"""Bounded `for i in range(…)` loops: recognition + invariant synthesis.

A `for` loop is verified without user-supplied invariants by lowering it
to structural recursion on native-ℕ fuel:

- *Accumulators* (`a += d`, `a = a ± d`, with `d` free of the induction
  variable and of other accumulators) ride a generated recursive helper
  `L`; its spec is the affine invariant `L f … a ≡ a + of_nat f · d`,
  proved by clauses mirroring `L` (the induction hypothesis is the
  recursive spec call).
- *Recomputed* variables (`x = E` where `E` is affine in `i`, captured
  vars and class-A accumulators) get the closed form `E(i_last)` under a
  `cond` on `b - a ≤ 0` — no helper needed.
- Everything else — `i`-dependent increments (`s += i`), coupled or
  geometric accumulators (`x *= 2`, `x += y`), conditional updates,
  break/continue/return, nested loops — is rejected with a message
  pointing at docs/subset.md for the accepted shapes.

The loop body's statements are executed *symbolically once*: each
assigned variable's value is tracked as an affine form
`c_i·i + Σ cₖ·acc_k + residual`, where coefficients are integer
literals and the residual is an opaque ℤ expression over captured
pre-loop variables (`cap:<name>` binder keys).
"""

from __future__ import annotations

import ast
import dataclasses
from dataclasses import dataclass, field

from .errors import Loc, PyanttError
from .ir import (
    LOOP_ACC,
    LOOP_CAP,
    LOOP_ELEM,
    LOOP_FUEL,
    Expr,
    ExprKind,
    ListLoopHelper,
    LoopHelper,
    Sort,
    Ty,
    TyKind,
    dead_expr,
    ty_of_sort,
    tys_compatible,
)

_FOR_DOCS = "see docs/subset.md for the accepted `for` shapes"


def append_call(node: ast.expr) -> tuple[str, ast.Call] | None:
    """`<name>.append(…)` — (target name, call node) for a method-call
    expression on a plain name, else None."""
    if (
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Attribute)
        and node.func.attr == "append"
        and isinstance(node.func.value, ast.Name)
    ):
        return node.func.value.id, node
    return None


def _docstring_stmt(st: ast.stmt) -> bool:
    return (
        isinstance(st, ast.Expr)
        and isinstance(st.value, ast.Constant)
        and isinstance(st.value.value, str)
    )


def _int_lit(e: Expr | None) -> int | None:
    if e is not None and e.kind == ExprKind.CONST and e.sort is Sort.INT and isinstance(e.value, int):
        return int(e.value)
    return None


class _Form:
    """Affine form `i·i_coeff + Σ coeff·acc + res` over the loop state.

    `i` and `accs` hold integer-literal coefficients; `res` is an opaque
    ℤ Expr over `var` nodes keyed `cap:<name>` (pre-loop variables are
    constants for the loop).
    """

    __slots__ = ("i", "accs", "res")

    def __init__(
        self, i: int = 0, accs: dict[str, int] | None = None, res: Expr | None = None
    ) -> None:
        self.i = i
        self.accs = accs if accs is not None else {}
        self.res = res

    def pure_res(self) -> bool:
        return self.i == 0 and not self.accs


def _res_op(op: str, a: Expr | None, b: Expr | None, loc: Loc | None) -> Expr | None:
    """Combine residual exprs with `+`/`-`, folding integer literals.

    Fold `±0` away too — keeping `n - 𝟘`-shaped atoms around measurably
    costs the backend tactics' case-split budget.
    """
    for x in (a, b):
        if x is not None and x.sort is not Sort.INT:
            raise PyanttError("arithmetic inside `for` must be on ints", loc)
    if a is None:
        return b if op == "+" else _res_neg(b, loc)
    if b is None:
        return a
    ca, cb = _int_lit(a), _int_lit(b)
    if ca is not None and cb is not None:
        v = ca + cb if op == "+" else ca - cb
        return Expr.const(v, loc=loc)
    if cb == 0:
        return a
    if ca == 0:
        return b if op == "+" else _res_neg(b, loc)
    return Expr(ExprKind.BINOP, Sort.INT, value=op, children=(a, b), loc=loc)


def _res_neg(e: Expr | None, loc: Loc | None) -> Expr | None:
    if e is None:
        return None
    c = _int_lit(e)
    if c is not None:
        return Expr.const(-c, loc=loc)
    if e.sort is not Sort.INT:
        raise PyanttError("arithmetic inside `for` must be on ints", loc)
    return Expr(ExprKind.NEG, Sort.INT, children=(e,), loc=loc)


def _res_scale(e: Expr | None, k: int, loc: Loc | None) -> Expr | None:
    if e is None or k == 0:
        return None
    if k == 1:
        return e
    c = _int_lit(e)
    if c is not None:
        return Expr.const(c * k, loc=loc)
    return Expr(
        ExprKind.BINOP, Sort.INT, value="*", children=(Expr.const(k, loc=loc), e), loc=loc
    )


def _res_mul(a: Expr | None, b: Expr | None, loc: Loc | None) -> Expr | None:
    if a is None or b is None:
        return None
    ca, cb = _int_lit(a), _int_lit(b)
    if ca is not None and cb is not None:
        return Expr.const(ca * cb, loc=loc)
    if cb in (0, 1):
        return Expr.const(0, loc=loc) if cb == 0 else a
    if ca in (0, 1):
        return Expr.const(0, loc=loc) if ca == 0 else b
    return Expr(ExprKind.BINOP, Sort.INT, value="*", children=(a, b), loc=loc)


def _form_merge(f: _Form, g: _Form, sign: int, loc: Loc | None) -> _Form:
    i = f.i + sign * g.i
    accs = dict(f.accs)
    for name, c in g.accs.items():
        accs[name] = accs.get(name, 0) + sign * c
        if accs[name] == 0:
            del accs[name]
    res = _res_op("+" if sign > 0 else "-", f.res, g.res, loc)
    return _Form(i, accs, res)


def _form_scale(f: _Form, k: int, loc: Loc | None) -> _Form:
    return _Form(
        f.i * k, {a: c * k for a, c in f.accs.items()}, _res_scale(f.res, k, loc)
    )


def _form_mul(f: _Form, g: _Form, loc: Loc | None) -> _Form:
    fr, gr = f.pure_res(), g.pure_res()
    if fr and gr:
        return _Form(res=_res_mul(f.res, g.res, loc))
    if gr:
        k = _int_lit(g.res)
        if k is not None:
            return _form_scale(f, k, loc)
    if fr:
        k = _int_lit(f.res)
        if k is not None:
            return _form_scale(g, k, loc)
    raise PyanttError(f"nonlinear update inside `for`: the update is not affine — {_FOR_DOCS}", loc)


def _cap_var(name: str, e: Expr) -> Expr:
    return Expr(ExprKind.VAR, e.sort, value=LOOP_CAP + name, ty=e.ty or ty_of_sort(e.sort))


def _cap_names(e: Expr, out: set[tuple[str, Ty]]) -> None:
    if e.kind == ExprKind.VAR and isinstance(e.value, str) and e.value.startswith(LOOP_CAP):
        out.add((e.value[len(LOOP_CAP):], e.ty))
    for c in e.children:
        _cap_names(c, out)


def _subst_caps(e: Expr, env: dict[str, Expr]) -> Expr:
    """Replace `var cap:<name>` nodes by the pre-loop env expressions."""
    if e.kind == ExprKind.VAR and isinstance(e.value, str) and e.value.startswith(LOOP_CAP):
        return env[e.value[len(LOOP_CAP):]]
    if e.children:
        return dataclasses.replace(
            e, children=tuple(_subst_caps(c, env) for c in e.children)
        )
    return e


@dataclass
class LoopOutcome:
    """What analyzing one `for` statement produces for the caller."""

    helper: LoopHelper | None
    entries: dict[str, Expr] = field(default_factory=dict)  # post-loop env entries
    scoped: tuple[str, ...] = ()  # names to drop from env (the loop variable)
    fresh: tuple[str, ...] = ()  # bound only inside the loop (possibly unbound)


_LOOP_REJECT = (
    (ast.Break, "`break` inside `for` is not supported — " + _FOR_DOCS),
    (ast.Continue, "`continue` inside `for` is not supported — " + _FOR_DOCS),
    (
        ast.Return,
        "`return` inside `for` is not supported (early exit) — restructure, or " + _FOR_DOCS,
    ),
    ((ast.For, ast.AsyncFor, ast.While), "nested loops are not supported yet"),
    (ast.Try, "`try` inside `for` is not supported"),
    ((ast.With, ast.AsyncWith), "`with` inside `for` is not supported"),
    (
        ast.Assert,
        "`assert` inside `for` is not supported — the invariant "
        "synthesis cannot state per-iteration obligations",
    ),
)


def _scan_body(stmts: list[ast.stmt], allow_append: bool = False) -> None:
    """Reject forbidden constructs anywhere inside the loop body.

    `allow_append` (set by `analyze_list_for`) lets `<list>.append(…)`
    calls appear under `if` — they lower to a conditional `++` delta.
    Other expression statements under `if` are rejected like conditional
    assignments (silently dropping them would be unsound).
    """
    for st in stmts:
        for node in ast.walk(st):
            for types, msg in _LOOP_REJECT:
                if isinstance(node, types):
                    raise PyanttError(msg, Loc.from_node(node))
            if isinstance(node, ast.If):
                for sub in ast.walk(node):
                    if isinstance(sub, (ast.Assign, ast.AnnAssign, ast.AugAssign)):
                        raise PyanttError(
                            "conditional updates inside `for` are not supported yet — " + _FOR_DOCS,
                            Loc.from_node(sub),
                        )
                    if isinstance(sub, ast.Expr) and not _docstring_stmt(sub):
                        if allow_append and append_call(sub.value) is not None:
                            continue
                        raise PyanttError(
                            "conditional updates inside `for` are not supported yet — "
                            + (
                                "only `<list>.append(…)` calls may be guarded by `if`"
                                if allow_append
                                else _FOR_DOCS
                            ),
                            Loc.from_node(sub),
                        )
            elif isinstance(node, (ast.NamedExpr, ast.Global, ast.Nonlocal, ast.Raise, ast.Delete)):
                raise PyanttError(
                    f"unsupported inside `for`: {type(node).__name__}", Loc.from_node(node)
                )


def _assigned_names(stmts: list[ast.stmt]) -> set[str]:
    """Names the loop body may update — assignment targets plus
    `<name>.append(…)` targets (also under `if`; conditional assignments
    are rejected by `_scan_body` anyway)."""
    out: set[str] = set()
    for st in stmts:
        for node in ast.walk(st):
            if isinstance(node, ast.Assign):
                out.update(t.id for t in node.targets if isinstance(t, ast.Name))
            elif isinstance(node, (ast.AnnAssign, ast.AugAssign)) and isinstance(
                node.target, ast.Name
            ):
                out.add(node.target.id)
            elif isinstance(node, ast.Expr):
                ref = append_call(node.value)
                if ref is not None:
                    out.add(ref[0])
    return out


def analyze_for(compiler, stmt: ast.For, env: dict[str, Expr]) -> LoopOutcome:
    """Analyze one `for i in range(…)` statement; return env updates.

    `compiler` is the enclosing `BodyCompiler` (used for `_value`/`_value_in`
    so range bounds and residual sub-expressions compile identically to the
    rest of the body). `env` is the pre-loop environment (python name → Expr).
    """
    loc = Loc.from_node(stmt)
    if stmt.orelse:
        raise PyanttError(
            "`for … else` is not supported — " + _FOR_DOCS, Loc.from_node(stmt.orelse[0])
        )
    it = stmt.iter
    if not (isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range"):
        source = compiler._value(it, env)
        if source.sort is Sort.LIST:
            return analyze_list_for(compiler, stmt, source, env)
        raise PyanttError(
            "`for` is only supported over `range(…)` and `list[…]` values "
            f"(got {source.ty.value if source.ty else source.sort.value})",
            Loc.from_node(it),
        )
    if not isinstance(stmt.target, ast.Name):
        raise PyanttError(
            "`for` loop target must be a plain name — tuple/subscript targets are not supported",
            Loc.from_node(stmt.target),
        )
    i_name = stmt.target.id
    if it.keywords or any(isinstance(a, ast.Starred) for a in it.args):
        raise PyanttError("`range` takes positional arguments only", Loc.from_node(it))
    if not 1 <= len(it.args) <= 3:
        raise PyanttError("`range` takes 1–3 arguments", loc)
    _scan_body(stmt.body)
    assigned = _assigned_names(stmt.body)
    if i_name in assigned:
        raise PyanttError(
            f"assignment to the loop variable `{i_name}` is not supported "
            "(range rebinding makes it dead code)",
            loc,
        )

    if len(it.args) == 1:
        a_expr, b_expr = Expr.const(0, loc=loc), compiler._value(it.args[0], env)
    else:
        a_expr = compiler._value(it.args[0], env)
        b_expr = compiler._value(it.args[1], env)
    step = 1
    if len(it.args) == 3:
        s_node = it.args[2]
        if not (
            isinstance(s_node, ast.Constant)
            and isinstance(s_node.value, int)
            and not isinstance(s_node.value, bool)
        ):
            raise PyanttError(
                "loop step must be a positive int literal (`range(a, b, s)`)",
                Loc.from_node(s_node),
            )
        step = int(s_node.value)
        if step <= 0:
            raise PyanttError(
                f"loop step must be positive, got {step} — descending ranges are not supported",
                Loc.from_node(s_node),
            )
    if a_expr.sort is not Sort.INT or b_expr.sort is not Sort.INT:
        raise PyanttError("`range` bounds must be int", loc)

    # -- symbolic execution over affine forms ------------------------------
    cap_env = {
        name: _cap_var(name, e)
        for name, e in env.items()
        if name not in assigned and name != i_name
    }
    forms: dict[str, _Form] = {i_name: _Form(i=1)}
    for name in env:
        if name in assigned:
            forms[name] = _Form(accs={name: 1})
        else:
            forms[name] = _Form(res=cap_env[name])

    def forms_eval(node: ast.expr) -> _Form:
        return _eval(compiler, node, forms, cap_env, i_name, assigned, env)

    for st in stmt.body:
        if isinstance(st, ast.Assign):
            if len(st.targets) != 1 or not isinstance(st.targets[0], ast.Name):
                raise PyanttError(
                    "only assignment to a plain name is supported inside `for`",
                    Loc.from_node(st.targets[0] if st.targets else st),
                )
            forms[st.targets[0].id] = forms_eval(st.value)
        elif isinstance(st, ast.AnnAssign):
            if not isinstance(st.target, ast.Name) or st.value is None:
                raise PyanttError(
                    "only assignment to a plain name is supported inside `for`",
                    Loc.from_node(st),
                )
            forms[st.target.id] = forms_eval(st.value)
        elif isinstance(st, ast.AugAssign):
            if not isinstance(st.target, ast.Name):
                raise PyanttError(
                    "only assignment to a plain name is supported inside `for`",
                    Loc.from_node(st),
                )
            name = st.target.id
            cur = forms.get(name)
            if cur is None:
                raise PyanttError(
                    f"`{name}` is not bound before the loop's `+=` — accumulators "
                    "must be initialized before `for`",
                    Loc.from_node(st),
                )
            rhs = forms_eval(st.value)
            op = type(st.op)
            if op is ast.Add:
                forms[name] = _form_merge(cur, rhs, 1, loc)
            elif op is ast.Sub:
                forms[name] = _form_merge(cur, rhs, -1, loc)
            elif op is ast.Mult:
                forms[name] = _form_mul(cur, rhs, loc)
            else:
                raise PyanttError(
                    f"`{type(st.op).__name__}=` inside `for` is not supported "
                    f"(non-affine update) — {_FOR_DOCS}",
                    Loc.from_node(st),
                )
        elif isinstance(st, (ast.If, ast.Pass)):
            continue  # pure `if`s (no assignments — checked by _scan_body) are no-ops
        elif _docstring_stmt(st):
            continue
        elif isinstance(st, ast.Expr) and append_call(st.value) is not None:
            raise PyanttError(
                f"`{append_call(st.value)[0]}.append(…)` inside `for i in range(…)` "
                "is not supported — list accumulation needs a `for x in xs` loop",
                Loc.from_node(st),
            )
        else:
            raise PyanttError(
                f"unsupported statement inside `for`: {type(st).__name__}",
                Loc.from_node(st),
            )

    # -- range/fuel geometry ----------------------------------------------
    b_minus_a = (
        b_expr
        if _int_lit(a_expr) == 0
        else Expr(ExprKind.BINOP, Sort.INT, value="-", children=(b_expr, a_expr), loc=loc)
    )
    if step == 1:
        q = b_minus_a
    else:
        q = Expr(
            ExprKind.BINOP,
            Sort.INT,
            value="//",
            children=(
                Expr(
                    ExprKind.BINOP, Sort.INT, value="+",
                    children=(b_minus_a, Expr.const(step - 1, loc=loc)), loc=loc,
                ),
                Expr.const(step, loc=loc),
            ),
            loc=loc,
        )
    fuel = Expr(ExprKind.TONAT, Sort.NAT, children=(q,), loc=loc)
    test = Expr(
        ExprKind.CMP,
        Sort.BOOL,
        value="==",
        children=(
            Expr(
                ExprKind.OFNAT, Sort.INT,
                children=(Expr(ExprKind.TONAT, Sort.NAT, children=(b_minus_a,)),), loc=loc,
            ),
            Expr.const(0, loc=loc),
        ),
        loc=loc,
    )
    q_minus_1 = Expr(ExprKind.BINOP, Sort.INT, value="-", children=(q, Expr.const(1, loc=loc)), loc=loc)
    stride = (
        q_minus_1
        if step == 1
        else Expr(ExprKind.BINOP, Sort.INT, value="*", children=(q_minus_1, Expr.const(step, loc=loc)), loc=loc)
    )
    i_last = stride if _int_lit(a_expr) == 0 else Expr(
        ExprKind.BINOP, Sort.INT, value="+", children=(a_expr, stride), loc=loc
    )

    # -- classify assigned vars -------------------------------------------
    entries: dict[str, Expr] = {}
    fresh: list[str] = []
    helper_accs: list[tuple[str, Expr]] = []  # (name, residual delta)
    overwrites: list[str] = []  # class-B names, resolved below

    for name in sorted(assigned):
        entry = env.get(name)
        f = forms[name]
        if f.i == 0 and f.accs == {name: 1} and f.res is None:
            continue  # effectively unchanged (e.g. `x = x`)
        if entry is None:
            fresh.append(name)
            continue
        if entry.sort is not Sort.INT:
            raise PyanttError(
                f"loop variable `{name}` must be int — other accumulator types "
                f"are not supported",
                loc,
            )
        self_c = f.accs.get(name, 0)
        others = {a: c for a, c in f.accs.items() if a != name}
        if self_c == 1 and f.i == 0 and not others:
            assert f.res is not None
            helper_accs.append((name, f.res))
        elif self_c == 0:
            overwrites.append(name)
        elif self_c != 0 and self_c != 1:
            raise PyanttError(
                f"nonlinear accumulator `{name}` (its coefficient is {self_c}, "
                f"e.g. `x *= k`) — {_FOR_DOCS}",
                loc,
            )
        elif f.i != 0:
            raise PyanttError(
                f"loop accumulator `{name}` depends on the induction variable "
                f"`{i_name}` (the closed form is quadratic) — {_FOR_DOCS}",
                loc,
            )
        else:
            raise PyanttError(
                f"accumulator `{name}` reads another loop-carried variable "
                f"(coupled updates are quadratic) — {_FOR_DOCS}",
                loc,
            )

    helper: LoopHelper | None = None
    loopcall: Expr | None = None
    acc_delta: dict[str, Expr] = {}
    if helper_accs:
        accs = tuple(n for n, _ in helper_accs)
        deltas = tuple(d for _, d in helper_accs)
        cap_set: set[tuple[str, Ty]] = set()
        for d in deltas:
            _cap_names(d, cap_set)
        caps = tuple(sorted(cap_set))
        for cname, cty in caps:
            if cty is None:
                raise PyanttError(
                    f"cannot determine the type of captured variable `{cname}`", loc
                )
        helper = LoopHelper(
            id=f"{compiler.module}.{compiler.self_name}#loop{len(compiler.loop_helpers) + 1}",
            owner=compiler.self_name,
            index=len(compiler.loop_helpers) + 1,
            i_name=i_name,
            a=a_expr,
            b=b_expr,
            step=step,
            q=q,
            caps=caps,
            accs=accs,
            deltas=deltas,
            loc=loc,
        )
        loopcall = Expr(
            ExprKind.LOOPCALL,
            Sort.INT if len(accs) == 1 else Sort.TUPLE,
            children=(
                fuel,
                *(env[c] for c, _ in caps),
                *(env[a] for a in accs),
            ),
            value=helper.id,
            loc=loc,
            ty=Ty.INT if len(accs) == 1 else Ty.tuple(*(Ty.INT for _ in accs)),
        )
        acc_delta = dict(helper_accs)
        for j, name in enumerate(accs):
            entries[name] = (
                loopcall
                if len(accs) == 1
                else Expr.proj(loopcall, j, loc=loc)
            )

    # class-B recomputes: E(i ↦ i_last, acc ↦ entry + (q - 1)·d, caps ↦ env)
    for name in overwrites:
        f = forms[name]
        terms: list[Expr] = []
        if f.i != 0:
            terms.append(i_last if f.i == 1 else Expr(
                ExprKind.BINOP, Sort.INT, value="*",
                children=(Expr.const(f.i, loc=loc), i_last), loc=loc,
            ))
        for acc, c in f.accs.items():
            d = acc_delta.get(acc)
            if d is None:
                raise PyanttError(
                    f"`{name}` reads loop variable `{acc}`, which is recomputed "
                    f"per-iteration — only reads of accumulators are "
                    f"supported — {_FOR_DOCS}",
                    loc,
                )
            prev = Expr(
                ExprKind.BINOP, Sort.INT, value="+",
                children=(
                    env[acc],
                    Expr(
                        ExprKind.BINOP, Sort.INT, value="*",
                        children=(q_minus_1, _subst_caps(d, env)), loc=loc,
                    ),
                ),
                loc=loc,
            )
            terms.append(prev if c == 1 else Expr(
                ExprKind.BINOP, Sort.INT, value="*",
                children=(Expr.const(c, loc=loc), prev), loc=loc,
            ))
        if f.res is not None:
            if f.res.sort is not Sort.INT:
                raise PyanttError(
                    f"loop assignments must keep `{name}`'s type (int)", loc
                )
            terms.append(_subst_caps(f.res, env))
        e_closed = terms[0]
        for t in terms[1:]:
            e_closed = Expr(ExprKind.BINOP, Sort.INT, value="+", children=(e_closed, t), loc=loc)
        entries[name] = Expr(
            ExprKind.ITE, Sort.INT, children=(test, env[name], e_closed), loc=loc
        )

    return LoopOutcome(
        helper=helper,
        entries=entries,
        scoped=(i_name,),
        fresh=tuple(sorted(fresh)),
    )


def _eval(
    compiler,
    node: ast.expr,
    forms: dict[str, _Form],
    cap_env: dict[str, Expr],
    i_name: str,
    assigned: set[str],
    env: dict[str, Expr],
) -> _Form:
    """Evaluate an expression in affine-form space.

    Affine positions (names, int literals, `+`/`-`/literal-scaled `*`,
    unary `-`) produce forms; anything else must be a pure residual —
    evaluated against `cap_env` where only captured pre-loop variables
    resolve (the induction variable and accumulators are absent on
    purpose).
    """
    loc = Loc.from_node(node)
    if isinstance(node, ast.Constant):
        if isinstance(node.value, (bool, int, float)):
            return _Form(res=Expr.const(node.value, loc=loc))
        raise PyanttError(
            f"unsupported constant {node.value!r} inside `for` (only int, float and bool literals)",
            loc,
        )
    if isinstance(node, ast.Name):
        f = forms.get(node.id)
        if f is not None:
            return f
        if node.id in compiler.possibly_unbound:
            raise PyanttError(f"variable `{node.id}` may be unbound on some path", loc)
        if node.id in compiler.loop_locals:
            raise PyanttError(
                f"loop variable `{node.id}` is scoped to its loop — it cannot be used here",
                loc,
            )
        raise PyanttError(f"undefined name `{node.id}`", loc)
    if isinstance(node, ast.BinOp) and type(node.op) in (ast.Add, ast.Sub, ast.Mult):
        left = _eval(compiler, node.left, forms, cap_env, i_name, assigned, env)
        right = _eval(compiler, node.right, forms, cap_env, i_name, assigned, env)
        if isinstance(node.op, ast.Add):
            return _form_merge(left, right, 1, loc)
        if isinstance(node.op, ast.Sub):
            return _form_merge(left, right, -1, loc)
        return _form_mul(left, right, loc)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
        f = _eval(compiler, node.operand, forms, cap_env, i_name, assigned, env)
        if isinstance(node.op, ast.UAdd):
            return f
        return _form_scale(f, -1, loc)
    # non-affine position: the expression must mention only captured vars
    for sub in ast.walk(node):
        if isinstance(sub, ast.Name) and (sub.id == i_name or sub.id in assigned):
            raise PyanttError(
                f"`{sub.id}` cannot appear in a non-affine position inside `for` — {_FOR_DOCS}",
                Loc.from_node(sub),
            )
    return _Form(res=compiler._value_in(node, cap_env))


# -- `for x in xs` (list spine recursion) ---------------------------------


def _binder_names(e: Expr, out: set[str]) -> None:
    """All `var` values of a residual (`cap:`/`acc:`/`elem` keys)."""
    if e.kind == ExprKind.VAR:
        out.add(str(e.value))
    for c in e.children:
        _binder_names(c, out)


def _has_acc_binder(e: Expr) -> bool:
    """Whether a residual mentions any loop-carried `acc:` binder."""
    if e.kind == ExprKind.VAR:
        return str(e.value).startswith(LOOP_ACC)
    return any(_has_acc_binder(c) for c in e.children)


def _spine_terms(e: Expr, acc_sort: Sort) -> list[tuple[int, Expr]]:
    """Flatten `t₁ ⊕ t₂ ⊕ …` into `(sign, term)` pairs — `+`/`-` for ints
    (sign ±1), `++` for lists (append is non-commutative: sign is +1 and
    the ORDER of the terms is the concatenation order)."""
    if acc_sort is Sort.INT:
        if e.kind == ExprKind.BINOP and e.value == "+":
            return _spine_terms(e.children[0], acc_sort) + _spine_terms(e.children[1], acc_sort)
        if e.kind == ExprKind.BINOP and e.value == "-":
            return _spine_terms(e.children[0], acc_sort) + [
                (-s, t) for s, t in _spine_terms(e.children[1], acc_sort)
            ]
        return [(1, e)]
    if e.kind == ExprKind.APPEND:
        return _spine_terms(e.children[0], acc_sort) + _spine_terms(e.children[1], acc_sort)
    return [(1, e)]


def _fold_terms(terms: list[tuple[int, Expr]], sort: Sort, loc: Loc) -> Expr:
    """Recombine a signed spine — `pos - neg` for ints, `d₁ ++ d₂ …` for lists."""
    if sort is Sort.LIST:
        acc = terms[0][1]
        for _, t in terms[1:]:
            acc = Expr(ExprKind.APPEND, Sort.LIST, children=(acc, t), loc=loc, ty=acc.ty)
        return acc
    pos = [t for s, t in terms if s > 0]
    neg = [t for s, t in terms if s < 0]
    ps = pos[0] if pos else Expr.const(0, loc=loc)
    for t in pos[1:]:
        ps = Expr(ExprKind.BINOP, Sort.INT, value="+", children=(ps, t), loc=loc, ty=Ty.INT)
    if not neg:
        return ps
    ns = neg[0]
    for t in neg[1:]:
        ns = Expr(ExprKind.BINOP, Sort.INT, value="+", children=(ns, t), loc=loc, ty=Ty.INT)
    return Expr(ExprKind.BINOP, Sort.INT, value="-", children=(ps, ns), loc=loc, ty=Ty.INT)


def _is_elem_singleton(d: Expr) -> bool:
    """`[x]`-shaped delta: a one-element list literal of the loop var —
    its shadow is the identity, so the helper spec states `a ++ xs`
    directly (no `E` decl)."""
    return (
        d.kind == ExprKind.LIST
        and len(d.children) == 1
        and d.children[0].kind == ExprKind.VAR
        and d.children[0].value == LOOP_ELEM
    )


def _apply_append(
    compiler,
    name: str,
    call: ast.Call,
    iter_env: dict[str, Expr],
    residuals: dict[str, Expr],
    guards: tuple[Expr, ...],
    loc: Loc,
) -> None:
    """`name.append(e)` — possibly under `if` guards — inside `for x in xs`:
    the residual `name ++ (e-list if guards hold else [])`."""
    if len(call.args) != 1 or call.keywords or any(
        isinstance(a, ast.Starred) for a in call.args
    ):
        raise PyanttError("`append` takes exactly one positional argument", loc)
    target = iter_env.get(name)
    if target is None:
        raise PyanttError(
            f"`{name}` is not bound before the loop — `append` accumulators "
            "must be initialized before `for`",
            loc,
        )
    if target.sort is not Sort.LIST or (
        target.ty is not None and target.ty.kind in (TyKind.STR, TyKind.BYTES)
    ):
        raise PyanttError(
            f"`{name}.append(…)` needs a list target — `{name}` is "
            f"{target.ty.value if target.ty else target.sort.value}",
            loc,
        )
    elem_ty = target.ty.args[0] if target.ty is not None and target.ty.args else None
    arg = compiler._value_in(
        call.args[0], iter_env, elem_ty,
        desc=f"`{name}.append(…)` expects an element of type ",
    )
    item = Expr.list((arg,), ty=Ty.list(arg.ty or elem_ty), loc=loc)
    if guards:
        cond = guards[0]
        for g in guards[1:]:
            cond = Expr(
                ExprKind.BINOP, Sort.BOOL, value="&&", children=(cond, g), ty=Ty.BOOL
            )
        item = Expr(
            ExprKind.ITE, Sort.LIST,
            children=(cond, item, Expr.list((), ty=item.ty, loc=loc)),
            loc=loc, ty=item.ty,
        )
    residuals[name] = Expr(
        ExprKind.APPEND, Sort.LIST, children=(target, item), loc=loc,
        ty=target.ty if target.ty is not None and target.ty.args else item.ty,
    )
    iter_env[name] = residuals[name]


def _append_stmts(
    compiler,
    stmts: list[ast.stmt],
    iter_env: dict[str, Expr],
    residuals: dict[str, Expr],
    guards: tuple[Expr, ...],
) -> None:
    """Process statements under an `if` (or nested `if`s) inside
    `for x in xs` — `_scan_body` restricted the shape to
    `<list>.append(…)` calls, `pass`, docstrings and nested `if`s."""
    for st in stmts:
        ref = append_call(st.value) if isinstance(st, ast.Expr) else None
        if ref is not None:
            _apply_append(
                compiler, ref[0], ref[1], iter_env, residuals, guards,
                Loc.from_node(st),
            )
        elif isinstance(st, ast.If):
            _cond_append(compiler, st, iter_env, residuals, guards)
        elif isinstance(st, ast.Pass) or _docstring_stmt(st):
            continue
        else:
            raise PyanttError(
                f"unsupported statement inside `for`: {type(st).__name__}",
                Loc.from_node(st),
            )


def _cond_append(
    compiler,
    st: ast.If,
    iter_env: dict[str, Expr],
    residuals: dict[str, Expr],
    guards: tuple[Expr, ...],
) -> None:
    """`if c: …append… [else: …append…]` — the `then` side is guarded by
    `c`, the `else` side by `¬c` (`elif` chains nest as `else`-`if`s)."""
    test = compiler._bool_test(st.test, iter_env)
    _append_stmts(compiler, st.body, iter_env, residuals, (*guards, test))
    if st.orelse:
        neg = Expr(ExprKind.NOT, Sort.BOOL, children=(test,), ty=Ty.BOOL)
        _append_stmts(compiler, st.orelse, iter_env, residuals, (*guards, neg))


def analyze_list_for(
    compiler, stmt: ast.For, source: Expr, env: dict[str, Expr]
) -> LoopOutcome:
    """Analyze `for x in xs` where `source` (xs) is a `list[T]` Expr.

    Accumulators (`a = a ± d`, `a = a ++ d`, with `d` free of loop-carried
    variables) ride a spine-recursive helper `L : List T → caps → accs →
    accs` whose spec is `L xs c a ≡ a ⊕ Ψ_j` per acc — `Ψ` is a shadow
    function `E_j` for element-dependent deltas, the closed form
    `of_nat (length xs) · d_j` for element-free int deltas, and the
    source itself for `a += [x]` (the delta is the identity).
    Recomputed variables (`v = e(x, caps, accs)`, no self-reference) get a
    `cond`-guarded closed form: `e` at the last element (`get_or xs
    (length xs - 1)`) and the accumulators' penultimate values
    (`E_j (take (length xs - 1) xs)` — i.e. summed over `init xs`).
    """
    loc = Loc.from_node(stmt)
    if source.ty is None or not source.ty.listish or not source.ty.args:
        raise PyanttError(
            "cannot determine the element type of the iterated list — "
            "annotate the source (`for x in (xs : list[T])` needs a "
            "fully-known `list[T]`/`str`/`bytes`)",
            Loc.from_node(stmt.iter),
        )
    elem_ty = source.ty.args[0]
    _scan_body(stmt.body, allow_append=True)
    assigned = _assigned_names(stmt.body)

    # loop target: `x` or `a, b` (tuple unpack of a tuple element)
    target = stmt.target
    if isinstance(target, ast.Name):
        x_names = (target.id,)
    elif isinstance(target, (ast.Tuple, ast.List)) and all(
        isinstance(elt, ast.Name) for elt in target.elts
    ):
        x_names = tuple(elt.id for elt in target.elts)  # type: ignore[union-attr]
        if len(set(x_names)) != len(x_names):
            raise PyanttError("duplicate names in the `for` target", Loc.from_node(target))
        if elem_ty.kind != TyKind.TUPLE or len(elem_ty.args) != len(x_names):
            raise PyanttError(
                f"cannot unpack `{x_names}` — the element type is {elem_ty.value}",
                Loc.from_node(target),
            )
    else:
        raise PyanttError(
            "`for` loop target must be a plain name or a tuple of names "
            "(matching the element type)",
            Loc.from_node(target),
        )
    x_name = ", ".join(x_names)
    for n in x_names:
        if n in assigned:
            raise PyanttError(
                f"assignment to the loop variable `{n}` is not supported", loc
            )

    # residual env: unassigned names -> `cap:` vars, loop var -> `elem`,
    # each assigned var -> its current residual (init `acc:<name>`).
    elem_var = Expr(ExprKind.VAR, elem_ty.sort, value=LOOP_ELEM, ty=elem_ty)
    iter_env: dict[str, Expr] = {
        name: _cap_var(name, e)
        for name, e in env.items()
        if name not in assigned and name not in x_names
    }
    for j, n in enumerate(x_names):
        iter_env[n] = elem_var if len(x_names) == 1 else Expr.proj(elem_var, j)
    residuals: dict[str, Expr] = {}
    for name in sorted(assigned):
        if name in env:
            iter_env[name] = Expr(
                ExprKind.VAR, env[name].sort, value=LOOP_ACC + name, ty=env[name].ty
            )

    for st in stmt.body:
        if isinstance(st, ast.Assign):
            if len(st.targets) != 1 or not isinstance(st.targets[0], ast.Name):
                raise PyanttError(
                    "only assignment to a plain name is supported inside `for`",
                    Loc.from_node(st.targets[0] if st.targets else st),
                )
            residuals[st.targets[0].id] = compiler._value_in(st.value, iter_env)
            iter_env[st.targets[0].id] = residuals[st.targets[0].id]
        elif isinstance(st, ast.AnnAssign):
            if not isinstance(st.target, ast.Name) or st.value is None:
                raise PyanttError(
                    "only assignment to a plain name is supported inside `for`",
                    Loc.from_node(st),
                )
            residuals[st.target.id] = compiler._value_in(st.value, iter_env)
            iter_env[st.target.id] = residuals[st.target.id]
        elif isinstance(st, ast.AugAssign):
            if not isinstance(st.target, ast.Name):
                raise PyanttError(
                    "only assignment to a plain name is supported inside `for`",
                    Loc.from_node(st),
                )
            name = st.target.id
            if name not in residuals and name not in iter_env:
                raise PyanttError(
                    f"`{name}` is not bound before the loop's augmented "
                    "assignment — accumulators must be initialized before `for`",
                    Loc.from_node(st),
                )
            combined = ast.BinOp(
                left=ast.Name(id=name, ctx=ast.Load()), op=st.op, right=st.value
            )
            residuals[name] = compiler._value_in(ast.copy_location(combined, st), iter_env)
            iter_env[name] = residuals[name]
        elif isinstance(st, ast.If):
            # `if c: …append…` — conditional `++` deltas (`_scan_body`
            # restricted the shape); `if`s without updates are no-ops.
            if any(
                isinstance(sub, ast.Expr) and append_call(sub.value) is not None
                for sub in ast.walk(st)
            ):
                _cond_append(compiler, st, iter_env, residuals, ())
        elif isinstance(st, ast.Pass) or _docstring_stmt(st):
            continue
        elif isinstance(st, ast.Expr) and append_call(st.value) is not None:
            name, call = append_call(st.value)
            _apply_append(
                compiler, name, call, iter_env, residuals, (), Loc.from_node(st)
            )
        else:
            raise PyanttError(
                f"unsupported statement inside `for`: {type(st).__name__}",
                Loc.from_node(st),
            )

    # -- classify assigned vars ---------------------------------------------
    acc_rows: list[tuple[str, str, Expr, Ty]] = []  # (name, op, delta, acc_ty)
    recomputed: list[str] = []
    fresh: list[str] = []

    for name in sorted(assigned):
        if name not in env:
            fresh.append(name)
            continue
        r = residuals[name]
        if r.kind == ExprKind.VAR and r.value == LOOP_ACC + name:
            continue  # effectively unchanged (e.g. `x = x`)
        acc_ty = env[name].ty
        acc_key = LOOP_ACC + name
        r_names: set[str] = set()
        _binder_names(r, r_names)
        if acc_key not in r_names:
            recomputed.append(name)
            continue
        others = [n for n in r_names if n.startswith(LOOP_ACC) and n != acc_key]
        if others:
            raise PyanttError(
                f"accumulator `{name}` reads another loop-carried variable "
                f"(coupled updates are not supported) — {_FOR_DOCS}",
                loc,
            )
        # `r` reads its own accumulator — either the affine spine `a ⊕ d`
        # (d free of loop-carried vars) or a general fold step σ.
        if acc_ty is None or r.sort is not acc_ty.sort or (
            r.ty is not None and not tys_compatible(r.ty, acc_ty)
        ):
            raise PyanttError(
                f"loop accumulator `{name}`'s update must keep its type "
                f"({acc_ty.value if acc_ty else '?'} — got "
                f"{r.ty.value if r.ty else r.sort.value})",
                loc,
            )
        if acc_ty.listish and acc_ty.kind == TyKind.LIST and not acc_ty.args:
            # `out = []` left the element type unknown — take it from
            # the step's type when the step carries one.
            if r.ty is not None and r.ty.kind == TyKind.LIST and r.ty.args:
                acc_ty = r.ty
            else:
                raise PyanttError(
                    f"cannot infer the element type of list accumulator "
                    f"`{name}` — annotate it (`{name}: list[T] = []`)",
                    loc,
                )
        affine_ok = acc_ty.kind in (TyKind.INT, TyKind.BINT) or acc_ty.listish
        delta_terms: list[tuple[int, Expr]] = []
        if affine_ok:
            terms = _spine_terms(r, acc_ty.sort)
            hits = [
                i for i, (s, t) in enumerate(terms)
                if t.kind == ExprKind.VAR and t.value == acc_key
            ]
            if len(hits) == 1:
                delta_terms = [
                    (s, t) for i, (s, t) in enumerate(terms) if i != hits[0]
                ]
                affine_ok = (
                    terms[hits[0]][0] == 1
                    and not any(_has_acc_binder(t) for _, t in delta_terms)
                    and not (acc_ty.listish and hits[0] != 0)
                    and not (
                        acc_ty.listish
                        and any(s != 1 for s, _ in delta_terms)
                    )
                )
            else:
                affine_ok = False
        if not affine_ok:
            # fold step σ = r — the helper's ∷ clause steps `a ↦ σ` and a
            # generated `F_j` names the fold; any σ over the element,
            # captures and the accumulator itself is sound.
            acc_rows.append((name, "fold", r, acc_ty))
            continue
        delta = _fold_terms(delta_terms, acc_ty.sort, loc)
        if acc_ty.listish:
            op = "++"
        elif any(sg < 0 for sg, _ in delta_terms) and not any(
            sg > 0 for sg, _ in delta_terms
        ):
            op, delta = "-", _fold_terms(
                [(-s, t) for s, t in delta_terms], acc_ty.sort, loc
            )
        else:
            op = "+"
        acc_rows.append((name, op, delta, acc_ty))

    entries: dict[str, Expr] = {}
    cap_set: set[tuple[str, Ty]] = set()
    for _, _, d, _ in acc_rows:
        _cap_names(d, cap_set)
    for name in recomputed:
        _cap_names(residuals[name], cap_set)
    caps = tuple(sorted(cap_set))
    for cname, cty in caps:
        if cty is None:
            raise PyanttError(
                f"cannot determine the type of captured variable `{cname}`", loc
            )

    helper: ListLoopHelper | None = None
    if acc_rows:
        accs = tuple(n for n, _, _, _ in acc_rows)
        acc_ops = tuple(op for _, op, _, _ in acc_rows)
        acc_tys = tuple(ty for _, _, _, ty in acc_rows)
        deltas = tuple(d for _, _, d, _ in acc_rows)
        shadows: list[Expr | None] = []
        for n, op, d, _ in acc_rows:
            d_names: set[str] = set()
            _binder_names(d, d_names)
            if op == "fold":
                shadows.append(None)  # the `F_j` fold names the invariant
            elif op == "++" and _is_elem_singleton(d):
                shadows.append(None)  # spec uses the source itself (`a ++ xs`)
            elif op == "++" or LOOP_ELEM in d_names:
                shadows.append(d)
            else:
                shadows.append(None)  # element-free int delta: `of_nat len · d`
        helper = ListLoopHelper(
            id=f"{compiler.module}.{compiler.self_name}#loop{len(compiler.loop_helpers) + 1}",
            owner=compiler.self_name,
            index=len(compiler.loop_helpers) + 1,
            x_name=x_name,
            source=source,
            elem_ty=elem_ty,
            caps=caps,
            accs=accs,
            acc_tys=acc_tys,
            acc_ops=acc_ops,
            deltas=deltas,
            shadows=tuple(shadows),
            loc=loc,
        )
        ret_ty = acc_tys[0] if len(accs) == 1 else Ty.tuple(*acc_tys)
        loopcall = Expr(
            ExprKind.LOOPCALL, ret_ty.sort,
            children=(source, *(env[c] for c, _ in caps), *(env[a] for a in accs)),
            value=helper.id, loc=loc, ty=ret_ty,
        )
        for j, name in enumerate(accs):
            entries[name] = (
                loopcall if len(accs) == 1 else Expr.proj(loopcall, j, loc=loc)
            )

    # recomputed vars: `cond (len xs ≡ 0) v_pre e[elem ↦ last, acc ↦ penult]`
    if recomputed:
        len_src = Expr(ExprKind.LEN, Sort.INT, children=(source,), loc=loc, ty=Ty.INT)
        last_idx = Expr(
            ExprKind.BINOP, Sort.INT, value="-",
            children=(len_src, Expr.const(1, loc=loc)), loc=loc, ty=Ty.INT,
        )
        last = Expr(
            ExprKind.GETOR, elem_ty.sort,
            children=(source, last_idx, dead_expr(elem_ty)), loc=loc, ty=elem_ty,
        )
        penult_src = Expr(
            ExprKind.TAKE, Sort.LIST, children=(source, last_idx), loc=loc, ty=source.ty,
        )
        penult: dict[str, Expr] = {}
        if acc_rows and helper is not None:
            for j, (name, op, d, _) in enumerate(acc_rows):
                base = env[name]
                if op == "fold":
                    # penultimate fold value: `F_j (init xs) c… a`
                    penult[name] = Expr(
                        ExprKind.FOLDCALL, helper.acc_tys[j].sort,
                        value=(helper.id, j),
                        children=(
                            penult_src,
                            *(env[c] for c, _ in caps),
                            base,
                        ),
                        loc=loc, ty=helper.acc_tys[j],
                    )
                elif helper.shadows[j] is not None:
                    e_app = Expr(
                        ExprKind.SHADOWCALL, helper.acc_tys[j].sort,
                        value=(helper.id, j),
                        children=(penult_src, *(env[c] for c, _ in caps)),
                        loc=loc, ty=helper.acc_tys[j],
                    )
                    penult[name] = Expr(
                        ExprKind.APPEND if op == "++" else "binop",
                        base.sort,
                        value=None if op == "++" else op,
                        children=(base, e_app), loc=loc, ty=base.ty,
                    )
                elif op == "++":  # `[x]`-singleton delta: penult = a ++ init xs
                    penult[name] = Expr(
                        ExprKind.APPEND, Sort.LIST, children=(base, penult_src),
                        loc=loc, ty=base.ty,
                    )
                else:  # const int delta: a ± (len - 1) · d
                    coef = Expr(
                        ExprKind.BINOP, Sort.INT, value="*",
                        children=(last_idx, _subst_caps(d, env)), loc=loc, ty=Ty.INT,
                    )
                    penult[name] = Expr(
                        ExprKind.BINOP, Sort.INT, value=op, children=(base, coef),
                        loc=loc, ty=Ty.INT,
                    )
        test = Expr(
            ExprKind.CMP, Sort.BOOL, value="==",
            children=(len_src, Expr.const(0, loc=loc)), loc=loc, ty=Ty.BOOL,
        )

        def subst_recomputed(e: Expr) -> Expr:
            if e.kind == ExprKind.VAR:
                v = str(e.value)
                if v == LOOP_ELEM:
                    return last
                if v.startswith(LOOP_CAP):
                    return env[v[len(LOOP_CAP):]]
                if v.startswith(LOOP_ACC):
                    return penult[v[len(LOOP_ACC):]]
            if e.children:
                return dataclasses.replace(
                    e, children=tuple(subst_recomputed(c) for c in e.children)
                )
            return e

        for name in recomputed:
            e_last = subst_recomputed(residuals[name])
            entries[name] = Expr(
                ExprKind.ITE, env[name].sort, children=(test, env[name], e_last),
                loc=loc, ty=env[name].ty,
            )

    return LoopOutcome(
        helper=helper,
        entries=entries,
        scoped=x_names,
        fresh=tuple(sorted(fresh)),
    )
