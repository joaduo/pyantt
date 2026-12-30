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
            from .list_loops import analyze_list_for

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


