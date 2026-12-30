"""`for x in xs` list loops: spine/fold/append analysis producing a
`ListLoopHelper` (a generated `F_j` + `F_j_fold` `≡ foldl` decl pair).

`analyze_list_for` runs where `analyze_for` (loops.py) recognizes a
`for x in xs` — the body must be assignments to non-accumulator names
(recomputed each iteration) plus `<list>.append(…)` accumulator
updates, possibly under `if`s. Non-affine `a = step(a, x)` updates
become "fold" accumulators; coupled updates are rejected.
"""

from __future__ import annotations

import ast
import dataclasses

from .errors import Loc, PyanttError
from .ir import (
    LOOP_ACC,
    LOOP_CAP,
    LOOP_ELEM,
    Expr,
    ExprKind,
    ListLoopHelper,
    Sort,
    Ty,
    TyKind,
    dead_expr,
    tys_compatible,
)
from .loops import (
    _FOR_DOCS,
    LoopOutcome,
    _assigned_names,
    _cap_names,
    _cap_var,
    _docstring_stmt,
    _scan_body,
    _subst_caps,
    append_call,
)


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
