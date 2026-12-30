"""Pure analysis over the IR: call-site/path grouping, proof-obligation
predicates, solver-budget accounting, name substitution, and the
topological helpers `render_project` orders emissions by.
"""

from __future__ import annotations

import dataclasses

from ..ir import (
    LOOP_ACC,
    LOOP_CAP,
    LOOP_ELEM,
    LOOP_FUEL,
    LOOP_SRC,
    CalleeRef,
    Expr,
    Function,
    ListLoopHelper,
    Sort,
    SpecDecl,
    Ty,
    dead_expr,
    ty_of_sort,
)
def _call_sites_with_paths(
    body: Expr, base: tuple[tuple[Expr, bool], ...] = ()
) -> list[tuple[Expr, tuple[tuple[Expr, bool], ...]]]:
    """`call` nodes in post-order — a call's argument calls come first, so
    their facts are let-bound before the outer site needs them — each with
    the `ite` path conditions enclosing it (`(cond, polarity)` pairs like
    `_group_call_paths`; a call inside a test sits at the enclosing path
    level). `base` seeds the walk — the enclosing loop site's path for
    calls inside helper Ψ/invariant terms."""
    out: list[tuple[Expr, tuple[tuple[Expr, bool], ...]]] = []
    seen: set[Expr] = set()

    def walk(e: Expr, path: tuple[tuple[Expr, bool], ...]) -> None:
        if e.kind == "ite":
            c, t, el = e.children
            walk(c, path)
            walk(t, (*path, (c, True)))
            walk(el, (*path, (c, False)))
            return
        for ch in e.children:
            walk(ch, path)
        if e.kind == "call" and e not in seen:
            seen.add(e)
            out.append((e, path))

    walk(body, base)
    return out


def _scalar_ty(sort: Sort) -> Ty:
    ty = ty_of_sort(sort)
    assert ty is not None, f"non-scalar sort {sort}"
    return ty


def _deadify(e: Expr, refs: dict[CalleeRef, Ty]) -> Expr:
    """Replace `call` nodes into the recursion group with dead constants
    — the body of an `f_rec zero` clause, where no fuel remains for a
    nested call. `refs` maps the call refs to deadify (the self-ref of a
    single recursive fn, or every member of a mutual group) to their
    return types."""
    if e.kind == "call" and e.value in refs:
        return dead_expr(refs[e.value])
    if e.children:
        children = tuple(_deadify(c, refs) for c in e.children)
        if e.kind == "proj" and children[0].kind == "tuple":
            # proj on the fresh dead literal — collapse like the frontend does
            return children[0].children[int(e.value)]
        return dataclasses.replace(e, children=children)
    return e


def _group_call_paths(
    body: Expr, refs: frozenset[CalleeRef]
) -> list[tuple[Expr, tuple[tuple[Expr, bool], ...]]]:
    """`call` nodes into `refs` — the recursion group's call sites:
    self-calls of one `decreases` fn, or all member calls of a mutual
    group — in post-order, each with the `ite` path conditions enclosing
    it (`(Bool test, taken polarity)` pairs). A call inside a test sits
    at the enclosing path level."""
    out: list[tuple[Expr, tuple[tuple[Expr, bool], ...]]] = []

    def walk(e: Expr, path: tuple[tuple[Expr, bool], ...]) -> None:
        if e.kind == "ite":
            c, t, el = e.children
            walk(c, path)
            walk(t, (*path, (c, True)))
            walk(el, (*path, (c, False)))
            return
        for ch in e.children:
            walk(ch, path)
        if e.kind == "call" and e.value in refs:
            out.append((e, path))

    walk(body, ())
    # `a, b = f(…)` duplicates the call node — one obligation per *distinct*
    # site (structural equality keeps same-located duplicates out).
    return list(dict.fromkeys(out))


def _bool_prop(e: Expr, pol: bool) -> Expr:
    """A Bool test as a proposition (`pol`=True) or its negation — the
    path-condition binders of `f_size` decls."""
    if e.kind == "not":
        return _bool_prop(e.children[0], not pol)
    if e.kind == "binop" and e.value in ("&&", "||"):
        # && true → a × b;  || true → a ⊎ b;  && false → ¬a ⊎ ¬b;  || false → ¬a × ¬b
        kind = "pand" if (e.value == "&&") == pol else "por"
        return Expr(
            kind, Sort.PROP,
            children=tuple(_bool_prop(c, pol) for c in e.children),
        )
    if e.kind == "cmp" and e.sort is Sort.BOOL:
        op = str(e.value)
        if e.children[0].sort is Sort.INT:
            # int comparisons translate to prop-level comparisons
            if not pol:
                op = {"<": ">=", "<=": ">", ">": "<=", ">=": "<",
                      "==": "!=", "!=": "=="}[op]
            return Expr("cmp", Sort.PROP, value=op, children=e.children)
        # other Bool tests (float/bool cmp, calls, vars): `e ≡ true/false`
        return Expr(
            "cmp", Sort.PROP, value="==",
            children=(e, Expr.const(pol)),
        )
    if e.kind == "isnone":
        x = e.children[0]
        op = "==" if (e.value == "is_none") == pol else "!="
        return Expr("cmp", Sort.PROP, value=op, children=(x, Expr.none(x.ty)))
    if e.kind == "const" and e.sort is Sort.BOOL:
        return Expr("pconst", Sort.PROP, value=bool(e.value) == pol)
    return Expr(
        "cmp", Sort.PROP, value="==",
        children=(e, Expr.const(pol)),
    )


def _mod_atoms(e: Expr, out: list[Expr]) -> None:
    """Collect the dividend of every `a % b` binop — each needs
    `mod-lt-abs`/`mod_nonneg`/`abs_of_nonneg` tactic entries."""
    if e.kind == "binop" and e.value == "%":
        out.append(e.children[0])
    for c in e.children:
        _mod_atoms(c, out)


def _expr_has_kind(e: Expr, kind: str) -> bool:
    return e.kind == kind or any(_expr_has_kind(c, kind) for c in e.children)


def _ite_count(e: Expr) -> int:
    """`ite`/`cond` nodes in a tree — the driver of `grind`'s
    case-splitting cost."""
    return (1 if e.kind == "ite" else 0) + sum(
        _ite_count(c) for c in e.children
    )


# `grind (…) steps n` — a call-arg after the ruleset list, which antt
# caps at 12.8M. The 4M default suffices until the goal carries several
# nested `cond`s (each split multiplies the remaining work — a two-list
# `match` nest overflows it), so the budget scales with the goal trees'
# `ite` count.
_GRIND_STEPS_PER_ITE = 3_000_000
_GRIND_STEPS_CAP = 12_800_000


def _grind_budget(trees: list[Expr]) -> str:
    """` steps N` suffix for a `grind (…)` call, or "" when the `ite`
    count stays inside grind's 4M default."""
    steps = sum(_ite_count(t) for t in trees) * _GRIND_STEPS_PER_ITE
    if steps <= 4_000_000:
        return ""
    return f" steps {min(steps, _GRIND_STEPS_CAP)}"


def _const_int_term(e: Expr) -> bool:
    """A numeral-shaped int term: a literal, possibly negated."""
    if e.kind == "const" and e.sort is Sort.INT:
        return True
    inner = e.children[0] if e.children else None
    return (
        e.kind == "neg"
        and inner is not None
        and inner.kind == "const"
        and inner.sort is Sort.INT
    )


def _has_nonlinear_int(e: Expr) -> bool:
    """An int `*` between two non-numeral subterms or a `**` power —
    the solver-channel trigger. `x * 2`/`2 * x` stay linear (omega's
    numeral scaling already covers them). Descent stops at anything
    `reify` reads as an opaque atom (`cond`/`ite`, calls, collection
    reads, `isnone`…): a `*` buried inside one is invisible to the
    solvers but visible to `grind`'s case splits, so it must not
    trigger. `binop`/`neg` are the term algebra; `old`/`result`/
    `up`/`of_nat` are the transparent wrappers the solver instances
    read through."""
    if e.sort is Sort.PROP:
        # the comparison wrapper itself — scan its term operands
        return any(_has_nonlinear_int(c) for c in e.children)
    if e.sort is not Sort.INT:
        return False
    if e.kind == "binop":
        if e.value == "**":
            return not _const_int_term(e.children[0])
        if e.value == "*" and not (
            _const_int_term(e.children[0]) or _const_int_term(e.children[1])
        ):
            return True
        return any(_has_nonlinear_int(c) for c in e.children)
    if e.kind in ("neg", "old", "result", "up", "ofnat", "tonat"):
        return any(_has_nonlinear_int(c) for c in e.children)
    return False


def _int_cmp(e: Expr) -> bool:
    """An int comparison proposition — the shape `reify` reads."""
    return (
        e.kind == "cmp"
        and bool(e.children)
        and e.children[0].sort is Sort.INT
    )


def _expr_eq(a: Expr, b: Expr) -> bool:
    """Structural equality ignoring `loc`/`ty` — two atoms written the
    same are the same rewrite target even when they sit at different
    source positions (`Expr.__eq__` would keep them distinct)."""
    return (
        a.kind == b.kind
        and a.sort == b.sort
        and a.value == b.value
        and len(a.children) == len(b.children)
        and all(_expr_eq(x, y) for x, y in zip(a.children, b.children))
    )


def _expr_contains(e: Expr, sub: Expr) -> bool:
    """Structural subterm check (loc-insensitive)."""
    return _expr_eq(e, sub) or any(_expr_contains(c, sub) for c in e.children)


def _expr_uniq(exprs: list[Expr]) -> list[Expr]:
    out: list[Expr] = []
    for e in exprs:
        if not any(_expr_eq(e, u) for u in out):
            out.append(e)
    return out


# Kinds whose rendered heads never occur in a type's computed form:
# clause-compiled definitions elaborate to recursor applications
# (`foldl`/`foldr`, `length`, `get_or`/`lget_or`, `get_elem?`, `take`,
# `drop`, `◌++◌`, `cond`, `Option-elim`, `fraction`), and the generated
# `L`/`E`/`F` loop decls are erased by the spec's `unfolding` line. A
# `with` atom containing one is a pattern `rw` can't find.


def _prop_leaf(e: Expr, spec_bodies: "dict[CalleeRef, SpecDecl]") -> Expr:
    """Chase a `specref` leaf to its abbrev body — an `abbrev pub` is
    transparent, so `reify` sees the spec's statement, not its name."""
    seen: set[CalleeRef] = set()
    while e.kind == "specref":
        ref = e.value
        assert isinstance(ref, CalleeRef)
        if ref in seen:
            return e
        seen.add(ref)
        decl = spec_bodies.get(ref)
        if decl is None:
            return e
        e = decl.body
    return e


def _prop_conjuncts(e: Expr) -> list[tuple[Expr, str]]:
    """(leaf prop, projection suffix) pairs of an `all`/`pand`
    conjunction — mirroring the right-nested `×` (`infixr 2`) a binder
    `h : A × B × C` projects as `h.0`, `h.1.0`, `h.1.1`."""
    if e.kind == "pand" and len(e.children) == 2:
        return [
            *[(l, ".0" + s) for l, s in _prop_conjuncts(e.children[0])],
            *[(l, ".1" + s) for l, s in _prop_conjuncts(e.children[1])],
        ]
    if e.kind == "all" and len(e.children) > 1:
        # `all` renders `A × B × C` — a FLAT n-tuple (`×` flattens an
        # unparenthesized chain), so child i projects as `h.i`.
        out: list[tuple[Expr, str]] = []
        for i, c in enumerate(e.children):
            out.extend((l, f".{i}" + s) for l, s in _prop_conjuncts(c))
        return out
    return [(e, "")]


def _right_tuple(terms: list[str]) -> str:
    """A flat tuple literal — the proof-term shape of `×` goals
    (`×` is flat: `(a, b, c)` is one triple): `[t]` -> `t`,
    `[a, b, c]` -> `(a, b, c)`."""
    if len(terms) == 1:
        return terms[0]
    return "(" + ", ".join(terms) + ")"


def _loop_sites_with_paths(body: Expr) -> list[tuple[Expr, tuple[tuple[Expr, bool], ...]]]:
    """`loopcall` nodes in post-order, each with its `ite` path —
    `(cond, polarity)` pairs like `_group_call_paths`. A `while` site
    under a branch only produces its facts under that polarity."""
    out: list[tuple[Expr, tuple[tuple[Expr, bool], ...]]] = []
    seen: set[Expr] = set()

    def walk(e: Expr, path: tuple[tuple[Expr, bool], ...]) -> None:
        if e.kind == "ite":
            c, t, el = e.children
            walk(c, path)
            walk(t, (*path, (c, True)))
            walk(el, (*path, (c, False)))
            return
        for ch in e.children:
            walk(ch, path)
        if e.kind == "loopcall" and e not in seen:
            seen.add(e)
            out.append((e, path))

    walk(body, ())
    return out


def _loop_psi(acc_name: str, delta: Expr) -> Expr:
    """`acc + of_nat fuel * delta` — the helper invariant's per-acc RHS."""
    return Expr(
        "binop", Sort.INT, value="+",
        children=(
            Expr("var", Sort.INT, value=LOOP_ACC + acc_name),
            Expr(
                "binop", Sort.INT, value="*",
                children=(
                    Expr(
                        "ofnat", Sort.INT,
                        children=(Expr("var", Sort.NAT, value=LOOP_FUEL),),
                    ),
                    delta,
                ),
            ),
        ),
    )


def _list_rulesets(e: Expr, out: set[str]) -> None:
    """native.List rulesets a goal may need as tactic entries — `lengths`
    rewrites `length`/`take`/append combinations, `elements` covers
    `get_or`/`get_elem?` indexing facts; `of_nat-add` pushes `of_nat`
    through the `+`s between `length`s (the `lensum`/`E_length` let
    goals)."""
    if e.kind in ("append", "len", "take"):
        out.add("lengths")
    if e.kind in ("getelem", "getor", "shadowcall", "drop", "foldcall"):
        out.add("elements")
        out.add("lengths")
    if (
        e.kind == "binop"
        and e.value in ("+", "-")
        and _expr_has_kind(e, "len")
    ):
        out.add("of_nat-add")
    for c in e.children:
        _list_rulesets(c, out)


def _list_psi(h: ListLoopHelper, j: int) -> Expr:
    """Per-acc invariant RHS `a_j ⊕ Ψ` for a `for x in xs` helper —
    `a ± of_nat (length src) · d` (element-free int delta),
    `a ± E_j src c…` (element-dependent int delta), `a ++ src` for a
    `[x]`-singleton delta (its shadow is the identity), `a ++ E_j src c…`
    otherwise."""
    ty = h.acc_tys[j]
    acc = Expr("var", ty.sort, value=LOOP_ACC + h.accs[j], ty=ty)
    src = Expr("var", Sort.LIST, value=LOOP_SRC, ty=Ty.list(h.elem_ty))
    op, d, shadow = h.acc_ops[j], h.deltas[j], h.shadows[j]
    if op == "fold":
        # `F_j src c… a` — the named fold is the invariant RHS itself.
        return Expr(
            "foldcall", ty.sort, value=(h.id, j),
            children=(
                src,
                *(Expr("var", t.sort, value=LOOP_CAP + c, ty=t) for c, t in h.caps),
                acc,
            ),
            ty=ty,
        )
    if shadow is not None:
        e_app = Expr(
            "shadowcall", ty.sort, value=(h.id, j),
            children=(
                src,
                *(Expr("var", t.sort, value=LOOP_CAP + c, ty=t) for c, t in h.caps),
            ),
            ty=ty,
        )
        if op == "++":
            return Expr("append", Sort.LIST, children=(acc, e_app), ty=ty)
        return Expr("binop", Sort.INT, value=op, children=(acc, e_app), ty=ty)
    if op == "++":
        return Expr("append", Sort.LIST, children=(acc, src), ty=ty)
    coef = Expr(
        "binop", Sort.INT, value="*",
        children=(Expr("len", Sort.INT, children=(src,), ty=Ty.INT), d),
        ty=Ty.INT,
    )
    return Expr("binop", Sort.INT, value=op, children=(acc, coef), ty=ty)


def _expr_key(e: Expr) -> tuple:
    """A structural, position- and type-insensitive key for `Expr`s —
    for comparing iterated sources, guards and captures across helpers
    (different `loc`s of the same variable still compare equal)."""
    return (
        e.kind,
        e.sort,
        e.value,
        tuple(_expr_key(c) for c in e.children),
    )


def _lit_len(e: Expr) -> int | None:
    """Static length of a list literal — `None` for anything else."""
    if e.kind == "list":
        return len(e.children)
    return None


def _len_le1(e: Expr) -> bool:
    """`len e ≤ 1` statically: a list literal of ≤ 1 element, or an
    `ite` both of whose arms satisfy it — the shape of filtered and
    singleton appends."""
    if e.kind == "ite" and len(e.children) == 3:
        return _len_le1(e.children[1]) and _len_le1(e.children[2])
    l = _lit_len(e)
    return l is not None and l <= 1


def _len_eq1(e: Expr) -> bool:
    """`len e ≡ 1` statically — `E`'s per-element contribution is
    provably one element (`[e]`, `ite g [a] [b]`)."""
    if e.kind == "ite" and len(e.children) == 3:
        return _len_eq1(e.children[1]) and _len_eq1(e.children[2])
    return _lit_len(e) == 1


def _filter_guard(sh: Expr) -> Expr | None:
    """The guard of a `cond`-filtered element append `ite g [x] []` —
    `None` for other delta shapes."""
    if sh.kind == "ite" and len(sh.children) == 3:
        t, el = sh.children[1], sh.children[2]
        if (
            t.kind == "list"
            and len(t.children) == 1
            and t.children[0].kind == "var"
            and t.children[0].value == LOOP_ELEM
            and el.kind == "list"
            and not el.children
        ):
            return sh.children[0]
    return None


def _atom_vec(
    l: Expr, r: Expr, op: str, pair: tuple[tuple, tuple] | None
) -> "tuple[tuple[bool, bool, bool] | None, tuple[tuple, tuple]]":
    """A `cmp` atom as a truth vector over the three order states
    `(a < b, a ≡ b, b < a)` of the family's canonical pair (`pair` as
    `_expr_key`s — the first atom seen fixes it)."""
    kl, kr = _expr_key(l), _expr_key(r)
    if pair is None:
        pair = (kl, kr)
        flipped = False
    elif (kl, kr) == pair:
        flipped = False
    elif (kr, kl) == pair:
        flipped = True
    else:
        return None, pair
    vec = {
        "<": (True, False, False),
        "<=": (True, True, False),
        ">": (False, False, True),
        ">=": (False, True, True),
        "==": (False, True, False),
        "!=": (True, False, True),
    }[op]
    if flipped:
        vec = (vec[2], vec[1], vec[0])
    return vec, pair


def _guard_vec(
    e: Expr, pair: tuple[tuple, tuple] | None
) -> "tuple[tuple[bool, bool, bool] | None, tuple[tuple, tuple] | None]":
    """A `cond` guard's truth vector over the pair's three order states —
    `None` when the guard is not a Boolean combination of integer
    comparisons over the family's single pair."""
    if e.kind == "not":
        v, pair = _guard_vec(e.children[0], pair)
        return (None if v is None else tuple(not x for x in v)), pair
    if e.kind == "binop" and e.value in ("&&", "||"):
        lv, pair = _guard_vec(e.children[0], pair)
        rv, pair = _guard_vec(e.children[1], pair)
        if lv is None or rv is None:
            return None, pair
        op = all if e.value == "&&" else any
        return tuple(op(x) for x in zip(lv, rv)), pair
    if (
        e.kind == "cmp"
        and e.sort is Sort.BOOL
        and e.value in ("<", "<=", ">", ">=", "==", "!=")
        and e.children[0].sort is Sort.INT
        and e.children[1].sort is Sort.INT
    ):
        return _atom_vec(e.children[0], e.children[1], str(e.value), pair)
    if e.kind == "const" and e.sort is Sort.BOOL:
        return (bool(e.value),) * 3, pair
    return None, pair


def _shadow_contrib(
    sh: Expr, pair: tuple[tuple, tuple] | None
) -> "tuple[tuple[bool, bool, bool] | None, int, int] | None":
    """A shadow delta's per-element length contribution —
    `(guard-vector | None for unconditional, len when guard, len when
    ¬guard)` — or `None` when the delta's length isn't statically ≤ 1
    or its guard isn't over the family's order pair."""
    if sh.kind == "ite" and len(sh.children) == 3:
        lt, le = _lit_len(sh.children[1]), _lit_len(sh.children[2])
        if lt is None or le is None or lt > 1 or le > 1:
            return None
        v, _ = _guard_vec(sh.children[0], pair)
        if v is None:
            return None
        return (v, lt, le)
    l = _lit_len(sh)
    if l is None or l > 1:
        return None
    return (None, l, l)


@dataclasses.dataclass(frozen=True)
class _LensumFamily:
    """A complementary set of list-shadow accs whose guards are jointly
    exhaustive and exclusive — `Σ_j len (E_j xs c…) ≡ len xs`. Members
    are `(helper id, acc index)` pairs, ordered by emission."""

    name: str
    members: tuple[tuple[str, int], ...]
    helper: "ListLoopHelper"  # the first member's helper — sig source


def _lensum_family(
    members: list[tuple["ListLoopHelper", int]],
) -> tuple[tuple[str, int], ...] | None:
    """The complementary family these shadows form — `(helper id, j)`
    members — or `None` when their deltas' guards don't cover the three
    order states of one comparison pair exactly once each."""
    if len(members) < 2:
        return None
    pair: tuple[tuple, tuple] | None = None
    terms = []
    for h, j in members:
        sh = h.shadows[j]
        assert sh is not None
        # find the family's pair from the first ite-guarded delta
        if pair is None and sh.kind == "ite" and len(sh.children) == 3:
            c = sh.children[0]
            for atom in _cmp_atoms(c):
                pair = (_expr_key(atom[0]), _expr_key(atom[1]))
                break
        terms.append((h, j, sh))
    out = []
    for h, j, sh in terms:
        c = _shadow_contrib(sh, pair)
        if c is None:
            return None
        out.append((h, j, c))
    for s in range(3):
        total = 0
        for _, _, (vec, lt, le) in out:
            total += lt if vec is None or vec[s] else le
        if total != 1:
            return None
    return tuple((h.id, j) for h, j, _ in out)


def _cmp_atoms(e: Expr, out: list[tuple[Expr, Expr]] | None = None) -> list[tuple[Expr, Expr]]:
    """`cmp` atoms of a Bool expression, in order."""
    if out is None:
        out = []
    if e.kind == "cmp":
        out.append((e.children[0], e.children[1]))
    for c in e.children:
        _cmp_atoms(c, out)
    return out


def _subst_var(e: Expr, key: str, repl: Expr) -> Expr:
    """Replace `var` nodes keyed `key` (`elem`/`cap:*`) by `repl`."""
    if e.kind == "var" and e.value == key:
        return repl
    if not e.children:
        return e
    return dataclasses.replace(
        e, children=tuple(_subst_var(c, key, repl) for c in e.children)
    )




def _tonat_sources(e: Expr, out: list[Expr]) -> None:
    """Collect the ℤ exprs wrapped by `tonat` (they need `one_part` args)."""
    if e.kind == "tonat":
        out.append(e.children[0])
    for c in e.children:
        _tonat_sources(c, out)


def _subst_contract(e: Expr, param_map: dict[str, Expr], call_node: Expr) -> Expr:
    """Instantiate a callee contract clause at a call site.

    `var` nodes naming callee params become the argument Exprs; `result`
    becomes the call node itself (it denotes `g args`). `old` substitutes
    inside — the backend renders `old` as its child anyway.
    """
    if e.kind == "var":
        return param_map.get(str(e.value), e)
    if e.kind == "result":
        return call_node
    if e.children:
        children = tuple(
            _subst_contract(c, param_map, call_node) for c in e.children
        )
        if e.kind == "proj":
            # `.j` / `.f` of a fresh literal collapses (AnTT can't type a
            # bare `record {…}.f` either — keep the IR-level reduction)
            return Expr.proj(children[0], int(e.value), loc=e.loc)
        if e.kind == "attr":
            return Expr.attr(children[0], str(e.value), loc=e.loc)
        return dataclasses.replace(e, children=children)
    return e


def _topo_units(fns: list[Function]) -> list[list[Function]]:
    """Order emission units so every callee's unit precedes its callers'
    — AnTT names see only what stands above them. A unit is one function
    or one mutual-recursion group (a call-graph SCC: its members emit
    together as `mutual` blocks, in source order). Cross-group call
    cycles can't exist — the members' callers/callees edge whole units.
    Foreign-module callees live in their own `pub mod` — not ordered
    here."""
    by_ref = {f.ref: f for f in fns}
    ref_to_unit: dict[CalleeRef, int] = {}
    units: list[list[Function]] = []
    for f in fns:
        if f.ref in ref_to_unit:
            continue
        idx = len(units)
        members = [by_ref[r] for r in f.group] if f.group else [f]
        units.append(members)
        for g in members:
            ref_to_unit[g.ref] = idx

    done: set[int] = set()
    out: list[list[Function]] = []

    def emit(u: int) -> None:
        if u in done:
            return
        done.add(u)
        for f in units[u]:
            for callee in f.calls:
                v = ref_to_unit.get(callee)
                if v is not None:
                    emit(v)
        out.append(units[u])

    for i in range(len(units)):
        emit(i)
    return out


def _topo_spec_decls(decls: list["SpecDecl"]) -> list["SpecDecl"]:
    """Order spec/lemma decls so applied abbrevs precede their users —
    foreign-module spec deps live in their own `pub mod`."""
    by_name = {CalleeRef(d.module, d.name): d for d in decls}
    done: set[CalleeRef] = set()
    out: list[SpecDecl] = []

    def emit(d: SpecDecl) -> None:
        ref = CalleeRef(d.module, d.name)
        if ref in done:
            return
        done.add(ref)
        for dep in d.deps:
            g = by_name.get(dep)
            if g is not None:
                emit(g)
        out.append(d)

    for d in decls:
        emit(d)
    return out

def _uses_divmod(e: Expr) -> bool:
    if e.kind == "binop" and e.value in ("//", "%"):
        return True
    return any(_uses_divmod(c) for c in e.children)

