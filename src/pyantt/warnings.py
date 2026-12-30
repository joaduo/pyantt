"""Semantic-delta warnings: constructs whose verified AnTT semantics
diverge from Python's runtime behavior (docs/subset.md §3.3) — plus
one automation-limit warning, `deep-disjunction` (§3.2), for `or`
clauses whose `⊎` shape outruns `grind`'s case-split search.

Warnings are collected during lowering — `annotation_ty` for
`str`/`bytes`/bounded-int annotations, `BodyCompiler._raise` for
`raise → none` — and by a post-pass IR walker (`warn_deltas`) that
flags Euclidean `//`/`%`, total float/Fraction `/`, and clamped
contract indexing. A warning is suppressed when the divergent corner is
provably unexercised: a positive literal divisor, a `bint` lower bound
≥ 1, or a `requires` sign fact (`v.d > 0`).
"""

from __future__ import annotations

import dataclasses
from collections.abc import Callable, Iterable
from pathlib import Path

from .errors import Loc
from .ir import (
    SLICE_MARK,
    Expr,
    ExprKind,
    ListLoopHelper,
    LoopHelper,
    Sort,
    Ty,
    TyKind,
    WhileLoopHelper,
)

_DOCS = "docs/subset.md §3.3"

RAISE_NONE_MSG = (
    "`raise` lowers to `none` — the exception value and type are "
    f"discarded; the model has no exception semantics ({_DOCS})"
)

_INT_DIV_MSG = (
    "`{op}` uses AnTT's Euclidean division — identical to Python's floor "
    "semantics only for positive divisors; a negative divisor changes "
    "both results and `x {op} 0 ≡ 0` instead of raising "
    f"`ZeroDivisionError` ({_DOCS})"
)
_RAT_DIV_MSG = (
    "Fraction `/` is total — `x / 0` computes the junk value `𝟘` where "
    "Python raises `ZeroDivisionError` (require the divisor nonzero when "
    f"it matters; {_DOCS})"
)
_FLOAT_DIV_MSG = (
    "float `/` is IEEE-754 division — `x / 0.0` is `inf`/`nan` where "
    "Python raises `ZeroDivisionError` (require the divisor nonzero when "
    f"it matters; {_DOCS})"
)
_INDEX_MSG = (
    "contract indexing `xs[i]` never raises — out-of-range reads `none`"
    "/a dead value and a possibly-negative index clamps to `xs[0]` via "
    f"`up` ({_DOCS})"
)
_SLICE_MSG = (
    "slicing clamps its bounds at 0 via `up` (`xs[k:]` is `drop (up k)`, "
    "`xs[:k]` is `take (up k)`) — a negative bound returns `xs`/`[]` "
    "where Python wraps around from the end "
    f"({_DOCS})"
)
_DEEP_OR_MSG = (
    "an `or` clause whose disjuncts carry `and`-nested or repeated "
    "`not`s makes `grind` search a deep `⊎` case split — it can "
    "exhaust its budget even at `steps 12800000`; restate the negated "
    "conditions positively (`x <= 0` for `not (1 <= x)`, a `no_*` prop "
    "for `not has_*`) or split the clause into one `premise or "
    "result` clause per failure mode (docs/subset.md §3.2)"
)

_STR_MSG = (
    "`str` is modeled as a list of code-point `ℤ`s — no Unicode "
    f"normalization, encoding or code-point range is enforced ({_DOCS})"
)
_BYTES_MSG = (
    "`bytes` elements are unbounded `ℤ` — Python's 0–255 range isn't "
    "enforced by the model; bound them in `requires` when it matters "
    f"({_DOCS})"
)


@dataclasses.dataclass(frozen=True)
class DeltaWarning:
    """One semantic-delta warning — `warning: <file>:<line>: <message>`."""

    file: str  # python source path
    loc: Loc | None
    delta: str  # stable id: "int-division" | "rat-division" | …
    message: str

    def format(self) -> str:
        head = f"warning: {self.file}"
        if self.loc is not None and self.loc.line:
            head += f":{self.loc.line}"
        return f"{head}: {self.message}"


Warn = Callable[[Loc | None, str, str], None]


def silent(loc: Loc | None, delta: str, message: str) -> None:
    """The default `warn` — drops warnings (callers that don't collect)."""


class Warnings:
    """Dedup-ing sink for `DeltaWarning`s, shared across a package.

    `warner(path)` returns the `warn` callable one module's lowering
    carries. The signature pass and the decl pass re-resolve the same
    annotations, so identical (file, line, col, delta) warnings emit
    once — distinct sites of the same delta each warn.
    """

    def __init__(self) -> None:
        self.items: list[DeltaWarning] = []
        self._seen: set[tuple[str, int, int, str]] = set()

    def warner(self, file: str | Path) -> Warn:
        name = str(file)

        def warn(loc: Loc | None, delta: str, message: str) -> None:
            key = (name, loc.line if loc else 0, loc.col if loc else 0, delta)
            if key not in self._seen:
                self._seen.add(key)
                self.items.append(DeltaWarning(name, loc, delta, message))

        return warn


# -- sign facts ----------------------------------------------------------
#
# `param_facts` extracts which parameter variables a function's `requires`
# provably bound from below/above — `v.d > 0`, `0 < v.d`, `v.d >= 1`,
# `v.x <= -1`, `v.e != 0`/`!= 0.0` (PROP `cmp`s, `coerce`d BOOL `cmp`s and
# `¬(x ≡ 0)` shapes), under `and`/`pa.all` conjunctions and `bint`-generated
# bound clauses. Facts: "pos" (> 0), "neg" (< 0), "nonneg" (≥ 0), "nz" (≠ 0).

def _add_fact(out: dict[str, set[str]], e: Expr, *facts: str) -> None:
    if e.kind == ExprKind.VAR:
        out.setdefault(str(e.value), set()).update(facts)


def _zero(e: Expr) -> bool:
    if e.kind == ExprKind.OFINT:  # `0` promoted to ℚ
        return _zero(e.children[0])
    return (
        e.kind == ExprKind.CONST
        and isinstance(e.value, (int, float))
        and not isinstance(e.value, bool)
        and e.value == 0
    )


def _const_num(e: Expr) -> int | float | None:
    if e.kind == ExprKind.OFINT:
        return _const_num(e.children[0])
    if (
        e.kind == ExprKind.CONST
        and isinstance(e.value, (int, float))
        and not isinstance(e.value, bool)
    ):
        return e.value
    return None


def _side_facts(
    var_side: Expr, const_side: Expr, op: str, out: dict[str, set[str]]
) -> None:
    """`var_side OP const_side` sign facts (`op` from the var's side)."""
    if var_side.kind != ExprKind.VAR:
        return
    c = _const_num(const_side)
    if c is None:
        return
    if op == ">":
        if c >= 0:
            _add_fact(out, var_side, "pos", "nonneg", "nz")
        elif c >= -1:
            _add_fact(out, var_side, "nonneg")
    elif op == ">=":
        if c >= 1:
            _add_fact(out, var_side, "pos", "nonneg", "nz")
        elif c >= 0:
            _add_fact(out, var_side, "nonneg")
    elif op == "<":
        if c <= 0:
            _add_fact(out, var_side, "neg", "nz")
    elif op == "<=":
        if c <= -1:
            _add_fact(out, var_side, "neg", "nz")


_FLIP = {"<": ">", "<=": ">=", ">": "<", ">=": "<="}


def _collect_facts(e: Expr, out: dict[str, set[str]]) -> None:
    if e.kind in (ExprKind.PAND, ExprKind.ALL):
        for c in e.children:
            _collect_facts(c, out)
        return
    if e.kind == ExprKind.COERCE:
        _collect_facts(e.children[0], out)
        return
    if e.kind == ExprKind.PNOT:
        # `x != 0` written as `¬(x ≡ 0)`
        inner = e.children[0]
        if inner.kind == ExprKind.COERCE:
            inner = inner.children[0]
        if inner.kind == ExprKind.CMP and inner.value == "==":
            l, r = inner.children
            if _zero(r):
                _add_fact(out, l, "nz")
            if _zero(l):
                _add_fact(out, r, "nz")
        return
    if e.kind != ExprKind.CMP:
        return
    l, r = e.children
    if e.value == "!=":
        if _zero(r):
            _add_fact(out, l, "nz")
        if _zero(l):
            _add_fact(out, r, "nz")
        return
    _side_facts(l, r, str(e.value), out)
    _side_facts(r, l, _FLIP.get(str(e.value), ""), out)


def param_facts(clauses: Iterable[Expr]) -> dict[str, frozenset[str]]:
    """`requires`-clause sign facts: variable name -> fact set."""
    out: dict[str, set[str]] = {}
    for c in clauses:
        _collect_facts(c, out)
    return {k: frozenset(v) for k, v in out.items()}


# -- provable sign checks -------------------------------------------------

def provably_positive(e: Expr, facts: dict[str, frozenset[str]]) -> bool:
    """Whether `e` is statically `> 0`: a positive literal, a `bint` whose
    lower bound is ≥ 1, or a variable with a `pos` sign fact."""
    if e.kind == ExprKind.CONST:
        return (
            isinstance(e.value, int)
            and not isinstance(e.value, bool)
            and e.value > 0
        )
    if e.kind == ExprKind.VAR:
        return "pos" in facts.get(str(e.value), ())
    ty = e.ty
    return (
        ty is not None
        and ty.kind == TyKind.BINT
        and bool(ty.bounds)
        and ty.bounds[0] >= 1
    )


def provably_nonzero(e: Expr, facts: dict[str, frozenset[str]]) -> bool:
    """Whether `e` is statically `≠ 0` (the total-division guard)."""
    if e.kind == ExprKind.CONST:
        return (
            isinstance(e.value, (int, float))
            and not isinstance(e.value, bool)
            and e.value != 0
        )
    if e.kind == ExprKind.VAR:
        return bool({"pos", "neg", "nz"} & facts.get(str(e.value), set()))
    if e.kind in (ExprKind.NEG, ExprKind.OFINT):
        return provably_nonzero(e.children[0], facts)
    if e.kind == ExprKind.BINOP and e.value == "**":
        return provably_nonzero(e.children[0], facts)
    if e.kind == ExprKind.BINOP and e.value == "*":
        return all(provably_nonzero(c, facts) for c in e.children)
    ty = e.ty
    return (
        ty is not None
        and ty.kind == TyKind.BINT
        and bool(ty.bounds)
        and (ty.bounds[0] >= 1 or ty.bounds[1] <= 0)
    )


def provably_nonneg(e: Expr, facts: dict[str, frozenset[str]]) -> bool:
    """Whether `e` is statically `≥ 0` (the `up`-clamp guard)."""
    if e.kind == ExprKind.CONST:
        return (
            isinstance(e.value, int)
            and not isinstance(e.value, bool)
            and e.value >= 0
        )
    if e.kind == ExprKind.VAR:
        return bool({"pos", "nonneg"} & facts.get(str(e.value), set()))
    if e.kind in (ExprKind.OFNAT, ExprKind.LEN, ExprKind.NCONST):
        return True
    if e.kind == ExprKind.BINOP and e.sort is Sort.INT:
        l, r = e.children
        if e.value in ("+", "*"):
            return provably_nonneg(l, facts) and provably_nonneg(r, facts)
        if e.value == "//":
            # Euclidean `//` by a positive divisor is floor
            return provably_nonneg(l, facts) and provably_positive(r, facts)
        if e.value == "%":
            # Euclidean `%` takes the divisor's sign
            return provably_positive(r, facts)
        if e.value == "**":
            return provably_nonneg(l, facts)
    if e.kind == ExprKind.ITE:
        return provably_nonneg(e.children[1], facts) and provably_nonneg(
            e.children[2], facts
        )
    ty = e.ty
    return (
        ty is not None
        and ty.kind == TyKind.BINT
        and bool(ty.bounds)
        and ty.bounds[0] >= 0
    )


# -- the delta walker ------------------------------------------------------

def _por_disjuncts(e: Expr) -> Iterable[Expr]:
    """The disjuncts of a `por` spine — `a or b or c` lowers
    right-folded, so the tail sits in `children[1]`."""
    while e.kind == ExprKind.POR:
        yield e.children[0]
        e = e.children[1]
    yield e


def _contains_pnot(e: Expr) -> bool:
    if e.kind == ExprKind.PNOT:
        return True
    return any(_contains_pnot(c) for c in e.children)


def warn_deltas(
    e: Expr,
    facts: dict[str, frozenset[str]],
    warn: Warn,
    bound_nonneg: frozenset[str] = frozenset(),
    index: bool = True,
) -> None:
    """Walk an IR tree, warning on each exercised semantic delta.

    `facts` are the sign facts `param_facts` extracted from the owning
    function's `requires`; `bound_nonneg` tracks `all(... for i in
    pa.range(lo, hi))` binders whose `lo` is provably ≥ 0. `index=False`
    walks value-level trees (bodies, loop deltas) where generated
    `getor` nodes are machinery, not user indexing — only contract
    positions may subscript.
    """
    if e.kind == ExprKind.BINOP:
        l, r = e.children
        if e.sort is Sort.INT and e.value in ("//", "%"):
            if not provably_positive(r, facts):
                warn(
                    e.loc, "int-division",
                    _INT_DIV_MSG.format(op=e.value),
                )
        elif e.sort is Sort.RAT and e.value == "/":
            if not provably_nonzero(r, facts):
                warn(e.loc, "rat-division", _RAT_DIV_MSG)
        elif e.sort is Sort.FLOAT and e.value == "/":
            if not provably_nonzero(r, facts):
                warn(e.loc, "float-division", _FLOAT_DIV_MSG)
    elif index and e.kind in (ExprKind.GETELEM, ExprKind.GETOR):
        idx = e.children[1]
        if not (
            provably_nonneg(idx, facts)
            or (idx.kind == ExprKind.VAR and str(idx.value) in bound_nonneg)
        ):
            warn(e.loc, "index", _INDEX_MSG)
    elif (
        e.kind in (ExprKind.TAKE, ExprKind.DROP)
        and isinstance(e.value, tuple)
        and len(e.value) >= 1
        and e.value[0] == SLICE_MARK
    ):
        # a user-written `xs[a:b]`/`xs[:b]`/`xs[a:]` — the bounds sit in
        # `value` (generated take/drop machinery carries `value=None`):
        # each bound not provably ≥ 0 is an exercised `up`-clamp delta.
        for bound in e.value[1:]:
            if bound is None or provably_nonneg(bound, facts):
                continue
            if bound.kind == ExprKind.VAR and str(bound.value) in bound_nonneg:
                continue
            warn(e.loc, "slice-clamp", _SLICE_MSG)
            break
    elif e.kind == ExprKind.FORALL:
        lo, hi, body = e.children
        warn_deltas(lo, facts, warn, bound_nonneg, index)
        warn_deltas(hi, facts, warn, bound_nonneg, index)
        if provably_nonneg(lo, facts):
            bound_nonneg = bound_nonneg | {str(e.value)}
            # let `provably_nonneg` see the binder's sign too, so bound
            # compositions (`xs[:i + 1]`) don't warn either
            facts = {**facts, str(e.value): frozenset({"nonneg"})}
        warn_deltas(body, facts, warn, bound_nonneg, index)
        return
    elif e.kind == ExprKind.POR:
        # `⊎`-spine depth vs `grind` (docs/subset.md §3.2): measured on
        # the auth PoC's "rejected ⇒ a failure mode holds" clause —
        # two `req × ¬P` disjuncts or five bare `¬P` disjuncts already
        # push the search past the 12.8M-step cap, while the same
        # spine with the conditions restated positively passes. Walk
        # each disjunct separately so a `por` nested under a `pand`
        # gets its own spine check.
        disjs = list(_por_disjuncts(e))
        negated_in_and = sum(
            1 for d in disjs if d.kind == ExprKind.PAND and _contains_pnot(d)
        )
        negated_heads = sum(1 for d in disjs if d.kind == ExprKind.PNOT)
        if negated_in_and >= 2 or negated_heads >= 5:
            warn(e.loc, "deep-disjunction", _DEEP_OR_MSG)
        for d in disjs:
            warn_deltas(d, facts, warn, bound_nonneg, index)
        return
    for c in e.children:
        warn_deltas(c, facts, warn, bound_nonneg, index)


def helper_exprs(
    h: LoopHelper | ListLoopHelper | WhileLoopHelper,
) -> tuple[Expr, ...]:
    """A generated loop helper's user-derived Expr trees (for `warn_deltas`)."""
    if isinstance(h, LoopHelper):
        return (h.a, h.b, h.q, *h.deltas)
    if isinstance(h, WhileLoopHelper):
        return (h.cond, *h.steps, h.invariant, h.measure)
    if isinstance(h, ListLoopHelper):
        return (h.source, *h.deltas, *(s for s in h.shadows if s is not None))
    return ()


def warn_annotation_ty(ty: Ty, loc: Loc | None, warn: Warn) -> None:
    """Annotation-level deltas: the `str`/`bytes`/`bint` type models."""
    if ty.kind == TyKind.STR:
        warn(loc, "str", _STR_MSG)
    elif ty.kind == TyKind.BYTES:
        warn(loc, "bytes", _BYTES_MSG)
    elif ty.kind == TyKind.BINT:
        warn(
            loc, "bint",
            f"`{ty.value}` bounds are contract certificates, not runtime "
            "checks — arithmetic never wraps; an out-of-range result "
            f"fails verification instead ({_DOCS})",
        )
