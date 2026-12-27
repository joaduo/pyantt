"""PyAnTT's verification IR.

An explicit intermediate representation, independent of both Python's `ast`
and AnTT's surface syntax. Expressions are tagged nodes carrying a *sort*:

- ``Sort.INT``   — AnTT's ``ℤ`` (native integers)
- ``Sort.BOOL``  — AnTT's ``Bool``
- ``Sort.FLOAT`` — ``RattleIeee.Float`` (IEEE-754 binary64)
- ``Sort.PROP``  — a proposition (a ``Type`` that is a proposition)

The frontend produces well-sorted IR; the backend renders it to AnTT text.
"""

from __future__ import annotations

import dataclasses
from enum import Enum

from .errors import Loc


class Sort(Enum):
    INT = "int"
    BOOL = "bool"
    FLOAT = "float"
    PROP = "prop"
    NAT = "nat"  # native ℕ — loop fuel only (not a first-class Ty)


class Ty(Enum):
    """The first-class types of the subset."""

    INT = "int"
    BOOL = "bool"
    FLOAT = "float"

    @property
    def sort(self) -> Sort:
        if self is Ty.INT:
            return Sort.INT
        if self is Ty.FLOAT:
            return Sort.FLOAT
        return Sort.BOOL


# IR node kinds (Expr.kind):
#   const    value: int | bool | float — int→ℤ, bool→Bool, float→Float
#            (floats carry the Python value; the backend emits `of_bits`)
#   pconst   value: True | False  (prop-level True/False -> Unit / ⊥)
#   nconst   value: int >= 0  — a ℕ literal, only as the exponent of `**`
#             (AnTT's `◌^◌ : ℤ → ℕ → ℤ` takes a natural, not an integer)
#   var      value: str (parameter name)
#   call     value: callee python name, children: arg Exprs,
#            sort: callee return sort — a call to another same-module
#            @pyantt.contract function (contracts may not contain calls)
#   loopcall value: LoopHelper id — a generated loop-helper application;
#            children: (fuel, *cap args, *acc args) where fuel is `tonat`
#   proj     value: int index, children: (loopcall,) — `.j` of a tuple
#            helper result (only emitted for multi-accumulator helpers)
#   tonat    children: (e,)            ℤ -> ℕ saturating `up` (loop fuel)
#   ofnat    children: (e,)            ℕ -> ℤ `of_nat` (fuel back to ℤ)
#   neg      children: (e,)            int unary minus
#   not      children: (e,)            Bool `not`   (value level)
#   binop    value: op, children: (l, r)   arith on int, && / || on bool
#   cmp      value: op, children: (l, r)   comparison; sort BOOL (body) or PROP (contract)
#   ite      children: (cond, then, else)
#   result                      `pr.result` — the function's return value
#   old      children: (e,)            `pr.old(e)`
#   all      children: (args...)       `pr.all(...)`  -> ×
#   any      children: (args...)       `pr.any(...)`  -> ⊎
#   pand     children: (l, r)          propositional and (×)
#   por      children: (l, r)          propositional or (⊎)
#   pnot     children: (e,)            propositional not (¬)
#   iff      children: (l, r)          propositional equality of props (↔)
#   coerce   children: (e,)            Bool -> Prop coercion (`e ≡ true`)


@dataclasses.dataclass(frozen=True)
class Expr:
    kind: str
    sort: Sort
    children: tuple["Expr", ...] = ()
    value: object = None
    loc: Loc | None = None

    # -- convenience constructors -------------------------------------

    @staticmethod
    def const(value: int | bool | float, loc: Loc | None = None) -> "Expr":
        if isinstance(value, bool):
            sort = Sort.BOOL
        elif isinstance(value, float):
            sort = Sort.FLOAT
        else:
            sort = Sort.INT
        return Expr("const", sort, value=value, loc=loc)

    @staticmethod
    def pconst(value: bool, loc: Loc | None = None) -> "Expr":
        return Expr("pconst", Sort.PROP, value=value, loc=loc)

    @staticmethod
    def var(name: str, ty: Ty, loc: Loc | None = None) -> "Expr":
        return Expr("var", ty.sort, value=name, loc=loc)

    @staticmethod
    def result(ty: Ty, loc: Loc | None = None) -> "Expr":
        return Expr("result", ty.sort, loc=loc)

    @staticmethod
    def old(inner: "Expr", loc: Loc | None = None) -> "Expr":
        return Expr("old", inner.sort, children=(inner,), loc=loc)

    @staticmethod
    def all_of(args: tuple["Expr", ...], loc: Loc | None = None) -> "Expr":
        return Expr("all", Sort.PROP, children=args, loc=loc)

    @staticmethod
    def any_of(args: tuple["Expr", ...], loc: Loc | None = None) -> "Expr":
        return Expr("any", Sort.PROP, children=args, loc=loc)


def promote_int_literal(e: Expr) -> Expr | None:
    """An int literal exactly representable as binary64 -> FLOAT const.

    Python promotes int literals in float contexts (`x * 2` where `x` is
    float); we do the same, but only for literals — promoting an int
    *expression* would need a rounding `of_int` that Python's exact
    int↔float comparison does not have. Returns None when not applicable.
    """
    if not (e.kind == "const" and e.sort is Sort.INT and isinstance(e.value, int)):
        return None
    v = int(e.value)
    try:
        f = float(v)
    except OverflowError:
        return None
    if not f.is_integer() or int(f) != v:
        return None
    return Expr.const(f, loc=e.loc)


@dataclasses.dataclass(frozen=True)
class Param:
    name: str
    ty: Ty
    loc: Loc | None = None


@dataclasses.dataclass(frozen=True)
class Signature:
    """A contract function's call interface: parameter and return types.

    Collected in a first pass over the module so that calls can be compiled
    before the callee's body has been extracted (forward references are
    fine; the backend topologically sorts emission order).
    """

    params: tuple[Param, ...]
    return_ty: Ty


# Binder keys used inside LoopHelper.deltas and the generated invariant
# (`var` node `value`s that cannot collide with Python identifiers).
LOOP_FUEL = "fuel"
LOOP_CAP = "cap:"
LOOP_ACC = "acc:"


@dataclasses.dataclass(frozen=True)
class LoopHelper:
    """A generated recursive helper for one `for i in range(…)` loop.

    The helper recurses on native-ℕ fuel: `h zero c… a… = a…` and
    `h (suc f) c… a… = h f c… (a + d…)`. Its spec states the affine
    invariant `h f … a_j ≡ a_j + of_nat f · d_j` per accumulator `a_j`.

    `caps` are pre-loop variables read by the step residuals (passed as
    extra params); `accs` are the loop accumulators; `deltas[j]` is the
    residual increment `d_j` as an Expr over `var` nodes keyed
    `cap:<name>`/`acc:<name>`/`fuel` — binder keys the backend maps to
    fresh names and the spec instantiation substitutes for arguments.
    """

    id: str  # unique per module: "<owner>#loop<index>"
    owner: str
    index: int
    i_name: str  # the induction variable's python name (for messages)
    a: Expr  # range lower bound (INT)
    b: Expr  # range upper bound (INT)
    step: int  # positive literal step
    q: Expr  # fuel source: `b - a` (step 1) or `(b - a + s - 1) // s`
    caps: tuple[tuple[str, Sort], ...]  # (name, sort) captured pre-loop vars
    accs: tuple[str, ...]
    deltas: tuple[Expr, ...]
    loc: Loc | None = None


@dataclasses.dataclass(frozen=True)
class Function:
    """A verified function: signature, contract and compiled body term."""

    name: str
    params: tuple[Param, ...]
    return_ty: Ty
    body: Expr  # value-level term of sort return_ty.sort
    requires: tuple[Expr, ...] = ()  # PROP clauses; empty = no requires
    ensures: tuple[Expr, ...] = ()  # PROP clauses; empty = Unit goal
    calls: tuple[str, ...] = ()  # python names of callees in `body` (sorted, deduped)
    loops: tuple[LoopHelper, ...] = ()  # generated helpers for `for` loops
    loc: Loc | None = None
    module: str = ""
