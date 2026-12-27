"""PyAnTT's verification IR.

An explicit intermediate representation, independent of both Python's `ast`
and AnTT's surface syntax. Expressions are tagged nodes carrying a *sort*:

- ``Sort.INT``   — AnTT's ``ℤ`` (native integers)
- ``Sort.BOOL``  — AnTT's ``Bool``
- ``Sort.FLOAT`` — ``RattleIeee.Float`` (IEEE-754 binary64)
- ``Sort.TUPLE`` — AnTT's ``×`` (flat n-ary product)
- ``Sort.OPTION`` — ``std.Option``
- ``Sort.PROP``  — a proposition (a ``Type`` that is a proposition)

The frontend produces well-sorted IR; the backend renders it to AnTT text.
"""

from __future__ import annotations

import dataclasses
from enum import Enum
from typing import ClassVar

from .errors import Loc


class Sort(Enum):
    INT = "int"
    BOOL = "bool"
    FLOAT = "float"
    PROP = "prop"
    NAT = "nat"  # native ℕ — loop fuel only (not a first-class Ty)
    TUPLE = "tuple"
    OPTION = "option"


@dataclasses.dataclass(frozen=True)
class Ty:
    """A first-class type of the subset.

    Scalar types are singletons — ``Ty.INT``, ``Ty.BOOL``, ``Ty.FLOAT``
    are class attributes pointing at shared instances, so both
    ``ty is Ty.INT`` and ``ty == Ty.INT`` hold. Parameterized types are
    built with ``Ty.tuple(t1, t2, …)`` / ``Ty.option(inner)``;
    ``Ty.option()`` with no argument is ``Optional[?]`` (bare ``none``
    whose element type is unknown — it never equals a fully-known option).
    """

    kind: str  # "int" | "bool" | "float" | "tuple" | "option"
    args: tuple["Ty", ...] = ()

    INT: ClassVar["Ty"]
    BOOL: ClassVar["Ty"]
    FLOAT: ClassVar["Ty"]

    @property
    def sort(self) -> Sort:
        return {
            "int": Sort.INT,
            "bool": Sort.BOOL,
            "float": Sort.FLOAT,
            "tuple": Sort.TUPLE,
            "option": Sort.OPTION,
        }[self.kind]

    @property
    def value(self) -> str:
        """Python-style display name for messages (`tuple[int, bool]`)."""
        if self.kind == "tuple":
            return "tuple[" + ", ".join(a.value for a in self.args) + "]"
        if self.kind == "option":
            inner = self.args[0].value if self.args else "?"
            return f"Optional[{inner}]"
        return self.kind

    @staticmethod
    def tuple(*args: "Ty") -> "Ty":
        return Ty("tuple", tuple(args))

    @staticmethod
    def option(inner: "Ty | None" = None) -> "Ty":
        return Ty("option", () if inner is None else (inner,))


Ty.INT = Ty("int")
Ty.BOOL = Ty("bool")
Ty.FLOAT = Ty("float")

_SORT_TY = {
    Sort.INT: Ty.INT,
    Sort.BOOL: Ty.BOOL,
    Sort.FLOAT: Ty.FLOAT,
}


def ty_of_sort(sort: Sort) -> Ty | None:
    """The scalar ``Ty`` for a sort, or ``None`` for PROP/NAT/data sorts."""
    return _SORT_TY.get(sort)


def tys_compatible(l: Ty | None, r: Ty | None) -> bool:
    """Whether two (possibly unknown) types may denote the same type.

    ``Optional[?]`` — a bare ``none`` whose element type is unknown — is
    compatible with any ``Optional``; ``None`` (untracked) is compatible
    with everything.
    """
    if l is None or r is None or l == r:
        return True
    return l.kind == r.kind == "option" and (not l.args or not r.args)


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
#   proj     value: int index, children: (tuple-sorted e,) — `.j`
#            projection (tuple subscripts, unpacking, multi-acc loopcalls)
#   tuple    children: element exprs — an n-ary `×` literal (n >= 2)
#   some     children: (e,) — `Option.some`; ty OPTION(inner)
#   none     bare `None` — `Option.none`; ty OPTION(inner) or OPTION()
#            when the element type is unknown
#   isnone   value: "is_none" | "is_not_none", children: (option e,) —
#            the `x is None` / `x is not None` Bool test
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
    ty: Ty | None = None  # populated where known; None for PROP/NAT sorts

    # -- convenience constructors -------------------------------------

    @staticmethod
    def const(value: int | bool | float, loc: Loc | None = None) -> "Expr":
        if isinstance(value, bool):
            ty = Ty.BOOL
        elif isinstance(value, float):
            ty = Ty.FLOAT
        else:
            ty = Ty.INT
        return Expr("const", ty.sort, value=value, loc=loc, ty=ty)

    @staticmethod
    def pconst(value: bool, loc: Loc | None = None) -> "Expr":
        return Expr("pconst", Sort.PROP, value=value, loc=loc)

    @staticmethod
    def var(name: str, ty: Ty, loc: Loc | None = None) -> "Expr":
        return Expr("var", ty.sort, value=name, loc=loc, ty=ty)

    @staticmethod
    def result(ty: Ty, loc: Loc | None = None) -> "Expr":
        return Expr("result", ty.sort, loc=loc, ty=ty)

    @staticmethod
    def old(inner: "Expr", loc: Loc | None = None) -> "Expr":
        return Expr("old", inner.sort, children=(inner,), loc=loc, ty=inner.ty)

    @staticmethod
    def tuple(children: tuple["Expr", ...], ty: Ty | None = None, loc: Loc | None = None) -> "Expr":
        if ty is None:
            elem_tys = tuple(c.ty for c in children)
            ty = (
                Ty.tuple(*elem_tys)
                if all(t is not None for t in elem_tys)
                else None
            )
        return Expr("tuple", Sort.TUPLE, children=children, loc=loc, ty=ty)

    @staticmethod
    def proj(inner: "Expr", index: int, loc: Loc | None = None) -> "Expr":
        if inner.kind == "tuple":
            # `.j` of a literal collapses at IR level — AnTT can't infer a
            # bare literal's type for the projection anyway.
            return inner.children[index]
        ty = None
        if inner.ty is not None and inner.ty.kind == "tuple":
            ty = inner.ty.args[index]
        sort = ty.sort if ty is not None else Sort.INT
        return Expr("proj", sort, children=(inner,), value=index, loc=loc, ty=ty)

    @staticmethod
    def some(inner: "Expr", ty: Ty | None = None, loc: Loc | None = None) -> "Expr":
        return Expr(
            "some", Sort.OPTION, children=(inner,), loc=loc,
            ty=ty if ty is not None else Ty.option(inner.ty),
        )

    @staticmethod
    def none(ty: Ty | None = None, loc: Loc | None = None) -> "Expr":
        return Expr("none", Sort.OPTION, loc=loc, ty=ty if ty is not None else Ty.option())

    @staticmethod
    def isnone(inner: "Expr", negate: bool, loc: Loc | None = None) -> "Expr":
        return Expr(
            "isnone", Sort.BOOL, children=(inner,),
            value="is_not_none" if negate else "is_none", loc=loc, ty=Ty.BOOL,
        )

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
    decreases: Expr | None = None  # INT-sorted measure over params (`decreases=`)
    loc: Loc | None = None
    module: str = ""

    @property
    def recursive(self) -> bool:
        """Whether `body` calls the function itself (needs `decreases`)."""
        return self.name in self.calls
