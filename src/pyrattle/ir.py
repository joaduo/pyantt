"""PyRattle's verification IR.

An explicit intermediate representation, independent of both Python's `ast`
and AnTT's surface syntax. Expressions are tagged nodes carrying a *sort*:

- ``Sort.INT``  — AnTT's ``ℤ`` (native integers)
- ``Sort.BOOL`` — AnTT's ``Bool``
- ``Sort.PROP`` — a proposition (a ``Type`` that is a proposition)

The frontend produces well-sorted IR; the backend renders it to AnTT text.
"""

from __future__ import annotations

import dataclasses
from enum import Enum

from .errors import Loc


class Sort(Enum):
    INT = "int"
    BOOL = "bool"
    PROP = "prop"


class Ty(Enum):
    """The only two first-class types of the subset."""

    INT = "int"
    BOOL = "bool"

    @property
    def sort(self) -> Sort:
        return Sort.INT if self is Ty.INT else Sort.BOOL


# IR node kinds (Expr.kind):
#   const    value: int | bool | None-for-prop? (prop consts use kind "pconst")
#   pconst   value: True | False  (prop-level True/False -> Unit / ⊥)
#   nconst   value: int >= 0  — a ℕ literal, only as the exponent of `**`
#             (AnTT's `◌^◌ : ℤ → ℕ → ℤ` takes a natural, not an integer)
#   var      value: str (parameter name)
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
    def const(value: int | bool, loc: Loc | None = None) -> "Expr":
        sort = Sort.INT if isinstance(value, int) and not isinstance(value, bool) else Sort.BOOL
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


@dataclasses.dataclass(frozen=True)
class Param:
    name: str
    ty: Ty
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
    loc: Loc | None = None
    module: str = ""
