"""PyAnTT's verification IR.

An explicit intermediate representation, independent of both Python's `ast`
and AnTT's surface syntax. Expressions are tagged nodes carrying a *sort*:

- ``Sort.INT``   — AnTT's ``ℤ`` (native integers)
- ``Sort.BOOL``  — AnTT's ``Bool``
- ``Sort.FLOAT`` — ``RattleIeee.Float`` (IEEE-754 binary64)
- ``Sort.TUPLE`` — AnTT's ``×`` (flat n-ary product)
- ``Sort.OPTION`` — ``std.Option``
- ``Sort.LIST``  — ``std.List.List`` (native-ℕ index/length functions)
- ``Sort.RECORD`` — an AnTT ``record`` (a frozen ``@dataclass``)
- ``Sort.RAT``   — ``native.Rat.ℚ`` (``fractions.Fraction``)
- ``Sort.PROP``  — a proposition (a ``Type`` that is a proposition)

The frontend produces well-sorted IR; the backend renders it to AnTT text.
"""

from __future__ import annotations

import dataclasses
from enum import Enum
from typing import ClassVar

from .errors import Loc, PyanttError


class Sort(Enum):
    INT = "int"
    BOOL = "bool"
    FLOAT = "float"
    PROP = "prop"
    NAT = "nat"  # native ℕ — loop fuel only (not a first-class Ty)
    TUPLE = "tuple"
    OPTION = "option"
    LIST = "list"
    RECORD = "record"
    RAT = "rat"


class TyKind:
    """`Ty.kind` tags — the first-class type vocabulary. Plain strings
    (not an `Enum`): `Ty.kind` is a `str` field compared with `==`/`in`
    across modules."""

    INT = "int"
    BOOL = "bool"
    FLOAT = "float"
    TUPLE = "tuple"
    OPTION = "option"
    LIST = "list"
    RECORD = "record"
    RAT = "rat"
    STR = "str"
    BYTES = "bytes"
    BINT = "bint"


@dataclasses.dataclass(frozen=True, eq=False)
class Ty:
    """A first-class type of the subset.

    Scalar types are singletons — ``Ty.INT``, ``Ty.BOOL``, ``Ty.FLOAT``
    are class attributes pointing at shared instances, so both
    ``ty is Ty.INT`` and ``ty == Ty.INT`` hold. Parameterized types are
    built with ``Ty.tuple(t1, t2, …)`` / ``Ty.option(inner)``;
    ``Ty.option()`` with no argument is ``Optional[?]`` (bare ``none``
    whose element type is unknown — it never equals a fully-known option).

    User record types carry metadata: a ``NamedTuple`` class is a
    ``"tuple"`` ``Ty`` plus ``name``/``fields`` (Python-faithful — a
    ``NamedTuple`` *is* its ``tuple[…]`` and compares equal to it), while
    a ``@dataclass(frozen=True)`` is a ``"record"`` ``Ty`` whose identity
    is the class name (two records with the same fields are *not* equal —
    ``Point`` never satisfies an ``Account`` parameter).

    A ``class U8(int)`` with ``__pa_bounds__ = (lo, hi)`` is a
    ``"bint"`` ``Ty``: a bounded-int newtype, nominal like a record.
    Its values are still ``ℤ`` — the bounds surface only as generated
    ``lo ≤ x``/``x < hi`` contract clauses at function boundaries, never
    in the sort or the rendering.
    """

    kind: str  # a `TyKind` tag
    args: tuple["Ty", ...] = ()
    name: str = ""  # record/namedtuple/bint class name ("" for plain types)
    fields: tuple[str, ...] = ()  # field names in declaration order
    module: str = ""  # defining module for record/namedtuple/bint types
    bounds: tuple[int, int] = ()  # (lo, hi) half-open range for "bint"

    INT: ClassVar["Ty"]
    BOOL: ClassVar["Ty"]
    FLOAT: ClassVar["Ty"]
    RAT: ClassVar["Ty"]
    STR: ClassVar["Ty"]
    BYTES: ClassVar["Ty"]

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Ty):
            return NotImplemented
        if self.kind in (TyKind.RECORD, TyKind.BINT) or other.kind in (TyKind.RECORD, TyKind.BINT):
            # nominal types: identity is the defining class, not the shape
            return (
                self.kind == other.kind
                and self.name == other.name
                and self.module == other.module
                and self.args == other.args
                and self.bounds == other.bounds
            )
        return self.kind == other.kind and self.args == other.args

    def __hash__(self) -> int:
        if self.kind in (TyKind.RECORD, TyKind.BINT):
            return hash((self.kind, self.name, self.module, self.args, self.bounds))
        return hash((self.kind, self.args))

    @property
    def sort(self) -> Sort:
        return {
            TyKind.INT: Sort.INT,
            TyKind.BOOL: Sort.BOOL,
            TyKind.FLOAT: Sort.FLOAT,
            TyKind.TUPLE: Sort.TUPLE,
            TyKind.OPTION: Sort.OPTION,
            TyKind.LIST: Sort.LIST,
            TyKind.RECORD: Sort.RECORD,
            TyKind.RAT: Sort.RAT,
            TyKind.STR: Sort.LIST,
            TyKind.BYTES: Sort.LIST,
            TyKind.BINT: Sort.INT,
        }[self.kind]

    @property
    def listish(self) -> bool:
        """Whether the type lowers onto `List` machinery — `list[T]`,
        `str` and `bytes` (both `List ℤ` of code points)."""
        return self.kind in (TyKind.LIST, TyKind.STR, TyKind.BYTES)

    @property
    def value(self) -> str:
        """Python-style display name for messages (`tuple[int, bool]`)."""
        if self.name:
            return self.name
        if self.kind == TyKind.TUPLE:
            return "tuple[" + ", ".join(a.value for a in self.args) + "]"
        if self.kind == TyKind.OPTION:
            inner = self.args[0].value if self.args else "?"
            return f"Optional[{inner}]"
        if self.kind == TyKind.LIST:
            inner = self.args[0].value if self.args else "?"
            return f"list[{inner}]"
        if self.kind == TyKind.RAT:
            return "Fraction"
        return self.kind

    @staticmethod
    def tuple(*args: "Ty") -> "Ty":
        return Ty(TyKind.TUPLE, tuple(args))

    @staticmethod
    def namedtuple(
        name: str, fields: tuple[str, ...], *args: "Ty", module: str = ""
    ) -> "Ty":
        """A `class X(NamedTuple)` — a ``tuple`` ``Ty`` with field names."""
        return Ty(TyKind.TUPLE, tuple(args), name=name, fields=tuple(fields), module=module)

    @staticmethod
    def record(
        name: str, fields: tuple[str, ...], *args: "Ty", module: str = ""
    ) -> "Ty":
        """A ``@dataclass(frozen=True)`` class — an AnTT ``record``."""
        return Ty(TyKind.RECORD, tuple(args), name=name, fields=tuple(fields), module=module)

    @staticmethod
    def bounded(name: str, lo: int, hi: int, module: str = "") -> "Ty":
        """A ``class X(int)`` with ``__pa_bounds__ = (lo, hi)`` — a
        bounded-int newtype: nominal, ``ℤ``-sorted, range ``[lo, hi)``."""
        return Ty(TyKind.BINT, (), name=name, module=module, bounds=(lo, hi))

    @staticmethod
    def option(inner: "Ty | None" = None) -> "Ty":
        return Ty(TyKind.OPTION, () if inner is None else (inner,))

    @staticmethod
    def list(inner: "Ty | None" = None) -> "Ty":
        """`list[T]`; ``Ty.list()`` is a bare ``[]`` whose element type is
        unknown (it never equals a fully-known list type)."""
        return Ty(TyKind.LIST, () if inner is None else (inner,))


Ty.INT = Ty(TyKind.INT)
Ty.BOOL = Ty(TyKind.BOOL)
Ty.FLOAT = Ty(TyKind.FLOAT)
Ty.RAT = Ty(TyKind.RAT)
Ty.STR = Ty(TyKind.STR, (Ty.INT,))
Ty.BYTES = Ty(TyKind.BYTES, (Ty.INT,))

_SORT_TY = {
    Sort.INT: Ty.INT,
    Sort.BOOL: Ty.BOOL,
    Sort.FLOAT: Ty.FLOAT,
    Sort.RAT: Ty.RAT,
}


def ty_of_sort(sort: Sort) -> Ty | None:
    """The scalar ``Ty`` for a sort, or ``None`` for PROP/NAT/data sorts."""
    return _SORT_TY.get(sort)


def tys_compatible(l: Ty | None, r: Ty | None) -> bool:
    """Whether two (possibly unknown) types may denote the same type.

    ``Optional[?]`` — a bare ``none`` whose element type is unknown — is
    compatible with any ``Optional``; ``list[?]`` likewise with any
    ``list``; ``None`` (untracked) is compatible with everything.
    """
    if l is None or r is None or l == r:
        return True
    if l.kind in (TyKind.INT, TyKind.BINT) and r.kind in (TyKind.INT, TyKind.BINT):
        # bounded ints and plain ints are all ℤ — a `bint`'s bound is a
        # contract-level certificate re-verified wherever a boundary
        # demands it, so the types interconvert freely
        return True
    if l.kind != r.kind:
        return False
    if l.kind == TyKind.TUPLE:
        return len(l.args) == len(r.args) and all(
            tys_compatible(a, b) for a, b in zip(l.args, r.args)
        )
    if l.kind in (TyKind.OPTION, TyKind.LIST):
        return not l.args or not r.args or tys_compatible(l.args[0], r.args[0])
    return False


class ExprKind:
    """`Expr.kind` node tags — the IR vocabulary catalogued in the comment
    block below. Plain strings (not an `Enum`): `Expr.kind` is a `str`
    field compared with `==`/`in` across modules."""

    CONST = "const"
    PCONST = "pconst"
    NCONST = "nconst"
    VAR = "var"
    CALL = "call"
    SPECREF = "specref"
    LOOPCALL = "loopcall"
    SHADOWCALL = "shadowcall"
    FOLDCALL = "foldcall"
    PROJ = "proj"
    ATTR = "attr"
    RECORD = "record"
    TUPLE = "tuple"
    LIST = "list"
    APPEND = "append"
    LEN = "len"
    GETELEM = "getelem"
    GETOR = "getor"
    TAKE = "take"
    DROP = "drop"
    SOME = "some"
    NONE = "none"
    ISNONE = "isnone"
    OGET = "oget"
    TONAT = "tonat"
    OFNAT = "ofnat"
    NEG = "neg"
    NOT = "not"
    BINOP = "binop"
    OFINT = "ofint"
    FRAC = "frac"
    RNUM = "rnum"
    RDEN = "rden"
    CMP = "cmp"
    ITE = "ite"
    HOLE = "hole"
    RESULT = "result"
    OLD = "old"
    ALL = "all"
    ANY = "any"
    PAND = "pand"
    POR = "por"
    PNOT = "pnot"
    IFF = "iff"
    COERCE = "coerce"
    FORALL = "forall"
    ANTTREF = "anttref"
    LFOLD = "lfold"


# `Expr.value` marker on a user-written `take`/`drop` slice node:
# `value=(SLICE_MARK, lo, hi)` — `warn_deltas` flags the `up`-clamp delta
# on bounds not provably ≥ 0; generated take/drop machinery keeps
# `value=None` (contracts.list_slice).
SLICE_MARK = "slice"


# IR node kinds (Expr.kind — see `ExprKind`):
#   const    value: int | bool | float — int→ℤ, bool→Bool, float→Float
#            (floats carry the Python value; the backend emits `of_bits`)
#   pconst   value: True | False  (prop-level True/False -> Unit / ⊥)
#   nconst   value: int >= 0  — a ℕ literal, only as the exponent of `**`
#             (AnTT's `◌^◌ : ℤ → ℕ → ℤ` takes a natural, not an integer)
#   var      value: str (parameter name)
#   call     value: CalleeRef — a call to a @pyantt.contract function in
#            the checked package (same- or cross-module); children: arg
#            Exprs, sort: callee return sort (contracts may not contain
#            calls)
#   specref  value: CalleeRef — a `name(arg, …)` application of a
#            @pa.spec/@pa.lemma abbrev inside a contract; children: arg
#            Exprs, sort PROP
#   loopcall value: loop helper id — a generated loop-helper application;
#            for range loops children: (fuel, *cap args, *acc args) where
#            fuel is `tonat`; for list loops: (source, *cap args, *acc args);
#            for `while` loops: (tonat m₀, *cap args, *acc args)
#   shadowcall value: (ListLoopHelper id, acc index) — a generated shadow
#            function application; children: (source, *cap args)
#   foldcall value: (ListLoopHelper id, acc index) — a generated fold
#            function `F_j` application; children: (source, *cap args,
#            acc arg)
#   proj     value: int index, children: (tuple-sorted e,) — `.j`
#            projection (tuple subscripts, unpacking, multi-acc loopcalls)
#   attr     value: str field name, children: (record-sorted e,) — `.f`
#            named projection on an AnTT `record` (frozen dataclass)
#   record   value: str record name, children: field exprs in declaration
#            order — an AnTT `record { f = e; … }` literal
#   tuple    children: element exprs — an n-ary `×` literal (n >= 2)
#   list     children: element exprs — a list literal `[e, …]`; children
#            empty is `[]`; ty LIST(inner) or LIST() when unknown
#   append   children: (l, r) — `l ++ r` list concatenation
#   len      children: (e,) — `of_nat (length e)` (list length as ℤ)
#   getelem  children: (list e, int i) — `get_elem? e (up i)`; sort
#            OPTION(elem) — indexing is a proposition in PyAnTT
#   getor    children: (list e, int i, dead d) — `lget_or e (up i) d` —
#            the list payload at a possibly out-of-range index; `d` is a
#            dead default (`dead_expr`) only read under the bounds guard
#   take     children: (list e, int k) — `take (up k) e` — a `xs[:b]`/
#            `xs[a:b]` slice (or the penultimate prefix of a `for x in
#            xs` recomputed var); `xs[a:b]` is `take (up (b - a)) (drop
#            (up a) e)` — nested take(drop). User slices carry
#            value=("slice", lo, hi) for the `up`-clamp delta warning.
#   drop     children: (list e, int k) — `drop (up k) e` — the tail of a
#            `match` cons pattern (`[x, …, *rest]` binds rest ↦ `drop k`)
#            or a `xs[a:]` slice (value=("slice", lo, hi), as `take`)
#   some     children: (e,) — `Option.some`; ty OPTION(inner)
#   none     bare `None` — `Option.none`; ty OPTION(inner) or OPTION()
#            when the element type is unknown
#   isnone   value: "is_none" | "is_not_none", children: (option e,) —
#            the `x is None` / `x is not None` Bool test
#   oget     children: (option e, default d) — `get_or e d` payload
#            extraction; the default is a dead value (`dead_expr`) that
#            the generated `==` decider only reads under `some` guards
#   tonat    children: (e,)            ℤ -> ℕ saturating `up` (loop fuel)
#   ofnat    children: (e,)            ℕ -> ℤ `of_nat` (fuel back to ℤ)
#   neg      children: (e,)            int/rat unary minus
#   not      children: (e,)            Bool `not`   (value level)
#   binop    value: op, children: (l, r)   arith on int/rat, && / || on bool
#   ofint    children: (e,)            ℤ -> ℚ `of_int` promotion
#   frac     value: int (denominator, a ℕ literal), children: (int e,) —
#            `fraction e d` from a literal `Fraction(n, d)` constructor
#   rnum     children: (rat e,)        `num e` — `x.numerator` (ℤ)
#   rden     children: (rat e,)        `of_nat (den e)` — `x.denominator` (ℤ)
#   cmp      value: op, children: (l, r)   comparison; sort BOOL (body) or PROP (contract)
#   ite      children: (cond, then, else)
#   hole     a fallthrough placeholder inside a `_Seq.term` template —
#            substituted by the enclosing block's continuation before
#            the term is complete; internal to `body.py`, never emitted
#   result                      `pa.var.result` — the function's return value
#   old      children: (e,)            `pa.old(e)`
#   all      children: (args...)       `pa.all(...)`  -> ×
#   any      children: (args...)       `pa.any(...)`  -> ⊎
#   pand     children: (l, r)          propositional and (×)
#   por      children: (l, r)          propositional or (⊎)
#   pnot     children: (e,)            propositional not (¬)
#   iff      children: (l, r)          propositional equality of props (↔)
#   coerce   children: (e,)            Bool -> Prop coercion (`e ≡ true`)
#   forall   value: str binder name, children: (lo, hi, body) — bounded
#            universal quantification `all(body for i in pa.range(lo,
#            hi))`, rendered as the dependent product `(i : ℤ) → lo ≤ i →
#            i < hi → body`; the binder is a fresh name (never a
#            parameter). The element form `all(P for x in xs)` desugars
#            to the same node over `pa.range(0, len xs)` with `x` bound
#            to the `getor` payload `lget_or xs (up i) <dead>`.
#   anttref  value: AnttRef(path, decl, asname), children: arg Exprs —
#            `pa.antt(path, decl)(args)`: a declaration in an external
#            `.antt` file, emitted verbatim (`decl args…`, or the `as_`
#            rename when given); sort PROP
#   lfold    value: "r" | "l", children: (src, init, step) — a
#            `foldr`/`foldl` application over a list; `step`'s free
#            `var`s are the LFOLD_ELEM/LFOLD_ACC sentinels, rendered as
#            the `(λ x a. step)` binders (`foldr` is `λ x a`, `foldl`
#            `λ a x`). `pa.sum(xs)` builds the `x + a` step; the
#            backend reuses the node for the `E_j`/`F_j` fold
#            characterizations it feeds the cascade.


@dataclasses.dataclass(frozen=True)
class CalleeRef:
    """Identifies a contract callee or spec: its python module and name.

    `module` is the dotted module path relative to the checked package
    root (``"core"``, ``"sub.x"``); `name` is the python function name
    (for ``call`` nodes) or the emitted spec name (for ``specref``). A
    same-module reference simply carries the current module's name —
    every ``call``/``specref`` is qualified.
    """

    module: str
    name: str

    def __str__(self) -> str:
        return f"{self.module}.{self.name}"


@dataclasses.dataclass(frozen=True)
class AnttRef:
    """An external `.antt` declaration referenced by `pa.antt(path, decl)`.

    `path` is the referenced file, resolved against the checked file's
    directory (it must live in an AnTT library, which the backend mounts);
    `decl` is the declaration name emitted verbatim. `asname` is the
    optional `pa.antt(path, decl, as_="name")` rename — the `use` import
    brings the decl in `as` it, and it is what terms and `unfolding`
    lines see instead.
    """

    path: str
    decl: str
    asname: str | None = None


@dataclasses.dataclass(frozen=True)
class Expr:
    kind: str  # an `ExprKind` tag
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
        return Expr(ExprKind.CONST, ty.sort, value=value, loc=loc, ty=ty)

    @staticmethod
    def pconst(value: bool, loc: Loc | None = None) -> "Expr":
        return Expr(ExprKind.PCONST, Sort.PROP, value=value, loc=loc)

    @staticmethod
    def var(name: str, ty: Ty, loc: Loc | None = None) -> "Expr":
        return Expr(ExprKind.VAR, ty.sort, value=name, loc=loc, ty=ty)

    @staticmethod
    def result(ty: Ty, loc: Loc | None = None) -> "Expr":
        return Expr(ExprKind.RESULT, ty.sort, loc=loc, ty=ty)

    @staticmethod
    def old(inner: "Expr", loc: Loc | None = None) -> "Expr":
        return Expr(ExprKind.OLD, inner.sort, children=(inner,), loc=loc, ty=inner.ty)

    @staticmethod
    def tuple(children: tuple["Expr", ...], ty: Ty | None = None, loc: Loc | None = None) -> "Expr":
        if ty is None:
            elem_tys = tuple(c.ty for c in children)
            ty = (
                Ty.tuple(*elem_tys)
                if all(t is not None for t in elem_tys)
                else None
            )
        return Expr(ExprKind.TUPLE, Sort.TUPLE, children=children, loc=loc, ty=ty)

    @staticmethod
    def proj(inner: "Expr", index: int, loc: Loc | None = None) -> "Expr":
        if inner.kind == ExprKind.TUPLE:
            # `.j` of a literal collapses at IR level — AnTT can't infer a
            # bare literal's type for the projection anyway.
            return inner.children[index]
        ty = None
        if inner.ty is not None and inner.ty.kind == TyKind.TUPLE:
            ty = inner.ty.args[index]
        sort = ty.sort if ty is not None else Sort.INT
        return Expr(ExprKind.PROJ, sort, children=(inner,), value=index, loc=loc, ty=ty)

    @staticmethod
    def attr(inner: "Expr", field: str, loc: Loc | None = None) -> "Expr":
        if inner.ty is not None and inner.ty.kind == TyKind.RECORD:
            i = inner.ty.fields.index(field)
            if inner.kind == ExprKind.RECORD:
                # `.f` of a `record { … }` literal collapses at IR level.
                return inner.children[i]
            ty = inner.ty.args[i]
            return Expr(ExprKind.ATTR, ty.sort, children=(inner,), value=field, loc=loc, ty=ty)
        return Expr(ExprKind.ATTR, Sort.INT, children=(inner,), value=field, loc=loc)

    @staticmethod
    def record(ty: Ty, children: tuple["Expr", ...], loc: Loc | None = None) -> "Expr":
        """A `record { f = e; … }` literal; `ty` is a ``record`` ``Ty``."""
        return Expr(ExprKind.RECORD, Sort.RECORD, children=children, value=ty.name, loc=loc, ty=ty)

    @staticmethod
    def list(children: tuple["Expr", ...], ty: Ty | None = None, loc: Loc | None = None) -> "Expr":
        if ty is None:
            ty = Ty.list(children[0].ty if children else None)
        return Expr(ExprKind.LIST, Sort.LIST, children=children, loc=loc, ty=ty)

    @staticmethod
    def some(inner: "Expr", ty: Ty | None = None, loc: Loc | None = None) -> "Expr":
        return Expr(
            ExprKind.SOME, Sort.OPTION, children=(inner,), loc=loc,
            ty=ty if ty is not None else Ty.option(inner.ty),
        )

    @staticmethod
    def none(ty: Ty | None = None, loc: Loc | None = None) -> "Expr":
        return Expr(ExprKind.NONE, Sort.OPTION, loc=loc, ty=ty if ty is not None else Ty.option())

    @staticmethod
    def isnone(inner: "Expr", negate: bool, loc: Loc | None = None) -> "Expr":
        return Expr(
            ExprKind.ISNONE, Sort.BOOL, children=(inner,),
            value="is_not_none" if negate else "is_none", loc=loc, ty=Ty.BOOL,
        )

    @staticmethod
    def all_of(args: tuple["Expr", ...], loc: Loc | None = None) -> "Expr":
        return Expr(ExprKind.ALL, Sort.PROP, children=args, loc=loc)

    @staticmethod
    def any_of(args: tuple["Expr", ...], loc: Loc | None = None) -> "Expr":
        return Expr(ExprKind.ANY, Sort.PROP, children=args, loc=loc)

    @staticmethod
    def anttref(ref: "AnttRef", args: tuple["Expr", ...], loc: Loc | None = None) -> "Expr":
        return Expr(ExprKind.ANTTREF, Sort.PROP, children=args, value=ref, loc=loc)

    @staticmethod
    def forall(binder: str, lo: "Expr", hi: "Expr", body: "Expr", loc: Loc | None = None) -> "Expr":
        return Expr(ExprKind.FORALL, Sort.PROP, children=(lo, hi, body), value=binder, loc=loc)


def promote_int_literal(e: Expr) -> Expr | None:
    """An int literal exactly representable as binary64 -> FLOAT const.

    Python promotes int literals in float contexts (`x * 2` where `x` is
    float); we do the same, but only for literals — promoting an int
    *expression* would need a rounding `of_int` that Python's exact
    int↔float comparison does not have. Returns None when not applicable.
    """
    if not (e.kind == ExprKind.CONST and e.sort is Sort.INT and isinstance(e.value, int)):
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


# Binder keys used inside LoopHelper/ListLoopHelper.deltas and the
# generated invariants (`var` node `value`s that cannot collide with
# Python identifiers).
LOOP_FUEL = "fuel"
LOOP_ELEM = "elem"  # the element binder of a `for x in xs` helper
LOOP_REST = "rest"  # the tail binder of `for x in xs` clauses
LOOP_SRC = "src"  # the spec's whole-list binder of a `for x in xs` helper
LOOP_CAP = "cap:"
LOOP_ACC = "acc:"

# `lfold` (`pa.sum`) step binders — the `var` keys a `foldr`/`foldl`
# step's element/accumulator read; the backend renders them as the
# `(λ x a. …)` binders.
LFOLD_ELEM = "lfold:elem"
LFOLD_ACC = "lfold:acc"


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

    id: str  # unique per package: "<module>.<owner>#loop<index>"
    owner: str
    index: int
    i_name: str  # the induction variable's python name (for messages)
    a: Expr  # range lower bound (INT)
    b: Expr  # range upper bound (INT)
    step: int  # positive literal step
    q: Expr  # fuel source: `b - a` (step 1) or `(b - a + s - 1) // s`
    caps: tuple[tuple[str, Ty], ...]  # (name, ty) captured pre-loop vars
    accs: tuple[str, ...]
    deltas: tuple[Expr, ...]
    loc: Loc | None = None


@dataclasses.dataclass(frozen=True)
class WhileLoopHelper:
    """A user-invariant `while` loop, lowered to native-ℕ fuel recursion.

    Unlike the `for` helpers (whose invariants are synthesized), the
    invariant and termination measure come from `invariants=`/`measure=`
    on `@pyantt.contract`; verification is the standard three
    obligations — entry (the invariant holds before the loop),
    preservation (`I ∧ cond ⇒ I` after the body), and a measure decrease
    (`I ∧ cond ⇒ 1 ≤ m ∧ m' < m`) — discharged by generated `pres`/`dec`
    declarations plus a clause-style `W_spec` mirroring the worker.

    The worker is `W : ℕ → caps… → accs… → accs…` with
    `W zero … = state` and `W (suc k) … = cond test (W k … σ…) state`:
    fuel `up m` bounds the iterations because `I ∧ C ⇒ m ≥ 1` and each
    back-edge strictly decreases `m`. Its spec is
    `(k : ℕ) → state… → up m ≤ₙ k → I → (I × ¬C)[state ↦ W k state]`.

    `cond`, `steps`, `invariant` and `measure` are Exprs over `var`
    nodes keyed by plain python names: `caps` are the read-only state
    variables (passed unchanged), `accs` the loop-carried ones (stepped
    by `steps[j]`). `loopcall` children at use sites are
    `(tonat m₀, *cap entry exprs, *acc entry exprs)` — the same shape as
    `LoopHelper` — where `m₀` is `measure` instantiated at the entry
    environment.
    """

    id: str  # unique per package: "<module>.<owner>#while<index>"
    owner: str
    index: int  # 1-based per-function `while` counter
    label: str  # the `invariants` dict key (names the emitted decls)
    cond: Expr  # BOOL test over `var` binders
    caps: tuple[tuple[str, Ty], ...]  # (name, ty) read-only state vars
    accs: tuple[tuple[str, Ty], ...]  # (name, ty) loop-carried vars
    steps: tuple[Expr, ...]  # per-acc next value over `var` binders
    invariant: Expr  # PROP over `var` binders
    measure: Expr  # INT over `var` binders
    loc: Loc | None = None


@dataclasses.dataclass(frozen=True)
class ListLoopHelper:
    """A generated spine-recursive helper for one `for x in xs` loop.

    The helper recurses on the list itself: `L [] c… a… = a…` and
    `L (x ∷ rest) c… a… = L rest c… (a ⊕ d…)` — no fuel. `x` is the
    `elem` binder key in `deltas`.

    Each accumulator `a_j` is int-typed (op ``+``/``-``) or list-typed
    (op ``++``). Element-dependent deltas ride a *shadow* spec-function
    `E_j` with `E_j (x ∷ xs) = d_j + E_j xs` (int) resp. `d_j ++ E_j xs`
    (list) — the ``-`` op only changes the spec to `a_j - E_j xs`; `E_j`
    itself accumulates `+d_j` in both cases. A `shadows[j]` of ``None``
    means no `E_j` decl: for int accs the delta is element-free and the
    spec uses the closed form `a_j ± of_nat (length xs) · d_j`; for a
    list acc it means the delta was the singleton `[x]` and the spec is
    `a_j ++ xs` directly.

    A ``"fold"`` accumulator is the general-fold escape hatch: when the
    update's residual `σ` reads the accumulator itself but fails the
    affine spine classification (`a = step(a, x)`, `a = min(a, x)`, …),
    the helper's ∷ clause steps `a ↦ σ` anyway and a generated fold
    function `F_j` (`F_j [] c… a = a`, `F_j (x ∷ rest) c… a = F_j rest
    c… σ`) names the folded result — the spec is `L xs c… a…`.j ≡
    `F_j xs c… a_j`, always provable since `L` is `F` for that
    component. `deltas[j]` then holds σ itself (over `elem`, `cap:` and
    the *own* `acc:` binder — reads of other accumulators stay
    rejected), `shadows[j]` is ``None``.

    `deltas[j]`/`shadows[j]` are Exprs over `var` nodes keyed `elem`
    (the element) and `cap:<name>` (captured pre-loop vars) — fold
    deltas additionally use their own `acc:<name>` binder.
    """

    id: str  # unique per package: "<module>.<owner>#loop<index>"
    owner: str
    index: int
    x_name: str  # the loop variable's python name (for messages)
    source: Expr  # the iterated list (LIST sort)
    elem_ty: Ty  # element type
    caps: tuple[tuple[str, Ty], ...]  # (name, ty) captured pre-loop vars
    accs: tuple[str, ...]
    acc_tys: tuple[Ty, ...]  # per-acc type (int | list[U] | any for folds)
    acc_ops: tuple[str, ...]  # "+" | "-" | "++" | "fold" per acc
    deltas: tuple[Expr, ...]  # step residual per acc — `a ⊕ d`, or the
    # full step σ for "fold" accs (elem/cap/own-acc binders)
    shadows: tuple[Expr | None, ...]  # signed delta per acc; None = const
    loc: Loc | None = None


def dead_expr(ty: Ty) -> Expr:
    """A syntactically valid inhabitant of `ty` — the `f_rec zero`
    clause's replacement for self-calls, and the never-taken default of
    `get_or xs (length xs - 1)` in list-loop last-element reads."""
    if ty.kind == TyKind.INT:
        return Expr.const(0)
    if ty.kind == TyKind.BINT:
        return Expr.const(ty.bounds[0])  # `lo` — an in-range inhabitant
    if ty.kind == TyKind.BOOL:
        return Expr.const(False)
    if ty.kind == TyKind.FLOAT:
        return Expr.const(0.0)
    if ty.kind == TyKind.OPTION:
        return Expr.none(ty)
    if ty.kind == TyKind.TUPLE:
        return Expr.tuple(tuple(dead_expr(a) for a in ty.args), ty=ty)
    if ty.kind == TyKind.LIST or ty.kind in (TyKind.STR, TyKind.BYTES):
        return Expr.list((), ty=ty)
    if ty.kind == TyKind.RAT:
        return Expr(ExprKind.OFINT, Sort.RAT, children=(Expr.const(0),), ty=Ty.RAT)
    if ty.kind == TyKind.RECORD:
        return Expr.record(ty, tuple(dead_expr(a) for a in ty.args))
    raise PyanttError(f"cannot make a dead value of type kind {ty.kind!r}")


@dataclasses.dataclass(frozen=True)
class Function:
    """A verified function: signature, contract and compiled body term."""

    name: str
    params: tuple[Param, ...]
    return_ty: Ty
    body: Expr  # value-level term of sort return_ty.sort
    requires: tuple[Expr, ...] = ()  # PROP clauses; empty = no requires
    ensures: tuple[Expr, ...] = ()  # PROP clauses; empty = Unit goal
    # CalleeRefs of contract callees in `body` (sorted, deduped)
    calls: tuple[CalleeRef, ...] = ()
    # generated `for`/`while` loop helpers
    loops: tuple["LoopHelper | ListLoopHelper | WhileLoopHelper", ...] = ()
    decreases: Expr | None = None  # INT-sorted measure over params (`decreases=`)
    # Mutual recursion: the member refs of this function's call-graph SCC
    # (source order, len ≥ 2); empty for non-mutual functions. Members
    # share a `mutual` block of fuel workers — a call to another member
    # consumes the caller's fuel like a self-call does.
    group: tuple[CalleeRef, ...] = ()
    # `assert` proof obligations: (BOOL-sorted cond, ite path conditions
    # `(test, polarity)` enclosing the statement); discharged by generated
    # `f_assert_i` decls — asserts carry no runtime value.
    asserts: tuple[tuple[Expr, tuple[tuple[Expr, bool], ...]], ...] = ()
    # `tactics=` on @pa.contract: the verbatim `first_of (...)` argument
    # list replacing the default `omega (…), grind (…)` cascade in the
    # function's public spec proof (None = default cascade). With
    # `tactics_term` set (`pa.tactics(term="…")`) it is instead the whole
    # verbatim proof term — for proofs that aren't tactic calls
    # (`first_of` admits no raw terms, e.g. a `subst`-chain over `≡`).
    tactics: str | None = None
    tactics_term: bool = False
    # `unfolds=` on @pa.contract: extra decl names appended to this
    # function's spec `unfolding` lines (`pa.unfolds("a", "b.c")`) — how
    # Python names an unfoldable decl like `native.Rat.computes` that the
    # generator doesn't collect itself.
    unfolds: tuple[str, ...] = ()
    loc: Loc | None = None
    module: str = ""
    # The module's usable record types (`NamedTuple`/`@dataclass(frozen=True)`
    # classes): python class name -> `Ty` (`tuple` resp. `record` kind).
    records: dict[str, "Ty"] = dataclasses.field(default_factory=dict)

    @property
    def recursive(self) -> bool:
        """Whether `body` calls the function itself (needs `decreases`)."""
        return CalleeRef(self.module, self.name) in self.calls

    @property
    def in_group(self) -> bool:
        """Whether the function is in a mutual-recursion group (SCC ≥ 2)."""
        return len(self.group) >= 2

    @property
    def fueled(self) -> bool:
        """Whether the function lowers to a fuel worker — a self-call
        (`decreases` measure) or membership of a mutual group."""
        return self.recursive or self.in_group

    @property
    def ref(self) -> CalleeRef:
        """This function's identity as a callee."""
        return CalleeRef(self.module, self.name)


class SpecKind:
    """`SpecDecl.kind` tags — which `@pa.*` decorator produced the decl."""

    SPEC = "spec"
    LEMMA = "lemma"


@dataclasses.dataclass(frozen=True)
class SpecDecl:
    """A `@pa.spec` / `@pa.lemma` declaration: a named, reusable contract
    proposition.

    The python function body is a contract-grammar `return <prop>` — it is
    read from the AST, never executed — and the whole thing is emitted as
    `abbrev pub <name> : <param tys> → Type 0` plus its clause
    `<name> <binders> = <prop>`. Contracts and other specs apply it as
    `name(arg, …)`, which becomes a `specref` Expr.

    `kind` is `"spec"` for a plain proposition library or `"lemma"` when
    the declaration should also be proven and registered as a tactic
    entry in the module's generated proofs (a `<name>_proof` decl with the
    same signature discharged by the cascade — or, when `proof` names an
    external `path.antt#decl`, that existing decl is the registered entry
    and no proof decl is generated).
    """

    name: str  # the application/emitted name (`name=` kwarg or python name)
    kind: str  # a `SpecKind` tag
    params: tuple[Param, ...]
    body: Expr  # PROP-sorted proposition
    proof: AnttRef | None = None  # lemma only: external `path.antt#decl`
    # CalleeRefs of specs applied inside `body` (topo key)
    deps: tuple[CalleeRef, ...] = ()
    loc: Loc | None = None
    module: str = ""
    # The module's usable record types (see `Function.records`).
    records: dict[str, "Ty"] = dataclasses.field(default_factory=dict)
