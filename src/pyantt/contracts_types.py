"""Contract type machinery: annotations -> `Ty`, record/bint
construction, and the contract `Expr` entry points (`ContractContext`,
`translate_contract`, `as_prop`).

The type model — `tuple[…]` → flat `×`, `Optional[T]`/`T | None` →
`Option`, `list[T]` → `List T`, `class X(int)` with `__pa_bounds__` → a
`bint` `Ty` — is documented in `docs/subset.md`; the generated `bint`
boundary clauses come from `bound_clauses`.
"""

from __future__ import annotations

import ast
import dataclasses
import itertools
from collections.abc import Callable
from pathlib import Path

from .errors import Loc, PyanttError
from .imports import Import, ImportKind, SymbolKind
from .ir import (
    SLICE_MARK,
    CalleeRef,
    Expr,
    ExprKind,
    Sort,
    Ty,
    TyKind,
    dead_expr,
    tys_compatible,
)
from .warnings import Warn, warn_annotation_ty

_ANNOTATION_WHAT = (
    "`int`, `float`, `bool`, `str`, `bytes`, `fractions.Fraction`, "
    "`tuple[T, …]`, `list[T]`, `Optional[T]`/`T | None`, a `NamedTuple`, "
    "a frozen dataclass or an `int` subclass with `__pa_bounds__`"
)


def _fraction_name(binding: Import | None) -> bool:
    """Whether a `from fractions import Fraction` binding names the
    constructor (attr `Fraction` of the outside module `fractions`)."""
    return (
        binding is not None
        and binding.kind == ImportKind.OUTSIDE
        and binding.module == "fractions"
        and binding.attr == "Fraction"
    )


def _fraction_attr(func: ast.Attribute, imports: "dict[str, Import]") -> bool:
    """Whether `func` is `fractions.Fraction` (the module itself imported
    as a name — `import fractions`, `import fractions as fr`)."""
    if func.attr != "Fraction" or not isinstance(func.value, ast.Name):
        return False
    b = imports.get(func.value.id)
    return (
        b is not None and b.kind == ImportKind.OUTSIDE and b.module == "fractions"
    )


def annotation_ty(
    node: ast.expr | None,
    what: str,
    loc: Loc,
    records: "dict[str, Ty | str] | None" = None,
    imports: "dict[str, Import] | None" = None,
    pkg=None,
    warn: "Warn | None" = None,
) -> Ty:
    """Parse a parameter/return/variable annotation into a `Ty`.

    `warn` (when given) collects a semantic-delta warning for each
    `str`/`bytes`/`bint` annotation element — the type models that
    diverge from Python (docs/subset.md §3.3).
    """
    ty = _annotation_ty(node, what, loc, records, imports, pkg, warn)
    if warn is not None:
        warn_annotation_ty(ty, loc, warn)
    return ty


def _annotation_ty(
    node: ast.expr | None,
    what: str,
    loc: Loc,
    records: "dict[str, Ty | str] | None" = None,
    imports: "dict[str, Import] | None" = None,
    pkg=None,
    warn: "Warn | None" = None,
) -> Ty:
    """The `annotation_ty` body — recursive calls re-enter the public
    wrapper so nested annotation elements warn too.

    Scalar names, `tuple[T1, T2, …]` (arity ≥ 2), `list[T]`, `Optional[T]`,
    `T | None` and user record classes are supported; `None`, bare unions
    and `tuple[…, …]` ellipses are rejected. `records` maps a recognized
    record class name to its `Ty` — or to a rejection message, raised
    when the unusable class is named in an annotation. `imports`/`pkg`
    resolve imported names (``from m import Account``) and module-
    qualified annotations (``m.Account``) inside the checked package.
    """
    if node is None:
        raise PyanttError(
            f"{what} lacks a type annotation (only {_ANNOTATION_WHAT} are supported)",
            loc,
        )
    if records is None:
        records = {}
    if imports is None:
        imports = {}
    if isinstance(node, ast.Name):
        ty = {
            "int": Ty.INT, "bool": Ty.BOOL, "float": Ty.FLOAT,
            "str": Ty.STR, "bytes": Ty.BYTES,
        }.get(node.id)
        if ty is not None:
            return ty
        rec = records.get(node.id)
        if rec is not None:
            if isinstance(rec, str):
                raise PyanttError(rec, loc)
            return rec
        binding = imports.get(node.id)
        if binding is not None:
            return _imported_ty(binding, node.id, what, loc, pkg)
        if node.id in ("list", "List"):
            raise PyanttError(
                f"bare `list` for {what} needs an element type — write `list[T]`",
                loc,
            )
        raise PyanttError(
            f"unsupported type `{node.id}` for {what}: only {_ANNOTATION_WHAT} are supported",
            loc,
        )
    if isinstance(node, ast.Attribute):
        fb = imports.get(node.value.id) if isinstance(node.value, ast.Name) else None
        if fb is not None and fb.kind == ImportKind.OUTSIDE and fb.module == "fractions":
            if node.attr == "Fraction":
                return Ty.RAT
            raise PyanttError(
                f"`fractions.{node.attr}` is not a type for {what}: "
                f"only {_ANNOTATION_WHAT} are supported",
                loc,
            )
        if pkg is not None:
            qualified = pkg.index.module_expr(node, imports)
            if qualified is not None:
                raise PyanttError(
                    f"module `{qualified}` is not a type — annotate "
                    f"{what} with a class, not a module",
                    loc,
                )
            mod = pkg.index.module_expr(node.value, imports)
            if mod is not None:
                return _module_ty(mod, node.attr, what, loc, pkg)
    if isinstance(node, ast.Constant):
        if isinstance(node.value, str):
            ty = {
                "int": Ty.INT, "bool": Ty.BOOL, "float": Ty.FLOAT,
                "str": Ty.STR, "bytes": Ty.BYTES,
            }.get(node.value)
            if ty is not None:
                return ty
            rec = records.get(node.value)
            if rec is not None:
                if isinstance(rec, str):
                    raise PyanttError(rec, loc)
                return rec
            binding = imports.get(node.value)
            if binding is not None:
                return _imported_ty(binding, node.value, what, loc, pkg)
            raise PyanttError(
                f"unsupported type `{node.value}` for {what}: only {_ANNOTATION_WHAT} are supported",
                loc,
            )
        if node.value is None:
            raise PyanttError(
                f"`None` is not a type: for {what} write `Optional[T]` or `T | None`",
                loc,
            )
        raise PyanttError(f"unsupported annotation for {what}: only {_ANNOTATION_WHAT} are supported", loc)
    if isinstance(node, ast.Subscript):
        base = node.value
        if isinstance(base, ast.Name) and base.id in ("list", "List"):
            list_elts = (
                node.slice.elts if isinstance(node.slice, ast.Tuple) else [node.slice]
            )
            if len(list_elts) != 1:
                raise PyanttError("`list` takes exactly one type argument", loc)
            return Ty.list(
                annotation_ty(list_elts[0], what, loc, records, imports, pkg, warn)
            )
        if not isinstance(base, ast.Name) or base.id not in ("tuple", "Optional", "Tuple"):
            raise PyanttError(
                f"unsupported annotation for {what}: only {_ANNOTATION_WHAT} are supported",
                loc,
            )
        elts = node.slice.elts if isinstance(node.slice, ast.Tuple) else [node.slice]
        if any(isinstance(e, ast.Constant) and e.value is Ellipsis for e in elts):
            raise PyanttError("`tuple[T, ...]` (ellipsis) is not supported", loc)
        if base.id == "Optional":
            if len(elts) != 1:
                raise PyanttError("`Optional` takes exactly one type argument", loc)
            return Ty.option(
                annotation_ty(elts[0], what, loc, records, imports, pkg, warn)
            )
        if len(elts) < 2:
            raise PyanttError("1-tuples are not supported — `tuple` needs at least 2 elements", loc)
        return Ty.tuple(
            *(annotation_ty(e, what, loc, records, imports, pkg, warn) for e in elts)
        )
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.BitOr):
        parts = _union_parts(node)
        non_none = [p for p in parts if not is_none_literal(p)]
        if len(parts) - len(non_none) == 1 and len(non_none) == 1:
            return Ty.option(
                annotation_ty(non_none[0], what, loc, records, imports, pkg, warn)
            )
        raise PyanttError(
            "unions other than `T | None` are not supported (only `Optional[T]`)",
            loc,
        )
    raise PyanttError(f"unsupported annotation for {what}: only {_ANNOTATION_WHAT} are supported", loc)


def _imported_ty(binding: Import, name: str, what: str, loc: Loc, pkg) -> Ty:
    """A record type named through a `from m import X` binding."""
    if _fraction_name(binding):
        return Ty.RAT
    if binding.kind == ImportKind.OUTSIDE:
        raise PyanttError(
            f"`{name}` is imported from `{binding.module}` — that module is "
            f"outside the checked root, so it can't be a type for {what}",
            loc,
        )
    if binding.kind == ImportKind.MODULE:
        raise PyanttError(
            f"`{name}` is the imported module `{binding.module}` — "
            f"modules are not types",
            loc,
        )
    return _module_ty(binding.module, binding.attr, what, loc, pkg)


def _module_ty(mod: str, attr: str, what: str, loc: Loc, pkg) -> Ty:
    """A record type `m.X` resolved inside the checked package."""
    kind, payload = pkg.resolve_symbol(mod, attr)
    if kind == SymbolKind.RECORD:
        return payload
    if kind == SymbolKind.BADRECORD:
        raise PyanttError(payload, loc)
    if kind == SymbolKind.OUTSIDE:
        raise PyanttError(
            f"`{mod}.{attr}` comes from `import {payload}` — "
            f"`{payload}` is outside the checked root, so it can't be "
            f"a type for {what}",
            loc,
        )
    if kind == SymbolKind.UNKNOWN:
        raise PyanttError(f"module `{mod}` has no `{attr}`", loc)
    raise PyanttError(
        f"`{mod}.{attr}` is not a supported type — it can't annotate {what}",
        loc,
    )


def field_access(inner: Expr, attr: str, loc: Loc) -> Expr:
    """`e.<field>` on a record- or NamedTuple-typed value.

    A `NamedTuple` field lowers to a `proj` at the field's tuple index; a
    frozen-dataclass field lowers to an `attr` named projection.
    """
    ty = inner.ty
    if ty is not None and ty.fields:
        if attr not in ty.fields:
            raise PyanttError(
                f"`{ty.value}` has no field `{attr}` "
                f"(fields: {', '.join(ty.fields)})",
                loc,
            )
        i = ty.fields.index(attr)
        if ty.kind == TyKind.RECORD:
            return Expr.attr(inner, attr, loc=loc)
        return Expr.proj(inner, i, loc=loc)
    if ty is not None and ty.kind == TyKind.RAT:
        if attr == "numerator":
            return Expr(ExprKind.RNUM, Sort.INT, children=(inner,), loc=loc, ty=Ty.INT)
        if attr == "denominator":
            return Expr(ExprKind.RDEN, Sort.INT, children=(inner,), loc=loc, ty=Ty.INT)
        raise PyanttError(
            f"`Fraction` attribute `.{attr}` is not supported "
            "(only `.numerator` and `.denominator`)",
            loc,
        )
    raise PyanttError(
        f"attribute access `.{attr}` is only supported on `NamedTuple` "
        "and frozen `@dataclass` fields",
        loc,
    )


def record_literal(
    name: str,
    ty: Ty,
    args: list[ast.expr],
    keywords: list[ast.keyword],
    translate: "Callable[[ast.expr, Ty], Expr]",
    loc: Loc,
) -> Expr:
    """A record constructor call `Point(e1, e2)` / `Account(f=…, …)`.

    Positional arguments fill the fields in declaration order; keyword
    arguments name their field. `translate(arg_node, field_ty)` compiles
    one argument expression (bodies pass an expected-typed translation;
    contracts a plain one). The result is a `tuple` literal for a
    `NamedTuple`, a `record` literal for a frozen dataclass.
    """
    fields, field_tys = ty.fields, ty.args
    if len(args) > len(fields):
        raise PyanttError(
            f"`{name}` takes {len(fields)} argument(s), got {len(args)}", loc
        )
    bound: dict[str, ast.expr] = {}
    for i, a in enumerate(args):
        if isinstance(a, ast.Starred):
            raise PyanttError(
                f"`*args` unpacking is not supported (call to `{name}`)",
                Loc.from_node(a),
            )
        bound[fields[i]] = a
    for kw in keywords:
        if kw.arg is None:
            raise PyanttError(
                f"`**kwargs` is not supported (call to `{name}`)",
                Loc.from_node(kw.value),
            )
        if kw.arg in bound:
            raise PyanttError(
                f"`{name}` got multiple values for field `{kw.arg}`",
                Loc.from_node(kw.value),
            )
        if kw.arg not in fields:
            raise PyanttError(
                f"`{name}` has no field `{kw.arg}`", Loc.from_node(kw.value)
            )
        bound[kw.arg] = kw.value
    missing = [f for f in fields if f not in bound]
    if missing:
        raise PyanttError(
            f"`{name}` needs a value for field(s) {', '.join(missing)}", loc
        )
    children: list[Expr] = []
    for f, fty in zip(fields, field_tys):
        child = translate(bound[f], fty)
        if not tys_compatible(child.ty, fty):
            raise PyanttError(
                f"field `{f}` of `{name}` expects {fty.value}, got "
                f"{child.ty.value if child.ty is not None else child.sort.value}",
                Loc.from_node(bound[f]),
            )
        children.append(child)
    if ty.kind == TyKind.RECORD:
        return Expr.record(ty, tuple(children), loc=loc)
    return Expr.tuple(tuple(children), ty=ty, loc=loc)


def is_none_literal(node: ast.expr) -> bool:
    """Whether an AST node is the literal `None`."""
    return isinstance(node, ast.Constant) and node.value is None


def _has_bint(ty: Ty) -> bool:
    """Whether `ty` contains a bounded-int position anywhere."""
    return ty.kind == TyKind.BINT or any(_has_bint(a) for a in ty.args)


def bound_clauses(ty: Ty, e: Expr) -> list[Expr]:
    """Generated `lo ≤ ·`/`· < hi` PROP clauses for the bounded-int
    (`class X(int)` with `__pa_bounds__`) positions inside `ty`, applied
    to the term `e` (a `var` for a parameter's requires, a `result` for
    the ensures).

    Direct annotations contribute `(lo ≤ e)` and `(e < hi)`; tuple and
    record components recurse through `.j`/`attr` projections;
    `Optional[U8]` wraps each inner clause as `(e ≡ none) ⊎ <clause>`
    over the `get_or` payload; `list[U8]` elements quantify as
    `(i : ℤ) → 0 ≤ i → i < len e → <clause>` over the `get_or` payload —
    the same encoding `all(... for x in v.xs)` desugars to.
    """
    counter = itertools.count()

    def walk(t: Ty, term: Expr) -> list[Expr]:
        if t.kind == TyKind.BINT:
            lo, hi = t.bounds
            return [
                Expr(ExprKind.CMP, Sort.PROP, value="<=",
                     children=(Expr.const(lo), term), loc=term.loc),
                Expr(ExprKind.CMP, Sort.PROP, value="<",
                     children=(term, Expr.const(hi)), loc=term.loc),
            ]
        if t.kind == TyKind.TUPLE and t.args:
            return [
                c for i, a in enumerate(t.args)
                for c in walk(a, Expr.proj(term, i))
            ]
        if t.kind == TyKind.RECORD and t.args:
            return [
                c for f, a in zip(t.fields, t.args)
                for c in walk(a, Expr.attr(term, f))
            ]
        if t.kind == TyKind.OPTION and t.args and _has_bint(t.args[0]):
            inner = t.args[0]
            payload = Expr(
                ExprKind.OGET, inner.sort,
                children=(term, dead_expr(inner)), loc=term.loc, ty=inner,
            )
            not_none = Expr(
                ExprKind.CMP, Sort.PROP, value="==",
                children=(term, Expr.none(term.ty)), loc=term.loc,
            )
            return [
                Expr(ExprKind.POR, Sort.PROP, children=(not_none, c), loc=term.loc)
                for c in walk(inner, payload)
            ]
        if t.listish and t.args and _has_bint(t.args[0]):
            inner = t.args[0]
            b = f"__b{next(counter)}"
            elem = Expr(
                ExprKind.GETOR, inner.sort,
                children=(term, Expr.var(b, Ty.INT), dead_expr(inner)),
                loc=term.loc, ty=inner,
            )
            hi = Expr(ExprKind.LEN, Sort.INT, children=(term,), loc=term.loc, ty=Ty.INT)
            return [
                Expr.forall(b, Expr.const(0), hi, c, loc=term.loc)
                for c in walk(inner, elem)
            ]
        return []

    return walk(ty, e)


def bounded_literal(
    name: str,
    ty: Ty,
    args: list[ast.expr],
    keywords: list[ast.keyword],
    translate: "Callable[[ast.expr, Ty], Expr]",
    loc: Loc,
) -> Expr:
    """`U8(e)` — the bounded-int constructor: narrows an int term to the
    wrapper type `ty` (a ``"bint"``). One positional argument; an int
    literal must already be in range (a symbolic out-of-range value is
    rejected by the generated boundary clauses instead — the constructor
    itself carries no runtime check, matching `int(e)`).
    """
    if keywords or any(isinstance(a, ast.Starred) for a in args):
        raise PyanttError(f"`{name}` takes positional arguments only", loc)
    if len(args) != 1:
        raise PyanttError(
            f"`{name}` takes exactly one argument, got {len(args)}", loc
        )
    term = translate(args[0], Ty.INT)
    if term.sort is not Sort.INT:
        raise PyanttError(
            f"`{name}` takes an int argument (got "
            f"{term.ty.value if term.ty else term.sort.value})",
            Loc.from_node(args[0]),
        )
    lo, hi = ty.bounds
    if term.kind == ExprKind.CONST and not lo <= int(term.value) < hi:
        raise PyanttError(
            f"`{name}({term.value})` is outside the type's range "
            f"{lo}..<{hi}",
            Loc.from_node(args[0]),
        )
    if term.ty != ty:
        term = dataclasses.replace(term, ty=ty)
    return term


def _union_parts(node: ast.expr) -> list[ast.expr]:
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.BitOr):
        return [*_union_parts(node.left), *_union_parts(node.right)]
    return [node]


def list_slice(
    inner: Expr,
    node: ast.Slice,
    arg: "Callable[[ast.expr], Expr]",
    loc: Loc,
) -> Expr:
    """`xs[a:b]` / `xs[:b]` / `xs[a:]` / `xs[:]` — the `take`/`drop`
    split primitives, shared between bodies and contracts.

    `xs[:b]` lowers to `take (up b) xs`, `xs[a:]` to `drop (up a) xs`,
    `xs[a:b]` to `take (up (b - a)) (drop (up a) xs)` — Python-faithful
    for nonnegative bounds, which is why literal negative bounds are
    rejected (Python's negative-index wrap has no counterpart — write
    `xs[len(xs) - k]`). `arg` translates a bound AST to an int Expr.
    The emitted `take`/`drop` nodes carry `("slice", lo, hi)` as their
    `value` so `warn_deltas` can flag the `up`-clamp delta when a bound
    is not provably ≥ 0 (docs/subset.md §3.3)."""
    if node.step is not None:
        raise PyanttError(
            "slice steps (`xs[a:b:s]`) are not supported",
            Loc.from_node(node.step),
        )
    lo = arg(node.lower) if node.lower is not None else None
    hi = arg(node.upper) if node.upper is not None else None
    for bound, bound_node in ((lo, node.lower), (hi, node.upper)):
        if bound is None:
            continue
        bloc = Loc.from_node(bound_node)
        if bound.sort is not Sort.INT:
            raise PyanttError("slice bounds must be int", bloc)
        if (
            bound.kind == ExprKind.CONST
            and isinstance(bound.value, int)
            and not isinstance(bound.value, bool)
            and bound.value < 0
        ):
            raise PyanttError(
                "negative slice indices are not supported — `xs[k:]` is "
                "`drop (up k) xs` and `up` clamps at 0 rather than "
                "wrapping; write `xs[len(xs) - k:]` (resp. `xs[:len(xs) - k]`)",
                bloc,
            )
    if lo is None and hi is None:
        return inner
    if lo is None:
        assert hi is not None
        return Expr(
            ExprKind.TAKE, Sort.LIST, children=(inner, hi),
            value=(SLICE_MARK, None, hi), loc=loc, ty=inner.ty,
        )
    if hi is None:
        return Expr(
            ExprKind.DROP, Sort.LIST, children=(inner, lo),
            value=(SLICE_MARK, lo, None), loc=loc, ty=inner.ty,
        )
    dropped = Expr(ExprKind.DROP, Sort.LIST, children=(inner, lo), loc=loc, ty=inner.ty)
    span = Expr(
        ExprKind.BINOP, Sort.INT, value="-", children=(hi, lo), loc=loc, ty=Ty.INT
    )
    return Expr(
        ExprKind.TAKE, Sort.LIST, children=(dropped, span),
        value=(SLICE_MARK, lo, hi), loc=loc, ty=inner.ty,
    )


def _int_constant(node: ast.expr) -> bool:
    return (
        isinstance(node, ast.Constant)
        and isinstance(node.value, int)
        and not isinstance(node.value, bool)
    )


def _bounded_index(node: ast.expr, bound: dict[str, Expr]) -> bool:
    """Is `node` a bound name plus a literal offset — `i`, `i + k`,
    `i - k` or `k + i` where `i` is bound by an enclosing quantifier?"""
    if isinstance(node, ast.Name):
        return node.id in bound
    if not (isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub))):
        return False
    left, right = node.left, node.right
    if isinstance(node.op, ast.Add) and _int_constant(left):
        return isinstance(right, ast.Name) and right.id in bound
    return (
        isinstance(left, ast.Name)
        and left.id in bound
        and _int_constant(right)
    )


def _uses_bound(node: ast.expr, bound: dict[str, Expr]) -> bool:
    return any(
        isinstance(sub, ast.Name) and sub.id in bound for sub in ast.walk(node)
    )


def tuple_index(node: ast.expr, ty: Ty, loc: Loc) -> int:
    """`t[<int literal>]` -> a projection index into a TUPLE `ty`."""
    if (
        isinstance(node, ast.UnaryOp)
        and isinstance(node.op, ast.USub)
        and isinstance(node.operand, ast.Constant)
        and isinstance(node.operand.value, int)
    ):
        raise PyanttError("negative tuple indices are not supported", loc)
    if not (
        isinstance(node, ast.Constant)
        and isinstance(node.value, int)
        and not isinstance(node.value, bool)
    ):
        raise PyanttError("tuple subscripts must be integer literals", loc)
    i = int(node.value)
    if not 0 <= i < len(ty.args):
        raise PyanttError(
            f"tuple index {i} out of range ({ty.value} has {len(ty.args)} elements)",
            loc,
        )
    return i


class ContractContext:
    """What a contract expression may refer to.

    `specs` maps the emitted name of each same-module `@pa.spec`/`@pa.lemma`
    to its parameters, so `name(arg, …)` calls resolve to `specref` nodes.
    `in_spec` marks translation of a spec's own body:
    `pa.var.result` has no call-site meaning there and is rejected.
    `bound` holds the bound variables of enclosing `all(...)` generators —
    each name maps to the term it stands for: an index `var` node for a
    `pa.range(...)` domain, or a `getor` element payload for a list
    domain. `records` maps a user record class name to its `Ty` (or to a
    rejection message) so `Point(a, b)` builds a literal in contracts.

    `imports` maps each module-level name bound by `import`/`from …
    import` to its `Import` — through `pkg` (the package resolver) a
    `mod.spec(...)` application or a `from m import spec` name resolves
    to a foreign-module `specref`; `module` is this module's dotted name
    (the `CalleeRef` module of same-module specrefs)."""

    def __init__(
        self,
        params: dict[str, Ty],
        return_ty: Ty,
        module_aliases: frozenset[str],
        var_aliases: frozenset[str],
        in_requires: bool,
        base_dir: Path,
        specs: dict[str, tuple] | None = None,
        imports: "dict[str, Import] | None" = None,
        in_spec: bool = False,
        records: "dict[str, Ty | str] | None" = None,
        module: str = "",
        pkg=None,
    ) -> None:
        self.params = params
        self.return_ty = return_ty
        self.module_aliases = module_aliases
        self.var_aliases = var_aliases
        self.in_requires = in_requires
        self.base_dir = base_dir
        self.specs = specs if specs is not None else {}
        self.imports = imports if imports is not None else {}
        self.in_spec = in_spec
        self.records = records if records is not None else {}
        self.module = module
        self.pkg = pkg
        self.bound: dict[str, Expr] = {}


def translate_contract(node: ast.expr, ctx: ContractContext) -> Expr:
    """Translate a contract AST expression to a PROP-sorted IR term."""
    # Deferred: `_translate` lives in `contracts`, which imports this module.
    from .contracts import _translate

    expr = _translate(node, ctx)
    return as_prop(expr, ctx)


def as_prop(expr: Expr, ctx: ContractContext | None = None) -> Expr:
    """Coerce an IR term to a proposition."""
    if expr.sort is Sort.PROP:
        return expr
    if expr.sort is Sort.BOOL:
        if expr.kind == ExprKind.CONST:
            return Expr.pconst(bool(expr.value), loc=expr.loc)
        return Expr(ExprKind.COERCE, Sort.PROP, children=(expr,), loc=expr.loc)
    loc = expr.loc
    raise PyanttError(
        f"expected a proposition (a comparison or logical combination), got {expr.sort.value}",
        loc,
    )


