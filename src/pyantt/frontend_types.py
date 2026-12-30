"""Record and bounded-int type registration: module-level
`class X(NamedTuple)` / `@dataclass(frozen=True)` / `class X(int)` with
`__pa_bounds__` become `Ty`s — or registered rejection messages — for
the package's record registry (docs/subset.md).
"""

from __future__ import annotations

import ast
from typing import TYPE_CHECKING

from .contracts_numeric import _int_literal
from .contracts_types import annotation_ty
from .errors import Loc
from .imports import Import
from .ir import Ty
from .warnings import Warn

if TYPE_CHECKING:
    from .frontend_pkg import _Package


def _typing_names(
    tree: ast.Module,
) -> tuple[frozenset[str], frozenset[str], frozenset[str], frozenset[str]]:
    """Names that refer to `typing.NamedTuple` and `dataclasses.dataclass`.

    Returns (namedtuple names, `typing` module aliases, dataclass names,
    `dataclasses` module aliases) so class bases/decorators can be
    recognized syntactically — the module is never imported.
    """
    namedtuple_names: set[str] = set()
    typing_aliases: set[str] = set()
    dataclass_names: set[str] = set()
    dataclasses_aliases: set[str] = set()
    for node in tree.body:
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "typing":
                    typing_aliases.add(alias.asname or "typing")
                elif alias.name == "dataclasses":
                    dataclasses_aliases.add(alias.asname or "dataclasses")
        elif isinstance(node, ast.ImportFrom):
            if node.module == "typing":
                for alias in node.names:
                    if alias.name == "NamedTuple":
                        namedtuple_names.add(alias.asname or "NamedTuple")
            elif node.module == "dataclasses":
                for alias in node.names:
                    if alias.name == "dataclass":
                        dataclass_names.add(alias.asname or "dataclass")
    return (
        frozenset(namedtuple_names),
        frozenset(typing_aliases),
        frozenset(dataclass_names),
        frozenset(dataclasses_aliases),
    )


def _is_namedtuple_base(
    base: ast.expr, nt_names: frozenset[str], typing_aliases: frozenset[str]
) -> bool:
    if isinstance(base, ast.Name):
        return base.id in nt_names
    return (
        isinstance(base, ast.Attribute)
        and base.attr == "NamedTuple"
        and isinstance(base.value, ast.Name)
        and base.value.id in typing_aliases
    )


def _dataclass_decorator(
    node: ast.ClassDef,
    dc_names: frozenset[str],
    dc_aliases: frozenset[str],
) -> ast.expr | None:
    """The `dataclass`/`dataclasses.dataclass` decorator node if present
    (a call, or the bare decorator), else None."""
    for deco in node.decorator_list:
        target = deco.func if isinstance(deco, ast.Call) else deco
        if isinstance(target, ast.Name):
            if target.id in dc_names:
                return deco
        elif (
            isinstance(target, ast.Attribute)
            and target.attr == "dataclass"
            and isinstance(target.value, ast.Name)
            and target.value.id in dc_aliases
        ):
            return deco
    return None


def _collect_fields(
    node: ast.ClassDef,
    what: str,
    records: "dict[str, Ty | str]",
    bindings: dict[str, Import],
    pkg: _Package,
    module_name: str,
    warn: Warn | None = None,
) -> "Ty | str":
    """`name: T` field annotations of a record class -> its `Ty`, or a
    rejection message when the class shape is out of scope (field
    defaults, `InitVar`). Field types may name records defined earlier
    in the file or imported from sibling modules."""
    fields: list[str] = []
    tys: list[Ty] = []
    for st in node.body:
        if isinstance(st, ast.AnnAssign) and isinstance(st.target, ast.Name):
            fname = st.target.id
            if st.value is not None:
                return (
                    f"{what} `{node.name}` field `{fname}` has a default "
                    "value — field defaults are not supported"
                )
            ann = st.annotation
            base = ann.value if isinstance(ann, ast.Subscript) else ann
            if isinstance(base, ast.Name) and base.id == "InitVar":
                return (
                    f"{what} `{node.name}` uses `InitVar` — only plain "
                    "annotated fields are supported"
                )
            if isinstance(base, ast.Name) and base.id == "ClassVar":
                continue  # a class variable, not a field
            tys.append(
                annotation_ty(
                    ann, f"field `{node.name}.{fname}`",
                    Loc.from_node(ann), records, bindings, pkg, warn,
                )
            )
            fields.append(fname)
        elif isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant):
            continue  # docstring
        elif isinstance(st, (ast.Pass, ast.FunctionDef, ast.AsyncFunctionDef)):
            continue  # methods can't be called anyway; `pass` is a no-op
        elif isinstance(st, ast.Assign):
            continue  # unannotated class attribute — not a field
        else:
            return (
                f"{what} `{node.name}` has a member PyAnTT cannot read — "
                "record classes need plain `name: T` fields only"
            )
    if not fields:
        return f"{what} `{node.name}` has no annotated fields"
    if what == "NamedTuple":
        if len(fields) < 2:
            return (
                f"NamedTuple `{node.name}` has fewer than 2 fields — "
                "1-tuples are not supported"
            )
        return Ty.namedtuple(node.name, tuple(fields), *tys, module=module_name)
    return Ty.record(node.name, tuple(fields), *tys, module=module_name)


def _record_types(
    tree: ast.Module,
    module_name: str,
    bindings: dict[str, Import],
    pkg: _Package,
    warn: Warn | None = None,
) -> "dict[str, Ty | str]":
    """Module-level type classes -> their `Ty`s (or rejection messages).

    `class X(NamedTuple)` maps onto the tuple sort (`×`); a
    `@dataclass(frozen=True)` class maps onto an AnTT `record`; a
    `class X(int)` carrying `__pa_bounds__` is a bounded-int wrapper
    (`bint` — nominal `ℤ` values plus generated range clauses). Classes
    decorated `@dataclass` without a literal `frozen=True` (and records
    with field defaults/`InitVar`s) are kept as rejection entries so
    naming them in an annotation reports a clear error; unrelated class
    definitions are ignored.
    """
    nt_names, typing_aliases, dc_names, dc_aliases = _typing_names(tree)
    out: dict[str, Ty | str] = {}
    for node in tree.body:
        if not isinstance(node, ast.ClassDef):
            continue
        is_nt = any(
            _is_namedtuple_base(b, nt_names, typing_aliases) for b in node.bases
        )
        dc = _dataclass_decorator(node, dc_names, dc_aliases)
        if not is_nt and dc is None:
            # `class X(int)` carrying `__pa_bounds__` — a bounded-int
            # wrapper (newtype): the class registers a `bint` `Ty` (or
            # the rejection raised when it is named).
            if (
                len(node.bases) == 1
                and isinstance(node.bases[0], ast.Name)
                and node.bases[0].id == "int"
                and not node.keywords
            ):
                out[node.name] = _bounded_int_class(node, module_name)
            continue
        if is_nt:
            if len(node.bases) != 1 or node.keywords:
                out[node.name] = (
                    f"NamedTuple `{node.name}`: multiple bases and class "
                    "keywords are not supported"
                )
            else:
                out[node.name] = _collect_fields(
                    node, "NamedTuple", out, bindings, pkg, module_name, warn
                )
            continue
        # a @dataclass-decorated class
        if not isinstance(dc, ast.Call):
            out[node.name] = (
                f"`@dataclass` on `{node.name}` is not supported — records "
                "must be immutable: write `@dataclass(frozen=True)`"
            )
            continue
        if dc.args:
            out[node.name] = (
                f"`@dataclass` on `{node.name}` takes keyword arguments "
                "only (`frozen=True`)"
            )
            continue
        frozen = False
        bad_kw: str | None = None
        for kw in dc.keywords:
            if kw.arg == "frozen":
                if isinstance(kw.value, ast.Constant) and kw.value.value is True:
                    frozen = True
                else:
                    bad_kw = (
                        f"`@dataclass` on `{node.name}` needs a literal "
                        "`frozen=True` — records must be immutable"
                    )
            else:
                bad_kw = (
                    f"`@dataclass` argument `{kw.arg}` on `{node.name}` is "
                    "not supported — only `frozen=True` is read"
                )
        if bad_kw is not None:
            out[node.name] = bad_kw
        elif not frozen:
            out[node.name] = (
                f"`@dataclass` on `{node.name}` is missing `frozen=True` — "
                "records must be immutable (mutation is out of scope)"
            )
        else:
            out[node.name] = _collect_fields(
                node, "dataclass", out, bindings, pkg, module_name, warn
            )
    return out


def _pa_bounds(node: ast.expr) -> "tuple[int, int] | str":
    """`(lo, hi)` from a `__pa_bounds__` literal — the half-open range a
    bounded-int wrapper inhabits — or the rejection message."""
    if (
        not isinstance(node, (ast.Tuple, ast.List))
        or len(node.elts) != 2
    ):
        return (
            "`__pa_bounds__` must be a `(<lo>, <hi>)` pair of int "
            "literals — the half-open range `lo ≤ x < hi`"
        )
    lo = _int_literal(node.elts[0])
    hi = _int_literal(node.elts[1])
    if lo is None or hi is None:
        return "`__pa_bounds__` bounds must be int literals"
    if not lo < hi:
        return "`__pa_bounds__` needs `lo < hi`"
    return (lo, hi)


def _bounded_int_class(node: ast.ClassDef, module_name: str) -> "Ty | str":
    """`class X(int)` with `__pa_bounds__ = (lo, hi)` -> a bounded-int
    `Ty` (`bint`), or the rejection raised when the class is named.
    Other class members are ignored — an `int` subclass's attributes
    can't be referenced through the verification model anyway.
    """
    bounds: tuple[int, int] | None = None
    for st in node.body:
        if isinstance(st, (ast.Assign, ast.AnnAssign)):
            target = st.targets[0] if isinstance(st, ast.Assign) else st.target
            value = st.value
            if (
                isinstance(target, ast.Name)
                and target.id == "__pa_bounds__"
                and value is not None
            ):
                res = _pa_bounds(value)
                if isinstance(res, str):
                    return res
                bounds = res
    if bounds is None:
        return (
            f"`int` subclass `{node.name}` can't be a type — bounded-int "
            "wrappers declare `__pa_bounds__ = (<lo>, <hi>)`"
        )
    return Ty.bounded(node.name, bounds[0], bounds[1], module=module_name)


