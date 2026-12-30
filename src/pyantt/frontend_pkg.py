"""The checked package: `_Unit`/`_Package` module loading (AST +
import bindings + dependency order + signatures-first), the public
`parse_package`/`parse_file` entry points, and the module-level name
scans (`pa.`/`typing.` aliases, contract decorators, `v = pa.var`)
that feed `_build_unit`.
"""

from __future__ import annotations

import ast
import dataclasses
from pathlib import Path
from typing import Iterable

from .errors import Loc, PyanttError
from .frontend_specs import (
    _check_spec_cycles,
    _extract_spec_decl,
    _spec_decorator,
    _spec_kwargs,
    _spec_signature,
)
from .frontend_types import _record_types
from .imports import Import, ImportKind, ModuleIndex, SymbolKind, scan_imports
from .ir import (
    CalleeRef,
    Function,
    Param,
    Signature,
    SpecDecl,
    SpecKind,
    Ty,
)
from .warnings import Warnings


@dataclasses.dataclass
class _Unit:
    """One parsed module of the checked package."""

    name: str  # dotted module name relative to the root
    path: Path
    bindings: dict[str, Import]  # top-level import bindings
    records: dict[str, "Ty | str"]  # type classes (records/bints) -> Ty or rejection
    sigs: dict[str, Signature]  # @pyantt.contract functions by python name
    spec_sigs: dict[str, tuple[Param, ...]]  # @pa.spec/@pa.lemma by emitted name
    defs: set[str]  # all top-level def/class/assigned names (diagnostics)
    decls: list[Function | SpecDecl] = dataclasses.field(default_factory=list)


class _Package:
    """The checked package: the modules under one root, parsed on demand.

    `load(name)` parses `name` — AST, import bindings, dependency
    modules, signatures, then decls — memoized in `units`; a `name`
    already on `stack` is a circular import, which is rejected (Python
    allows it; PyAnTT's signatures-first pipeline doesn't)."""

    def __init__(self, root: Path, warnings: Warnings | None = None):
        self.index = ModuleIndex(root)
        self.units: dict[str, _Unit] = {}
        self.stack: list[str] = []
        # semantic-delta warnings collected while lowering (§3.3)
        self.warnings = warnings if warnings is not None else Warnings()

    def load(self, name: str) -> _Unit:
        unit = self.units.get(name)
        if unit is not None:
            return unit
        if name in self.stack:
            cycle = " -> ".join([*self.stack[self.stack.index(name):], name])
            raise PyanttError(f"circular import: {cycle}")
        path = self.index.files.get(name)
        if path is None:
            raise PyanttError(f"module `{name}` has no file in the checked root")
        source = path.read_text(encoding="utf-8")
        try:
            tree = ast.parse(source, filename=str(path))
        except SyntaxError as e:
            raise PyanttError(
                f"cannot parse {path.name}: {e}", Loc(e.lineno or 0, e.offset or 0)
            ) from e
        bindings, deps = scan_imports(tree, self.index.package_of(name), self.index)
        self.stack.append(name)
        try:
            for dep in sorted(deps):
                if dep != name:  # `from . import x` inside `x`'s own __init__
                    self.load(dep)
            unit = _build_unit(name, path, tree, bindings, self)
        finally:
            self.stack.pop()
        self.units[name] = unit
        return unit

    def resolve_symbol(self, mod: str, attr: str, _seen: tuple = ()):
        """Classify `attr` of module `mod` -> ``(kind, payload)``:

        - ``SymbolKind.FN``         → ``(CalleeRef, Signature)`` — a contract call
        - ``SymbolKind.SPEC``       → ``(CalleeRef, params)`` — a spec application
        - ``SymbolKind.RECORD``     → ``Ty`` — a record constructor / annotation
        - ``SymbolKind.BADRECORD``  → ``str`` rejection message
        - ``SymbolKind.MODULE``     → dotted name — `attr` is a submodule
        - ``SymbolKind.NONCONTRACT``→ a def/class that isn't verifiable
        - ``SymbolKind.OUTSIDE``    → written module — `attr` re-exports an
          import from outside the checked root
        - ``SymbolKind.UNKNOWN``    → `mod` has no such name

        `mod` is a file module or a package (`""` is the root package,
        whose symbols live in `__init__.py`); packages prefer symbols
        over submodules, matching `from pkg import x`. `attr` may also
        be a name `mod` itself imported (`deep.Point` where `deep` did
        `from core import Point`) — symbol bindings are chased."""
        if (mod, attr) in _seen:
            # chasing re-export bindings looped back (`from . import x`
            # binding x, or a symbol cycle) — nothing definable here
            return SymbolKind.UNKNOWN, None
        file_mod = mod or "__init__"
        if file_mod in self.index.files:
            unit = self.load(file_mod)
            sig = unit.sigs.get(attr)
            if sig is not None:
                return SymbolKind.FN, (CalleeRef(file_mod, attr), sig)
            params = unit.spec_sigs.get(attr)
            if params is not None:
                return SymbolKind.SPEC, (CalleeRef(file_mod, attr), params)
            rec = unit.records.get(attr)
            if rec is not None:
                return (
                    (SymbolKind.RECORD, rec)
                    if isinstance(rec, Ty)
                    else (SymbolKind.BADRECORD, rec)
                )
            if attr in unit.defs:
                return SymbolKind.NONCONTRACT, None
            b = unit.bindings.get(attr)
            if b is not None:
                if b.kind == ImportKind.SYMBOL:
                    return self.resolve_symbol(
                        b.module, b.attr, (*_seen, (mod, attr))
                    )
                if b.kind == ImportKind.MODULE:
                    return SymbolKind.MODULE, b.module
                return SymbolKind.OUTSIDE, b.module
        cand = f"{mod}.{attr}" if mod else attr
        if cand in self.index.files or self.index.is_package(cand):
            return SymbolKind.MODULE, cand
        return SymbolKind.UNKNOWN, None


def parse_package(
    root: str | Path,
    entries: Iterable[Path],
    warnings: Warnings | None = None,
) -> list[Function | SpecDecl]:
    """Parse `entries` — files inside the package rooted at `root` —
    plus every module they import, in dependency order. `warnings`, when
    given, collects semantic-delta warnings (docs/subset.md §3.3)."""
    # Deferred: see `_build_unit`.
    from .frontend import _link_groups

    pkg = _Package(Path(root).resolve(), warnings)
    for p in entries:
        p = Path(p).resolve()
        try:
            name = pkg.index.module_name(p)
        except ValueError:
            raise PyanttError(
                f"`{p}` is not under the checked root `{pkg.index.root}`"
            )
        if name not in pkg.index.files:
            raise PyanttError(f"`{p}` is not a checkable module")
        pkg.load(name)
    decls = [d for u in pkg.units.values() for d in u.decls]
    fns = _link_groups([d for d in decls if isinstance(d, Function)])
    by_ref = {f.ref: f for f in fns}
    decls = [
        by_ref.get(d.ref, d) if isinstance(d, Function) else d for d in decls
    ]
    _check_spec_cycles([d for d in decls if isinstance(d, SpecDecl)])
    return decls


def parse_file(
    path: str | Path, warnings: Warnings | None = None
) -> list[Function | SpecDecl]:
    """Parse one Python file and return its contract-annotated functions
    and `@pa.spec`/`@pa.lemma` declarations — plus every in-package
    module its imports reach."""
    path = Path(path)
    return parse_package(path.parent, [path], warnings)




def _build_unit(
    name: str, path: Path, tree: ast.Module, bindings: dict[str, Import], pkg: _Package
) -> _Unit:
    """The old `parse_file` body: signatures first, decls in source
    order — against `bindings`/`pkg` instead of a bare file."""
    # Deferred: the extraction pipeline lives in `frontend`, which
    # re-exports `parse_package`/`parse_file` from this module.
    from .frontend import _extract_function, _extract_signature

    warn = pkg.warnings.warner(path)
    (
        module_aliases, contract_names, spec_names, lemma_names,
        tactics_names, unfolds_names,
    ) = _pyantt_names(tree)
    # Record classes (`NamedTuple` / `@dataclass(frozen=True)`): usable
    # names map to `Ty`s, unusable ones to rejection messages.
    records = _record_types(tree, name, bindings, pkg, warn)
    defs: set[str] = set()
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            defs.add(node.name)
        elif isinstance(node, (ast.Assign, ast.AnnAssign)):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            for t in targets:
                if isinstance(t, ast.Name):
                    defs.add(t.id)

    unit = _Unit(
        name=name,
        path=path,
        bindings=bindings,
        records=records,
        sigs={},
        spec_sigs={},
        defs=defs,
    )

    top_level_ids = {id(n) for n in tree.body}
    for node in ast.walk(tree):
        if (
            isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
            and id(node) not in top_level_ids
            and (
                _contract_decorator(node, module_aliases, contract_names) is not None
                or _spec_decorator(node, module_aliases, spec_names, lemma_names) is not None
            )
        ):
            raise PyanttError(
                "@pyantt.contract/@pa.spec/@pa.lemma are only supported on "
                "module-level functions",
                Loc.from_node(node),
            )

    # `assert` only means something inside a contract body — reject it
    # anywhere else at module level.
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        for sub in ast.walk(node):
            if isinstance(sub, ast.Assert):
                raise PyanttError(
                    "`assert` is only supported inside @pyantt.contract functions",
                    Loc.from_node(sub),
                )

    # Signature pass: name + param/return types of every @pyantt.contract
    # function, so calls can be compiled regardless of definition order.
    for node in tree.body:
        if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        if _contract_decorator(node, module_aliases, contract_names) is not None:
            unit.sigs[node.name] = _extract_signature(
                node, records, bindings, pkg, warn
            )

    # Spec signature pass: emitted name -> params, so `name(args)` calls
    # in contracts/specs resolve regardless of definition order.
    for node in tree.body:
        if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        sd = _spec_decorator(node, module_aliases, spec_names, lemma_names)
        if sd is None:
            continue
        kind, deco = sd
        emitted, _ = _spec_kwargs(deco, kind, node.name)
        if emitted in unit.spec_sigs:
            raise PyanttError(
                f"duplicate @pa.spec/@pa.lemma name `{emitted}`",
                Loc.from_node(node),
            )
        unit.spec_sigs[emitted] = _spec_signature(
            node, kind, records, bindings, pkg, warn
        )

    # Ordered pass over module level: `v = pa.var` aliases accumulate and
    # must precede the functions that use them.
    var_aliases: set[str] = set()
    for node in tree.body:
        alias = _var_alias(node, module_aliases)
        if alias is not None:
            if alias in module_aliases:
                raise PyanttError(
                    f"alias `{alias}` conflicts with the pyantt module alias",
                    Loc.from_node(node),
                )
            var_aliases.add(alias)
            continue
        if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        deco = _contract_decorator(node, module_aliases, contract_names)
        if deco is not None:
            unit.decls.append(
                _extract_function(
                    node, deco, module_aliases, frozenset(var_aliases),
                    tactics_names, unfolds_names, unit, pkg, warn,
                )
            )
            continue
        sd = _spec_decorator(node, module_aliases, spec_names, lemma_names)
        if sd is not None:
            kind, sdeco = sd
            unit.decls.append(
                _extract_spec_decl(
                    node, kind, sdeco, module_aliases,
                    frozenset(var_aliases), unit, pkg, warn,
                )
            )
    return unit




# -- module-level name scans -------------------------------------------


def _var_alias(node: ast.stmt, module_aliases: frozenset[str]) -> str | None:
    """`v = pa.var` (or `v: _ = pa.var`) at module level -> alias name `v`."""
    if isinstance(node, ast.Assign) and len(node.targets) == 1:
        target, value = node.targets[0], node.value
    elif isinstance(node, ast.AnnAssign):
        target, value = node.target, node.value
    else:
        return None
    if not isinstance(target, ast.Name) or value is None:
        return None
    if (
        isinstance(value, ast.Attribute)
        and value.attr == "var"
        and isinstance(value.value, ast.Name)
        and value.value.id in module_aliases
    ):
        return target.id
    return None


def _pyantt_names(tree: ast.Module) -> tuple[
    frozenset[str], frozenset[str], frozenset[str], frozenset[str],
    frozenset[str], frozenset[str],
]:
    """Names that refer to the pyantt module / its `contract`, `spec`,
    `lemma`, `tactics` and `unfolds` attributes."""
    module_aliases: set[str] = set()
    contract_names: set[str] = set()
    spec_names: set[str] = set()
    lemma_names: set[str] = set()
    tactics_names: set[str] = set()
    unfolds_names: set[str] = set()
    for node in tree.body:
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "pyantt" or alias.name.startswith("pyantt."):
                    module_aliases.add(alias.asname or alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.module == "pyantt":
            for alias in node.names:
                if alias.name == "contract":
                    contract_names.add(alias.asname or "contract")
                elif alias.name == SpecKind.SPEC:
                    spec_names.add(alias.asname or SpecKind.SPEC)
                elif alias.name == SpecKind.LEMMA:
                    lemma_names.add(alias.asname or SpecKind.LEMMA)
                elif alias.name == "tactics":
                    tactics_names.add(alias.asname or "tactics")
                elif alias.name == "unfolds":
                    unfolds_names.add(alias.asname or "unfolds")
    return (
        frozenset(module_aliases), frozenset(contract_names),
        frozenset(spec_names), frozenset(lemma_names), frozenset(tactics_names),
        frozenset(unfolds_names),
    )




def _is_contract_ref(node: ast.expr, module_aliases: frozenset[str], contract_names: frozenset[str]) -> bool:
    if isinstance(node, ast.Name):
        return node.id in contract_names
    return (
        isinstance(node, ast.Attribute)
        and node.attr == "contract"
        and isinstance(node.value, ast.Name)
        and node.value.id in module_aliases
    )


def _contract_decorator(
    fn: ast.FunctionDef | ast.AsyncFunctionDef,
    module_aliases: frozenset[str],
    contract_names: frozenset[str],
) -> ast.Call | None:
    for deco in fn.decorator_list:
        target = deco.func if isinstance(deco, ast.Call) else deco
        if _is_contract_ref(target, module_aliases, contract_names):
            if not isinstance(deco, ast.Call):
                raise PyanttError(
                    "@pyantt.contract must be called, e.g. @pyantt.contract(requires=..., ensures=...)",
                    Loc.from_node(deco),
                )
            return deco
    return None



