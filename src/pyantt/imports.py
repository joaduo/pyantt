"""Module-level import resolution for the checked package.

`parse_package`/`parse_file` check a *package*: every ``*.py`` file under
a single root directory. This module indexes those files by their python
module name (``core``, ``sub.x``, ``sub`` for ``sub/__init__.py`` — a
root ``__init__.py`` is named ``__init__``) and resolves top-level
``import``/``from`` statements into name bindings.

A binding tells the frontend what a module-level name refers to:

- ``module`` — a module or package inside the root (``import a.b``,
  ``import m as x``, ``from . import sub``); attribute chains like
  ``a.b.f`` navigate it via `ModuleIndex.module_expr`.
- ``symbol`` — a name inside a module (``from m import f``); the symbol
  itself (contract function, spec, record, or submodule) is classified
  lazily at each use site, once the target module is parsed.
- ``outside`` — the written module could not be resolved inside the
  root (stdlib, third-party, a ``..`` that escapes it). Python allows
  such imports — PyAnTT rejects only when a contract or body *uses*
  the bound name, keeping single-module files with stdlib imports
  checkable.

Bindings for ``pyantt``/``__future__``/``typing``/``dataclasses`` are
never recorded: those names are consumed by the frontend's own
machinery (contract decorators, records) or are meaningless to it.
"""

from __future__ import annotations

import ast
import dataclasses
from pathlib import Path

from .errors import Loc, PyanttError

# Imports never recorded as bindings.
_BLANKET = {"__future__", "typing", "dataclasses"}


class ImportKind:
    """`Import.kind` tags — what an `import`/`from` binds a name to."""

    MODULE = "module"
    SYMBOL = "symbol"
    OUTSIDE = "outside"


class SymbolKind:
    """`_Package.resolve_symbol` result tags — what an attribute of a
    package module resolves to (payload shapes are documented on
    `resolve_symbol` in frontend.py)."""

    FN = "fn"
    SPEC = "spec"
    RECORD = "record"
    BADRECORD = "badrecord"
    MODULE = "module"
    NONCONTRACT = "noncontract"
    OUTSIDE = "outside"
    UNKNOWN = "unknown"


@dataclasses.dataclass(frozen=True)
class Import:
    """What one `import`/`from` statement binds a module-level name to."""

    kind: str  # an `ImportKind` tag
    module: str  # dotted path inside the root (or the written name)
    attr: str = ""  # "symbol": the imported name in `module`
    loc: Loc | None = None


class ModuleIndex:
    """Dotted module names to files under one checked package root."""

    def __init__(self, root: Path):
        self.root = root
        self.files: dict[str, Path] = {}
        for p in sorted(root.rglob("*.py")):
            if any(part.startswith(".") for part in p.relative_to(root).parts):
                continue
            self.files[self.module_name(p)] = p

    def module_name(self, path: Path) -> str:
        """A file's python module name relative to the root."""
        parts = list(path.relative_to(self.root).with_suffix("").parts)
        if parts[-1] == "__init__":
            parts = parts[:-1] or ["__init__"]
        return ".".join(parts)

    def package_of(self, name_or_path: "str | Path") -> str:
        """The package a module is nested in — for relative imports.

        ``sub/x.py`` and ``sub/__init__.py`` both sit in package ``sub``;
        a top-level file sits in ``""`` (the root package).
        """
        path = (
            self.files.get(name_or_path)
            if isinstance(name_or_path, str)
            else name_or_path
        )
        if path is None:
            return ""
        rel = path.relative_to(self.root)
        return ".".join(rel.parent.parts)

    def _dir(self, dotted: str) -> Path | None:
        d = self.root.joinpath(*dotted.split("."))
        return d if d.is_dir() else None

    def is_package(self, dotted: str) -> bool:
        """Whether `dotted` names a package (a directory, with or without
        an `__init__.py`) rather than a flat ``.py`` module."""
        p = self.files.get(dotted)
        if p is not None:
            return p.name == "__init__.py"
        return dotted == "" or self._dir(dotted) is not None

    def resolve_module(self, name: str) -> str | None:
        """Resolve `a.b.c` as an imported module path: every prefix must
        be a package and the leaf a module or package. Returns the
        dotted name inside the root, or None when it isn't there."""
        if not name:
            return "" if self.root.is_dir() else None
        parts = name.split(".")
        cur = ""
        for i, part in enumerate(parts):
            cand = f"{cur}.{part}" if cur else part
            if i < len(parts) - 1:
                if self.is_package(cand):
                    cur = cand
                    continue
                return None
            if cand in self.files or self.is_package(cand):
                return cand
            return None
        return cur

    def module_expr(self, node: ast.expr, bindings: dict[str, Import]) -> str | None:
        """Resolve a `Name`/`Attribute` chain to a module or package
        inside the root — e.g. `a.b` under `import a.b` — or None when
        the chain stops being a module (`a.CONST`, plain names)."""
        if isinstance(node, ast.Name):
            b = bindings.get(node.id)
            if b is None:
                return None
            if b.kind == ImportKind.MODULE:
                return b.module
            if b.kind == ImportKind.SYMBOL:
                # `from pkg import mod` — the symbol may itself be a
                # submodule (file modules resolve lazily at use sites)
                cand = f"{b.module}.{b.attr}" if b.module else b.attr
                if cand in self.files or self.is_package(cand):
                    return cand
            return None
        if isinstance(node, ast.Attribute):
            mod = self.module_expr(node.value, bindings)
            if mod is None:
                return None
            cand = f"{mod}.{node.attr}" if mod else node.attr
            if cand in self.files or self.is_package(cand):
                return cand
            return None
        return None

    def from_base(self, package: str, level: int, module: str | None) -> str | None:
        """Resolve `from <dots>module import x` written by a module in
        `package` to the imported module's dotted name — the package
        ``""`` itself when only dots are given. None when the `..`
        climb escapes the root."""
        if level == 0:
            return module or ""
        parts = package.split(".") if package else []
        if level - 1 > len(parts):
            return None
        base = ".".join(parts[: len(parts) - (level - 1)])
        if not module:
            return base
        return f"{base}.{module}" if base else module


def scan_imports(
    tree: ast.Module, package: str, index: ModuleIndex
) -> tuple[dict[str, Import], set[str]]:
    """Collect a module's name bindings and same-package dependencies.

    Returns (bindings, deps): `bindings` maps each bound name to an
    `Import`; `deps` are the dotted module names that must be parsed
    before this module's signatures (imported modules whose records,
    contracts, and specs may be referenced).
    """
    bindings: dict[str, Import] = {}
    deps: set[str] = set()
    for node in tree.body:
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name == "pyantt" or a.name.startswith("pyantt."):
                    continue
                written = a.name
                loc = Loc.from_node(node)
                resolved = index.resolve_module(written)
                if a.asname:
                    bound = a.asname
                    mod = resolved if resolved is not None else written
                    kind = ImportKind.MODULE if resolved is not None else ImportKind.OUTSIDE
                else:
                    # `import a.b` binds `a`; `a.b` navigates through it.
                    bound = written.split(".")[0]
                    mod = bound if resolved is not None else written
                    kind = ImportKind.MODULE if resolved is not None else ImportKind.OUTSIDE
                bindings[bound] = Import(kind, mod, loc=loc)
                if resolved is not None and resolved in index.files:
                    deps.add(resolved)
        elif isinstance(node, ast.ImportFrom):
            if node.level == 0 and (
                node.module in _BLANKET
                or node.module == "pyantt"
                or (node.module or "").startswith("pyantt.")
            ):
                continue
            loc = Loc.from_node(node)
            if any(a.name == "*" for a in node.names):
                raise PyanttError("`from <module> import *` is not supported", loc)
            base = index.from_base(package, node.level, node.module)
            resolved = index.resolve_module(base) if base is not None else None
            if resolved is not None:
                kind, mod = ImportKind.SYMBOL, resolved
                for a in node.names:
                    # `from pkg import sub` — `sub` may be a submodule;
                    # that file is the real dep. Otherwise the name is a
                    # symbol of `pkg` itself (`__init__.py` when `pkg` is
                    # a package — the root package's is `__init__`).
                    cand = f"{resolved}.{a.name}" if resolved else a.name
                    cand_res = index.resolve_module(cand)
                    if cand_res is not None and cand_res in index.files:
                        deps.add(cand_res)
                    elif resolved in index.files:
                        deps.add(resolved)
                    elif not resolved and "__init__" in index.files:
                        deps.add("__init__")
            else:
                kind, mod = ImportKind.OUTSIDE, node.module or ""
            for a in node.names:
                bindings[a.asname or a.name] = Import(kind, mod, a.name, loc)
    return bindings, deps
