"""Python frontend: parse a checked package's modules, find
@pyantt.contract functions, extract signatures, contracts and bodies —
all from the AST. The analyzed module is never imported or executed.

The checked unit is a *package*: one root directory, indexed as python
modules (`core` → `core.py`, `sub.x` → `sub/x.py`, `sub` →
`sub/__init__.py`). `parse_package` parses the entry modules plus
everything their `import`/`from` statements reach, in dependency order,
and rejects circular imports. Call-graph SCCs of size ≥ 2 become mutual
recursion groups (`Function.group`), verified through shared-fuel
workers in an AnTT `mutual` block.
"""

from __future__ import annotations

import ast
import dataclasses
import re
from pathlib import Path
from typing import Iterable

from .body import BodyCompiler
from .contracts import _translate
from .contracts_numeric import _int_literal
from .contracts_types import (
    ContractContext,
    annotation_ty,
    bound_clauses,
    translate_contract,
)
from .errors import Loc, PyanttError
from .imports import Import, ImportKind, ModuleIndex, SymbolKind, scan_imports
from .ir import (
    AnttRef,
    CalleeRef,
    Expr,
    ExprKind,
    Function,
    Param,
    Signature,
    Sort,
    SpecDecl,
    SpecKind,
    Ty,
)
from .warnings import (
    Warn,
    Warnings,
    helper_exprs,
    param_facts,
    silent,
    warn_deltas,
)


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


def _extract_signature(
    node: ast.FunctionDef | ast.AsyncFunctionDef,
    records: "dict[str, Ty | str]",
    bindings: dict[str, Import],
    pkg: _Package,
    warn: Warn | None = None,
) -> Signature:
    """Name + parameter/return types only — no contracts, no body."""
    loc = Loc.from_node(node)
    positional = list(node.args.posonlyargs) + list(node.args.args)
    params = tuple(
        Param(
            arg.arg,
            annotation_ty(
                arg.annotation, f"parameter `{arg.arg}`",
                Loc.from_node(arg), records, bindings, pkg, warn,
            ),
            Loc.from_node(arg),
        )
        for arg in positional
    )
    return_ty = annotation_ty(
        node.returns, f"return type of `{node.name}`", loc, records, bindings, pkg, warn
    )
    return Signature(params, return_ty)


def _call_names(e: Expr, out: set[CalleeRef]) -> None:
    if e.kind == ExprKind.CALL:
        out.add(e.value)
    for c in e.children:
        _call_names(c, out)


def _call_graph_sccs(functions: list[Function]) -> list[list[CalleeRef]]:
    """Strongly-connected components of the contract call graph (Tarjan,
    iterative). A component with one node is a plain callee or a
    self-recursion (`decreases`); ≥ 2 nodes is a mutual-recursion group."""
    graph = {fn.ref: fn.calls for fn in functions}
    index: dict[CalleeRef, int] = {}
    low: dict[CalleeRef, int] = {}
    on_stack: set[CalleeRef] = set()
    stack: list[CalleeRef] = []
    sccs: list[list[CalleeRef]] = []
    counter = 0
    for root in graph:
        if root in index:
            continue
        index[root] = low[root] = counter
        counter += 1
        stack.append(root)
        on_stack.add(root)
        work = [(root, iter(graph[root]))]
        while work:
            node, it = work[-1]
            descended = False
            for m in it:
                if m not in graph:
                    continue  # callees are always contract functions
                if m not in index:
                    index[m] = low[m] = counter
                    counter += 1
                    stack.append(m)
                    on_stack.add(m)
                    work.append((m, iter(graph[m])))
                    descended = True
                    break
                if m in on_stack:
                    low[node] = min(low[node], index[m])
            if descended:
                continue
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[node])
            if low[node] == index[node]:
                comp: list[CalleeRef] = []
                while True:
                    w = stack.pop()
                    on_stack.discard(w)
                    comp.append(w)
                    if w == node:
                        break
                sccs.append(comp)
    return sccs


def _link_groups(functions: list[Function]) -> list[Function]:
    """Find mutual-recursion groups — call-graph SCCs of size ≥ 2 — and
    tag each member's `group` with the component's refs (source order).

    Every member needs a measure (explicit `decreases=` or the
    auto-default first `int` parameter): the group's shared-fuel workers
    consume one fuel unit per call, so each call site must decrease the
    *callee's* measure below the *caller's*. Rejected shapes:

    - a cycle reaching across modules (groups are same-module only; in
      practice the circular-import check fires first anyway);
    - `tactics=` on a member (the generated induction hypotheses must
      stay in the tactic list — same reason as self-recursion);
    - a call back into the group inside a member's `for`-loop delta
      (the loop helper is emitted before the group's workers);
    - a member with no `int` parameter and no `decreases=`."""
    by_ref = {fn.ref: fn for fn in functions}
    order = {fn.ref: i for i, fn in enumerate(functions)}
    groups: dict[CalleeRef, tuple[CalleeRef, ...]] = {}
    for comp in _call_graph_sccs(functions):
        if len(comp) < 2:
            continue
        members = tuple(sorted(comp, key=lambda r: order[r]))
        mods = {r.module for r in members}
        if len(mods) != 1:
            raise PyanttError(
                "mutual recursion across modules is not supported: "
                + " -> ".join(str(r) for r in members),
                by_ref[members[0]].loc,
            )
        for r in members:
            groups[r] = members
    out: list[Function] = []
    for fn in functions:
        group = groups.get(fn.ref)
        if group is None:
            out.append(fn)
            continue
        names = " -> ".join([*(r.name for r in group), group[0].name])
        if fn.tactics is not None:
            raise PyanttError(
                "`tactics=` is not supported on mutually recursive "
                "functions — the generated induction hypotheses must "
                "stay in the tactic list",
                fn.loc,
            )
        refs = set(group)
        for helper in fn.loops:
            deltas = list(getattr(helper, "deltas", ()))
            deltas += [s for s in getattr(helper, "shadows", ()) if s is not None]
            for delta in deltas:
                delta_calls: set[CalleeRef] = set()
                _call_names(delta, delta_calls)
                if delta_calls & refs:
                    raise PyanttError(
                        "recursive calls inside `for` loop bodies are not "
                        "supported (the loop helper is emitted before the "
                        "function)",
                        helper.loc,
                    )
        decreases = fn.decreases
        if decreases is None:
            first_int = next(
                (p for p in fn.params if p.ty.sort is Sort.INT), None
            )
            if first_int is None:
                raise PyanttError(
                    f"`{fn.name}` is mutually recursive ({names}) — "
                    "it needs `decreases=` (no `int` parameter to "
                    "default the measure to)",
                    fn.loc,
                )
            decreases = Expr.var(first_int.name, first_int.ty, loc=first_int.loc)
        out.append(dataclasses.replace(fn, group=group, decreases=decreases))
    return out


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


def _spec_decorator(
    fn: ast.FunctionDef | ast.AsyncFunctionDef,
    module_aliases: frozenset[str],
    spec_names: frozenset[str],
    lemma_names: frozenset[str],
) -> tuple[str, ast.expr] | None:
    """`(kind, decorator node)` when `fn` is decorated with
    `@pa.spec`/`@pa.lemma` (bare or called), else None."""
    for deco in fn.decorator_list:
        target = deco.func if isinstance(deco, ast.Call) else deco
        kind: str | None = None
        if isinstance(target, ast.Name):
            if target.id in spec_names:
                kind = SpecKind.SPEC
            elif target.id in lemma_names:
                kind = SpecKind.LEMMA
        elif (
            isinstance(target, ast.Attribute)
            and target.attr in (SpecKind.SPEC, SpecKind.LEMMA)
            and isinstance(target.value, ast.Name)
            and target.value.id in module_aliases
        ):
            kind = target.attr
        if kind is not None:
            return kind, deco
    return None


def _spec_kwargs(
    deco: ast.expr, kind: str, pyname: str
) -> tuple[str, str | None]:
    """`(emitted name, proof string or None)` from the decorator's
    `name=`/`proof=` kwargs (`proof=` is `@pa.lemma`-only)."""
    emitted = pyname
    proof: str | None = None
    if not isinstance(deco, ast.Call):
        return emitted, proof
    if deco.args:
        raise PyanttError(
            f"@pa.{kind} takes keyword arguments only (`name=`, `proof=`)",
            Loc.from_node(deco.args[0]),
        )
    for kw in deco.keywords:
        if kw.arg == "name":
            if not (isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, str)):
                raise PyanttError("`name=` must be a string literal", Loc.from_node(kw))
            emitted = kw.value.value
            if not emitted.isidentifier():
                raise PyanttError(
                    f"`name=` must be a valid identifier — contracts apply it "
                    f"as `{emitted}(...)`",
                    Loc.from_node(kw),
                )
        elif kw.arg == "proof":
            if kind != SpecKind.LEMMA:
                raise PyanttError("`proof=` is only valid on @pa.lemma", Loc.from_node(kw))
            if not (isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, str)):
                raise PyanttError(
                    "`proof=` must be a string literal: `file.antt#decl`",
                    Loc.from_node(kw),
                )
            proof = kw.value.value
        else:
            raise PyanttError(
                f"unknown @pa.{kind} argument `{kw.arg}` (expected `name=`/`proof=`)",
                Loc.from_node(kw),
            )
    return emitted, proof


def _spec_signature(
    node: ast.FunctionDef | ast.AsyncFunctionDef,
    kind: str,
    records: "dict[str, Ty | str]",
    bindings: dict[str, Import],
    pkg: _Package,
    warn: Warn | None = None,
) -> tuple[Param, ...]:
    """Parameter list of a spec/lemma — signature only, no body."""
    positional = list(node.args.posonlyargs) + list(node.args.args)
    return tuple(
        Param(
            arg.arg,
            annotation_ty(
                arg.annotation, f"parameter `{arg.arg}`",
                Loc.from_node(arg), records, bindings, pkg, warn,
            ),
            Loc.from_node(arg),
        )
        for arg in positional
    )


def _extract_spec_decl(
    node: ast.FunctionDef | ast.AsyncFunctionDef,
    kind: str,
    deco: ast.expr,
    module_aliases: frozenset[str],
    var_aliases: frozenset[str],
    unit: _Unit,
    pkg: _Package,
    warn: Warn | None = None,
) -> SpecDecl:
    """`@pa.spec`/`@pa.lemma` -> a SpecDecl: `return <prop>` parsed with
    the contract grammar."""
    loc = Loc.from_node(node)
    if isinstance(node, ast.AsyncFunctionDef):
        raise PyanttError("async functions are not supported", loc)
    for d in node.decorator_list:
        if d is not deco:
            raise PyanttError(
                f"unsupported decorator on `{node.name}`: only @pa.{kind} is allowed",
                Loc.from_node(d),
            )
    args = node.args
    if args.vararg or args.kwarg or args.kwonlyargs:
        raise PyanttError(
            "*args, **kwargs and keyword-only parameters are not supported", loc
        )
    if node.returns is not None:
        raise PyanttError(
            f"@pa.{kind} returns a proposition — remove the `->` return annotation",
            Loc.from_node(node.returns),
        )
    positional = list(args.posonlyargs) + list(args.args)
    params: dict[str, Ty] = {}
    param_list: list[Param] = []
    for arg in positional:
        if arg.arg == "result":
            raise PyanttError(
                "parameter name `result` is reserved (it is `pa.var.result` in contracts)",
                Loc.from_node(arg),
            )
        ty = annotation_ty(
            arg.annotation, f"parameter `{arg.arg}`",
            Loc.from_node(arg), unit.records, unit.bindings, pkg, warn,
        )
        params[arg.arg] = ty
        param_list.append(Param(arg.arg, ty, Loc.from_node(arg)))

    emitted, proof_str = _spec_kwargs(deco, kind, node.name)
    if emitted != node.name and not emitted.isidentifier():
        raise PyanttError(
            f"`name=` must be a valid identifier (got {emitted!r})", loc
        )

    # body: optional docstring then exactly one `return <proposition>`
    stmts = list(node.body)
    if (
        stmts
        and isinstance(stmts[0], ast.Expr)
        and isinstance(stmts[0].value, ast.Constant)
        and isinstance(stmts[0].value.value, str)
    ):
        stmts = stmts[1:]
    if (
        len(stmts) != 1
        or not isinstance(stmts[0], ast.Return)
        or stmts[0].value is None
    ):
        raise PyanttError(
            f"@pa.{kind} body must be a single `return <proposition>` statement",
            Loc.from_node(node),
        )
    ctx = ContractContext(
        params, Ty.BOOL, module_aliases, var_aliases, False, unit.path.parent,
        specs=unit.spec_sigs, imports=unit.bindings, in_spec=True,
        records=unit.records, module=unit.name, pkg=pkg,
    )
    body_ir = translate_contract(stmts[0].value, ctx)
    if warn is not None:
        warn_deltas(body_ir, {}, warn)

    proof_ref: AnttRef | None = None
    if proof_str is not None:
        path_s, sep, decl_s = proof_str.partition("#")
        if not sep or not path_s.endswith(".antt") or not decl_s or "#" in decl_s:
            raise PyanttError(
                "`proof=` must be `file.antt#decl` — an existing declaration "
                "in an .antt file that proves the lemma",
                Loc.from_node(deco),
            )
        proof_ref = AnttRef(str((unit.path.parent / path_s).resolve()), decl_s)

    deps: set[CalleeRef] = set()
    _specref_names(body_ir, deps)
    return SpecDecl(
        name=emitted,
        kind=kind,
        params=tuple(param_list),
        body=body_ir,
        proof=proof_ref,
        deps=tuple(sorted(deps, key=str)),
        loc=loc,
        module=unit.name,
        records={n: t for n, t in unit.records.items() if isinstance(t, Ty)},
    )


def _specref_names(e: Expr, out: set[CalleeRef]) -> None:
    if e.kind == ExprKind.SPECREF:
        out.add(e.value)
    for c in e.children:
        _specref_names(c, out)


def _check_spec_cycles(decls: list[SpecDecl]) -> None:
    """Spec applications form a dag — a spec may call another spec but
    never itself, directly or transitively (an `abbrev` cannot be
    recursive). Across modules the same rule holds."""
    graph = {(d.module, d.name): d.deps for d in decls}
    locs = {(d.module, d.name): d.loc for d in decls}
    color: dict[tuple[str, str], int] = {}
    stack: list[tuple[str, str]] = []

    def dfs(n: tuple[str, str]) -> None:
        color[n] = 1
        stack.append(n)
        for m in graph.get(n, ()):
            key = (m.module, m.name)
            if key not in graph:
                continue  # the frontend rejects applications of non-specs
            if key == n or color.get(key) == 1:
                i = stack.index(key) if key in stack else len(stack)
                raise PyanttError(
                    "recursive @pa.spec/@pa.lemma applications are not supported: "
                    + " -> ".join(
                        [*(f"{m}.{n}" for m, n in stack[i:]), str(m)]
                    ),
                    locs.get(key),
                )
            if color.get(key, 0) == 0:
                dfs(key)
        stack.pop()
        color[n] = 2

    for d in decls:
        if color.get((d.module, d.name), 0) == 0:
            dfs((d.module, d.name))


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



def _extract_function(
    node: ast.FunctionDef | ast.AsyncFunctionDef,
    deco: ast.Call,
    module_aliases: frozenset[str],
    var_aliases: frozenset[str],
    tactics_names: frozenset[str],
    unfolds_names: frozenset[str],
    unit: _Unit,
    pkg: _Package,
    warn: Warn | None = None,
) -> Function:
    loc = Loc.from_node(node)
    if isinstance(node, ast.AsyncFunctionDef):
        raise PyanttError("async functions are not supported", loc)

    for d in node.decorator_list:
        if d is not deco:
            raise PyanttError(
                f"unsupported decorator on `{node.name}`: only @pyantt.contract is allowed",
                Loc.from_node(d),
            )

    args = node.args
    if args.vararg or args.kwarg or args.kwonlyargs:
        raise PyanttError(
            "*args, **kwargs and keyword-only parameters are not supported", loc
        )

    positional = list(args.posonlyargs) + list(args.args)
    params: dict[str, Ty] = {}
    param_list: list[Param] = []
    for arg in positional:
        if arg.arg == "result":
            raise PyanttError(
                "parameter name `result` is reserved (it is `pa.var.result` in contracts)",
                Loc.from_node(arg),
            )
        ty = annotation_ty(
            arg.annotation, f"parameter `{arg.arg}`",
            Loc.from_node(arg), unit.records, unit.bindings, pkg, warn,
        )
        params[arg.arg] = ty
        param_list.append(Param(arg.arg, ty, Loc.from_node(arg)))

    return_ty = annotation_ty(
        node.returns, f"return type of `{node.name}`",
        loc, unit.records, unit.bindings, pkg, warn,
    )

    (
        requires_asts, ensures_asts, decreases_ast, tactics_arg, unfolds,
        invariant_items, measure_ast,
    ) = _contract_args(deco, module_aliases, tactics_names, unfolds_names, loc)
    tactics = tactics_arg[0] if tactics_arg is not None else None
    tactics_term = tactics_arg[1] if tactics_arg is not None else False

    decreases_ir: Expr | None = None
    if decreases_ast is not None:
        # `decreases` is a *value-level* contract expression (an int-sorted
        # measure over the parameters), not a clause — `in_requires=True`
        # rejects `pa.var.result`.
        ctx = ContractContext(
            params, return_ty, module_aliases, var_aliases, True, unit.path.parent,
            specs=unit.spec_sigs, imports=unit.bindings, records=unit.records,
            module=unit.name, pkg=pkg,
        )
        decreases_ir = _translate(decreases_ast, ctx)
        if decreases_ir.sort is not Sort.INT:
            raise PyanttError(
                f"`decreases` must be an int-sorted measure, got {decreases_ir.sort.value}",
                Loc.from_node(decreases_ast),
            )

    # `while` annotations: `invariants={label: prop}` matched to `while`
    # statements in source order; `measure=` is a bare expression (one
    # loop only) or a `{label: expr}` dict keyed by the same labels.
    while_specs: list[tuple[str, ast.expr, ast.expr | None]] = []
    if invariant_items:
        measure_map: dict[str, ast.expr] = {}
        if measure_ast is None:
            pass
        elif isinstance(measure_ast, ast.Dict):
            measure_map = _measure_map(measure_ast)
            labels = {l for l, _ in invariant_items}
            bad = [l for l in measure_map if l not in labels]
            if bad:
                raise PyanttError(
                    f"`measure=` names loop(s) {bad!r} with no matching "
                    "`invariants=` label",
                    Loc.from_node(measure_ast),
                )
        elif len(invariant_items) == 1:
            measure_map[invariant_items[0][0]] = measure_ast
        else:
            raise PyanttError(
                "`measure=` must be a dict `{label: <int expr>}` when the "
                "contract has several `while` loops",
                Loc.from_node(measure_ast),
            )
        while_specs = [(l, inv, measure_map.get(l)) for l, inv in invariant_items]
    elif measure_ast is not None:
        raise PyanttError(
            "`measure=` needs `invariants=` — a `while` loop is verified "
            "by its invariant plus a termination measure",
            Loc.from_node(measure_ast),
        )

    # Self-recursion is allowed when a measure is available: explicit
    # `decreases=`, or the auto-default first `ℤ`-sorted parameter
    # (`int` and bounded-int wrappers both count).
    allow_recursion = decreases_ir is not None or any(
        p.ty.sort is Sort.INT for p in param_list
    )
    body_compiler = BodyCompiler(
        params, return_ty, symbols=unit.sigs, self_name=node.name,
        allow_recursion=allow_recursion,
        while_specs=while_specs,
        contract_kwargs={
            "module_aliases": module_aliases,
            "var_aliases": var_aliases,
            "base_dir": unit.path.parent,
            "specs": unit.spec_sigs,
            "records": unit.records,
        },
        records=unit.records,
        imports=unit.bindings,
        module=unit.name,
        defs=unit.defs,
        pkg=pkg,
        warn=warn,
    )
    body = body_compiler.compile(node.body)
    if body_compiler.while_index < len(while_specs):
        raise PyanttError(
            f"`invariants=` provides {len(while_specs)} loop(s) but "
            f"`{node.name}` contains {body_compiler.while_index} `while` "
            "statement(s) — labels match `while` statements in source order",
            loc,
        )

    requires_ir = _translate_clauses(
        requires_asts, params, return_ty, module_aliases, var_aliases,
        unit, pkg, in_requires=True,
    )
    ensures_ir = _translate_clauses(
        ensures_asts, params, return_ty, module_aliases, var_aliases,
        unit, pkg, in_requires=False,
    )

    # A `class X(int)` with `__pa_bounds__` contributes its range as
    # generated boundary clauses: parameters gain `lo ≤ x`/`x < hi`
    # requires, the return `lo ≤ f(…)`/`f(…) < hi` ensures — and every
    # caller must discharge them at the call site. Nested positions
    # (tuple components, record fields, Optional payloads, list
    # elements) contribute the corresponding accessor-level clauses.
    requires_ir = (
        *(
            c
            for p in param_list
            for c in bound_clauses(p.ty, Expr.var(p.name, p.ty, loc=p.loc))
        ),
        *requires_ir,
    )
    ensures_ir = (
        *ensures_ir,
        *bound_clauses(return_ty, Expr.result(return_ty, loc=loc)),
    )

    self_ref = CalleeRef(unit.name, node.name)
    calls: set[CalleeRef] = set()
    _call_names(body, calls)
    for cond, path in body_compiler.asserts:
        _call_names(cond, calls)
        for test, _ in path:
            _call_names(test, calls)
    for helper in body_compiler.loop_helpers:
        for delta in getattr(helper, "deltas", ()):
            delta_calls: set[CalleeRef] = set()
            _call_names(delta, delta_calls)
            if self_ref in delta_calls:
                raise PyanttError(
                    "recursive calls inside `for` loop bodies are not supported "
                    "(the loop helper is emitted before the function)",
                    helper.loc,
                )
            calls |= delta_calls
    if self_ref in calls and decreases_ir is None:
        # auto-default: the first `ℤ`-sorted parameter is the measure
        first_int = next(p for p in param_list if p.ty.sort is Sort.INT)
        decreases_ir = Expr.var(first_int.name, first_int.ty, loc=first_int.loc)
    if tactics is not None and self_ref in calls:
        raise PyanttError(
            "`tactics=` is not supported on recursive functions — the "
            "generated induction hypotheses must stay in the tactic list",
            loc,
        )

    # Semantic-delta warnings (docs/subset.md §3.3): flag `//`/`%`,
    # total float/Fraction `/` and clamped contract indexing where the
    # divergent corner is exercised — suppressed when the `requires`
    # sign facts (or a `bint` bound) prove the divisor positive/nonzero
    # resp. the index nonnegative. Value-level trees walk with
    # `index=False` — only contract positions may subscript.
    if warn is not None:
        facts = param_facts(requires_ir)
        for t in (*requires_ir, *ensures_ir):
            warn_deltas(t, facts, warn)
        if decreases_ir is not None:
            warn_deltas(decreases_ir, facts, warn, index=False)
        warn_deltas(body, facts, warn, index=False)
        for cond, path in body_compiler.asserts:
            warn_deltas(cond, facts, warn, index=False)
            for test, _ in path:
                warn_deltas(test, facts, warn, index=False)
        for h in body_compiler.loop_helpers:
            for t in helper_exprs(h):
                warn_deltas(
                    t, facts, warn,
                    index=t.sort is Sort.PROP,  # while invariants are contract-level
                )
    return Function(
        name=node.name,
        params=tuple(param_list),
        return_ty=return_ty,
        body=body,
        requires=requires_ir,
        ensures=ensures_ir,
        calls=tuple(sorted(calls, key=str)),
        loops=tuple(body_compiler.loop_helpers),
        decreases=decreases_ir,
        asserts=tuple(body_compiler.asserts),
        tactics=tactics,
        tactics_term=tactics_term,
        unfolds=tuple(unfolds),
        loc=loc,
        module=unit.name,
        records={n: t for n, t in unit.records.items() if isinstance(t, Ty)},
    )


def _translate_clauses(
    asts: list[ast.expr],
    params: dict[str, Ty],
    return_ty: Ty,
    module_aliases: frozenset[str],
    var_aliases: frozenset[str],
    unit: _Unit,
    pkg: _Package,
    *,
    in_requires: bool,
) -> tuple[Expr, ...]:
    """Translate clause ASTs to PROP IR, dropping vacuous `True` clauses."""
    out = []
    for expr in asts:
        ctx = ContractContext(
            params, return_ty, module_aliases, var_aliases, in_requires,
            unit.path.parent,
            specs=unit.spec_sigs, imports=unit.bindings, records=unit.records,
            module=unit.name, pkg=pkg,
        )
        clause = translate_contract(expr, ctx)
        if clause.kind == ExprKind.PCONST and clause.value:
            continue  # `True` clause: vacuous
        out.append(clause)
    return tuple(out)


def _contract_args(
    deco: ast.Call,
    module_aliases: frozenset[str],
    tactics_names: frozenset[str],
    unfolds_names: frozenset[str],
    loc: Loc,
) -> tuple[
    list[ast.expr],
    list[ast.expr],
    ast.expr | None,
    tuple[str, bool] | None,
    list[str],
    list[tuple[str, ast.expr]],
    ast.expr | None,
]:
    """Collect requires/ensures clause expressions from the decorator call.

    Sources: `requires=`/`ensures=` kwargs (a tuple/list literal splits
    into clauses) and positional `pa.requires(...)`/`pa.ensures(...)`
    calls (each argument is one clause). `decreases=` is a single
    int-sorted measure expression (not a clause) for recursive functions.
    `tactics=` is a verbatim `first_of` argument list — a string literal
    or `pa.tactics("...", "...")` — replacing the default cascade in the
    function's spec proof. `unfolds=` names extra decls for the spec's
    `unfolding` line — a string literal or `pa.unfolds("a", "b.c", ...)`.
    `invariants={label: prop}` names `while` loop
    invariants (matched to statements in source order); `measure=` is a
    single int-sorted expression (one `while`) or a `{label: expr}` dict
    keyed by the same labels — each is a contract expression, read from
    the AST, never evaluated.
    """
    requires_clauses: list[ast.expr] = []
    ensures_clauses: list[ast.expr] = []
    decreases: ast.expr | None = None
    tactics: tuple[str, bool] | None = None
    unfolds: list[str] | None = None
    invariants: list[tuple[str, ast.expr]] | None = None
    measure: ast.expr | None = None
    for arg in deco.args:
        kind, exprs = _clause_call(arg, module_aliases)
        (requires_clauses if kind == "requires" else ensures_clauses).extend(exprs)
    for kw in deco.keywords:
        if kw.arg not in (
            "requires", "ensures", "decreases", "tactics", "unfolds",
            "invariants", "measure",
        ):
            raise PyanttError(
                f"unknown @pyantt.contract argument `{kw.arg}` (expected "
                "requires=/ensures=/decreases=/tactics=/unfolds="
                "invariants=/measure=)",
                Loc.from_node(kw),
            )
        if kw.arg == "decreases":
            if decreases is not None:
                raise PyanttError("duplicate `decreases=` argument", Loc.from_node(kw))
            if isinstance(kw.value, (ast.Tuple, ast.List)):
                raise PyanttError(
                    "`decreases` takes a single expression (a tuple of measures "
                    "is not supported yet)",
                    Loc.from_node(kw),
                )
            decreases = kw.value
            continue
        if kw.arg == "tactics":
            if tactics is not None:
                raise PyanttError("duplicate `tactics=` argument", Loc.from_node(kw))
            tactics = _parse_tactics(
                kw.value, module_aliases, tactics_names, Loc.from_node(kw)
            )
            continue
        if kw.arg == "unfolds":
            if unfolds is not None:
                raise PyanttError("duplicate `unfolds=` argument", Loc.from_node(kw))
            unfolds = _parse_unfolds(
                kw.value, module_aliases, unfolds_names, Loc.from_node(kw)
            )
            continue
        if kw.arg == "invariants":
            if invariants is not None:
                raise PyanttError("duplicate `invariants=` argument", Loc.from_node(kw))
            invariants = _parse_invariants(kw.value, Loc.from_node(kw))
            continue
        if kw.arg == "measure":
            if measure is not None:
                raise PyanttError("duplicate `measure=` argument", Loc.from_node(kw))
            measure = kw.value
            continue
        target = requires_clauses if kw.arg == "requires" else ensures_clauses
        target.extend(_clause_exprs(kw.value, Loc.from_node(kw)))
    return requires_clauses, ensures_clauses, decreases, tactics, (
        unfolds or []
    ), (invariants or []), measure


def _label_keys(node: ast.Dict, what: str, loc: Loc) -> list[tuple[str, ast.expr]]:
    """`{label: expr}` dict literal -> ordered (label, expr) pairs."""
    if not node.keys:
        raise PyanttError(f"`{what}=` is an empty dict", loc)
    out: list[tuple[str, ast.expr]] = []
    for k, v in zip(node.keys, node.values):
        if not (isinstance(k, ast.Constant) and isinstance(k.value, str)):
            raise PyanttError(
                f"`{what}=` keys must be string literals (the `while` "
                "loop's label)",
                Loc.from_node(k) if k is not None else loc,
            )
        out.append((k.value, v))
    labels = [l for l, _ in out]
    if len(set(labels)) != len(labels):
        raise PyanttError(f"`{what}=` has duplicate loop labels", loc)
    return out


def _parse_invariants(value: ast.expr, loc: Loc) -> list[tuple[str, ast.expr]]:
    """`invariants={label: prop}` -> ordered (label, proposition-AST)
    pairs. Labels match `while` statements in source order. A tuple/
    list value is a multi-clause invariant — the conjunction of its
    elements, like top-level `requires=` splitting."""
    if not isinstance(value, ast.Dict):
        raise PyanttError(
            '`invariants=` must be a dict literal `{"<label>": <prop>}` — '
            "one entry per `while` statement, in source order",
            loc,
        )
    out = []
    for label, prop in _label_keys(value, "invariants", loc):
        if isinstance(prop, (ast.Tuple, ast.List)):
            prop = ast.copy_location(
                ast.BoolOp(op=ast.And(), values=list(prop.elts)), prop
            )
        out.append((label, prop))
    return out


def _measure_map(node: ast.Dict) -> dict[str, ast.expr]:
    """`measure={label: expr}` -> {label: expression-AST}."""
    return dict(_label_keys(node, "measure", Loc.from_node(node)))


_TACTICS_BANNED = set("\n\r\t;\"'`{}[]\\=")
# A `term=` proof is emitted as the whole proof expression, not wrapped
# in `first_of (…)` — `=`/`(`/`)` are legitimate term syntax (`let`,
# applications), so the ban list only bars text that could escape the
# expression position.
_TERM_BANNED = set("\n\r\t;\"'`{}[]\\")


def _parse_tactics(
    value: ast.expr,
    module_aliases: frozenset[str],
    tactics_names: frozenset[str],
    loc: Loc,
) -> tuple[str, bool]:
    """`tactics="omega (…), grind (…)"` or `tactics=pa.tactics("...", ...)`
    -> (the verbatim `first_of` argument list text, False);
    `pa.tactics(term="<proof>")` -> (the verbatim proof *term*, True) —
    emitted as the whole proof expression, for proofs that aren't tactic
    calls at all (`subst`-chains over `≡`, which `first_of` can't hold)."""
    term = False
    if isinstance(value, ast.Constant) and isinstance(value.value, str):
        text = value.value
    elif isinstance(value, ast.Call):
        func = value.func
        is_tactics = (
            isinstance(func, ast.Attribute)
            and func.attr == "tactics"
            and isinstance(func.value, ast.Name)
            and func.value.id in module_aliases
        ) or (
            isinstance(func, ast.Name) and func.id in tactics_names
        )
        if not is_tactics:
            raise PyanttError(
                "`tactics=` must be a string literal or `pa.tactics(\"...\")`",
                Loc.from_node(value),
            )
        parts: list[str] = []
        for a in value.args:
            if not (isinstance(a, ast.Constant) and isinstance(a.value, str)):
                raise PyanttError(
                    "`pa.tactics` arguments must be string literals",
                    Loc.from_node(a),
                )
            parts.append(a.value)
        for kw in value.keywords:
            if kw.arg != "term":
                raise PyanttError(
                    f"unknown `pa.tactics` argument `{kw.arg}` "
                    "(expected `term=`)",
                    Loc.from_node(kw),
                )
            if term:
                raise PyanttError(
                    "duplicate `term=` argument", Loc.from_node(kw)
                )
            if not (
                isinstance(kw.value, ast.Constant)
                and isinstance(kw.value.value, str)
            ):
                raise PyanttError(
                    "`pa.tactics(term=…)` must be a string literal",
                    Loc.from_node(kw.value),
                )
            text = kw.value.value
            term = True
        if term:
            if parts:
                raise PyanttError(
                    "`pa.tactics` takes positional entries or `term=`, "
                    "not both",
                    Loc.from_node(value),
                )
        else:
            text = ", ".join(parts)
    else:
        raise PyanttError(
            "`tactics=` must be a string literal or `pa.tactics(\"...\")`",
            Loc.from_node(value),
        )
    text = text.strip()
    if not text:
        raise PyanttError(
            "`tactics=` is an empty tactic list"
            if not term
            else "`pa.tactics(term=…)` is an empty proof",
            loc,
        )
    if term:
        for ch in text:
            if ch in _TERM_BANNED:
                raise PyanttError(
                    f"`pa.tactics(term=…)` contains a forbidden character "
                    f"{ch!r} — it is emitted verbatim into the .antt file",
                    loc,
                )
        if len(text) > 2000:
            raise PyanttError("`pa.tactics(term=…)` is too long", loc)
        return text, True
    depth = 0
    for ch in text:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth < 0:
                raise PyanttError("`tactics=` has unbalanced parentheses", loc)
        elif ch in _TACTICS_BANNED:
            raise PyanttError(
                f"`tactics=` contains a forbidden character {ch!r} — it is "
                "emitted verbatim into the .antt file",
                loc,
            )
    if depth != 0:
        raise PyanttError("`tactics=` has unbalanced parentheses", loc)
    if len(text) > 2000:
        raise PyanttError("`tactics=` is too long", loc)
    return text, False


def _parse_unfolds(
    value: ast.expr,
    module_aliases: frozenset[str],
    unfolds_names: frozenset[str],
    loc: Loc,
) -> list[str]:
    """`unfolds="a b.c"` or `unfolds=pa.unfolds("a", "b.c", ...)` ->
    decl names appended to the spec's `unfolding` line. Names are
    emitted verbatim: a dotted `lib.mod.decl` resolves through the
    mounts, a bare name must be imported or declared in the generated
    module."""
    if isinstance(value, ast.Constant) and isinstance(value.value, str):
        texts = [value.value]
    elif isinstance(value, ast.Call):
        func = value.func
        is_unfolds = (
            isinstance(func, ast.Attribute)
            and func.attr == "unfolds"
            and isinstance(func.value, ast.Name)
            and func.value.id in module_aliases
        ) or (
            isinstance(func, ast.Name) and func.id in unfolds_names
        )
        if not is_unfolds:
            raise PyanttError(
                '`unfolds=` must be a string literal or `pa.unfolds("…")`',
                Loc.from_node(value),
            )
        if value.keywords:
            raise PyanttError(
                "`pa.unfolds` takes positional string arguments only",
                Loc.from_node(value),
            )
        texts = []
        for a in value.args:
            if not (isinstance(a, ast.Constant) and isinstance(a.value, str)):
                raise PyanttError(
                    "`pa.unfolds` arguments must be string literals",
                    Loc.from_node(a),
                )
            texts.append(a.value)
    else:
        raise PyanttError(
            '`unfolds=` must be a string literal or `pa.unfolds("…")`',
            Loc.from_node(value),
        )
    names: list[str] = []
    for text in texts:
        for tok in re.split(r"[\s,]+", text.strip()):
            if not tok:
                continue
            for ch in tok:
                if ch in _TACTICS_BANNED or ch in "()":
                    raise PyanttError(
                        f"`unfolds=` name {tok!r} contains a forbidden "
                        f"character {ch!r} — it is emitted verbatim into "
                        "the .antt file",
                        loc,
                    )
            if tok not in names:
                names.append(tok)
    if not names:
        raise PyanttError("`unfolds=` names no declarations", loc)
    return names


def _clause_exprs(value: ast.expr, loc: Loc) -> list[ast.expr]:
    """A kwarg value: a tuple/list literal yields one clause per element."""
    if isinstance(value, (ast.Tuple, ast.List)):
        if not value.elts:
            raise PyanttError("empty clause tuple in @pyantt.contract", loc)
        return list(value.elts)
    return [value]


def _clause_call(arg: ast.expr, module_aliases: frozenset[str]) -> tuple[str, list[ast.expr]]:
    """A positional decorator arg: `pa.requires(e1, ...)` / `pa.ensures(e1, ...)`."""
    loc = Loc.from_node(arg)
    msg = (
        "positional @pyantt.contract arguments must be "
        "`pa.requires(...)` or `pa.ensures(...)` calls"
    )
    if not isinstance(arg, ast.Call):
        raise PyanttError(msg, loc)
    func = arg.func
    if not (
        isinstance(func, ast.Attribute)
        and func.attr in ("requires", "ensures")
        and isinstance(func.value, ast.Name)
        and func.value.id in module_aliases
    ):
        raise PyanttError(msg, loc)
    if arg.keywords:
        raise PyanttError(f"`pa.{func.attr}` takes only positional arguments", loc)
    if not arg.args:
        raise PyanttError(f"`pa.{func.attr}` takes at least one clause", loc)
    return func.attr, list(arg.args)
