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
from typing import TYPE_CHECKING

from .body import BodyCompiler
from .contracts import _translate
from .contracts_types import (
    ContractContext,
    annotation_ty,
    bound_clauses,
    translate_contract,
)
from .errors import Loc, PyanttError
from .frontend_pkg import parse_file, parse_package
from .imports import Import
from .ir import (
    CalleeRef,
    Expr,
    ExprKind,
    Function,
    Param,
    Signature,
    Sort,
    Ty,
)
from .warnings import Warn, helper_exprs, param_facts, warn_deltas

if TYPE_CHECKING:
    from .frontend_pkg import _Package, _Unit

__all__ = ["parse_file", "parse_package"]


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
