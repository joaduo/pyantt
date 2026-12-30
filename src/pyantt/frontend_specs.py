"""`@pa.spec`/`@pa.lemma` declaration parsing: decorator detection,
emitted-name kwargs, spec signatures and bodies, and the specref
cycle check.
"""

from __future__ import annotations

import ast
from typing import TYPE_CHECKING

from .contracts_types import ContractContext, annotation_ty, translate_contract
from .errors import Loc, PyanttError
from .imports import Import
from .ir import (
    AnttRef,
    CalleeRef,
    Expr,
    ExprKind,
    Param,
    SpecDecl,
    SpecKind,
    Ty,
)
from .warnings import Warn, warn_deltas

if TYPE_CHECKING:
    from .frontend_pkg import _Package, _Unit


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


