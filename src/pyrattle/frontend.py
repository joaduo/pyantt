"""Python frontend: parse source, find @pyrattle.contract functions, extract
signatures, contracts and bodies — all from the AST. The analyzed module is
never imported or executed.
"""

from __future__ import annotations

import ast
from pathlib import Path

from .body import BodyCompiler
from .contracts import ContractContext, translate_contract
from .errors import Loc, PyrattleError
from .ir import Function, Param, Ty


def parse_file(path: str | Path) -> list[Function]:
    """Parse one Python file and return its contract-annotated functions."""
    path = Path(path)
    source = path.read_text(encoding="utf-8")
    try:
        tree = ast.parse(source, filename=str(path))
    except SyntaxError as e:
        raise PyrattleError(f"cannot parse {path.name}: {e}", Loc(e.lineno or 0, e.offset or 0)) from e

    module_name = path.stem
    pr_aliases, contract_names = _pyrattle_names(tree)

    top_level_ids = {id(n) for n in tree.body}
    functions: list[Function] = []
    for node in ast.walk(tree):
        if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        deco = _contract_decorator(node, pr_aliases, contract_names)
        if deco is None:
            continue
        if id(node) not in top_level_ids:
            raise PyrattleError(
                "@pyrattle.contract is only supported on module-level functions",
                Loc.from_node(node),
            )
        functions.append(_extract_function(node, deco, module_name, pr_aliases))
    return functions


def _pyrattle_names(tree: ast.Module) -> tuple[frozenset[str], frozenset[str]]:
    """Names that refer to the pyrattle module / its `contract` attribute."""
    module_aliases: set[str] = set()
    contract_names: set[str] = set()
    for node in tree.body:
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "pyrattle" or alias.name.startswith("pyrattle."):
                    module_aliases.add(alias.asname or alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.module == "pyrattle":
            for alias in node.names:
                if alias.name == "contract":
                    contract_names.add(alias.asname or "contract")
    return frozenset(module_aliases), frozenset(contract_names)


def _is_contract_ref(node: ast.expr, pr_aliases: frozenset[str], contract_names: frozenset[str]) -> bool:
    if isinstance(node, ast.Name):
        return node.id in contract_names
    return (
        isinstance(node, ast.Attribute)
        and node.attr == "contract"
        and isinstance(node.value, ast.Name)
        and node.value.id in pr_aliases
    )


def _contract_decorator(
    fn: ast.FunctionDef | ast.AsyncFunctionDef,
    pr_aliases: frozenset[str],
    contract_names: frozenset[str],
) -> ast.Call | None:
    for deco in fn.decorator_list:
        target = deco.func if isinstance(deco, ast.Call) else deco
        if _is_contract_ref(target, pr_aliases, contract_names):
            if not isinstance(deco, ast.Call):
                raise PyrattleError(
                    "@pyrattle.contract must be called, e.g. @pyrattle.contract(requires=..., ensures=...)",
                    Loc.from_node(deco),
                )
            return deco
    return None


def _annotation_ty(node: ast.expr | None, what: str, loc: Loc) -> Ty:
    if node is None:
        raise PyrattleError(f"{what} lacks a type annotation (only `int` and `bool` are supported)", loc)
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        name = node.value
    elif isinstance(node, ast.Name):
        name = node.id
    else:
        raise PyrattleError(
            f"unsupported annotation for {what}: only `int` and `bool` are supported", loc
        )
    if name == "int":
        return Ty.INT
    if name == "bool":
        return Ty.BOOL
    raise PyrattleError(
        f"unsupported type `{name}` for {what}: only `int` and `bool` are supported", loc
    )


def _extract_function(
    node: ast.FunctionDef | ast.AsyncFunctionDef,
    deco: ast.Call,
    module_name: str,
    pr_aliases: frozenset[str],
) -> Function:
    loc = Loc.from_node(node)
    if isinstance(node, ast.AsyncFunctionDef):
        raise PyrattleError("async functions are not supported", loc)

    for d in node.decorator_list:
        if d is not deco:
            raise PyrattleError(
                f"unsupported decorator on `{node.name}`: only @pyrattle.contract is allowed",
                Loc.from_node(d),
            )

    args = node.args
    if args.vararg or args.kwarg or args.kwonlyargs:
        raise PyrattleError(
            "*args, **kwargs and keyword-only parameters are not supported", loc
        )

    positional = list(args.posonlyargs) + list(args.args)
    params: dict[str, Ty] = {}
    param_list: list[Param] = []
    for arg in positional:
        ty = _annotation_ty(arg.annotation, f"parameter `{arg.arg}`", Loc.from_node(arg))
        params[arg.arg] = ty
        param_list.append(Param(arg.arg, ty, Loc.from_node(arg)))

    return_ty = _annotation_ty(node.returns, f"return type of `{node.name}`", loc)

    requires_expr, ensures_expr = _contract_args(deco, loc)

    body_compiler = BodyCompiler(params, return_ty)
    body = body_compiler.compile(node.body)

    requires_ir = None
    if requires_expr is not None:
        ctx = ContractContext(params, return_ty, pr_aliases, in_requires=True)
        requires_ir = translate_contract(requires_expr, ctx)

    ensures_ir = None
    if ensures_expr is not None:
        ctx = ContractContext(params, return_ty, pr_aliases, in_requires=False)
        ensures_ir = translate_contract(ensures_expr, ctx)

    return Function(
        name=node.name,
        params=tuple(param_list),
        return_ty=return_ty,
        body=body,
        requires=requires_ir,
        ensures=ensures_ir,
        loc=loc,
        module=module_name,
    )


def _contract_args(deco: ast.Call, loc: Loc) -> tuple[ast.expr | None, ast.expr | None]:
    """Extract requires=/ensures= from the decorator call (kwargs or positionals)."""
    requires_expr = ensures_expr = None
    positional = list(deco.args)
    if len(positional) > 2:
        raise PyrattleError("@pyrattle.contract takes at most `requires` and `ensures`", Loc.from_node(deco))
    if positional:
        requires_expr = positional[0]
    if len(positional) > 1:
        ensures_expr = positional[1]
    for kw in deco.keywords:
        if kw.arg == "requires":
            if requires_expr is not None:
                raise PyrattleError("duplicate `requires` argument", Loc.from_node(kw))
            requires_expr = kw.value
        elif kw.arg == "ensures":
            if ensures_expr is not None:
                raise PyrattleError("duplicate `ensures` argument", Loc.from_node(kw))
            ensures_expr = kw.value
        else:
            raise PyrattleError(
                f"unknown @pyrattle.contract argument `{kw.arg}` (expected requires=/ensures=)",
                Loc.from_node(kw),
            )
    return requires_expr, ensures_expr
