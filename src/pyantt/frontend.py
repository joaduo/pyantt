"""Python frontend: parse source, find @pyantt.contract functions, extract
signatures, contracts and bodies — all from the AST. The analyzed module is
never imported or executed.
"""

from __future__ import annotations

import ast
from pathlib import Path

from .body import BodyCompiler
from .contracts import ContractContext, annotation_ty, translate_contract, _translate
from .errors import Loc, PyanttError
from .ir import Expr, Function, Param, Signature, Sort, Ty


def parse_file(path: str | Path) -> list[Function]:
    """Parse one Python file and return its contract-annotated functions."""
    path = Path(path)
    source = path.read_text(encoding="utf-8")
    try:
        tree = ast.parse(source, filename=str(path))
    except SyntaxError as e:
        raise PyanttError(f"cannot parse {path.name}: {e}", Loc(e.lineno or 0, e.offset or 0)) from e

    module_name = path.stem
    module_aliases, contract_names = _pyantt_names(tree)

    top_level_ids = {id(n) for n in tree.body}
    for node in ast.walk(tree):
        if (
            isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
            and id(node) not in top_level_ids
            and _contract_decorator(node, module_aliases, contract_names) is not None
        ):
            raise PyanttError(
                "@pyantt.contract is only supported on module-level functions",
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
    sigs: dict[str, Signature] = {}
    for node in tree.body:
        if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        if _contract_decorator(node, module_aliases, contract_names) is not None:
            sigs[node.name] = _extract_signature(node)

    # Ordered pass over module level: `v = pa.var` aliases accumulate and
    # must precede the functions that use them.
    var_aliases: set[str] = set()
    functions: list[Function] = []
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
        if deco is None:
            continue
        functions.append(
            _extract_function(
                node, deco, module_name, module_aliases, frozenset(var_aliases),
                sigs, path.parent,
            )
        )
    _check_call_cycles(functions)
    return functions


def _extract_signature(node: ast.FunctionDef | ast.AsyncFunctionDef) -> Signature:
    """Name + parameter/return types only — no contracts, no body."""
    loc = Loc.from_node(node)
    positional = list(node.args.posonlyargs) + list(node.args.args)
    params = tuple(
        Param(
            arg.arg,
            annotation_ty(arg.annotation, f"parameter `{arg.arg}`", Loc.from_node(arg)),
            Loc.from_node(arg),
        )
        for arg in positional
    )
    return_ty = annotation_ty(node.returns, f"return type of `{node.name}`", loc)
    return Signature(params, return_ty)


def _call_names(e: Expr, out: set[str]) -> None:
    if e.kind == "call":
        out.add(str(e.value))
    for c in e.children:
        _call_names(c, out)


def _check_call_cycles(functions: list[Function]) -> None:
    """Reject call-graph cycles of length >= 2 (self-loops are the
    `decreases`-measured recursion this stage supports)."""
    graph = {fn.name: fn.calls for fn in functions}
    locs = {fn.name: fn.loc for fn in functions}
    color: dict[str, int] = {}  # 1 = on stack, 2 = done
    stack: list[str] = []

    def dfs(n: str) -> None:
        color[n] = 1
        stack.append(n)
        for m in graph.get(n, ()):
            if m == n:
                continue  # self-recursion is allowed (carries `decreases`)
            c = color.get(m, 0)
            if c == 1:
                i = stack.index(m)
                raise PyanttError(
                    "mutual recursion is not supported: " + " -> ".join([*stack[i:], m]),
                    locs.get(m),
                )
            if c == 0:
                dfs(m)
        stack.pop()
        color[n] = 2

    for fn in functions:
        if color.get(fn.name, 0) == 0:
            dfs(fn.name)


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


def _pyantt_names(tree: ast.Module) -> tuple[frozenset[str], frozenset[str]]:
    """Names that refer to the pyantt module / its `contract` attribute."""
    module_aliases: set[str] = set()
    contract_names: set[str] = set()
    for node in tree.body:
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "pyantt" or alias.name.startswith("pyantt."):
                    module_aliases.add(alias.asname or alias.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.module == "pyantt":
            for alias in node.names:
                if alias.name == "contract":
                    contract_names.add(alias.asname or "contract")
    return frozenset(module_aliases), frozenset(contract_names)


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
    module_name: str,
    module_aliases: frozenset[str],
    var_aliases: frozenset[str],
    symbols: dict[str, Signature],
    base_dir: Path,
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
        ty = annotation_ty(arg.annotation, f"parameter `{arg.arg}`", Loc.from_node(arg))
        params[arg.arg] = ty
        param_list.append(Param(arg.arg, ty, Loc.from_node(arg)))

    return_ty = annotation_ty(node.returns, f"return type of `{node.name}`", loc)

    requires_asts, ensures_asts, decreases_ast = _contract_args(deco, module_aliases, loc)

    decreases_ir: Expr | None = None
    if decreases_ast is not None:
        # `decreases` is a *value-level* contract expression (an int-sorted
        # measure over the parameters), not a clause — `in_requires=True`
        # rejects `pa.var.result`.
        ctx = ContractContext(params, return_ty, module_aliases, var_aliases, True, base_dir)
        decreases_ir = _translate(decreases_ast, ctx)
        if decreases_ir.sort is not Sort.INT:
            raise PyanttError(
                f"`decreases` must be an int-sorted measure, got {decreases_ir.sort.value}",
                Loc.from_node(decreases_ast),
            )

    # Self-recursion is allowed when a measure is available: explicit
    # `decreases=`, or the auto-default first `int` parameter.
    allow_recursion = decreases_ir is not None or any(
        p.ty is Ty.INT for p in param_list
    )
    body_compiler = BodyCompiler(
        params, return_ty, symbols=symbols, self_name=node.name,
        allow_recursion=allow_recursion,
    )
    body = body_compiler.compile(node.body)

    requires_ir = _translate_clauses(
        requires_asts, params, return_ty, module_aliases, var_aliases,
        base_dir, in_requires=True,
    )
    ensures_ir = _translate_clauses(
        ensures_asts, params, return_ty, module_aliases, var_aliases,
        base_dir, in_requires=False,
    )

    calls: set[str] = set()
    _call_names(body, calls)
    for cond, path in body_compiler.asserts:
        _call_names(cond, calls)
        for test, _ in path:
            _call_names(test, calls)
    for helper in body_compiler.loop_helpers:
        for delta in helper.deltas:
            delta_calls: set[str] = set()
            _call_names(delta, delta_calls)
            if node.name in delta_calls:
                raise PyanttError(
                    "recursive calls inside `for` loop bodies are not supported "
                    "(the loop helper is emitted before the function)",
                    helper.loc,
                )
            calls |= delta_calls
    if node.name in calls and decreases_ir is None:
        # auto-default: the first `int` parameter is the measure
        first_int = next(p for p in param_list if p.ty is Ty.INT)
        decreases_ir = Expr.var(first_int.name, Ty.INT, loc=first_int.loc)
    return Function(
        name=node.name,
        params=tuple(param_list),
        return_ty=return_ty,
        body=body,
        requires=requires_ir,
        ensures=ensures_ir,
        calls=tuple(sorted(calls)),
        loops=tuple(body_compiler.loop_helpers),
        decreases=decreases_ir,
        asserts=tuple(body_compiler.asserts),
        loc=loc,
        module=module_name,
    )


def _translate_clauses(
    asts: list[ast.expr],
    params: dict[str, Ty],
    return_ty: Ty,
    module_aliases: frozenset[str],
    var_aliases: frozenset[str],
    base_dir: Path,
    *,
    in_requires: bool,
) -> tuple[Expr, ...]:
    """Translate clause ASTs to PROP IR, dropping vacuous `True` clauses."""
    out = []
    for expr in asts:
        ctx = ContractContext(
            params, return_ty, module_aliases, var_aliases, in_requires, base_dir
        )
        clause = translate_contract(expr, ctx)
        if clause.kind == "pconst" and clause.value:
            continue  # `True` clause: vacuous
        out.append(clause)
    return tuple(out)


def _contract_args(
    deco: ast.Call, module_aliases: frozenset[str], loc: Loc
) -> tuple[list[ast.expr], list[ast.expr], ast.expr | None]:
    """Collect requires/ensures clause expressions from the decorator call.

    Sources: `requires=`/`ensures=` kwargs (a tuple/list literal splits
    into clauses) and positional `pa.requires(...)`/`pa.ensures(...)`
    calls (each argument is one clause). `decreases=` is a single
    int-sorted measure expression (not a clause) for recursive functions.
    """
    requires_clauses: list[ast.expr] = []
    ensures_clauses: list[ast.expr] = []
    decreases: ast.expr | None = None
    for arg in deco.args:
        kind, exprs = _clause_call(arg, module_aliases)
        (requires_clauses if kind == "requires" else ensures_clauses).extend(exprs)
    for kw in deco.keywords:
        if kw.arg not in ("requires", "ensures", "decreases"):
            raise PyanttError(
                f"unknown @pyantt.contract argument `{kw.arg}` (expected requires=/ensures=/decreases=)",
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
        target = requires_clauses if kw.arg == "requires" else ensures_clauses
        target.extend(_clause_exprs(kw.value, Loc.from_node(kw)))
    return requires_clauses, ensures_clauses, decreases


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
