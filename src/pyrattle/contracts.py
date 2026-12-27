"""Contract expression translation: Python AST -> verification IR.

Contract expressions are interpreted from the AST, never evaluated. The
contract namespace is syntactic:

- ``pr.var.<param>`` / ``pr.var.result`` — bound variables, also
  reachable through a module-level alias ``v = pr.var`` as ``v.<name>``
- ``pr.old(e)``, ``pr.all(...)``, ``pr.any(...)`` — combinators
- ``pr.requires(...)`` / ``pr.ensures(...)`` — clause constructors,
  valid only as ``@pyrattle.contract`` arguments, never in expressions

Every contract subexpression is assigned a *sort*:

- ``Sort.INT``  — integer term (``ℤ``)
- ``Sort.BOOL`` — boolean term (``Bool``)
- ``Sort.PROP`` — a proposition

Where a proposition is expected, a ``bool`` coerces via ``b ≡ true``; an
``int`` is rejected. ``and``/``or``/``not`` are logical connectives
(``×``/``⊎``/``¬``), never Python truthiness.
"""

from __future__ import annotations

import ast

from .errors import Loc, PyrattleError
from .ir import Expr, Sort, Ty

INT_ARITH_OPS = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "//", ast.Mod: "%", ast.Pow: "**"}
CONTRACT_CMP_OPS = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "==", ast.NotEq: "!="}


class ContractContext:
    """What a contract expression may refer to."""

    def __init__(
        self,
        params: dict[str, Ty],
        return_ty: Ty,
        pr_aliases: frozenset[str],
        var_aliases: frozenset[str],
        in_requires: bool,
    ) -> None:
        self.params = params
        self.return_ty = return_ty
        self.pr_aliases = pr_aliases
        self.var_aliases = var_aliases
        self.in_requires = in_requires


def translate_contract(node: ast.expr, ctx: ContractContext) -> Expr:
    """Translate a contract AST expression to a PROP-sorted IR term."""
    expr = _translate(node, ctx)
    return as_prop(expr, ctx)


def as_prop(expr: Expr, ctx: ContractContext | None = None) -> Expr:
    """Coerce an IR term to a proposition."""
    if expr.sort is Sort.PROP:
        return expr
    if expr.sort is Sort.BOOL:
        if expr.kind == "const":
            return Expr.pconst(bool(expr.value), loc=expr.loc)
        return Expr("coerce", Sort.PROP, children=(expr,), loc=expr.loc)
    loc = expr.loc
    raise PyrattleError(
        "expected a proposition (a comparison or logical combination), got an integer",
        loc,
    )


def _is_pr(node: ast.expr, ctx: ContractContext) -> bool:
    return (
        isinstance(node, ast.Name)
        and node.id in ctx.pr_aliases
    )


def _is_var_ns(node: ast.expr, ctx: ContractContext) -> bool:
    """Whether `node` denotes the variable namespace: `pr.var` or an alias."""
    if isinstance(node, ast.Name):
        return node.id in ctx.var_aliases
    return (
        isinstance(node, ast.Attribute)
        and node.attr == "var"
        and _is_pr(node.value, ctx)
    )


def _translate(node: ast.expr, ctx: ContractContext) -> Expr:
    loc = Loc.from_node(node)

    if isinstance(node, ast.Constant):
        if isinstance(node.value, bool):
            return Expr.const(node.value, loc=loc)
        if isinstance(node.value, int):
            return Expr.const(node.value, loc=loc)
        raise PyrattleError(
            f"unsupported constant {node.value!r} in contract (only int and bool)", loc
        )

    if isinstance(node, ast.Name):
        raise PyrattleError(
            "bare names are not allowed in contracts; use `pr.<parameter>`", loc
        )

    if isinstance(node, ast.Attribute):
        if _is_var_ns(node.value, ctx):
            return _translate_var_attr(node.attr, loc, ctx)
        if _is_pr(node.value, ctx):
            return _translate_pr_attr(node.attr, loc, ctx)
        raise PyrattleError(
            f"unsupported attribute access `{ast.unparse(node)}` in contracts", loc
        )

    if isinstance(node, ast.Call):
        return _translate_call(node, ctx)

    if isinstance(node, ast.Compare):
        return _translate_compare(node, ctx)

    if isinstance(node, ast.BoolOp):
        parts = [as_prop(_translate(v, ctx), ctx) for v in node.values]
        is_and = isinstance(node.op, ast.And)
        # constant folding: `⊥` absorbs `and`, `Unit` absorbs `or`
        if is_and:
            if any(p.kind == "pconst" and not p.value for p in parts):
                return Expr.pconst(False, loc=loc)
            parts = [p for p in parts if p.kind != "pconst" or not p.value]
        else:
            if any(p.kind == "pconst" and p.value for p in parts):
                return Expr.pconst(True, loc=loc)
            parts = [p for p in parts if p.kind != "pconst" or p.value]
        if not parts:
            return Expr.pconst(is_and, loc=loc)
        kind = "pand" if is_and else "por"
        # fold right, matching the right-associativity of × and ⊎
        acc = parts[-1]
        for part in reversed(parts[:-1]):
            acc = Expr(kind, Sort.PROP, children=(part, acc), loc=loc)
        return acc

    if isinstance(node, ast.UnaryOp):
        if isinstance(node.op, ast.Not):
            inner = as_prop(_translate(node.operand, ctx), ctx)
            if inner.kind == "pconst":
                return Expr.pconst(not inner.value, loc=loc)
            return Expr("pnot", Sort.PROP, children=(inner,), loc=loc)
        if isinstance(node.op, ast.USub):
            operand = _translate(node.operand, ctx)
            if operand.sort is not Sort.INT:
                raise PyrattleError("unary minus requires an integer operand", loc)
            if operand.kind == "const":
                return Expr.const(-int(operand.value), loc=loc)
            return Expr("neg", Sort.INT, children=(operand,), loc=loc)
        if isinstance(node.op, ast.UAdd):
            return _translate(node.operand, ctx)
        raise PyrattleError(f"unsupported unary operator in contract: {type(node.op).__name__}", loc)

    if isinstance(node, ast.BinOp):
        op = INT_ARITH_OPS.get(type(node.op))
        if op is None:
            raise PyrattleError(
                f"unsupported operator in contract: {type(node.op).__name__} "
                "(only + - * // % ** on integers)",
                loc,
            )
        left = _translate(node.left, ctx)
        right = _translate(node.right, ctx)
        for side, e in (("left", left), ("right", right)):
            if e.sort is not Sort.INT:
                raise PyrattleError(f"operator {op} requires integer operands ({side} is not int)", loc)
        if op == "**":
            return power_expr(left, right, loc)
        return Expr("binop", Sort.INT, value=op, children=(left, right), loc=loc)

    raise PyrattleError(
        f"unsupported expression in contract: {type(node).__name__}", loc
    )


def power_expr(left: Expr, right: Expr, loc: Loc) -> Expr:
    """`**` -> AnTT `^`, whose exponent is a `ℕ`, not a `ℤ`.

    Only a non-negative integer literal is accepted as the exponent; a
    literal base is folded. Variable exponents would need a `ℕ`-sorted IR
    type, which the subset does not have.
    """
    if not (
        right.kind == "const"
        and right.sort is Sort.INT
        and isinstance(right.value, int)
        and right.value >= 0
    ):
        raise PyrattleError(
            "the exponent of `**` must be a non-negative integer literal "
            "(AnTT's `^` takes a natural number)",
            right.loc or loc,
        )
    exponent = int(right.value)
    if left.kind == "const" and isinstance(left.value, int):
        return Expr.const(int(left.value) ** exponent, loc=loc)
    nat = Expr("nconst", Sort.INT, value=exponent, loc=right.loc)
    return Expr("binop", Sort.INT, value="**", children=(left, nat), loc=loc)


def _translate_var_attr(attr: str, loc: Loc, ctx: ContractContext) -> Expr:
    """`pr.var.<name>` / `<alias>.<name>`: parameters and `result`."""
    if attr == "result":
        if ctx.in_requires:
            raise PyrattleError("`pr.var.result` cannot be used in `requires`", loc)
        return Expr.result(ctx.return_ty, loc=loc)
    if attr in ctx.params:
        return Expr.var(attr, ctx.params[attr], loc=loc)
    raise PyrattleError(
        f"unknown contract variable `{attr}`; expected a parameter name or `result`",
        loc,
    )


def _translate_pr_attr(attr: str, loc: Loc, ctx: ContractContext) -> Expr:
    if attr in ("old", "all", "any"):
        raise PyrattleError(f"`pr.{attr}` must be called: `pr.{attr}(...)`", loc)
    if attr in ("requires", "ensures"):
        raise PyrattleError(
            f"`pr.{attr}(...)` is only valid as a `@pyrattle.contract` argument", loc
        )
    if attr == "var":
        raise PyrattleError(
            "`pr.var` is a namespace, not a value; write `pr.var.<name>`", loc
        )
    raise PyrattleError(
        f"unknown contract symbol `pr.{attr}`; expected `var`, `old`, `all`, `any`, "
        "`requires` or `ensures` — parameters live under `pr.var`",
        loc,
    )


def _check_no_result(expr: Expr, loc: Loc) -> None:
    if expr.kind == "result":
        raise PyrattleError("`pr.result` cannot appear inside `pr.old(...)`", loc)
    for child in expr.children:
        _check_no_result(child, loc)


def _translate_call(node: ast.Call, ctx: ContractContext) -> Expr:
    loc = Loc.from_node(node)
    func = node.func
    if not (isinstance(func, ast.Attribute) and _is_pr(func.value, ctx)):
        raise PyrattleError("only `pr.old(...)`, `pr.all(...)` and `pr.any(...)` calls are supported in contracts", loc)
    kind = func.attr
    if kind in ("requires", "ensures"):
        raise PyrattleError(
            f"`pr.{kind}(...)` is only valid as a `@pyrattle.contract` argument", loc
        )
    if kind == "old":
        if len(node.args) != 1 or node.keywords:
            raise PyrattleError("`pr.old` takes exactly one argument", loc)
        inner = _translate(node.args[0], ctx)
        _check_no_result(inner, loc)
        if inner.sort is Sort.PROP:
            raise PyrattleError("`pr.old` applies to values (int or bool), not propositions", loc)
        return Expr.old(inner, loc=loc)
    if kind in ("all", "any"):
        if node.keywords:
            raise PyrattleError(f"`pr.{kind}` takes only positional arguments", loc)
        args = tuple(as_prop(_translate(a, ctx), ctx) for a in node.args)
        return Expr.all_of(args, loc=loc) if kind == "all" else Expr.any_of(args, loc=loc)
    raise PyrattleError(f"unsupported contract call `pr.{kind}(...)`", loc)


def _operand_sort(left: Expr, right: Expr, loc: Loc) -> Sort:
    if left.sort is right.sort:
        return left.sort
    raise PyrattleError(
        f"cannot compare {left.sort.value} with {right.sort.value} in contract", loc
    )


def _translate_compare(node: ast.Compare, ctx: ContractContext) -> Expr:
    loc = Loc.from_node(node)
    operands = [node.left, *node.comparators]
    terms = [_translate(o, ctx) for o in operands]

    cmps: list[Expr] = []
    for i, op_type in enumerate(node.ops):
        op = CONTRACT_CMP_OPS.get(type(op_type))
        if op is None:
            raise PyrattleError(f"unsupported comparison operator in contract: {type(op_type).__name__}", loc)
        left, right = terms[i], terms[i + 1]
        sort = _operand_sort(left, right, loc)
        if op in ("<", "<=", ">", ">="):
            if sort is not Sort.INT:
                raise PyrattleError(f"operator {op} requires integer operands", loc)
            cmps.append(Expr("cmp", Sort.PROP, value=op, children=(left, right), loc=loc))
        else:  # == / !=
            cmps.append(Expr("cmp", Sort.PROP, value=op, children=(left, right), loc=loc))

    # chained comparisons `a < b < c` mean `a < b and b < c`
    acc = cmps[-1]
    for cmp_ in reversed(cmps[:-1]):
        acc = Expr("pand", Sort.PROP, children=(cmp_, acc), loc=loc)
    return acc
