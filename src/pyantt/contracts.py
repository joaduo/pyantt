"""Contract expression translation: Python AST -> verification IR.

Contract expressions are interpreted from the AST, never evaluated. The
contract namespace is syntactic:

- ``pa.var.<param>`` / ``pa.var.result`` — bound variables, also
  reachable through a module-level alias ``v = pa.var`` as ``v.<name>``
- ``pa.old(e)``, ``pa.all(...)``, ``pa.any(...)`` — combinators
- ``pa.requires(...)`` / ``pa.ensures(...)`` — clause constructors,
  valid only as ``@pyantt.contract`` arguments, never in expressions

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

from .contracts_numeric import (
    float_arith,
    fraction_literal,
    num_builtin,
    power_expr,
    promote_pair,
    rat_arith,
    rat_power_expr,
)
from .contracts_types import (
    ContractContext,
    _bounded_index,
    _fraction_attr,
    _fraction_name,
    _uses_bound,
    as_prop,
    bounded_literal,
    field_access,
    is_none_literal,
    list_slice,
    record_literal,
    tuple_index,
)
from .errors import Loc, PyanttError
from .imports import Import, ImportKind, SymbolKind
from .ir import (
    LFOLD_ACC,
    LFOLD_ELEM,
    AnttRef,
    CalleeRef,
    Expr,
    ExprKind,
    Sort,
    Ty,
    TyKind,
    dead_expr,
    promote_int_literal,
    tys_compatible,
)


INT_ARITH_OPS = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "//", ast.Mod: "%", ast.Pow: "**"}
FLOAT_ARITH_OPS = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/"}
CONTRACT_CMP_OPS = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "==", ast.NotEq: "!="}
_BITWISE_OPS = {ast.BitOr: "|", ast.BitAnd: "&", ast.BitXor: "^"}


def _is_module(node: ast.expr, ctx: ContractContext) -> bool:
    return (
        isinstance(node, ast.Name)
        and node.id in ctx.module_aliases
    )


def _is_var_ns(node: ast.expr, ctx: ContractContext) -> bool:
    """Whether `node` denotes the variable namespace: `pa.var` or an alias."""
    if isinstance(node, ast.Name):
        return node.id in ctx.var_aliases
    return (
        isinstance(node, ast.Attribute)
        and node.attr == "var"
        and _is_module(node.value, ctx)
    )


def _translate(node: ast.expr, ctx: ContractContext) -> Expr:
    loc = Loc.from_node(node)

    if isinstance(node, ast.Constant):
        if node.value is None:
            return Expr.none(loc=loc)
        if isinstance(node.value, bool):
            return Expr.const(node.value, loc=loc)
        if isinstance(node.value, (int, float)):
            return Expr.const(node.value, loc=loc)
        if isinstance(node.value, str):
            # a `str` literal is a `List ℤ` of code points
            return Expr.list(
                tuple(Expr.const(ord(c), loc=loc) for c in node.value),
                ty=Ty.STR, loc=loc,
            )
        if isinstance(node.value, bytes):
            return Expr.list(
                tuple(Expr.const(b, loc=loc) for b in node.value),
                ty=Ty.BYTES, loc=loc,
            )
        raise PyanttError(
            f"unsupported constant {node.value!r} in contract "
            "(only int, float, bool, str, bytes and None)", loc
        )

    if isinstance(node, ast.Tuple):
        if len(node.elts) < 2:
            raise PyanttError("1-tuples are not supported in contracts", loc)
        children = []
        for elt in node.elts:
            child = _translate(elt, ctx)
            if child.sort not in (Sort.INT, Sort.BOOL, Sort.FLOAT, Sort.TUPLE, Sort.OPTION, Sort.LIST, Sort.RECORD, Sort.RAT):
                raise PyanttError(
                    "tuple elements must be values, not propositions",
                    Loc.from_node(elt),
                )
            children.append(child)
        return Expr.tuple(tuple(children), loc=loc)

    if isinstance(node, ast.List):
        children = []
        for elt in node.elts:
            child = _translate(elt, ctx)
            if child.sort not in (Sort.INT, Sort.BOOL, Sort.FLOAT, Sort.TUPLE, Sort.OPTION, Sort.LIST, Sort.RECORD, Sort.RAT):
                raise PyanttError(
                    "list elements must be values, not propositions",
                    Loc.from_node(elt),
                )
            children.append(child)
        first = children[0] if children else None
        for c in children[1:]:
            if not tys_compatible(first.ty, c.ty):
                raise PyanttError("list elements must have the same type", loc)
        return Expr.list(tuple(children), loc=loc)

    if isinstance(node, ast.Subscript):
        inner = _translate(node.value, ctx)
        if inner.ty is not None and inner.ty.listish:
            if isinstance(node.slice, ast.Slice):
                return list_slice(
                    inner, node.slice, lambda n: _translate(n, ctx), loc
                )
            idx = _translate(node.slice, ctx)
            if idx.sort is not Sort.INT:
                raise PyanttError(
                    "list indices in contracts must be int", Loc.from_node(node.slice)
                )
            if idx.kind == ExprKind.CONST and isinstance(idx.value, int) and idx.value < 0:
                raise PyanttError(
                    "negative list indices are not supported "
                    "(`xs[i]` is `get_elem? xs (up i)` — `up` clamps at 0)",
                    Loc.from_node(node.slice),
                )
            if inner.ty.args:
                if _bounded_index(node.slice, ctx.bound):
                    # `xs[i]` / `xs[i + k]` / `xs[i - k]` / `xs[k + i]`
                    # under a bounded quantifier whose `i` is bound: the
                    # domain guard `lo ≤ i < hi` is meant to keep the
                    # index in range, so the element itself is what's
                    # being talked about — read the `get_or` payload (a
                    # dead value where out of range) rather than
                    # `get_elem?`'s `Option`.
                    elem_ty = inner.ty.args[0]
                    return Expr(
                        ExprKind.GETOR, elem_ty.sort,
                        children=(inner, idx, dead_expr(elem_ty)), loc=loc,
                        ty=elem_ty,
                    )
                if _uses_bound(node.slice, ctx.bound):
                    raise PyanttError(
                        "a bound index may only occur in a list subscript "
                        "as `xs[i]`, `xs[i + k]`, `xs[i - k]` or "
                        "`xs[k + i]` for an integer literal `k`",
                        Loc.from_node(node.slice),
                    )
            elem = inner.ty.args[0] if inner.ty.args else None
            return Expr(
                ExprKind.GETELEM, Sort.OPTION, children=(inner, idx), loc=loc,
                ty=Ty.option(elem),
            )
        if inner.ty is None or inner.ty.kind != TyKind.TUPLE:
            raise PyanttError(
                "subscripts in contracts are only supported on tuple-typed and "
                "list/str/bytes-typed values (e.g. `pa.var.result[0]`, "
                "`pa.var.xs[i]`)",
                Loc.from_node(node.value),
            )
        return Expr.proj(inner, tuple_index(node.slice, inner.ty, loc), loc=loc)

    if isinstance(node, ast.Name):
        bound = ctx.bound.get(node.id)
        if bound is not None:
            return bound
        raise PyanttError(
            "bare names are not allowed in contracts; use `pa.var.<parameter>` "
            "(bound variables of `all(...)` generators are the exception)", loc
        )

    if isinstance(node, ast.Attribute):
        if _is_var_ns(node.value, ctx):
            return _translate_var_attr(node.attr, loc, ctx)
        if _is_module(node.value, ctx):
            return _translate_module_attr(node.attr, loc, ctx)
        if (
            ctx.pkg is not None
            and ctx.pkg.index.module_expr(node.value, ctx.imports) is not None
        ):
            raise PyanttError(
                f"module attribute `{ast.unparse(node)}` is not a contract "
                "value — modules provide specs (`m.spec(...)`) and record "
                "types, not values",
                loc,
            )
        if isinstance(node.value, ast.Name) and node.value.id not in ctx.bound:
            raise PyanttError(
                f"unsupported attribute access `{ast.unparse(node)}` in contracts",
                loc,
            )
        inner = _translate(node.value, ctx)
        return field_access(inner, node.attr, loc)

    if isinstance(node, ast.Call):
        return _translate_call(node, ctx)

    if isinstance(node, ast.GeneratorExp):
        raise PyanttError(
            "generator expressions are only supported as the single argument "
            "of `all(...)`: `all(<prop> for i in pa.range(...))`",
            loc,
        )

    if isinstance(node, ast.Compare):
        return _translate_compare(node, ctx)

    if isinstance(node, ast.BoolOp):
        parts = [as_prop(_translate(v, ctx), ctx) for v in node.values]
        is_and = isinstance(node.op, ast.And)
        # constant folding: `⊥` absorbs `and`, `Unit` absorbs `or`
        if is_and:
            if any(p.kind == ExprKind.PCONST and not p.value for p in parts):
                return Expr.pconst(False, loc=loc)
            parts = [p for p in parts if p.kind != ExprKind.PCONST or not p.value]
        else:
            if any(p.kind == ExprKind.PCONST and p.value for p in parts):
                return Expr.pconst(True, loc=loc)
            parts = [p for p in parts if p.kind != ExprKind.PCONST or p.value]
        if not parts:
            return Expr.pconst(is_and, loc=loc)
        kind = ExprKind.PAND if is_and else ExprKind.POR
        # fold right, matching the right-associativity of × and ⊎
        acc = parts[-1]
        for part in reversed(parts[:-1]):
            acc = Expr(kind, Sort.PROP, children=(part, acc), loc=loc)
        return acc

    if isinstance(node, ast.UnaryOp):
        if isinstance(node.op, ast.Not):
            inner = as_prop(_translate(node.operand, ctx), ctx)
            if inner.kind == ExprKind.PCONST:
                return Expr.pconst(not inner.value, loc=loc)
            return Expr(ExprKind.PNOT, Sort.PROP, children=(inner,), loc=loc)
        if isinstance(node.op, ast.USub):
            operand = _translate(node.operand, ctx)
            if operand.sort is Sort.FLOAT:
                if operand.kind == ExprKind.CONST:
                    return Expr.const(-float(operand.value), loc=loc)
                return Expr(ExprKind.NEG, Sort.FLOAT, children=(operand,), loc=loc, ty=Ty.FLOAT)
            if operand.sort is Sort.RAT:
                return Expr(ExprKind.NEG, Sort.RAT, children=(operand,), loc=loc, ty=Ty.RAT)
            if operand.sort is not Sort.INT:
                raise PyanttError("unary minus requires an int, float or Fraction operand", loc)
            if operand.kind == ExprKind.CONST:
                return Expr.const(-int(operand.value), loc=loc)
            return Expr(ExprKind.NEG, Sort.INT, children=(operand,), loc=loc, ty=Ty.INT)
        if isinstance(node.op, ast.UAdd):
            return _translate(node.operand, ctx)
        raise PyanttError(f"unsupported unary operator in contract: {type(node.op).__name__}", loc)

    if isinstance(node, ast.BinOp):
        left = _translate(node.left, ctx)
        right = _translate(node.right, ctx)
        if left.sort is Sort.LIST or right.sort is Sort.LIST:
            if not isinstance(node.op, ast.Add):
                raise PyanttError(
                    f"`{type(node.op).__name__}` is not supported on "
                    "lists/str/bytes in contracts (only `+` concatenation)",
                    loc,
                )
            if (
                left.sort is not Sort.LIST
                or right.sort is not Sort.LIST
                or not tys_compatible(left.ty, right.ty)
            ):
                raise PyanttError(
                    "`+` in contracts needs two list/str/bytes values of "
                    "the same element type",
                    loc,
                )
            ty = left.ty if left.ty is not None and left.ty.args else right.ty
            return Expr(
                ExprKind.APPEND, Sort.LIST, children=(left, right), loc=loc, ty=ty
            )
        if left.sort is Sort.RAT or right.sort is Sort.RAT:
            if left.sort is Sort.FLOAT or right.sort is Sort.FLOAT:
                raise PyanttError(
                    "cannot mix float and Fraction — Python's float result "
                    "has no faithful model here (both are exact rationals; "
                    "convert explicitly)",
                    loc,
                )
            if isinstance(node.op, (ast.FloorDiv, ast.Mod)):
                raise PyanttError(
                    f"`{type(node.op).__name__}` is not supported on Fraction",
                    loc,
                )
            if isinstance(node.op, ast.Pow):
                return rat_power_expr(left, right, loc)
            op = FLOAT_ARITH_OPS.get(type(node.op))
            if op is None:
                raise PyanttError(
                    f"unsupported operator on Fraction in contract: "
                    f"{type(node.op).__name__} (only + - * / and **)",
                    loc,
                )
            return rat_arith(op, left, right, loc)
        if left.sort is Sort.FLOAT or right.sort is Sort.FLOAT:
            if isinstance(node.op, ast.Pow):
                raise PyanttError(
                    "`**` is not supported on floats (CPython `pow` is not correctly rounded)",
                    loc,
                )
            if isinstance(node.op, (ast.FloorDiv, ast.Mod)):
                raise PyanttError(
                    f"`{type(node.op).__name__}` is not supported on floats", loc
                )
            op = FLOAT_ARITH_OPS.get(type(node.op))
            if op is None:
                raise PyanttError(
                    f"unsupported operator in contract: {type(node.op).__name__}", loc
                )
            return float_arith(op, left, right, loc)
        if isinstance(node.op, (ast.BitOr, ast.BitAnd, ast.BitXor)):
            sym = _BITWISE_OPS[type(node.op)]
            if left.sort in (Sort.BOOL, Sort.PROP) and right.sort in (
                Sort.BOOL,
                Sort.PROP,
            ):
                if isinstance(node.op, ast.BitOr):
                    hint = "use `or` for the boolean connective"
                elif isinstance(node.op, ast.BitAnd):
                    hint = "use `and` for the boolean connective"
                else:
                    hint = (
                        "exclusive-or has no boolean keyword — rewrite `a ^ b` "
                        "as `(a and not b) or (not a and b)`"
                    )
                raise PyanttError(
                    f"bitwise `{sym}` is not supported in contracts — {hint} "
                    "(bitwise ops on ints are not modeled either)",
                    loc,
                )
            raise PyanttError(
                f"`{sym}` is a bitwise operator — `|`/`&`/`^` are not "
                "supported in contracts",
                loc,
            )
        op = INT_ARITH_OPS.get(type(node.op))
        if op is None:
            raise PyanttError(
                f"unsupported operator in contract: {type(node.op).__name__} "
                "(only + - * // % ** on integers, + - * / on floats)",
                loc,
            )
        for side, e in (("left", left), ("right", right)):
            if e.sort is not Sort.INT:
                raise PyanttError(f"operator {op} requires integer operands ({side} is not int)", loc)
        if op == "**":
            return power_expr(left, right, loc)
        return Expr(ExprKind.BINOP, Sort.INT, value=op, children=(left, right), loc=loc, ty=Ty.INT)

    raise PyanttError(
        f"unsupported expression in contract: {type(node).__name__}", loc
    )




def _translate_var_attr(attr: str, loc: Loc, ctx: ContractContext) -> Expr:
    """`pa.var.<name>` / `<alias>.<name>`: parameters, `result` and the
    bound variables of enclosing `all(...)` generators."""
    if attr == "result":
        if ctx.in_requires:
            raise PyanttError("`pa.var.result` cannot be used in `requires`", loc)
        if ctx.in_spec:
            raise PyanttError(
                "`pa.var.result` has no meaning inside @pa.spec/@pa.lemma — "
                "make the checked value an explicit parameter instead",
                loc,
            )
        return Expr.result(ctx.return_ty, loc=loc)
    bound = ctx.bound.get(attr)
    if bound is not None:
        return bound
    if attr in ctx.params:
        return Expr.var(attr, ctx.params[attr], loc=loc)
    raise PyanttError(
        f"unknown contract variable `{attr}`; expected a parameter name or `result`",
        loc,
    )


def _translate_module_attr(attr: str, loc: Loc, ctx: ContractContext) -> Expr:
    if attr in (
        "old", "all", "any", "some", "is_some", "is_none", "len",
        "abs", "min", "max", "range", "sum",
    ):
        raise PyanttError(f"`pa.{attr}` must be called: `pa.{attr}(...)`", loc)
    if attr == "antt":
        raise PyanttError(
            "`pa.antt` must be called twice: `pa.antt(path, decl)(args)`", loc
        )
    if attr in ("requires", "ensures"):
        raise PyanttError(
            f"`pa.{attr}(...)` is only valid as a `@pyantt.contract` argument", loc
        )
    if attr == "var":
        raise PyanttError(
            "`pa.var` is a namespace, not a value; write `pa.var.<name>`", loc
        )
    if attr == "none":
        return Expr.none(loc=loc)
    raise PyanttError(
        f"unknown contract symbol `pa.{attr}`; expected `var`, `old`, `all`, `any`, "
        "`some`, `is_some`, `is_none`, `none`, `len`, `abs`, `min`, `max`, `antt`, "
        "`range`, `sum`, `requires` or `ensures` — parameters live under `pa.var`",
        loc,
    )


def _none_prop(e: Expr, negated: bool, loc: Loc) -> Expr:
    """`e is None`/`e == None`/`pa.is_none(e)` -> `e ≡ none` (or `≢`).

    The proposition encoding deliberately uses `≡` rather than `IsNone`/
    `IsSome`: those are `unfoldable` and would force the spec's `unfolding`
    line to name them, while `none` needs no unfolding.
    """
    if e.sort is not Sort.OPTION:
        raise PyanttError(
            "`is None` / `== None` / `pa.is_none` need an Optional-typed operand",
            e.loc or loc,
        )
    return Expr(
        ExprKind.CMP, Sort.PROP, value="!=" if negated else "==",
        children=(e, Expr.none(e.ty, loc=loc)), loc=loc,
    )


def _check_no_result(expr: Expr, loc: Loc) -> None:
    if expr.kind == ExprKind.RESULT:
        raise PyanttError("`pa.result` cannot appear inside `pa.old(...)`", loc)
    for child in expr.children:
        _check_no_result(child, loc)


_CALLABLE = (
    "only `pa.old(...)`, `pa.all(...)`, `pa.any(...)`, `pa.some(...)`, "
    "`pa.is_some(...)`, `pa.is_none(...)`, `pa.len(...)`, `pa.sum(...)`, "
    "`pa.abs(...)`/`pa.min(...)`/`pa.max(...)` and "
    "`pa.antt(path, decl)(...)` calls are supported in contracts"
)


def _antt_ref(node: ast.Call, ctx: ContractContext) -> AnttRef:
    """`pa.antt(path, decl, as_=…)` -> the external declaration reference.

    `path` must be a string literal naming an `.antt` file, resolved
    against the checked file's directory; `decl` a string literal — the
    reference is read statically, never evaluated. The optional `as_`
    keyword renames the decl where it is imported (`from <mod> use decl
    as <as_>`) — how a lib decl gets a non-colliding scope name.
    """
    loc = Loc.from_node(node)
    if (
        len(node.args) != 2
        or len(node.keywords) > 1
        or (node.keywords and node.keywords[0].arg != "as_")
    ):
        raise PyanttError(
            "`pa.antt` takes two positional arguments and an optional "
            '`as_` rename: `pa.antt(path, decl, as_="alias")`',
            loc,
        )
    path_node, decl_node = node.args
    if not (isinstance(path_node, ast.Constant) and isinstance(path_node.value, str)):
        raise PyanttError(
            "the `pa.antt` path must be a string literal", Loc.from_node(path_node)
        )
    if not (isinstance(decl_node, ast.Constant) and isinstance(decl_node.value, str)):
        raise PyanttError(
            "the `pa.antt` declaration must be a string literal",
            Loc.from_node(decl_node),
        )
    path, decl = path_node.value, decl_node.value
    if not path.endswith(".antt"):
        raise PyanttError(
            f"the `pa.antt` path must name an .antt file (got {path!r})",
            Loc.from_node(path_node),
        )
    if not decl:
        raise PyanttError(
            "the `pa.antt` declaration is an empty string",
            Loc.from_node(decl_node),
        )
    asname: str | None = None
    if node.keywords:
        kw = node.keywords[0]
        if not (isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, str)):
            raise PyanttError(
                "the `pa.antt` `as_` rename must be a string literal",
                Loc.from_node(kw.value),
            )
        asname = kw.value.value
        if not asname.isidentifier():
            raise PyanttError(
                f"the `pa.antt` `as_` rename must be a plain identifier "
                f"(got {asname!r})",
                Loc.from_node(kw.value),
            )
        if asname == decl:
            asname = None
    return AnttRef(str((ctx.base_dir / path).resolve()), decl, asname)


def _translate_antt_ref(node: ast.Call, ctx: ContractContext) -> Expr:
    """`pa.antt(path, decl)(arg, …)` -> an `anttref` PROP node.

    The application emits `decl arg…` verbatim: the referenced `.antt`
    file's library is mounted into the generated project and the decl
    imported. Args are ordinary contract expressions (terms *or*
    propositions — the decl's parameter sorts are the `.antt` file's
    business).
    """
    loc = Loc.from_node(node)
    inner = node.func
    assert isinstance(inner, ast.Call)
    if not (
        isinstance(inner.func, ast.Attribute)
        and inner.func.attr == "antt"
        and _is_module(inner.func.value, ctx)
    ):
        raise PyanttError(_CALLABLE, loc)
    ref = _antt_ref(inner, ctx)
    if node.keywords:
        raise PyanttError(
            "`pa.antt(path, decl)(...)` takes only positional arguments", loc
        )
    args: list[Expr] = []
    for a in node.args:
        if isinstance(a, ast.Starred):
            raise PyanttError(
                "`*args` unpacking is not supported in `pa.antt(...)` applications",
                Loc.from_node(a),
            )
        args.append(_translate(a, ctx))
    return Expr.anttref(ref, tuple(args), loc=loc)


def _spec_args(
    display: str, params: tuple, node: ast.Call, ctx: ContractContext, loc: Loc
) -> tuple[Expr, ...]:
    """Translate and type-check the arguments of a spec application."""
    if len(node.args) != len(params):
        raise PyanttError(
            f"`{display}` takes {len(params)} argument(s), got {len(node.args)}",
            loc,
        )
    args: list[Expr] = []
    for i, (a, p) in enumerate(zip(node.args, params)):
        e = _translate(a, ctx)
        if e.ty is not None and not tys_compatible(e.ty, p.ty):
            promoted = promote_int_literal(e) if p.ty is Ty.FLOAT else None
            if promoted is None or not tys_compatible(promoted.ty, p.ty):
                raise PyanttError(
                    f"`{display}` argument {i + 1} has type {e.ty.value}, "
                    f"expected {p.ty.value}",
                    Loc.from_node(a),
                )
            e = promoted
        args.append(e)
    return tuple(args)


def _symbol_spec_call(
    mod: str, attr: str, display: str, node: ast.Call, ctx: ContractContext, loc: Loc
) -> Expr:
    """`attr` of module `mod` applied in a contract — a @pa.spec/@pa.lemma
    application, a record literal, or a rejection for the other kinds."""
    kind, payload = ctx.pkg.resolve_symbol(mod, attr)
    if kind == SymbolKind.SPEC:
        ref, params = payload
        return Expr(
            ExprKind.SPECREF, Sort.PROP, value=ref,
            children=_spec_args(display, params, node, ctx, loc), loc=loc,
        )
    if kind == SymbolKind.RECORD:
        if payload.kind == TyKind.BINT:
            return bounded_literal(
                display, payload, node.args, node.keywords,
                lambda a, _fty: _translate(a, ctx), loc,
            )
        return record_literal(
            display, payload, node.args, node.keywords,
            lambda a, _fty: _translate(a, ctx), loc,
        )
    if kind == SymbolKind.BADRECORD:
        raise PyanttError(payload, loc)
    if kind == SymbolKind.FN:
        raise PyanttError(
            f"`{display}` is a @pyantt.contract function — it composes in "
            "bodies, not inside contract expressions",
            loc,
        )
    if kind == SymbolKind.MODULE:
        raise PyanttError(
            f"`{display}` is a module — apply a spec on it: "
            f"`{display}.<spec>(...)`",
            loc,
        )
    if kind == SymbolKind.NONCONTRACT:
        raise PyanttError(
            f"`{display}` is not a @pa.spec/@pa.lemma — only specs apply "
            "in contract expressions",
            loc,
        )
    raise PyanttError(f"module `{mod}` has no `{attr}`", loc)


def _bound_spec_call(
    name: str, binding: Import, node: ast.Call, ctx: ContractContext, loc: Loc
) -> Expr:
    """`name(...)` in a contract, where `name` is bound by an import."""
    if _fraction_name(binding):
        return fraction_literal(
            name, node, lambda a: _translate(a, ctx), loc
        )
    if binding.kind == ImportKind.OUTSIDE:
        raise PyanttError(
            f"`{name}` comes from `import {binding.module}` — "
            f"`{binding.module}` is outside the checked root, so it can't "
            "be applied in a contract",
            loc,
        )
    if binding.kind == ImportKind.MODULE:
        raise PyanttError(
            f"`{name}` is the imported module `{binding.module}` — apply a "
            f"spec on it: `{name}.<spec>(...)`",
            loc,
        )
    return _symbol_spec_call(binding.module, binding.attr, name, node, ctx, loc)


def _translate_spec_call(node: ast.Call, ctx: ContractContext) -> Expr:
    """`name(arg, …)` where `name` is a `@pa.spec`/`@pa.lemma` — same-
    module, `from m import name`, or `m.name` — or a record constructor
    -> a `specref` PROP node / record literal."""
    loc = Loc.from_node(node)
    if node.keywords:
        name = node.func.id if isinstance(node.func, ast.Name) else ast.unparse(node.func)
        raise PyanttError(
            f"`{name}(...)` takes only positional arguments", loc
        )
    for a in node.args:
        if isinstance(a, ast.Starred):
            raise PyanttError(
                "`*args` unpacking is not supported in spec applications",
                Loc.from_node(a),
            )
    func = node.func
    if isinstance(func, ast.Attribute):
        mod = (
            ctx.pkg.index.module_expr(func.value, ctx.imports)
            if ctx.pkg is not None
            else None
        )
        if mod is not None:
            return _symbol_spec_call(mod, func.attr, f"{mod}.{func.attr}", node, ctx, loc)
        raise PyanttError(_CALLABLE, loc)
    name = func.id  # type: ignore[union-attr]
    if name in ctx.specs:
        params = ctx.specs[name]
        ref = CalleeRef(ctx.module, name)
        return Expr(
            ExprKind.SPECREF, Sort.PROP, value=ref,
            children=_spec_args(name, params, node, ctx, loc), loc=loc,
        )
    binding = ctx.imports.get(name)
    if binding is not None:
        return _bound_spec_call(name, binding, node, ctx, loc)
    if name == "isinstance":
        raise PyanttError(
            "`isinstance` is not supported — PyAnTT types are checked "
            "statically, and records are the only user-defined types",
            loc,
        )
    rec = ctx.records.get(name)
    if rec is not None:
        if isinstance(rec, str):
            raise PyanttError(rec, loc)
        if rec.kind == TyKind.BINT:
            # `U8(e)` — the bounded-int constructor narrows an int term.
            return bounded_literal(
                name, rec, node.args, node.keywords,
                lambda a, _fty: _translate(a, ctx), loc,
            )
        # `Point(a, b)` / `Account(f=…, …)` — a record literal (a `×`
        # literal for a NamedTuple) inside a contract.
        return record_literal(
            name, rec, node.args, node.keywords,
            lambda a, _fty: _translate(a, ctx), loc,
        )
    raise PyanttError(
        f"unknown contract call `{name}(...)` — only @pa.spec/@pa.lemma "
        "names (same-module or imported), record constructors and `pa.*` "
        "combinators can be applied",
        loc,
    )


def _genexp_arg(node: ast.Call) -> ast.GeneratorExp | None:
    """The sole `GeneratorExp` argument of a call, or None."""
    if node.keywords or len(node.args) != 1:
        return None
    arg = node.args[0]
    return arg if isinstance(arg, ast.GeneratorExp) else None


def _translate_call(node: ast.Call, ctx: ContractContext) -> Expr:
    loc = Loc.from_node(node)
    func = node.func
    if isinstance(func, ast.Call):
        return _translate_antt_ref(node, ctx)
    if isinstance(func, ast.Name):
        genexp = _genexp_arg(node)
        if func.id == "all" and genexp is not None:
            return _translate_forall(genexp, ctx)
        if func.id == "any" and genexp is not None:
            raise PyanttError(
                "bounded `any` (existential quantification) is not supported — "
                "only `all(...)` generators",
                loc,
            )
        return _translate_spec_call(node, ctx)
    if isinstance(func, ast.Attribute) and not _is_module(func.value, ctx):
        # `m.f(...)` where `m` is an imported package module — a spec
        # application or record constructor, handled like a bare call.
        if ctx.pkg is not None:
            b = (
                ctx.imports.get(func.value.id)
                if isinstance(func.value, ast.Name)
                else None
            )
            if b is not None and b.kind == ImportKind.OUTSIDE:
                if _fraction_attr(func, ctx.imports):
                    return fraction_literal(
                        ast.unparse(func), node, lambda a: _translate(a, ctx), loc
                    )
                raise PyanttError(
                    f"`{func.value.id}` comes from `import {b.module}` — "
                    f"`{b.module}` is outside the checked root, so "
                    f"`{ast.unparse(func)}(...)` can't be verified",
                    loc,
                )
            if ctx.pkg.index.module_expr(func.value, ctx.imports) is not None:
                return _translate_spec_call(node, ctx)
        raise PyanttError(_CALLABLE, loc)
    if not isinstance(func, ast.Attribute):
        raise PyanttError(_CALLABLE, loc)
    attr = func.attr
    if attr == "range":
        raise PyanttError(
            "`pa.range(...)` is only valid as the iterable of an `all(...)` "
            "generator: `all(<prop> for i in pa.range(hi))`",
            loc,
        )
    if attr == "antt":
        _antt_ref(node, ctx)  # validates path/decl so the error is precise
        raise PyanttError(
            "`pa.antt(path, decl)` names a declaration — apply it to "
            "contract arguments: `pa.antt(path, decl)(arg, …)`",
            loc,
        )
    if attr in ("requires", "ensures"):
        raise PyanttError(
            f"`pa.{attr}(...)` is only valid as a `@pyantt.contract` argument", loc
        )
    if attr == "len":
        if len(node.args) != 1 or node.keywords:
            raise PyanttError("`pa.len` takes exactly one argument", loc)
        inner = _translate(node.args[0], ctx)
        if inner.ty is not None and inner.ty.kind == TyKind.TUPLE:
            return Expr.const(len(inner.ty.args), loc=loc)
        if inner.sort is not Sort.LIST:
            raise PyanttError("`pa.len` requires a list (or tuple) operand", loc)
        return Expr(ExprKind.LEN, Sort.INT, children=(inner,), loc=loc, ty=Ty.INT)
    if attr == "some":
        if len(node.args) != 1 or node.keywords:
            raise PyanttError("`pa.some` takes exactly one argument", loc)
        inner = _translate(node.args[0], ctx)
        if inner.sort is Sort.PROP:
            raise PyanttError("`pa.some` wraps a value, not a proposition", loc)
        return Expr.some(inner, loc=loc)
    if attr == "sum":
        if len(node.args) != 1 or node.keywords:
            raise PyanttError("`pa.sum` takes exactly one argument", loc)
        return _pa_sum(node.args[0], ctx, loc)
    if attr in ("abs", "min", "max"):
        if node.keywords or any(isinstance(a, ast.Starred) for a in node.args):
            raise PyanttError(f"`pa.{attr}` takes positional arguments only", loc)
        args = [_translate(a, ctx) for a in node.args]
        for a, n in zip(args, node.args):
            if a.sort is Sort.PROP:
                raise PyanttError(
                    f"`pa.{attr}` applies to values, not propositions",
                    Loc.from_node(n),
                )
        return num_builtin(attr, args, loc)
    if attr in ("is_some", "is_none"):
        if len(node.args) != 1 or node.keywords:
            raise PyanttError(f"`pa.{attr}` takes exactly one argument", loc)
        return _none_prop(
            _translate(node.args[0], ctx), negated=attr == "is_some", loc=loc
        )
    if attr == "old":
        if len(node.args) != 1 or node.keywords:
            raise PyanttError("`pa.old` takes exactly one argument", loc)
        inner = _translate(node.args[0], ctx)
        _check_no_result(inner, loc)
        if inner.sort is Sort.PROP:
            raise PyanttError("`pa.old` applies to values (int or bool), not propositions", loc)
        return Expr.old(inner, loc=loc)
    if attr in ("all", "any"):
        genexp = _genexp_arg(node)
        if genexp is not None:
            if attr == "any":
                raise PyanttError(
                    "bounded `pa.any` (existential quantification) is not "
                    "supported — only `all(...)` generators",
                    loc,
                )
            return _translate_forall(genexp, ctx)
        if node.keywords:
            raise PyanttError(f"`pa.{attr}` takes only positional arguments", loc)
        args = tuple(as_prop(_translate(a, ctx), ctx) for a in node.args)
        return Expr.all_of(args, loc=loc) if attr == "all" else Expr.any_of(args, loc=loc)
    raise PyanttError(f"unsupported contract call `pa.{attr}(...)`", loc)


def _pa_range_bounds(node: ast.Call, ctx: ContractContext) -> tuple[Expr, Expr]:
    """`pa.range(hi)` / `pa.range(lo, hi)` -> the `lo ≤ i < hi` domain
    bounds (INT-sorted)."""
    loc = Loc.from_node(node)
    if node.keywords or any(isinstance(a, ast.Starred) for a in node.args):
        raise PyanttError("`pa.range` takes positional arguments only", loc)
    if len(node.args) not in (1, 2):
        raise PyanttError(
            "`pa.range` takes one or two arguments: `pa.range(hi)` or "
            "`pa.range(lo, hi)` (a `step` is not supported)",
            loc,
        )
    bounds = [_translate(a, ctx) for a in node.args]
    for b, a in zip(bounds, node.args):
        if b.sort is not Sort.INT:
            raise PyanttError(
                "`pa.range` bounds must be int", Loc.from_node(a)
            )
    lo = bounds[0] if len(bounds) == 2 else Expr.const(0, loc=loc)
    hi = bounds[-1]
    return lo, hi


def _pa_sum(arg: ast.expr, ctx: ContractContext, loc: Loc) -> Expr:
    """`pa.sum(xs)` -> an `lfold` node — the element sort picks the fold
    spelling the generated loop characterizations can equate to:
    int-family elements lower to `foldr (λ x a. x + a) 𝟘` (the `E_j`
    shadow's `foldr` direction), `fractions.Fraction` to
    `foldl (λ a x. radd a x) (of_int 𝟘)` (a ℚ accumulator is never
    affine, so it is always a general `F_j` fold). Other element sorts
    are rejected loudly rather than silently mis-lowered."""
    inner = _translate(arg, ctx)
    if inner.ty is None or not inner.ty.listish or not inner.ty.args:
        raise PyanttError(
            "`pa.sum` takes a `list[T]` operand (got "
            f"{inner.ty.value if inner.ty is not None else inner.sort.value})",
            Loc.from_node(arg),
        )
    elem = inner.ty.args[0]
    ev = Expr(ExprKind.VAR, elem.sort, value=LFOLD_ELEM, ty=elem, loc=loc)
    av = Expr(ExprKind.VAR, elem.sort, value=LFOLD_ACC, ty=elem, loc=loc)
    if elem.sort is Sort.INT:
        # int, `bint`, and `str`/`bytes` (List ℤ of code points); the
        # sum of bounded ints is a plain `int` (bounds don't survive).
        step = Expr(
            ExprKind.BINOP, Sort.INT, value="+", children=(ev, av), ty=Ty.INT
        )
        return Expr(
            ExprKind.LFOLD, Sort.INT, value="r",
            children=(inner, Expr.const(0, loc=loc), step), loc=loc, ty=Ty.INT,
        )
    if elem.kind == TyKind.RAT:
        step = Expr(
            ExprKind.BINOP, Sort.RAT, value="+", children=(av, ev), ty=Ty.RAT
        )
        zero = Expr(
            ExprKind.OFINT, Sort.RAT, children=(Expr.const(0, loc=loc),), ty=Ty.RAT
        )
        return Expr(
            ExprKind.LFOLD, Sort.RAT, value="l",
            children=(inner, zero, step), loc=loc, ty=Ty.RAT,
        )
    raise PyanttError(
        f"`pa.sum` does not support `{elem.value}` elements "
        "(only `int` and `fractions.Fraction`)",
        Loc.from_node(arg),
    )


def _is_pa_range(node: ast.expr, ctx: ContractContext) -> bool:
    return (
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Attribute)
        and node.func.attr == "range"
        and _is_module(node.func.value, ctx)
    )


def _translate_forall(gen: ast.GeneratorExp, ctx: ContractContext) -> Expr:
    """`all(<prop> for <target> in <domain>)` -> a `forall` PROP node.

    The domain is `pa.range(hi)`/`pa.range(lo, hi)` (index quantification
    — the binder is a fresh ℤ variable, and `xs[i]` inside the body reads
    the element payload) or a `list[T]` expression (element
    quantification — the binder stands for the `get_or` payload
    `xs[i]`, desugared to `pa.range(0, len xs)`).
    """
    loc = Loc.from_node(gen)
    if len(gen.generators) != 1:
        raise PyanttError(
            "quantified generators support exactly one `for` clause", loc
        )
    comp = gen.generators[0]
    if comp.is_async:
        raise PyanttError(
            "`async for` is not supported in contracts", Loc.from_node(comp.target)
        )
    if comp.ifs:
        raise PyanttError(
            "`if` clauses are not supported in quantified generators",
            Loc.from_node(comp.ifs[0]),
        )
    target = comp.target
    if isinstance(target, ast.Name):
        name = target.id
    elif isinstance(target, ast.Attribute) and _is_var_ns(target.value, ctx):
        name = target.attr
    else:
        raise PyanttError(
            "the `for` target must be a name or `pa.var.<name>`",
            Loc.from_node(target),
        )
    if name == "result" or name in ctx.params:
        raise PyanttError(
            f"the `for` target `{name}` is not a fresh variable — bound "
            "variables may not reuse `result` or a parameter name",
            Loc.from_node(target),
        )

    it = comp.iter
    if _is_pa_range(it, ctx):
        lo, hi = _pa_range_bounds(it, ctx)
        bound: Expr = Expr.var(name, Ty.INT, loc=Loc.from_node(target))
    else:
        src = _translate(it, ctx)
        if src.ty is None or not src.ty.listish or not src.ty.args:
            raise PyanttError(
                "the iterated domain must be `pa.range(...)` or a "
                "`list[T]`/`str`/`bytes` value "
                f"(got {src.ty.value if src.ty is not None else src.sort.value})",
                Loc.from_node(it),
            )
        elem_ty = src.ty.args[0]
        lo = Expr.const(0, loc=loc)
        hi = Expr(ExprKind.LEN, Sort.INT, children=(src,), loc=loc, ty=Ty.INT)
        bound = Expr(
            ExprKind.GETOR, elem_ty.sort,
            children=(
                src,
                Expr.var(name, Ty.INT, loc=Loc.from_node(target)),
                dead_expr(elem_ty),
            ),
            loc=loc, ty=elem_ty,
        )
    prev = ctx.bound.get(name)
    ctx.bound[name] = bound
    try:
        body = as_prop(_translate(gen.elt, ctx), ctx)
    finally:
        if prev is None:
            del ctx.bound[name]
        else:
            ctx.bound[name] = prev
    return Expr.forall(name, lo, hi, body, loc=loc)


def _operand_sort(left: Expr, right: Expr, loc: Loc) -> Sort:
    if left.sort is right.sort:
        return left.sort
    raise PyanttError(
        f"cannot compare {left.sort.value} with {right.sort.value} in contract", loc
    )


def _translate_compare(node: ast.Compare, ctx: ContractContext) -> Expr:
    loc = Loc.from_node(node)
    operands = [node.left, *node.comparators]
    terms = [None if is_none_literal(o) else _translate(o, ctx) for o in operands]

    cmps: list[Expr] = []
    for i, op_type in enumerate(node.ops):
        l_none, r_none = terms[i] is None, terms[i + 1] is None
        if isinstance(op_type, (ast.Is, ast.IsNot)):
            if not (l_none ^ r_none):
                raise PyanttError(
                    "`is` / `is not` are only supported against `None` in contracts",
                    loc,
                )
            e = terms[i + 1] if l_none else terms[i]
            cmps.append(
                _none_prop(e, negated=isinstance(op_type, ast.IsNot), loc=loc)
            )
            continue
        if isinstance(op_type, (ast.Eq, ast.NotEq)) and (l_none or r_none):
            e = terms[i + 1] if l_none else terms[i]
            cmps.append(
                _none_prop(e, negated=isinstance(op_type, ast.NotEq), loc=loc)
            )
            continue
        op = CONTRACT_CMP_OPS.get(type(op_type))
        if op is None:
            raise PyanttError(f"unsupported comparison operator in contract: {type(op_type).__name__}", loc)
        if terms[i] is None or terms[i + 1] is None:
            raise PyanttError(
                "`None` can only be compared with `is`, `==` or `!=`", loc
            )
        left, right = promote_pair(terms[i], terms[i + 1], loc)
        # `xs[i] == v`: one Option side, one plain side — wrap the plain
        # side in `some` so the equation reads `get_elem? xs i ≡ some v`.
        if op in ("==", "!=") and (left.sort is Sort.OPTION) != (right.sort is Sort.OPTION):
            if left.sort is Sort.OPTION:
                right = Expr.some(right, loc=right.loc)
            else:
                left = Expr.some(left, loc=left.loc)
        sort = _operand_sort(left, right, loc)
        if not tys_compatible(left.ty, right.ty):
            raise PyanttError(
                f"cannot compare {left.ty.value} with {right.ty.value} in contract",
                loc,
            )
        if sort is Sort.FLOAT:
            # Float comparisons are Bool-valued (`lt`/`le`/`eq`/`ne`);
            # coerce each to a proposition.
            cmps.append(
                as_prop(
                    Expr(ExprKind.CMP, Sort.BOOL, value=op, children=(left, right), loc=loc, ty=Ty.BOOL),
                    ctx,
                )
            )
            continue
        if op in ("<", "<=", ">", ">="):
            if sort not in (Sort.INT, Sort.RAT):
                raise PyanttError(
                    f"operator {op} requires int or Fraction operands", loc
                )
            cmps.append(Expr(ExprKind.CMP, Sort.PROP, value=op, children=(left, right), loc=loc))
        else:  # == / !=
            cmps.append(Expr(ExprKind.CMP, Sort.PROP, value=op, children=(left, right), loc=loc))

    # chained comparisons `a < b < c` mean `a < b and b < c`
    acc = cmps[-1]
    for cmp_ in reversed(cmps[:-1]):
        acc = Expr(ExprKind.PAND, Sort.PROP, children=(cmp_, acc), loc=loc)
    return acc
