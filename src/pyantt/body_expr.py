"""Expression lowering for function bodies: the `ast.expr` -> `Expr`
half of `BodyCompiler`, split out as `BodyExprMixin` — the `_term`
dispatcher, call sites, comparisons/`None` tests, and `_expect`'s
expected-type coercion (the implicit `some` wrap and the `bint`
boundary certificate). Statement-level lowering stays in `body`.
"""

from __future__ import annotations

import ast
import dataclasses

from .contracts import FLOAT_ARITH_OPS
from .contracts_numeric import (
    float_arith,
    fraction_literal,
    num_builtin,
    power_expr,
    promote_pair,
    rat_arith,
    rat_of,
    rat_power_expr,
)
from .contracts_types import (
    _fraction_attr,
    _fraction_name,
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
    CalleeRef,
    Expr,
    ExprKind,
    Signature,
    Sort,
    Ty,
    TyKind,
    dead_expr,
    tys_compatible,
)
from .list_loops import analyze_list_for

INT_BINOPS = {
    ast.Add: "+",
    ast.Sub: "-",
    ast.Mult: "*",
    ast.FloorDiv: "//",
    ast.Mod: "%",
    ast.Pow: "**",
}
BOOL_BINOPS = {ast.And: "&&", ast.Or: "||"}
CMP_OPS = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "==", ast.NotEq: "!="}
ORDER_OPS = {"<", "<=", ">", ">="}


class BodyExprMixin:


    def _lookup(self, name: str, env: dict[str, Expr], loc: Loc) -> Expr:
        if name in env:
            return env[name]
        if name in self.loop_locals:
            raise PyanttError(
                f"loop variable `{name}` is scoped to its loop — it cannot be used here",
                loc,
            )
        if name in self.possibly_unbound:
            raise PyanttError(f"variable `{name}` may be unbound on some path", loc)
        raise PyanttError(f"undefined name `{name}`", loc)

    def _value(self, node: ast.expr, env: dict[str, Expr]) -> Expr:
        return self._value_in(node, env)

    def _value_in(
        self,
        node: ast.expr,
        env: dict[str, Expr],
        expected: Ty | None = None,
        desc: str = "",
    ) -> Expr:
        """Compile an expression, then apply the expected type (if any).

        `expected` drives inference for `None`/`Some`/implicit `some`
        wrapping — see `_expect`. `desc` prefixes mismatch errors.
        """
        term = self._term(node, env, expected)
        return self._expect(term, expected, Loc.from_node(node), desc)

    def _expect(self, term: Expr, expected: Ty | None, loc: Loc, desc: str) -> Expr:
        """Apply an expected type to a produced term.

        A term whose `ty` equals `expected` passes through; a bare `none`
        of unknown element type is re-typed; a non-Optional term in an
        `Optional[T]` position is wrapped in `some` (the subset's implicit
        wrap — `return 5` in a `-> int | None` function means `Some 5`).
        A `bint` (`class U8(int)`) expected type takes any `ℤ` term —
        int↔bint interconvert freely since the bound certificate is
        re-verified at the boundary — with int *literals* range-checked
        eagerly (matching `tys_compatible`, the same applies
        elementwise to tuple/option/list positions). Everything else is
        a type error (or a sort check when `ty` is untracked).
        """
        if expected is None or term.ty == expected:
            return term
        ty = term.ty
        if expected.kind == TyKind.OPTION:
            if ty is not None and ty.kind == TyKind.OPTION:
                if not ty.args:
                    return Expr.none(expected, loc=term.loc)
                if not expected.args or tys_compatible(ty.args[0], expected.args[0]):
                    return dataclasses.replace(term, ty=expected)
            else:
                inner = expected.args[0] if expected.args else None
                if inner is None or ty is None:
                    if inner is not None and term.sort is not inner.sort:
                        raise PyanttError(
                            f"{desc}{expected.value}, got {term.sort.value}", loc
                        )
                    return Expr.some(term, ty=expected, loc=term.loc)
                # `return e` in `-> Optional[T]` — wrap after `e` is
                # applied to the payload's expected type (this is how
                # `return 5` in `-> U8 | None` range-checks the literal)
                return Expr.some(
                    self._expect(term, inner, loc, desc), ty=expected,
                    loc=term.loc,
                )
            raise PyanttError(
                f"{desc}{expected.value}, got {ty.value if ty else term.sort.value}",
                loc,
            )
        if expected.kind == TyKind.BINT:
            if term.sort is Sort.INT:
                lo, hi = expected.bounds
                if (
                    term.kind == ExprKind.CONST
                    and isinstance(term.value, int)
                    and not lo <= term.value < hi
                ):
                    raise PyanttError(
                        f"{desc}`{expected.value}` — the literal "
                        f"{term.value} is outside its range {lo}..<{hi}",
                        loc,
                    )
                return dataclasses.replace(term, ty=expected)
            raise PyanttError(
                f"{desc}{expected.value}, got "
                f"{ty.value if ty else term.sort.value}",
                loc,
            )
        if expected.kind == TyKind.LIST and ty is not None and ty.kind == TyKind.LIST:
            if (
                not ty.args
                or not expected.args
                or tys_compatible(ty.args[0], expected.args[0])
            ):
                if not ty.args and term.kind == ExprKind.LIST:
                    # bare `[]` takes its element type from the context
                    return Expr.list(term.children, ty=expected, loc=term.loc)
                return dataclasses.replace(term, ty=expected)
            raise PyanttError(f"{desc}{expected.value}, got {ty.value}", loc)
        if (
            expected.kind == TyKind.TUPLE
            and ty is not None
            and ty.kind == TyKind.TUPLE
            and tys_compatible(ty, expected)
        ):
            return dataclasses.replace(term, ty=expected)
        if ty is not None:
            if tys_compatible(ty, expected):
                # compatible-but-unequal types — `bint` widening to `int`
                # and friends — carry the expected type forward
                return dataclasses.replace(term, ty=expected)
            raise PyanttError(f"{desc}{expected.value}, got {ty.value}", loc)
        if term.sort is not expected.sort:
            raise PyanttError(
                f"{desc}{expected.value}, got {term.sort.value}", loc
            )
        return term

    def _term(self, node: ast.expr, env: dict[str, Expr], expected: Ty | None = None) -> Expr:
        loc = Loc.from_node(node)

        if isinstance(node, ast.Constant):
            if node.value is None:
                if expected is not None and expected.kind == TyKind.OPTION:
                    return Expr.none(expected, loc=loc)
                raise PyanttError(
                    "cannot infer the Optional type of bare `None` — annotate "
                    "(`x: Optional[T] = None`) or use it where a type is expected",
                    loc,
                )
            if isinstance(node.value, (bool, int, float)):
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
                f"unsupported constant {node.value!r} (only int, float, "
                "bool, str, bytes and None literals)", loc
            )

        if isinstance(node, ast.Name):
            return self._lookup(node.id, env, loc)

        if isinstance(node, ast.Attribute):
            return field_access(self._value(node.value, env), node.attr, loc)

        if isinstance(node, ast.Tuple):
            if len(node.elts) < 2:
                raise PyanttError("1-tuples are not supported", loc)
            elem_expected: tuple[Ty | None, ...] = (
                expected.args
                if expected is not None
                and expected.kind == TyKind.TUPLE
                and len(expected.args) == len(node.elts)
                else (None,) * len(node.elts)
            )
            children = tuple(
                self._value_in(e, env, elem_expected[i])
                for i, e in enumerate(node.elts)
            )
            return Expr.tuple(children, loc=loc)

        if isinstance(node, ast.List):
            elem_exp: Ty | None = (
                expected.args[0]
                if expected is not None and expected.kind == TyKind.LIST and expected.args
                else None
            )
            children = tuple(self._value_in(e, env, elem_exp) for e in node.elts)
            first = children[0] if children else None
            for c in children[1:]:
                if not tys_compatible(first.ty, c.ty):
                    raise PyanttError("list elements must have the same type", loc)
            return Expr.list(children, loc=loc)

        if isinstance(node, ast.Subscript):
            inner = self._value(node.value, env)
            if inner.ty is not None and inner.ty.listish:
                if isinstance(node.slice, ast.Slice):
                    return list_slice(
                        inner, node.slice,
                        lambda n: self._value(n, env), loc,
                    )
                raise PyanttError(
                    "indexing a list/str/bytes value is a proposition in "
                    "PyAnTT — `xs[i]` exists only in contracts; use "
                    "`xs[a:b]`/`xs[:b]`/`xs[a:]` slices, `match` "
                    "destructuring or `for x in xs`",
                    Loc.from_node(node.value),
                )
            if inner.ty is None or inner.ty.kind != TyKind.TUPLE:
                raise PyanttError(
                    "subscripts are only supported on tuple-typed values",
                    Loc.from_node(node.value),
                )
            return Expr.proj(inner, tuple_index(node.slice, inner.ty, loc), loc=loc)

        if isinstance(node, ast.Call):
            return self._call(node, env, expected)

        if isinstance(node, ast.BinOp):
            op_type = type(node.op)
            if op_type in INT_BINOPS or op_type is ast.Div:
                left = self._value(node.left, env)
                right = self._value(node.right, env)
                if left.sort is Sort.LIST or right.sort is Sort.LIST:
                    if op_type is not ast.Add:
                        raise PyanttError(
                            "only `+` (concatenation) is supported on lists "
                            "(no `*` repetition)",
                            loc,
                        )
                    if (
                        left.sort is not Sort.LIST
                        or right.sort is not Sort.LIST
                        or not tys_compatible(left.ty, right.ty)
                    ):
                        raise PyanttError(
                            "`+` on lists needs two lists of the same element type",
                            loc,
                        )
                    ty = left.ty if left.ty is not None and left.ty.args else right.ty
                    return Expr(ExprKind.APPEND, Sort.LIST, children=(left, right), loc=loc, ty=ty)
                if left.sort is Sort.RAT or right.sort is Sort.RAT:
                    if left.sort is Sort.FLOAT or right.sort is Sort.FLOAT:
                        raise PyanttError(
                            "cannot mix float and Fraction — Python's "
                            "float result has no faithful model here "
                            "(both are exact rationals; convert explicitly)",
                            loc,
                        )
                    if op_type in (ast.FloorDiv, ast.Mod):
                        raise PyanttError(
                            f"`{op_type.__name__}` is not supported on Fraction",
                            loc,
                        )
                    if op_type is ast.Pow:
                        return rat_power_expr(left, right, loc)
                    return rat_arith(FLOAT_ARITH_OPS[op_type], left, right, loc)
                if left.sort is Sort.FLOAT or right.sort is Sort.FLOAT:
                    if op_type is ast.Pow:
                        raise PyanttError(
                            "`**` is not supported on floats (CPython `pow` is not correctly rounded)",
                            loc,
                        )
                    if op_type in (ast.FloorDiv, ast.Mod):
                        raise PyanttError(f"`{op_type.__name__}` is not supported on floats", loc)
                    op = FLOAT_ARITH_OPS[op_type]
                    return float_arith(op, left, right, loc)
                op = INT_BINOPS.get(op_type)
                if op is None:
                    raise PyanttError(
                        "`/` requires float or Fraction operands (true division is not defined on int)", loc
                    )
                for e in (left, right):
                    if e.sort is not Sort.INT:
                        raise PyanttError(f"operator {op} requires integer operands", loc)
                if op == "**":
                    return power_expr(left, right, loc)
                return Expr(ExprKind.BINOP, Sort.INT, value=op, children=(left, right), loc=loc, ty=Ty.INT)
            bop = BOOL_BINOPS.get(type(node.op))
            if bop is not None:
                left = self._value(node.left, env)
                right = self._value(node.right, env)
                for e in (left, right):
                    if e.sort is not Sort.BOOL:
                        raise PyanttError("`and`/`or` require boolean operands", loc)
                return Expr(ExprKind.BINOP, Sort.BOOL, value=bop, children=(left, right), loc=loc, ty=Ty.BOOL)
            if isinstance(node.op, (ast.BitAnd, ast.BitOr)):
                left = self._value(node.left, env)
                right = self._value(node.right, env)
                for e in (left, right):
                    if e.sort is not Sort.BOOL:
                        raise PyanttError("bitwise operators are only supported on bools", loc)
                return Expr(
                    ExprKind.BINOP,
                    Sort.BOOL,
                    value="&&" if isinstance(node.op, ast.BitAnd) else "||",
                    children=(left, right),
                    loc=loc,
                    ty=Ty.BOOL,
                )
            raise PyanttError(f"unsupported operator: {type(node.op).__name__}", loc)

        if isinstance(node, ast.BoolOp):
            op = BOOL_BINOPS[type(node.op)]
            terms = []
            for v in node.values:
                e = self._value(v, env)
                if e.sort is not Sort.BOOL:
                    raise PyanttError("`and`/`or` require boolean operands", loc)
                terms.append(e)
            acc = terms[-1]
            for t in reversed(terms[:-1]):
                acc = Expr(ExprKind.BINOP, Sort.BOOL, value=op, children=(t, acc), loc=loc, ty=Ty.BOOL)
            return acc

        if isinstance(node, ast.UnaryOp):
            if isinstance(node.op, ast.USub):
                operand = self._value(node.operand, env)
                if operand.sort is Sort.FLOAT:
                    if operand.kind == ExprKind.CONST:
                        return Expr.const(-float(operand.value), loc=loc)
                    return Expr(ExprKind.NEG, Sort.FLOAT, children=(operand,), loc=loc, ty=operand.ty)
                if operand.sort is Sort.RAT:
                    return Expr(ExprKind.NEG, Sort.RAT, children=(operand,), loc=loc, ty=operand.ty)
                if operand.sort is not Sort.INT:
                    raise PyanttError("unary minus requires an int, float or Fraction", loc)
                if operand.kind == ExprKind.CONST:
                    return Expr.const(-int(operand.value), loc=loc)
                return Expr(ExprKind.NEG, Sort.INT, children=(operand,), loc=loc, ty=operand.ty)
            if isinstance(node.op, ast.UAdd):
                return self._value(node.operand, env)
            if isinstance(node.op, ast.Not):
                operand = self._value(node.operand, env)
                if operand.sort is not Sort.BOOL:
                    raise PyanttError("`not` requires a boolean operand", loc)
                return Expr(ExprKind.NOT, Sort.BOOL, children=(operand,), loc=loc, ty=Ty.BOOL)
            raise PyanttError(f"unsupported unary operator: {type(node.op).__name__}", loc)

        if isinstance(node, ast.Compare):
            return self._compare(node, env)

        if isinstance(node, ast.IfExp):
            test = self._bool_test(node.test, env)
            t_none = is_none_literal(node.body)
            e_none = is_none_literal(node.orelse)
            branch_expected: Ty | None = None
            if t_none != e_none:
                # `x if c else None` / `None if c else x` — the other side
                # fixes the Optional's element type.
                probe = self._value(node.orelse if t_none else node.body, env)
                if probe.ty is None:
                    raise PyanttError(
                        "cannot infer the Optional type of `None` here", loc
                    )
                branch_expected = (
                    probe.ty if probe.ty.kind == TyKind.OPTION else Ty.option(probe.ty)
                )
            elif expected is not None and expected.kind == TyKind.OPTION:
                branch_expected = expected
            then = self._value_in(node.body, env, branch_expected)
            otherwise = self._value_in(node.orelse, env, branch_expected)
            if then.sort is not otherwise.sort or not tys_compatible(then.ty, otherwise.ty):
                raise PyanttError("if-expression branches must have the same type", loc)
            return Expr(
                ExprKind.ITE, then.sort, children=(test, then, otherwise), loc=loc,
                ty=then.ty if then.ty == otherwise.ty else None,
            )

        if isinstance(node, ast.ListComp):
            return self._list_comp(node, env)

        if isinstance(node, ast.DictComp):
            raise PyanttError("dict comprehensions are not supported", loc)
        if isinstance(node, ast.SetComp):
            raise PyanttError("set comprehensions are not supported", loc)
        if isinstance(node, ast.GeneratorExp):
            raise PyanttError(
                "generator expressions are not supported in bodies — only "
                "`[e for x in xs]` list comprehensions",
                loc,
            )

        raise PyanttError(f"unsupported expression: {type(node).__name__}", loc)

    def _list_comp(self, node: ast.ListComp, env: dict[str, Expr]) -> Expr:
        """`[e for x in xs]` (with `if` filters) — desugared to a
        generated accumulator plus `for x in xs` + `append`;
        `analyze_list_for` does the verification work and the
        comprehension's value is the accumulator's `loopcall`.

        The generated acc name cannot collide with user code: python
        names already bound simply skip it (`_comp`, `__comp`, …).
        """
        loc = Loc.from_node(node)
        if len(node.generators) != 1:
            raise PyanttError(
                "comprehensions with multiple `for` clauses are not supported",
                loc,
            )
        gen = node.generators[0]
        if gen.is_async:
            raise PyanttError("`async for` comprehensions are not supported", loc)
        if (
            isinstance(gen.iter, ast.Call)
            and isinstance(gen.iter.func, ast.Name)
            and gen.iter.func.id == "range"
        ):
            raise PyanttError(
                "`range(…)` comprehensions are not supported — only "
                "iteration over `list[…]` values",
                Loc.from_node(gen.iter),
            )
        source = self._value(gen.iter, env)
        if source.sort is not Sort.LIST:
            raise PyanttError(
                "comprehensions are only supported over `list[…]` values",
                Loc.from_node(gen.iter),
            )
        acc = "_comp"
        while (
            acc in env or acc in self.loop_locals or acc in self.possibly_unbound
        ):
            acc = "_" + acc
        append_stmt: ast.stmt = ast.Expr(
            value=ast.Call(
                func=ast.Attribute(
                    value=ast.Name(id=acc, ctx=ast.Load()),
                    attr="append",
                    ctx=ast.Load(),
                ),
                args=[node.elt],
                keywords=[],
            )
        )
        body: list[ast.stmt] = [append_stmt]
        for cond in reversed(gen.ifs):
            body = [ast.If(test=cond, body=body, orelse=[])]
        for_stmt = ast.For(
            target=gen.target, iter=gen.iter, body=body, orelse=[],
            type_comment=None,
        )
        ast.fix_missing_locations(ast.copy_location(for_stmt, node))
        comp_env = dict(env)
        comp_env[acc] = Expr.list((), ty=Ty.list(), loc=loc)
        outcome = analyze_list_for(self, for_stmt, source, comp_env)
        if outcome.helper is not None:
            self.loop_helpers.append(outcome.helper)
        # Python scopes the comprehension variable to the comprehension:
        # an outer binding survives, an unbound one stays unbound.
        for name in outcome.scoped:
            if name not in env and name not in self.possibly_unbound:
                self.loop_locals.add(name)
        return outcome.entries[acc]

    def _call(self, node: ast.Call, env: dict[str, Expr], expected: Ty | None = None) -> Expr:
        """A call to another @pyantt.contract function in the checked
        package — or `Some(v)`, the subset's Option-injection surface.

        The callee's signature (collected by the frontend's signature pass)
        fixes the arity, argument sorts and the result sort; the backend
        turns each call site into proof obligations (callee `requires`) and
        hypotheses (callee `ensures`) in the caller's spec.
        """
        loc = Loc.from_node(node)
        func = node.func
        if isinstance(func, ast.Attribute):
            # `fractions.Fraction(...)` — the constructor of a type the
            # annotations table recognizes.
            if _fraction_attr(func, self.imports):
                return fraction_literal(
                    ast.unparse(func), node,
                    lambda a: self._value(a, env), loc,
                )
            if self.pkg is not None:
                mod = self.pkg.index.module_expr(func.value, self.imports)
                if mod is not None:
                    return self._module_call(mod, func.attr, node, env, loc)
                # leftmost name of the `a.b.c` chain — its import
                # binding explains the failure (`import os; os.path.join`)
                v = func.value
                while isinstance(v, ast.Attribute):
                    v = v.value
                b = self.imports.get(v.id) if isinstance(v, ast.Name) else None
                if b is not None and b.kind == ImportKind.OUTSIDE:
                    raise PyanttError(
                        f"`{v.id}` comes from `import {b.module}` — "
                        f"`{b.module}` is outside the checked root, so "
                        f"`{ast.unparse(func)}(...)` can't be verified",
                        loc,
                    )
            raise PyanttError(
                "only calls to @pyantt.contract functions in the checked "
                "package are supported — method calls and attribute calls "
                "on non-imported values (including "
                "`dataclasses.replace`/`fields`) are not",
                loc,
            )
        if not isinstance(func, ast.Name):
            raise PyanttError(
                "only calls to @pyantt.contract functions in the checked "
                "package are supported — method and attribute calls "
                "(including `dataclasses.replace`/`fields`) are not",
                loc,
            )
        name = func.id
        sig = self.symbols.get(name)
        if sig is not None:
            return self._contract_call(
                CalleeRef(self.module, name), sig, name, node, env, loc
            )
        binding = self.imports.get(name)
        if binding is not None:
            if _fraction_name(binding):
                return fraction_literal(
                    name, node, lambda a: self._value(a, env), loc
                )
            return self._bound_call(name, binding, node, env, loc)
        rec = self.records.get(name)
        if rec is not None:
            if isinstance(rec, str):
                raise PyanttError(rec, loc)
            if rec.kind == TyKind.BINT:
                # `U8(e)` — the bounded-int constructor narrows an int
                # term; a literal must already be in range.
                return bounded_literal(
                    name, rec, node.args, node.keywords,
                    lambda a, fty: self._value_in(
                        a, env, fty, desc=f"`{name}` expects "
                    ),
                    loc,
                )
            return record_literal(
                name, rec, node.args, node.keywords,
                lambda a, fty: self._value_in(
                    a, env, fty, desc=f"field of `{name}` expects "
                ),
                loc,
            )
        if name == "len":
            if len(node.args) != 1 or node.keywords or any(
                isinstance(a, ast.Starred) for a in node.args
            ):
                raise PyanttError("`len` takes exactly one argument", loc)
            inner = self._value(node.args[0], env)
            if inner.ty is not None and inner.ty.kind == TyKind.TUPLE:
                return Expr.const(len(inner.ty.args), loc=loc)
            if inner.sort is not Sort.LIST:
                raise PyanttError(
                    "`len` requires a list (or tuple) operand", loc
                )
            return Expr(ExprKind.LEN, Sort.INT, children=(inner,), loc=loc, ty=Ty.INT)
        if name == "isinstance":
            raise PyanttError(
                "`isinstance` is not supported — PyAnTT types are "
                "checked statically, and records are the only "
                "user-defined types",
                loc,
            )
        if name in ("abs", "min", "max"):
            if node.keywords or any(isinstance(a, ast.Starred) for a in node.args):
                raise PyanttError(
                    f"`{name}` takes positional arguments only", loc
                )
            return num_builtin(
                name, [self._value(a, env) for a in node.args], loc
            )
        if name != "Some":
            if name in self.defs:
                raise PyanttError(
                    f"`{name}` is not a @pyantt.contract function — only "
                    "contract functions compose in bodies",
                    loc,
                )
            raise PyanttError(
                f"unknown function `{name}`: only @pyantt.contract functions in "
                "the checked package can be called (plus `Some(v)`, `len(…)` and "
                "`abs`/`min`/`max`)",
                loc,
            )
        if len(node.args) != 1 or node.keywords or any(
            isinstance(a, ast.Starred) for a in node.args
        ):
            raise PyanttError("`Some` takes exactly one argument", loc)
        inner_expected = (
            expected.args[0]
            if expected is not None and expected.kind == TyKind.OPTION and expected.args
            else None
        )
        inner = self._value_in(node.args[0], env, inner_expected)
        return Expr.some(
            inner,
            ty=expected if expected is not None and expected.kind == TyKind.OPTION else None,
            loc=loc,
        )

    def _bound_call(
        self, name: str, binding: Import, node: ast.Call, env: dict[str, Expr], loc: Loc
    ) -> Expr:
        """`name(...)` where `name` was bound by `import`/`from … import`."""
        if binding.kind == ImportKind.OUTSIDE:
            raise PyanttError(
                f"`{name}` comes from `import {binding.module}` — "
                f"`{binding.module}` is outside the checked root, so the "
                "call can't be verified",
                loc,
            )
        if binding.kind == ImportKind.MODULE:
            raise PyanttError(
                f"`{name}` is the imported module `{binding.module}` — "
                f"modules aren't callable; call a function on it: "
                f"`{name}.<fn>(...)`",
                loc,
            )
        return self._symbol_call(binding.module, binding.attr, name, node, env, loc)

    def _module_call(
        self, mod: str, attr: str, node: ast.Call, env: dict[str, Expr], loc: Loc
    ) -> Expr:
        """`mod.attr(...)` where `mod` resolves to a checked module."""
        return self._symbol_call(mod, attr, f"{mod}.{attr}", node, env, loc)

    def _symbol_call(
        self, mod: str, attr: str, display: str, node: ast.Call,
        env: dict[str, Expr], loc: Loc,
    ) -> Expr:
        """A call to `attr` of module `mod` — contract function, record
        constructor, or a clear rejection for the other symbol kinds."""
        kind, payload = self.pkg.resolve_symbol(mod, attr)
        if kind == SymbolKind.FN:
            ref, sig = payload
            return self._contract_call(ref, sig, display, node, env, loc)
        if kind == SymbolKind.RECORD:
            if payload.kind == TyKind.BINT:
                return bounded_literal(
                    display, payload, node.args, node.keywords,
                    lambda a, fty: self._value_in(
                        a, env, fty, desc=f"`{display}` expects "
                    ),
                    loc,
                )
            return record_literal(
                display, payload, node.args, node.keywords,
                lambda a, fty: self._value_in(
                    a, env, fty, desc=f"field of `{display}` expects "
                ),
                loc,
            )
        if kind == SymbolKind.BADRECORD:
            raise PyanttError(payload, loc)
        if kind == SymbolKind.SPEC:
            raise PyanttError(
                f"`{display}` is a @pa.spec/@pa.lemma proposition — it "
                "applies inside contracts, not bodies",
                loc,
            )
        if kind == SymbolKind.MODULE:
            raise PyanttError(
                f"`{display}` is a module — modules aren't callable", loc
            )
        if kind == SymbolKind.NONCONTRACT:
            raise PyanttError(
                f"`{display}` is not a @pyantt.contract function — only "
                "contract functions compose across modules",
                loc,
            )
        if kind == SymbolKind.OUTSIDE:
            raise PyanttError(
                f"`{display}` comes from `import {payload}` — "
                f"`{payload}` is outside the checked root, so the "
                "call can't be verified",
                loc,
            )
        raise PyanttError(f"module `{mod}` has no `{attr}`", loc)

    def _contract_call(
        self, ref: CalleeRef, sig: Signature, display: str,
        node: ast.Call, env: dict[str, Expr], loc: Loc,
    ) -> Expr:
        """Arity/sort-check a contract call and emit the `call` node."""
        if (
            ref.name == self.self_name
            and ref.module == self.module
            and not self.allow_recursion
        ):
            raise PyanttError(
                "recursion needs a decreasing measure — pass "
                "`decreases=pa.var.<param>` to @pyantt.contract "
                "(an int-sorted expression over the parameters)",
                loc,
            )
        if node.keywords:
            raise PyanttError(
                f"keyword arguments are not supported (call to `{display}`)", loc
            )
        if any(isinstance(a, ast.Starred) for a in node.args):
            raise PyanttError(
                f"`*args` unpacking is not supported (call to `{display}`)", loc
            )
        if len(node.args) != len(sig.params):
            raise PyanttError(
                f"`{display}` takes {len(sig.params)} argument(s), "
                f"got {len(node.args)}",
                loc,
            )
        args: list[Expr] = []
        for arg_node, param in zip(node.args, sig.params):
            arg = self._value_in(
                arg_node, env, param.ty,
                desc=f"argument `{param.name}` of `{display}` expects ",
            )
            if arg.sort is not param.ty.sort or not tys_compatible(arg.ty, param.ty):
                raise PyanttError(
                    f"argument `{param.name}` of `{display}` expects {param.ty.value}, "
                    f"got {arg.ty.value if arg.ty else arg.sort.value}",
                    Loc.from_node(arg_node),
                )
            args.append(arg)
        return Expr(
            ExprKind.CALL, sig.return_ty.sort, children=tuple(args), value=ref,
            loc=loc, ty=sig.return_ty,
        )

    def _none_test(self, left: ast.expr, right: ast.expr, negated: bool, env: dict[str, Expr], loc: Loc) -> Expr:
        """`x is [not] None` (and `x ==/!= None`) -> `isnone` Bool node."""
        if is_none_literal(left) and is_none_literal(right):
            raise PyanttError("a `None`-to-`None` comparison is not supported", loc)
        if not (is_none_literal(left) or is_none_literal(right)):
            raise PyanttError(
                "`is` / `is not` are only supported against `None`", loc
            )
        operand = right if is_none_literal(left) else left
        e = self._value(operand, env)
        if e.sort is not Sort.OPTION:
            raise PyanttError(
                "`is None` / `== None` need an Optional-typed operand", loc
            )
        return Expr.isnone(e, negated, loc=loc)

    def _eq_decider(self, left: Expr, right: Expr, loc: Loc) -> Expr:
        """A Bool-valued structural `==` for tuples and Optionals.

        Tuples compare componentwise (`&&` over `.j` projections);
        Optionals compare `none`/`some` shapes and then payloads via
        `get_or` with a dead default (only read under `some` guards).
        Both recurse — `Optional[tuple[int, int]]` works. Lists have no
        decider: element equality is type-dependent, so they stay
        rejected (contracts' `≡` remains the list-equality surface).
        """
        if left.sort is Sort.LIST:
            raise PyanttError(
                "== / != on lists is not supported in bodies (list "
                "equality needs a per-element-type decider) — `len` "
                "comparisons and contracts' `≡` are available",
                loc,
            )
        ty = left.ty if left.ty is not None and left.ty.args else right.ty
        if left.sort is Sort.TUPLE:
            if ty is None or ty.kind != TyKind.TUPLE:
                raise PyanttError(
                    "cannot decide `==` on a tuple of unknown arity", loc
                )
            parts = [
                self._eq_decider(
                    Expr.proj(left, i, loc=loc),
                    Expr.proj(right, i, loc=loc),
                    loc,
                )
                for i in range(len(ty.args))
            ]
            acc = parts[-1]
            for p in reversed(parts[:-1]):
                acc = Expr(
                    ExprKind.BINOP, Sort.BOOL, value="&&", children=(p, acc),
                    loc=loc, ty=Ty.BOOL,
                )
            return acc
        if left.sort is Sort.RECORD:
            # `dataclass` generates `__eq__` — fieldwise equality, same
            # shape as the tuple decider but with named projections.
            if ty is None or ty.kind != TyKind.RECORD:
                raise PyanttError(
                    "cannot decide `==` on a record of unknown type", loc
                )
            parts = [
                self._eq_decider(
                    Expr.attr(left, f, loc=loc),
                    Expr.attr(right, f, loc=loc),
                    loc,
                )
                for f in ty.fields
            ]
            acc = parts[-1]
            for p in reversed(parts[:-1]):
                acc = Expr(
                    ExprKind.BINOP, Sort.BOOL, value="&&", children=(p, acc),
                    loc=loc, ty=Ty.BOOL,
                )
            return acc
        if left.sort is Sort.OPTION:
            if ty is None or ty.kind != TyKind.OPTION or not ty.args:
                raise PyanttError(
                    "cannot decide `==` on `Optional[?]` — the element "
                    "type is unknown",
                    loc,
                )
            elem = ty.args[0]
            pay_l = Expr(
                ExprKind.OGET, elem.sort, children=(left, dead_expr(elem)),
                loc=loc, ty=elem,
            )
            pay_r = Expr(
                ExprKind.OGET, elem.sort, children=(right, dead_expr(elem)),
                loc=loc, ty=elem,
            )
            both_none = Expr(
                ExprKind.BINOP, Sort.BOOL, value="&&",
                children=(
                    Expr.isnone(left, False, loc=loc),
                    Expr.isnone(right, False, loc=loc),
                ),
                loc=loc, ty=Ty.BOOL,
            )
            both_some = Expr(
                ExprKind.BINOP, Sort.BOOL, value="&&",
                children=(
                    Expr.isnone(left, True, loc=loc),
                    Expr(
                        ExprKind.BINOP, Sort.BOOL, value="&&",
                        children=(
                            Expr.isnone(right, True, loc=loc),
                            self._eq_decider(pay_l, pay_r, loc),
                        ),
                        loc=loc, ty=Ty.BOOL,
                    ),
                ),
                loc=loc, ty=Ty.BOOL,
            )
            return Expr(
                ExprKind.BINOP, Sort.BOOL, value="||", children=(both_none, both_some),
                loc=loc, ty=Ty.BOOL,
            )
        return Expr(
            ExprKind.CMP, Sort.BOOL, value="==", children=(left, right),
            loc=loc, ty=Ty.BOOL,
        )

    def _compare(self, node: ast.Compare, env: dict[str, Expr]) -> Expr:
        loc = Loc.from_node(node)
        operands = [node.left, *node.comparators]
        terms = [None if is_none_literal(o) else self._value(o, env) for o in operands]
        cmps = []
        for i, op_type in enumerate(node.ops):
            if isinstance(op_type, (ast.Is, ast.IsNot)):
                cmps.append(
                    self._none_test(
                        operands[i], operands[i + 1],
                        negated=isinstance(op_type, ast.IsNot),
                        env=env, loc=loc,
                    )
                )
                continue
            if (
                isinstance(op_type, (ast.Eq, ast.NotEq))
                and (terms[i] is None or terms[i + 1] is None)
            ):
                cmps.append(
                    self._none_test(
                        operands[i], operands[i + 1],
                        negated=isinstance(op_type, ast.NotEq),
                        env=env, loc=loc,
                    )
                )
                continue
            op = CMP_OPS.get(type(op_type))
            if op is None:
                raise PyanttError(f"unsupported comparison: {type(op_type).__name__}", loc)
            if terms[i] is None or terms[i + 1] is None:
                raise PyanttError(
                    "`None` can only be compared with `is`, `==` or `!=`", loc
                )
            left, right = promote_pair(terms[i], terms[i + 1], loc)
            if left.sort is not right.sort:
                raise PyanttError("comparison operands must have the same type", loc)
            if not tys_compatible(left.ty, right.ty):
                raise PyanttError(
                    f"comparison operands must have the same type "
                    f"({left.ty.value} vs {right.ty.value})",
                    loc,
                )
            if left.sort is Sort.BOOL and op in ORDER_OPS:
                raise PyanttError("ordering comparisons are not supported on bools", loc)
            if left.sort in (Sort.TUPLE, Sort.OPTION, Sort.LIST, Sort.RECORD):
                if op in ORDER_OPS:
                    raise PyanttError(
                        "ordering comparisons are not supported on tuples, "
                        "records, Optionals and lists",
                        loc,
                    )
                dec = self._eq_decider(left, right, loc)
                if op == "!=":
                    dec = Expr(ExprKind.NOT, Sort.BOOL, children=(dec,), loc=loc, ty=Ty.BOOL)
                cmps.append(dec)
                continue
            cmps.append(Expr(ExprKind.CMP, Sort.BOOL, value=op, children=(left, right), loc=loc, ty=Ty.BOOL))
        acc = cmps[-1]
        for c in reversed(cmps[:-1]):
            acc = Expr(ExprKind.BINOP, Sort.BOOL, value="&&", children=(c, acc), loc=loc, ty=Ty.BOOL)
        return acc

    def _bool_test(self, node: ast.expr, env: dict[str, Expr]) -> Expr:
        """A condition position: bool stays, int/float coerce via `!= 0`."""
        e = self._value(node, env)
        if e.sort is Sort.BOOL:
            return e
        if e.sort is Sort.INT:
            return Expr(ExprKind.CMP, Sort.BOOL, value="!=", children=(e, Expr.const(0, loc=e.loc)), loc=e.loc, ty=Ty.BOOL)
        if e.sort is Sort.FLOAT:
            return Expr(
                ExprKind.CMP, Sort.BOOL, value="!=",
                children=(e, Expr.const(0.0, loc=e.loc)), loc=e.loc, ty=Ty.BOOL,
            )
        if e.sort is Sort.RAT:
            return Expr(
                ExprKind.CMP, Sort.BOOL, value="!=",
                children=(e, rat_of(Expr.const(0, loc=e.loc))), loc=e.loc, ty=Ty.BOOL,
            )
        raise PyanttError(
            "condition must be a bool, int, float or Fraction "
            "(use `x is None` / `x is not None` for Optional values)",
            e.loc,
        )
