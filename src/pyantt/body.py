"""Function body compilation: Python statements -> IR terms.

Supported subset (everything else is rejected with a source location):

- assignments to plain names (``x = e``, ``x += e``, ``x: int = e``)
- ``return <expr>``
- ``if`` / ``elif`` / ``else`` with full Python assignment semantics:
  branch environments are merged with ``cond`` per variable
- ``for i in range(…)`` — bounded loops verified by generated recursive
  helpers (see `loops.py`); no break/continue/else/return/nesting
- ``pass``

Every path must end in ``return``. There is no ``while``, recursion,
attribute or subscript targets, ``try``, ``with``, walrus, or comprehensions.
Calls to other same-module ``@pyantt.contract`` functions are supported;
recursion, cross-module and uncontracted calls are rejected.
"""

from __future__ import annotations

import ast

from .contracts import FLOAT_ARITH_OPS, float_arith, power_expr, promote_pair
from .errors import Loc, PyanttError
from .ir import Expr, LoopHelper, Signature, Sort, Ty
from .loops import analyze_for

INT_BINOPS = {
    ast.Add: "+",
    ast.Sub: "-",
    ast.Mult: "*",
    ast.FloorDiv: "//",
    ast.Mod: "%",
    ast.Pow: "**",
}
AUG_OPS = {
    "Add": "+",
    "Sub": "-",
    "Mult": "*",
    "Div": "/",
    "FloorDiv": "//",
    "Mod": "%",
    "Pow": "**",
}
BOOL_BINOPS = {ast.And: "&&", ast.Or: "||"}
CMP_OPS = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "==", ast.NotEq: "!="}
ORDER_OPS = {"<", "<=", ">", ">="}


class _Seq:
    """Result of compiling a statement sequence: env, return term, coverage."""

    __slots__ = ("env", "term", "noreturn")

    def __init__(self, env: dict[str, Expr], term: Expr | None, noreturn: bool) -> None:
        self.env = env
        self.term = term
        self.noreturn = noreturn


class BodyCompiler:
    def __init__(
        self,
        params: dict[str, Ty],
        return_ty: Ty,
        symbols: dict[str, Signature] | None = None,
        self_name: str | None = None,
    ) -> None:
        self.return_ty = return_ty
        self.params = params
        self.symbols = symbols if symbols is not None else {}
        self.self_name = self_name
        self.possibly_unbound: set[str] = set()
        self.loop_helpers: list[LoopHelper] = []
        self.loop_locals: set[str] = set()  # names scoped to a completed loop

    # -- entry point ----------------------------------------------------

    def compile(self, body: list[ast.stmt]) -> Expr:
        base_env = {name: Expr.var(name, ty) for name, ty in self.params.items()}
        seq = self._seq(body, 0, base_env)
        if not seq.noreturn:
            loc = Loc.from_node(body[-1]) if body else None
            raise PyanttError(
                "missing return statement: every path through the function must return", loc
            )
        assert seq.term is not None
        return seq.term

    # -- statements -----------------------------------------------------

    def _seq(self, stmts: list[ast.stmt], i: int, env: dict[str, Expr]) -> _Seq:
        while i < len(stmts):
            stmt = stmts[i]
            if isinstance(stmt, ast.Assign):
                env = self._assign(stmt.targets, stmt.value, env)
                i += 1
            elif isinstance(stmt, ast.AnnAssign):
                env = self._ann_assign(stmt, env)
                i += 1
            elif isinstance(stmt, ast.AugAssign):
                env = self._aug_assign(stmt, env)
                i += 1
            elif isinstance(stmt, ast.Return):
                if stmt.value is None:
                    raise PyanttError(
                        "`return` without a value is not supported (None is not a PyAnTT type)",
                        Loc.from_node(stmt),
                    )
                term = self._value(stmt.value, env)
                if term.sort is not self.return_ty.sort:
                    raise PyanttError(
                        f"return type mismatch: expected {self.return_ty.value}, "
                        f"got {term.sort.value}",
                        Loc.from_node(stmt.value),
                    )
                return _Seq(env, term, True)
            elif isinstance(stmt, ast.If):
                return self._if(stmt, stmts, i, env)
            elif isinstance(stmt, ast.For):
                env = self._for(stmt, env)
                i += 1
            elif isinstance(stmt, ast.While):
                raise PyanttError(
                    "`while` loops are not supported (needs invariants — "
                    "Stage 1 manual proofs or a later roadmap stage)",
                    Loc.from_node(stmt),
                )
            elif isinstance(stmt, ast.Pass):
                i += 1
            elif (
                isinstance(stmt, ast.Expr)
                and isinstance(stmt.value, ast.Constant)
                and isinstance(stmt.value.value, str)
            ):
                i += 1  # docstring / bare string literal: no-op
            else:
                raise PyanttError(
                    f"unsupported statement: {type(stmt).__name__}", Loc.from_node(stmt)
                )
        return _Seq(env, None, False)

    def _assign(self, targets: list[ast.expr], value: ast.expr, env: dict[str, Expr]) -> dict[str, Expr]:
        if len(targets) != 1 or not isinstance(targets[0], ast.Name):
            raise PyanttError(
                "only assignment to a plain name is supported",
                Loc.from_node(targets[0] if targets else value),
            )
        name = targets[0].id
        new_env = env.copy()
        new_env[name] = self._value(value, env)
        self.possibly_unbound.discard(name)
        return new_env

    def _ann_assign(self, stmt: ast.AnnAssign, env: dict[str, Expr]) -> dict[str, Expr]:
        if not isinstance(stmt.target, ast.Name):
            raise PyanttError("annotated assignment only supports plain names", Loc.from_node(stmt))
        if stmt.value is None:
            raise PyanttError("declaration without assignment is not supported", Loc.from_node(stmt))
        return self._assign([stmt.target], stmt.value, env)

    def _aug_assign(self, stmt: ast.AugAssign, env: dict[str, Expr]) -> dict[str, Expr]:
        if not isinstance(stmt.target, ast.Name):
            raise PyanttError("augmented assignment only supports plain names", Loc.from_node(stmt))
        op = AUG_OPS.get(type(stmt.op).__name__)
        if op is None:
            raise PyanttError(f"unsupported augmented operator: {type(stmt.op).__name__}", Loc.from_node(stmt))
        name = stmt.target.id
        current = env.get(name)
        if current is None:
            if name in self.possibly_unbound:
                raise PyanttError(f"variable `{name}` may be unbound on some path", Loc.from_node(stmt))
            raise PyanttError(f"augmented assignment to undefined name `{name}`", Loc.from_node(stmt))
        rhs = self._value(stmt.value, env)
        if current.sort is Sort.FLOAT or rhs.sort is Sort.FLOAT:
            if op in ("**", "//", "%"):
                raise PyanttError(f"`{op}` is not supported on floats", Loc.from_node(stmt))
            combined = float_arith(op, current, rhs, Loc.from_node(stmt))
        else:
            if current.sort is not Sort.INT or rhs.sort is not Sort.INT:
                raise PyanttError("augmented arithmetic assignment requires integers", Loc.from_node(stmt))
            if op == "/":
                raise PyanttError(
                    "`/=` requires float operands (true division is not defined on int)",
                    Loc.from_node(stmt),
                )
            combined = power_expr(current, rhs, Loc.from_node(stmt)) if op == "**" else Expr(
                "binop", Sort.INT, value=op, children=(current, rhs), loc=Loc.from_node(stmt)
            )
        new_env = env.copy()
        new_env[name] = combined
        self.possibly_unbound.discard(name)
        return new_env

    def _if(self, stmt: ast.If, stmts: list[ast.stmt], i: int, env: dict[str, Expr]) -> _Seq:
        test = self._bool_test(stmt.test, env)
        res_t = self._seq(stmt.body, 0, env.copy())
        res_e = self._seq(stmt.orelse, 0, env.copy()) if stmt.orelse else _Seq(env.copy(), None, False)

        env_t, ret_t, nr_t = res_t.env, res_t.term, res_t.noreturn
        env_e, ret_e, nr_e = res_e.env, res_e.term, res_e.noreturn
        loc = Loc.from_node(stmt)

        if nr_t and nr_e:
            if i + 1 < len(stmts):
                raise PyanttError(
                    "unreachable statement after an `if` whose branches all return",
                    Loc.from_node(stmts[i + 1]),
                )
            return _Seq(env, Expr("ite", self.return_ty.sort, children=(test, ret_t, ret_e), loc=loc), True)

        # environment seen by the continuation
        if nr_t:
            kenv = env_e
        elif nr_e:
            kenv = env_t
        else:
            kenv = self._merge_envs(test, env_t, env_e, env)

        cont = self._seq(stmts, i + 1, kenv)

        def combine(then_term: Expr | None, else_term: Expr | None) -> Expr | None:
            if then_term is None or else_term is None:
                return None
            return Expr("ite", self.return_ty.sort, children=(test, then_term, else_term), loc=loc)

        if nr_t:
            return _Seq(cont.env, combine(ret_t, cont.term), cont.noreturn)
        if nr_e:
            return _Seq(cont.env, combine(cont.term, ret_e), cont.noreturn)
        return _Seq(cont.env, cont.term, cont.noreturn)

    def _merge_envs(
        self, test: Expr, env_t: dict[str, Expr], env_e: dict[str, Expr], base: dict[str, Expr]
    ) -> dict[str, Expr]:
        merged: dict[str, Expr] = {}
        maybe_unbound: set[str] = set()
        for name in env_t.keys() | env_e.keys():
            vt, ve = env_t.get(name), env_e.get(name)
            if vt is not None and ve is not None:
                if vt == ve:
                    merged[name] = vt
                else:
                    merged[name] = Expr("ite", vt.sort, children=(test, vt, ve), loc=test.loc)
            elif vt is not None:
                if name in base:
                    merged[name] = Expr("ite", vt.sort, children=(test, vt, base[name]), loc=test.loc)
                else:
                    maybe_unbound.add(name)
            else:
                if name in base:
                    merged[name] = Expr("ite", ve.sort, children=(test, base[name], ve), loc=test.loc)
                else:
                    maybe_unbound.add(name)
        self.possibly_unbound |= maybe_unbound
        for name in list(self.possibly_unbound):
            if name in merged:
                self.possibly_unbound.discard(name)
        return merged

    def _for(self, stmt: ast.For, env: dict[str, Expr]) -> dict[str, Expr]:
        """Compile a `for i in range(…)` loop to env entries — the loop's
        effect is projections of a generated helper call plus closed-form
        `cond`s for recomputed variables (`loops.py` does the analysis)."""
        outcome = analyze_for(self, stmt, env)
        if outcome.helper is not None:
            self.loop_helpers.append(outcome.helper)
        new_env = env.copy()
        for name, e in outcome.entries.items():
            new_env[name] = e
            self.possibly_unbound.discard(name)
        for name in outcome.scoped:
            new_env.pop(name, None)
            self.loop_locals.add(name)
        for name in outcome.fresh:
            self.possibly_unbound.add(name)
        return new_env

    # -- expressions ----------------------------------------------------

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

    def _value_in(self, node: ast.expr, env: dict[str, Expr]) -> Expr:
        loc = Loc.from_node(node)

        if isinstance(node, ast.Constant):
            if isinstance(node.value, (bool, int, float)):
                return Expr.const(node.value, loc=loc)
            raise PyanttError(
                f"unsupported constant {node.value!r} (only int, float and bool literals)", loc
            )

        if isinstance(node, ast.Name):
            return self._lookup(node.id, env, loc)

        if isinstance(node, ast.Attribute):
            raise PyanttError("attribute access is not supported", loc)

        if isinstance(node, ast.Call):
            return self._call(node, env)

        if isinstance(node, ast.BinOp):
            op_type = type(node.op)
            if op_type in INT_BINOPS or op_type is ast.Div:
                left = self._value(node.left, env)
                right = self._value(node.right, env)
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
                        "`/` requires float operands (true division is not defined on int)", loc
                    )
                for e in (left, right):
                    if e.sort is not Sort.INT:
                        raise PyanttError(f"operator {op} requires integer operands", loc)
                if op == "**":
                    return power_expr(left, right, loc)
                return Expr("binop", Sort.INT, value=op, children=(left, right), loc=loc)
            bop = BOOL_BINOPS.get(type(node.op))
            if bop is not None:
                left = self._value(node.left, env)
                right = self._value(node.right, env)
                for e in (left, right):
                    if e.sort is not Sort.BOOL:
                        raise PyanttError("`and`/`or` require boolean operands", loc)
                return Expr("binop", Sort.BOOL, value=bop, children=(left, right), loc=loc)
            if isinstance(node.op, (ast.BitAnd, ast.BitOr)):
                left = self._value(node.left, env)
                right = self._value(node.right, env)
                for e in (left, right):
                    if e.sort is not Sort.BOOL:
                        raise PyanttError("bitwise operators are only supported on bools", loc)
                return Expr(
                    "binop",
                    Sort.BOOL,
                    value="&&" if isinstance(node.op, ast.BitAnd) else "||",
                    children=(left, right),
                    loc=loc,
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
                acc = Expr("binop", Sort.BOOL, value=op, children=(t, acc), loc=loc)
            return acc

        if isinstance(node, ast.UnaryOp):
            if isinstance(node.op, ast.USub):
                operand = self._value(node.operand, env)
                if operand.sort is Sort.FLOAT:
                    if operand.kind == "const":
                        return Expr.const(-float(operand.value), loc=loc)
                    return Expr("neg", Sort.FLOAT, children=(operand,), loc=loc)
                if operand.sort is not Sort.INT:
                    raise PyanttError("unary minus requires an int or float", loc)
                if operand.kind == "const":
                    return Expr.const(-int(operand.value), loc=loc)
                return Expr("neg", Sort.INT, children=(operand,), loc=loc)
            if isinstance(node.op, ast.UAdd):
                return self._value(node.operand, env)
            if isinstance(node.op, ast.Not):
                operand = self._value(node.operand, env)
                if operand.sort is not Sort.BOOL:
                    raise PyanttError("`not` requires a boolean operand", loc)
                return Expr("not", Sort.BOOL, children=(operand,), loc=loc)
            raise PyanttError(f"unsupported unary operator: {type(node.op).__name__}", loc)

        if isinstance(node, ast.Compare):
            return self._compare(node, env)

        if isinstance(node, ast.IfExp):
            test = self._bool_test(node.test, env)
            then = self._value(node.body, env)
            otherwise = self._value(node.orelse, env)
            if then.sort is not otherwise.sort:
                raise PyanttError("if-expression branches must have the same type", loc)
            return Expr("ite", then.sort, children=(test, then, otherwise), loc=loc)

        raise PyanttError(f"unsupported expression: {type(node).__name__}", loc)

    def _call(self, node: ast.Call, env: dict[str, Expr]) -> Expr:
        """A call to another same-module @pyantt.contract function.

        The callee's signature (collected by the frontend's signature pass)
        fixes the arity, argument sorts and the result sort; the backend
        turns each call site into proof obligations (callee `requires`) and
        hypotheses (callee `ensures`) in the caller's spec.
        """
        loc = Loc.from_node(node)
        func = node.func
        if not isinstance(func, ast.Name):
            raise PyanttError(
                "only calls to same-module @pyantt.contract functions are supported",
                loc,
            )
        name = func.id
        if name == self.self_name:
            raise PyanttError(
                "recursion is not supported yet (roadmap Stage 5: @pr.decreases)", loc
            )
        sig = self.symbols.get(name)
        if sig is None:
            raise PyanttError(
                f"unknown function `{name}`: only same-module @pyantt.contract "
                "functions can be called",
                loc,
            )
        if node.keywords:
            raise PyanttError(f"keyword arguments are not supported (call to `{name}`)", loc)
        if any(isinstance(a, ast.Starred) for a in node.args):
            raise PyanttError(f"`*args` unpacking is not supported (call to `{name}`)", loc)
        if len(node.args) != len(sig.params):
            raise PyanttError(
                f"`{name}` takes {len(sig.params)} argument(s), got {len(node.args)}", loc
            )
        args: list[Expr] = []
        for arg_node, param in zip(node.args, sig.params):
            arg = self._value(arg_node, env)
            if arg.sort is not param.ty.sort:
                raise PyanttError(
                    f"argument `{param.name}` of `{name}` expects {param.ty.value}, "
                    f"got {arg.sort.value}",
                    Loc.from_node(arg_node),
                )
            args.append(arg)
        return Expr("call", sig.return_ty.sort, children=tuple(args), value=name, loc=loc)

    def _compare(self, node: ast.Compare, env: dict[str, Expr]) -> Expr:
        loc = Loc.from_node(node)
        operands = [node.left, *node.comparators]
        terms = [self._value(o, env) for o in operands]
        cmps = []
        for i, op_type in enumerate(node.ops):
            op = CMP_OPS.get(type(op_type))
            if op is None:
                raise PyanttError(f"unsupported comparison: {type(op_type).__name__}", loc)
            left, right = promote_pair(terms[i], terms[i + 1], loc)
            if left.sort is not right.sort:
                raise PyanttError("comparison operands must have the same type", loc)
            if left.sort is Sort.BOOL and op in ORDER_OPS:
                raise PyanttError("ordering comparisons are not supported on bools", loc)
            cmps.append(Expr("cmp", Sort.BOOL, value=op, children=(left, right), loc=loc))
        acc = cmps[-1]
        for c in reversed(cmps[:-1]):
            acc = Expr("binop", Sort.BOOL, value="&&", children=(c, acc), loc=loc)
        return acc

    def _bool_test(self, node: ast.expr, env: dict[str, Expr]) -> Expr:
        """A condition position: bool stays, int coerces via `!= 0`."""
        e = self._value(node, env)
        if e.sort is Sort.BOOL:
            return e
        if e.sort is Sort.INT:
            return Expr("cmp", Sort.BOOL, value="!=", children=(e, Expr.const(0, loc=e.loc)), loc=e.loc)
        if e.sort is Sort.FLOAT:
            return Expr(
                "cmp", Sort.BOOL, value="!=",
                children=(e, Expr.const(0.0, loc=e.loc)), loc=e.loc,
            )
        raise PyanttError("condition must be a bool, int or float", e.loc)
