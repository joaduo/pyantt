"""Function body compilation: Python statements -> IR terms.

Supported subset (everything else is rejected with a source location):

- assignments to plain names (``x = e``, ``x += e``, ``x: int = e``)
- ``return <expr>``
- ``if`` / ``elif`` / ``else`` with full Python assignment semantics:
  branch environments are merged with ``cond`` per variable
- ``for i in range(…)`` — bounded loops verified by generated recursive
  helpers (see `loops.py`); no break/continue/else/return/nesting
- ``for x in xs`` — iteration over ``list[T]`` via spine recursion
- ``xs.append(v)`` — the pure reading ``xs = xs + [v]`` (also under
  ``if`` and inside ``for x in xs`` list loops, where it is an
  accumulator delta)
- list comprehensions ``[e for x in xs]`` (single generator, optional
  ``if`` filters) — desugared to a ``for x in xs`` + ``append`` loop
- ``raise <exc>`` in an ``-> Optional[T]`` function — lowers to ``none``
  (the exception is discarded)
- ``assert cond`` — a proof obligation discharged by a generated
  ``f_assert_i`` declaration (the optional message is ignored)
- ``while cond`` — when the contract names it: ``invariants={label:
  <prop>}`` and ``measure=<int expr>`` on ``@pyantt.contract`` (labels
  match ``while`` statements in source order; the dict-measure form
  ``measure={label: <expr>}`` handles several loops). No nesting,
  ``break``/``continue``/``return``/``for``/``assert``/calls inside
- ``pass``

Every path must end in ``return`` or ``raise``. There is no ``while``
without invariants, attribute or
subscript targets, ``try``, ``with``, walrus, or dict/set comprehensions.
Calls to other ``@pyantt.contract`` functions in the checked package are
supported — same-module, ``mod.f(...)`` through an import, or ``f(...)``
through ``from mod import f``; uncontracted calls are rejected.
Self-recursion needs a ``decreases=`` measure on the contract (see
`frontend.py`).
"""

from __future__ import annotations

import ast
import dataclasses

from .contracts import FLOAT_ARITH_OPS, _translate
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
    ContractContext,
    _fraction_attr,
    _fraction_name,
    annotation_ty,
    bounded_literal,
    field_access,
    is_none_literal,
    list_slice,
    record_literal,
    translate_contract,
    tuple_index,
)
from .errors import Loc, PyanttError
from .imports import Import, ImportKind, SymbolKind
from .ir import (
    CalleeRef,
    Expr,
    ExprKind,
    ListLoopHelper,
    LoopHelper,
    Signature,
    Sort,
    Ty,
    TyKind,
    WhileLoopHelper,
    dead_expr,
    tys_compatible,
    ty_of_sort,
)
from .loops import analyze_for, analyze_list_for, append_call
from .warnings import RAISE_NONE_MSG, Warn, silent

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
    """Result of compiling a statement sequence: env, return term, coverage.

    `term` is the sequence's return term when `noreturn` (every path
    returns or raises). A non-noreturn sequence may still return on
    *some* paths — then `term` is a template containing `hole` markers
    where the enclosing block's continuation term goes (`if c: return …`
    without `else` returns `c`-conditionally); `term=None` means no path
    returns. `hole` nodes are always substituted before a term becomes
    complete (`noreturn`) — they never reach the backend.
    """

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
        allow_recursion: bool = False,
        while_specs: list[tuple[str, ast.expr, ast.expr | None]] | None = None,
        contract_kwargs: dict | None = None,
        records: "dict[str, Ty | str] | None" = None,
        imports: "dict[str, Import] | None" = None,
        module: str = "",
        defs: set[str] | None = None,
        pkg=None,
        warn: Warn | None = None,
    ) -> None:
        self.return_ty = return_ty
        self.params = params
        # User record classes (NamedTuple/frozen dataclass): name -> Ty
        # (usable) or rejection message (unusable).
        self.records = records if records is not None else {}
        self.symbols = symbols if symbols is not None else {}
        self.self_name = self_name
        self.allow_recursion = allow_recursion
        # Import bindings (`mod`/`f` names) and the package resolver for
        # cross-module calls; `module` is this function's own module name.
        self.imports = imports if imports is not None else {}
        self.module = module
        # the module's own top-level names (diagnostics — a known but
        # uncontracted def gets a better message than "unknown function")
        self.defs = defs if defs is not None else set()
        self.pkg = pkg
        # semantic-delta warnings collected during lowering (§3.3)
        self.warn: Warn = warn if warn is not None else silent
        # `while` annotations in source order: (label, invariant AST,
        # measure AST|None) — one entry consumed per `while` statement.
        self.while_specs = list(while_specs or ())
        # ContractContext kwargs (module/var aliases, specs, base_dir, …)
        # for translating `while` invariants and measures.
        self.contract_kwargs = contract_kwargs if contract_kwargs is not None else {}
        self.while_index = 0  # how many `while` statements compiled so far
        self._while_depth = 0  # >0 inside a `while` body (nesting rejected)
        self.possibly_unbound: set[str] = set()
        self.loop_helpers: list[LoopHelper | ListLoopHelper | WhileLoopHelper] = []
        self.loop_locals: set[str] = set()  # names scoped to a completed loop
        # `assert` obligations: (cond, enclosing `ite` path conditions)
        self.asserts: list[tuple[Expr, tuple[tuple[Expr, bool], ...]]] = []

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

    def _seq(
        self,
        stmts: list[ast.stmt],
        i: int,
        env: dict[str, Expr],
        path: tuple[tuple[Expr, bool], ...] = (),
    ) -> _Seq:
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
                term = self._value_in(
                    stmt.value, env, self.return_ty,
                    desc="return type mismatch: expected ",
                )
                if term.sort is not self.return_ty.sort:
                    raise PyanttError(
                        f"return type mismatch: expected {self.return_ty.value}, "
                        f"got {term.sort.value}",
                        Loc.from_node(stmt.value),
                    )
                return _Seq(env, term, True)
            elif isinstance(stmt, ast.If):
                return self._if(stmt, stmts, i, env, path)
            elif isinstance(stmt, ast.Assert):
                cond = self._bool_test(stmt.test, env)
                # `assert cond, msg` — the message is failure-time output
                # with no verification content; it is ignored.
                self.asserts.append((cond, path))
                i += 1
            elif isinstance(stmt, ast.For):
                env = self._for(stmt, env)
                i += 1
            elif isinstance(stmt, ast.Match):
                return self._match(stmt, stmts, i, env, path)
            elif isinstance(stmt, ast.While):
                env = self._while(stmt, env)
                i += 1
            elif isinstance(stmt, ast.Raise):
                return self._raise(stmt, env)
            elif isinstance(stmt, ast.Pass):
                i += 1
            elif isinstance(stmt, ast.Expr):
                if (
                    isinstance(stmt.value, ast.Constant)
                    and isinstance(stmt.value.value, str)
                ):
                    i += 1  # docstring / bare string literal: no-op
                elif append_call(stmt.value) is not None:
                    env = self._append_stmt(stmt, env)
                    i += 1
                else:
                    raise PyanttError(
                        "unsupported expression statement — only "
                        "`<list>.append(v)` is allowed as a bare call",
                        Loc.from_node(stmt),
                    )
            else:
                raise PyanttError(
                    f"unsupported statement: {type(stmt).__name__}", Loc.from_node(stmt)
                )
        return _Seq(env, None, False)

    def _assign(self, targets: list[ast.expr], value: ast.expr, env: dict[str, Expr]) -> dict[str, Expr]:
        if len(targets) != 1:
            raise PyanttError(
                "only a single assignment target is supported",
                Loc.from_node(targets[0] if targets else value),
            )
        target = targets[0]
        if isinstance(target, ast.Name):
            new_env = env.copy()
            new_env[target.id] = self._value(value, env)
            self.possibly_unbound.discard(target.id)
            return new_env
        if isinstance(target, (ast.Tuple, ast.List)):
            new_env = env.copy()
            self._unpack_target(target, self._value(value, env), new_env)
            return new_env
        raise PyanttError(
            "only assignment to a plain name or tuple unpacking is supported",
            Loc.from_node(target),
        )

    def _unpack_target(self, target: ast.expr, term: Expr, new_env: dict[str, Expr]) -> None:
        """`a, b = f()` / `a, b = (e1, e2)` — bind each name to a `.j`
        projection of the right-hand tuple. Nested targets recurse."""
        loc = Loc.from_node(target)
        if term.ty is None or term.ty.kind != TyKind.TUPLE:
            raise PyanttError(
                "tuple unpacking requires a value of tuple type "
                "(a tuple literal or a call returning `tuple[…]`)",
                loc,
            )
        elts = target.elts  # type: ignore[union-attr]
        if len(elts) != len(term.ty.args):
            raise PyanttError(
                f"cannot unpack {len(term.ty.args)} values into {len(elts)} names",
                loc,
            )
        for j, elt in enumerate(elts):
            piece = Expr.proj(term, j, loc=Loc.from_node(elt))
            if isinstance(elt, ast.Name):
                new_env[elt.id] = piece
                self.possibly_unbound.discard(elt.id)
            elif isinstance(elt, (ast.Tuple, ast.List)):
                self._unpack_target(elt, piece, new_env)
            else:
                raise PyanttError(
                    "only names (and nested tuples) are supported in unpacking targets",
                    Loc.from_node(elt),
                )

    def _ann_assign(self, stmt: ast.AnnAssign, env: dict[str, Expr]) -> dict[str, Expr]:
        if not isinstance(stmt.target, ast.Name):
            raise PyanttError("annotated assignment only supports plain names", Loc.from_node(stmt))
        if stmt.value is None:
            raise PyanttError("declaration without assignment is not supported", Loc.from_node(stmt))
        declared = annotation_ty(
            stmt.annotation,
            f"variable `{stmt.target.id}`",
            Loc.from_node(stmt.annotation),
            self.records,
            self.imports,
            self.pkg,
            warn=self.warn,
        )
        term = self._value_in(
            stmt.value, env, declared,
            desc=f"variable `{stmt.target.id}` is annotated ",
        )
        new_env = env.copy()
        new_env[stmt.target.id] = term
        self.possibly_unbound.discard(stmt.target.id)
        return new_env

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
        if current.sort is Sort.LIST:
            if op != "+":
                raise PyanttError(
                    "only `+=` (concatenation) is supported on lists",
                    Loc.from_node(stmt),
                )
            if rhs.sort is not Sort.LIST or not tys_compatible(current.ty, rhs.ty):
                raise PyanttError(
                    f"`+=` needs a list of the same element type "
                    f"(got {rhs.ty.value if rhs.ty else rhs.sort.value})",
                    Loc.from_node(stmt),
                )
            combined = Expr(
                ExprKind.APPEND, Sort.LIST, children=(current, rhs),
                loc=Loc.from_node(stmt), ty=current.ty if current.ty.args else rhs.ty,
            )
            new_env = env.copy()
            new_env[name] = combined
            self.possibly_unbound.discard(name)
            return new_env
        if current.sort is Sort.RAT or rhs.sort is Sort.RAT:
            if current.sort is Sort.FLOAT or rhs.sort is Sort.FLOAT:
                raise PyanttError(
                    "cannot mix float and Fraction — Python's float "
                    "result has no faithful model here",
                    Loc.from_node(stmt),
                )
            if op in ("//", "%"):
                raise PyanttError(
                    f"`{op}=` is not supported on Fraction", Loc.from_node(stmt)
                )
            if op == "**":
                combined = rat_power_expr(current, rhs, Loc.from_node(stmt))
            else:
                combined = rat_arith(op, current, rhs, Loc.from_node(stmt))
        elif current.sort is Sort.FLOAT or rhs.sort is Sort.FLOAT:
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
                ExprKind.BINOP, Sort.INT, value=op, children=(current, rhs), loc=Loc.from_node(stmt), ty=Ty.INT
            )
        new_env = env.copy()
        new_env[name] = combined
        self.possibly_unbound.discard(name)
        return new_env

    def _append_stmt(self, stmt: ast.Expr, env: dict[str, Expr]) -> dict[str, Expr]:
        """`xs.append(v)` — the pure reading `xs = xs + [v]`: lists are
        immutable values, so the method-call surface is sugar for
        rebinding (the caller's `xs` is not mutated)."""
        loc = Loc.from_node(stmt)
        ref = append_call(stmt.value)
        assert ref is not None
        name, call = ref
        if len(call.args) != 1 or call.keywords or any(
            isinstance(a, ast.Starred) for a in call.args
        ):
            raise PyanttError(
                "`append` takes exactly one positional argument", loc
            )
        cur = env.get(name)
        if cur is None:
            if name in self.possibly_unbound:
                raise PyanttError(
                    f"variable `{name}` may be unbound on some path", loc
                )
            raise PyanttError(f"`append` on undefined name `{name}`", loc)
        if cur.ty is not None and cur.ty.kind in (TyKind.STR, TyKind.BYTES):
            raise PyanttError(
                f"`{name}.append(…)` — `{cur.ty.value}` has no `append` "
                f"method (use `{name} += <other {cur.ty.value}>` to "
                "concatenate)",
                loc,
            )
        if cur.sort is not Sort.LIST:
            raise PyanttError(
                f"`{name}.append(…)` needs a list target — `{name}` is "
                f"{cur.ty.value if cur.ty else cur.sort.value}",
                loc,
            )
        elem_ty = cur.ty.args[0] if cur.ty is not None and cur.ty.args else None
        arg = self._value_in(
            call.args[0], env, elem_ty,
            desc=f"`{name}.append(…)` expects an element of type ",
        )
        item = Expr.list((arg,), ty=Ty.list(arg.ty or elem_ty), loc=loc)
        new_env = env.copy()
        new_env[name] = Expr(
            ExprKind.APPEND, Sort.LIST, children=(cur, item), loc=loc,
            ty=cur.ty if cur.ty is not None and cur.ty.args else item.ty,
        )
        self.possibly_unbound.discard(name)
        return new_env

    def _raise(self, stmt: ast.Raise, env: dict[str, Expr]) -> _Seq:
        """`raise <exc>` inside an `-> Optional[T]` function lowers to
        `none` — the exception value is discarded (the subset has no
        exception clauses; `try`/`except` stay rejected)."""
        loc = Loc.from_node(stmt)
        if self.return_ty.kind != TyKind.OPTION:
            raise PyanttError(
                "`raise` is only supported in functions returning "
                "`Optional[…]`/`T | None`, where it lowers to `none` — "
                "other functions cannot raise",
                loc,
            )
        self.warn(loc, "raise-none", RAISE_NONE_MSG)
        return _Seq(env, Expr.none(self.return_ty, loc=loc), True)

    def _if(
        self,
        stmt: ast.If,
        stmts: list[ast.stmt],
        i: int,
        env: dict[str, Expr],
        path: tuple[tuple[Expr, bool], ...],
    ) -> _Seq:
        test = self._bool_test(stmt.test, env)
        res_t = self._seq(stmt.body, 0, env.copy(), (*path, (test, True)))
        res_e = (
            self._seq(stmt.orelse, 0, env.copy(), (*path, (test, False)))
            if stmt.orelse
            else _Seq(env.copy(), None, False)
        )

        env_t, ret_t, nr_t = res_t.env, res_t.term, res_t.noreturn
        env_e, ret_e, nr_e = res_e.env, res_e.term, res_e.noreturn
        loc = Loc.from_node(stmt)

        if nr_t and nr_e:
            if i + 1 < len(stmts):
                raise PyanttError(
                    "unreachable statement after an `if` whose branches all return",
                    Loc.from_node(stmts[i + 1]),
                )
            return _Seq(env, Expr(ExprKind.ITE, self.return_ty.sort, children=(test, ret_t, ret_e), loc=loc, ty=self.return_ty), True)

        # environment seen by the continuation
        if nr_t:
            kenv = env_e
        elif nr_e:
            kenv = env_t
        else:
            kenv = self._merge_envs(test, env_t, env_e, env)

        # When a branch returns early the continuation sits in the `ite`'s
        # other slot — it executes under the test's opposite polarity
        # (`if c: return …` continues under `¬c`); `assert` obligations
        # there carry that path condition, matching `_group_call_paths`.
        if nr_t:
            cont_path = (*path, (test, False))
        elif nr_e:
            cont_path = (*path, (test, True))
        else:
            cont_path = path
        cont = self._seq(stmts, i + 1, kenv, cont_path)

        # A falling-through branch's contribution to the return term is
        # the continuation's — but first wrapped in the branch's own
        # pending `ite`s: a non-noreturn `_Seq.term` is a template whose
        # `hole` markers sit where the enclosing block's continuation
        # goes, so `if c: return …` without `else` at the end of a block
        # keeps its returned term instead of dropping it.
        def branch_term(res: _Seq) -> Expr | None:
            if res.noreturn:
                return res.term
            if res.term is None:
                return cont.term
            return _fill_holes(res.term, cont.term)

        term_t, term_e = branch_term(res_t), branch_term(res_e)
        if term_t is None and term_e is None:
            return _Seq(cont.env, None, False)
        term = Expr(
            ExprKind.ITE, self.return_ty.sort,
            children=(
                test,
                term_t if term_t is not None else _hole(self.return_ty, loc),
                term_e if term_e is not None else _hole(self.return_ty, loc),
            ),
            loc=loc, ty=self.return_ty,
        )
        return _Seq(cont.env, term, not _has_hole(term))

    def _match(
        self,
        stmt: ast.Match,
        stmts: list[ast.stmt],
        i: int,
        env: dict[str, Expr],
        path: tuple[tuple[Expr, bool], ...],
    ) -> _Seq:
        """`match xs: case []: …; case [h, *t]: …` — list destructuring.

        The subject must be a `list[T]`; each arm lowers to a `len` test
        plus `get_or`/`drop` bindings (`[x₀, x₁, …, *rest]` matches
        `len ≥ k` with `x_j ↦ xs[j]` and `rest ↦ xs[k:]`), so the whole
        `match` is a right-nested `ite` over the arm tests — first
        matching arm wins, exactly as Python. `case _:` (or `case
        name:`) is an unconditional arm; without one a non-matching
        subject falls through, like Python. Pattern names are scoped to
        their arm: bound on all arms (or the fallthrough) they merge
        into the continuation env; bound on some only they land in
        `possibly_unbound`.
        """
        loc = Loc.from_node(stmt)
        subj = self._value(stmt.subject, env)
        if subj.ty is None or subj.ty.kind != TyKind.LIST or not subj.ty.args:
            raise PyanttError(
                "only `match` on a `list[T]` value is supported — "
                "`[]` / `[x, …, *rest]` / `_` sequence patterns "
                "(no `str`/`bytes`/tuple subjects, no guards, no "
                "literal or class patterns)",
                loc,
            )
        elem_ty = subj.ty.args[0]
        arms: list[tuple[Expr | None, list[ast.stmt], dict[str, Expr]]] = []
        for idx, case in enumerate(stmt.cases):
            if case.guard is not None:
                raise PyanttError(
                    "`case … if …` guards are not supported",
                    Loc.from_node(case.pattern),
                )
            test, binds = self._match_pattern(case.pattern, subj, elem_ty)
            aenv = env.copy()
            aenv.update(binds)
            arms.append((test, case.body, aenv))
            if test is None and idx + 1 < len(stmt.cases):
                raise PyanttError(
                    "`case` after a catch-all pattern is unreachable",
                    Loc.from_node(stmt.cases[idx + 1].pattern),
                )
        if not arms:
            raise PyanttError("`match` needs at least one `case`", loc)

        results: list[tuple[Expr | None, _Seq]] = []
        priors: list[Expr] = []
        for test, body, aenv in arms:
            apath = (*path, *((t, False) for t in priors))
            if test is not None:
                apath = (*apath, (test, True))
            results.append((test, self._seq(body, 0, aenv, apath)))
            if test is not None:
                priors.append(test)
        exhaustive = results[-1][0] is None
        all_nr = all(res.noreturn for _, res in results)

        if all_nr and exhaustive:
            if i + 1 < len(stmts):
                raise PyanttError(
                    "unreachable statement after a `match` whose cases "
                    "all return",
                    Loc.from_node(stmts[i + 1]),
                )
            term = results[-1][1].term
            assert term is not None
            for (test, res) in reversed(results[:-1]):
                term = Expr(
                    ExprKind.ITE, self.return_ty.sort,
                    children=(test, res.term, term), loc=loc, ty=self.return_ty,
                )
            return _Seq(env, term, True)

        # continuation env — the n-way analogue of `_merge_envs`: each
        # name's post-match value is `ite t₀ v₀ (ite t₁ v₁ (… tail))`
        # where `tail` is the fallthrough (base) value when the last arm
        # is conditional.
        names: set[str] = set(env)
        for _, res in results:
            names.update(res.env)
        merged: dict[str, Expr] = {}
        maybe_unbound: set[str] = set()
        for name in names:
            leaves: list[Expr | None] = []
            missing = False
            for _, res in results:
                v = res.env.get(name)
                if v is None:
                    v = env.get(name)
                    if v is None:
                        missing = True
                leaves.append(v)
            tail = leaves[-1] if exhaustive else env.get(name)
            if tail is None or missing:
                if name in env or any(x is not None for x in leaves):
                    maybe_unbound.add(name)
                continue
            vals = [*leaves, tail]
            ref_ty = next(v.ty for v in vals if v is not None and v.ty)
            for v in vals:
                if v is not None and v.ty is not None and ref_ty is not None and (
                    not tys_compatible(ref_ty, v.ty)
                ):
                    raise PyanttError(
                        f"variable `{name}` has different types across "
                        f"`match` cases ({ref_ty.value} vs {v.ty.value})",
                        loc,
                    )
            assert tail is not None
            val = tail
            for (test, _), v in reversed(list(zip(results, leaves))):
                if test is not None:
                    val = Expr(
                        ExprKind.ITE, v.sort, children=(test, v, val),
                        loc=loc, ty=v.ty or tail.ty,
                    )
                else:
                    val = v
            merged[name] = val
        self.possibly_unbound |= maybe_unbound
        for name in list(self.possibly_unbound):
            if name in merged:
                self.possibly_unbound.discard(name)

        # the continuation only provably runs under `all tests false`
        # when every arm returns; otherwise any arm may fall through.
        if all_nr:
            cont_path = (*path, *((t, False) for t in priors))
        else:
            cont_path = path
        cont = self._seq(stmts, i + 1, merged, cont_path)

        def branch_term(res: _Seq) -> Expr | None:
            if res.noreturn:
                return res.term
            if res.term is None:
                return cont.term
            return _fill_holes(res.term, cont.term)

        term: Expr | None = cont.term if cont.term is not None else _hole(
            self.return_ty, loc
        )
        for (test, res) in reversed(results):
            bt = branch_term(res)
            if test is None:
                term = bt if bt is not None else _hole(self.return_ty, loc)
            else:
                term = Expr(
                    ExprKind.ITE, self.return_ty.sort,
                    children=(
                        test,
                        bt if bt is not None else _hole(self.return_ty, loc),
                        term,
                    ),
                    loc=loc, ty=self.return_ty,
                )
        return _Seq(cont.env, term, not _has_hole(term))

    def _match_pattern(
        self, pat: ast.pattern, subj: Expr, elem_ty: Ty
    ) -> tuple[Expr | None, dict[str, Expr]]:
        """One `case` pattern over a `list[T]` subject: returns the arm's
        Bool test (`None` = catch-all) and the names it binds.

        Supported shapes: `[]`/`[x, …]`/`[x, …, *rest]` (`MatchSequence`
        of `MatchAs` items plus an optional trailing `MatchStar`), and
        `MatchAs` (`_` / `name`, or `<pat> as name`). `x_j` binds to
        `get_or xs (up j) <dead>` — total like every generated list
        read; `rest` binds to `drop (up k) xs` so `len` measures of
        structural recursions decrease by `length-drop`."""
        loc = Loc.from_node(pat)
        len_s = Expr(ExprKind.LEN, Sort.INT, children=(subj,), loc=loc, ty=Ty.INT)
        if isinstance(pat, ast.MatchAs):
            binds: dict[str, Expr] = {}
            test: Expr | None = None
            if pat.pattern is not None:
                test, binds = self._match_pattern(pat.pattern, subj, elem_ty)
            if pat.name is not None:
                binds[pat.name] = subj
            return test, binds
        if isinstance(pat, ast.MatchSequence):
            items = list(pat.patterns)
            star: ast.MatchStar | None = None
            if items and isinstance(items[-1], ast.MatchStar):
                star = items.pop()  # type: ignore[assignment]
            binds = {}
            for j, p in enumerate(items):
                if not isinstance(p, ast.MatchAs) or p.pattern is not None:
                    raise PyanttError(
                        "only plain names (`case [x, y, *rest]`), `_` and "
                        "`[]` are supported inside list patterns",
                        Loc.from_node(p),
                    )
                if p.name is not None:
                    binds[p.name] = Expr(
                        ExprKind.GETOR, elem_ty.sort,
                        children=(subj, Expr.const(j, loc=loc), dead_expr(elem_ty)),
                        loc=Loc.from_node(p), ty=elem_ty,
                    )
            if star is not None and star.name is not None:
                binds[star.name] = Expr(
                    ExprKind.DROP, Sort.LIST,
                    children=(subj, Expr.const(len(items), loc=loc)),
                    loc=Loc.from_node(star), ty=subj.ty,
                )
            if star is None:
                test = Expr(
                    ExprKind.CMP, Sort.BOOL, value="==",
                    children=(len_s, Expr.const(len(items), loc=loc)),
                    loc=loc, ty=Ty.BOOL,
                )
            elif not items:
                test = None  # `case [*rest]` matches any list
            else:
                test = Expr(
                    ExprKind.CMP, Sort.BOOL, value=">=",
                    children=(len_s, Expr.const(len(items), loc=loc)),
                    loc=loc, ty=Ty.BOOL,
                )
            return test, binds
        raise PyanttError(
            "unsupported `case` pattern — only `[]`, `[x, …]`, "
            "`[x, …, *rest]` and `_`/`name` are supported on lists",
            loc,
        )

    def _merge_envs(
        self, test: Expr, env_t: dict[str, Expr], env_e: dict[str, Expr], base: dict[str, Expr]
    ) -> dict[str, Expr]:
        merged: dict[str, Expr] = {}
        maybe_unbound: set[str] = set()
        for name in env_t.keys() | env_e.keys():
            vt, ve = env_t.get(name), env_e.get(name)
            if vt is not None and ve is not None:
                if not tys_compatible(vt.ty, ve.ty):
                    raise PyanttError(
                        f"variable `{name}` has different types across branches "
                        f"({vt.ty.value} vs {ve.ty.value})",
                        test.loc,
                    )
                if vt == ve:
                    merged[name] = vt
                else:
                    merged[name] = Expr(ExprKind.ITE, vt.sort, children=(test, vt, ve), loc=test.loc, ty=vt.ty or ve.ty)
            elif vt is not None:
                if name in base:
                    if not tys_compatible(vt.ty, base[name].ty):
                        raise PyanttError(
                            f"variable `{name}` has different types across branches",
                            test.loc,
                        )
                    merged[name] = Expr(ExprKind.ITE, vt.sort, children=(test, vt, base[name]), loc=test.loc, ty=vt.ty or base[name].ty)
                else:
                    maybe_unbound.add(name)
            else:
                if name in base:
                    if not tys_compatible(ve.ty, base[name].ty):
                        raise PyanttError(
                            f"variable `{name}` has different types across branches",
                            test.loc,
                        )
                    merged[name] = Expr(ExprKind.ITE, ve.sort, children=(test, base[name], ve), loc=test.loc, ty=ve.ty or base[name].ty)
                else:
                    maybe_unbound.add(name)
        self.possibly_unbound |= maybe_unbound
        for name in list(self.possibly_unbound):
            if name in merged:
                self.possibly_unbound.discard(name)
        return merged

    def _for(self, stmt: ast.For, env: dict[str, Expr]) -> dict[str, Expr]:
        """Compile a `for` loop to env entries — the loop's effect is
        projections of a generated helper call plus closed-form `cond`s
        for recomputed variables (`loops.py` does the analysis — fuel
        recursion for `range`, spine recursion for lists)."""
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

    def _while(self, stmt: ast.While, env: dict[str, Expr]) -> dict[str, Expr]:
        """Compile an annotated `while` loop to env entries.

        The body is compiled once over a symbolic state (each pre-loop
        variable stands for a `var` binder), yielding the step exprs
        `acc ↦ σ(state)`; the contract's `invariants`/`measure` are
        translated in the same scope and ride the generated
        `WhileLoopHelper` whose fuel-recursive worker the backend emits.
        Post-loop each accumulator is a projection of the helper call —
        `env[acc] = W (up m₀) caps… accs…` — matching `analyze_for`'s
        `loopcall` convention.
        """
        loc = Loc.from_node(stmt)
        if self._while_depth:
            raise PyanttError("nested `while` loops are not supported yet", loc)
        if stmt.orelse:
            raise PyanttError(
                "`while … else` is not supported", Loc.from_node(stmt.orelse[0])
            )
        _while_scan(stmt.body)
        if self.while_index >= len(self.while_specs):
            raise PyanttError(
                "`while` loops need a loop invariant and a termination "
                'measure — pass `invariants={"<label>": <prop>}` and '
                "`measure=<int expr>` to @pyantt.contract "
                "(labels match `while` statements in source order)",
                loc,
            )
        label, inv_ast, measure_ast = self.while_specs[self.while_index]
        self.while_index += 1
        if measure_ast is None:
            raise PyanttError(
                f"`while` loop `{label}` has no termination measure — "
                "add `measure=<int expr>` (or a `measure={label: expr}` "
                "entry) to @pyantt.contract",
                loc,
            )

        assigned = _while_assigned_names(stmt.body)
        acc_names = sorted(n for n in assigned if n in env)
        fresh = sorted(n for n in assigned if n not in env)
        if not acc_names:
            raise PyanttError(
                "a `while` body must assign at least one variable bound "
                "before the loop (nothing else can be tracked as loop "
                "state)",
                loc,
            )

        # The invariant's scope is the pre-loop environment: every
        # variable a `pa.var.<name>` may denote needs a type.
        state_tys: dict[str, Ty] = {}
        for name, e in env.items():
            ty = e.ty or ty_of_sort(e.sort)
            if ty is None:
                raise PyanttError(
                    f"cannot determine the type of `{name}` (needed for "
                    "the `while` invariant's scope)",
                    e.loc or loc,
                )
            state_tys[name] = ty
        sym_env = {name: Expr.var(name, ty) for name, ty in state_tys.items()}
        cond = self._bool_test(stmt.test, sym_env)
        self._while_depth += 1
        try:
            seq = self._seq(stmt.body, 0, sym_env)
        finally:
            self._while_depth -= 1
        env2 = seq.env
        for node in (cond, *(env2[a] for a in acc_names)):
            if _has_call(node):
                raise PyanttError(
                    "`while` bodies may not call @pyantt.contract functions "
                    "or contain comprehensions (a call's contract facts "
                    "cannot reach the loop's preservation proof)",
                    node.loc or loc,
                )
        steps: list[Expr] = []
        acc_tys: list[Ty] = []
        for a in acc_names:
            entry, step = env[a], env2[a]
            if not tys_compatible(entry.ty, step.ty):
                raise PyanttError(
                    f"loop variable `{a}` changes type across the `while` "
                    f"body ({entry.ty.value if entry.ty else entry.sort.value} "
                    f"vs {step.ty.value if step.ty else step.sort.value})",
                    loc,
                )
            steps.append(step)
            acc_tys.append(state_tys[a])

        ctx = ContractContext(
            state_tys,
            self.return_ty,
            self.contract_kwargs.get("module_aliases", frozenset()),
            self.contract_kwargs.get("var_aliases", frozenset()),
            True,
            self.contract_kwargs["base_dir"],
            specs=self.contract_kwargs.get("specs"),
            imports=self.imports,
            records=self.records,
            module=self.module,
            pkg=self.pkg,
        )
        invariant = translate_contract(inv_ast, ctx)
        measure = _translate(measure_ast, ctx)
        if measure.sort is not Sort.INT:
            raise PyanttError(
                f"`measure` for `while` loop `{label}` must be an "
                f"int-sorted expression, got {measure.sort.value}",
                Loc.from_node(measure_ast),
            )

        referenced: set[str] = set()
        for t in (cond, *steps, invariant, measure):
            _var_names(t, referenced)
        caps = tuple(
            sorted(
                (n, state_tys[n])
                for n in referenced
                if n in env and n not in assigned
            )
        )
        helper = WhileLoopHelper(
            id=f"{self.module}.{self.self_name}#while{self.while_index}",
            owner=str(self.self_name),
            index=self.while_index,
            label=label,
            cond=cond,
            caps=caps,
            accs=tuple(zip(acc_names, acc_tys)),
            steps=tuple(steps),
            invariant=invariant,
            measure=measure,
            loc=loc,
        )
        self.loop_helpers.append(helper)

        n_acc = len(acc_names)
        loopcall = Expr(
            ExprKind.LOOPCALL,
            acc_tys[0].sort if n_acc == 1 else Sort.TUPLE,
            children=(
                Expr(
                    ExprKind.TONAT, Sort.NAT,
                    children=(_subst_vars(measure, env),), loc=loc,
                ),
                *(env[c] for c, _ in caps),
                *(env[a] for a in acc_names),
            ),
            value=helper.id,
            loc=loc,
            ty=acc_tys[0] if n_acc == 1 else Ty.tuple(*acc_tys),
        )
        new_env = env.copy()
        for j, a in enumerate(acc_names):
            new_env[a] = loopcall if n_acc == 1 else Expr.proj(loopcall, j, loc=loc)
            self.possibly_unbound.discard(a)
        # Names bound only inside the loop are unbound after zero
        # iterations — like `for`, they become possibly-unbound.
        for n in fresh:
            self.possibly_unbound.add(n)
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


_WHILE_REJECT: tuple = (
    (
        ast.Break,
        "`break` inside `while` is not supported (the invariant only "
        "applies at loop boundaries)",
    ),
    (
        ast.Continue,
        "`continue` inside `while` is not supported (the invariant only "
        "applies at loop boundaries)",
    ),
    (ast.Return, "`return` inside `while` is not supported (early exit)"),
    (
        (ast.For, ast.AsyncFor, ast.While),
        "nested loops inside `while` are not supported yet",
    ),
    (ast.Try, "`try` inside `while` is not supported"),
    ((ast.With, ast.AsyncWith), "`with` inside `while` is not supported"),
    (
        ast.Assert,
        "`assert` inside `while` is not supported yet — put the fact in "
        "the `invariants=` proposition instead",
    ),
)


def _while_scan(stmts: list[ast.stmt]) -> None:
    """Reject constructs the `while` encoding cannot state."""
    for st in stmts:
        for node in ast.walk(st):
            for types, msg in _WHILE_REJECT:
                if isinstance(node, types):
                    raise PyanttError(msg, Loc.from_node(node))
            if isinstance(
                node,
                (
                    ast.NamedExpr, ast.Global, ast.Nonlocal, ast.Raise,
                    ast.Delete, ast.Await, ast.Yield, ast.YieldFrom,
                ),
            ):
                raise PyanttError(
                    f"unsupported inside `while`: {type(node).__name__}",
                    Loc.from_node(node),
                )


def _target_names(t: ast.expr, out: set[str]) -> None:
    if isinstance(t, ast.Name):
        out.add(t.id)
    elif isinstance(t, (ast.Tuple, ast.List)):
        for e in t.elts:
            _target_names(e, out)


def _while_assigned_names(stmts: list[ast.stmt]) -> set[str]:
    """All names assigned anywhere in a `while` body (including `if`
    branches and unpacking targets — unlike `loops._assigned_names`,
    which only sees a `for` body's flat statement list)."""
    out: set[str] = set()
    for st in stmts:
        for node in ast.walk(st):
            if isinstance(node, ast.Assign):
                for t in node.targets:
                    _target_names(t, out)
            elif isinstance(node, (ast.AnnAssign, ast.AugAssign)):
                _target_names(node.target, out)
            elif isinstance(node, ast.Expr):
                ref = append_call(node.value)
                if ref is not None:
                    out.add(ref[0])
    return out


def _var_names(e: Expr, out: set[str]) -> None:
    if e.kind == ExprKind.VAR:
        out.add(str(e.value))
    for c in e.children:
        _var_names(c, out)


def _subst_vars(e: Expr, env: dict[str, Expr]) -> Expr:
    """`var` nodes renamed to their env exprs — the measure instantiated
    at the loop's entry environment."""
    if e.kind == ExprKind.VAR:
        return env.get(str(e.value), e)
    if e.children:
        return dataclasses.replace(
            e, children=tuple(_subst_vars(c, env) for c in e.children)
        )
    return e


def _has_call(e: Expr) -> bool:
    return e.kind in (ExprKind.CALL, ExprKind.LOOPCALL, ExprKind.SHADOWCALL, ExprKind.FOLDCALL) or any(
        _has_call(c) for c in e.children
    )


def _hole(ty: Ty, loc: Loc | None) -> Expr:
    """A fallthrough marker inside a `_Seq.term` template — replaced by
    the enclosing block's continuation term (see `_if`)."""
    return Expr(ExprKind.HOLE, ty.sort, loc=loc, ty=ty)


def _has_hole(e: Expr) -> bool:
    return e.kind == ExprKind.HOLE or any(_has_hole(c) for c in e.children)


def _fill_holes(e: Expr, cont: Expr | None) -> Expr:
    """Substitute `cont` for every `hole` in a `_Seq.term` template.
    `cont=None` (or a `cont` still carrying holes) leaves them pending
    for an outer continuation."""
    if e.kind == ExprKind.HOLE:
        return cont if cont is not None else e
    children = tuple(_fill_holes(c, cont) for c in e.children)
    if all(n is c for c, n in zip(e.children, children)):
        return e
    return dataclasses.replace(e, children=children)
