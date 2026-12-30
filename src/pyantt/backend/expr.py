"""`_Renderer` mixin: expression rendering (`Expr` -> `.antt` text)."""

from __future__ import annotations

import struct

from ..errors import PyanttError
from ..ir import (
    LFOLD_ACC,
    LFOLD_ELEM,
    AnttRef,
    CalleeRef,
    Expr,
    Function,
    Sort,
    Ty,
)
from .constants import _ARROW
from .names import (
    _ARITH_OPS,
    _FLOAT_BINOP_FN,
    _FLOAT_CMP_FN,
    _INFIX,
    sanitize,
)
class _ExprMixin:

    # -- expressions ----------------------------------------------------

    @staticmethod
    def _paren(s: str) -> str:
        """Parenthesize a rendered operand containing a space (an
        application or infix) unless it already is parenthesized."""
        if " " in s and not s.startswith("("):
            return f"({s})"
        return s


    def render(self, e: Expr) -> str:
        assert self.ctx is not None
        kind = e.kind
        if kind == "const":
            v = e.value
            if e.sort is Sort.FLOAT:
                # Python float IS binary64: emit the exact bits as `of_bits`.
                bits = int.from_bytes(struct.pack(">d", float(v)), "big")
                self.ctx.use("of_bits")
                self.ctx.use("binary64")
                return f"of_bits binary64 {bits}"
            if e.sort is Sort.INT:
                if v == 0:
                    self.ctx.use("𝟘")
                    return "𝟘"
                if v == 1:
                    self.ctx.use("𝟙")
                    return "𝟙"
                if v > 1:
                    self.ctx.use("of_nat")
                    return f"of_nat {v}"
                self.ctx.use("neg_of_nat")
                return f"neg_of_nat {-v}"
            self.ctx.use("true" if v else "false")
            return "true" if v else "false"
        if kind == "nconst":
            return str(int(e.value))  # ℕ numeral: `^`'s exponent
        if kind == "pconst":
            return "Unit {0}" if e.value else "⊥"
        if kind == "var":
            return self.ctx.param_names[str(e.value)]
        if kind == "anttref":
            # `pa.antt(path, decl)(args)` — emit `decl args…` verbatim (or
            # the `as_` rename); the decl's module (resolved and mounted
            # by render_project) is imported and the decl named on the
            # spec's `unfolding` line.
            ref = e.value
            assert isinstance(ref, AnttRef)
            self.ctx.use_ext(
                self.ctx.antt_ref_mods[ref.path], ref.decl, ref.asname
            )
            name = ref.asname or ref.decl
            if not e.children:
                return name
            return f"{name} {self._app_args(e.children)}"
        if kind == "specref":
            # `name(args)` — an applied @pa.spec/@pa.lemma abbrev.
            ref = e.value
            assert isinstance(ref, CalleeRef)
            name = self.ctx.qual(ref.module, self.ctx.spec_abbrev_names[ref])
            if not e.children:
                return name
            return f"{name} {self._app_args(e.children)}"
        if kind == "call":
            ref = e.value
            assert isinstance(ref, CalleeRef)
            # Inside a fuel worker a call into the recursion group (self
            # or mutual sibling) is `<member>_rec <fuel> args`.
            if self.ctx.fuel_name and ref in self.ctx.workers:
                name = self.ctx.workers[ref]
                args = self._app_args(e.children)
                return f"{name} {self.ctx.fuel_name} {args}".rstrip()
            name = self.ctx.qual(ref.module, self.ctx.antt_names[ref])
            if not e.children:
                return name
            return f"{name} {self._app_args(e.children)}"
        if kind == "loopcall":
            name = self.ctx.loop_names[str(e.value)]
            if not e.children:
                return name
            return f"{name} {self._app_args(e.children)}"
        if kind == "shadowcall":
            # a generated list-fold shadow `E_j` — value is (helper id, j)
            name = self.ctx.shadow_names[(str(e.value[0]), e.value[1])]
            if not e.children:
                return name
            return f"{name} {self._app_args(e.children)}"
        if kind == "foldcall":
            # a generated fold function `F_j` — value is (helper id, j);
            # children: (source, *cap args, acc arg)
            name = self.ctx.fold_names[(str(e.value[0]), e.value[1])]
            return f"{name} {self._app_args(e.children)}"
        if kind == "proj":
            return f"({self.render(e.children[0])}).{e.value}"
        if kind == "attr":
            # `.f` on a `record` — the antt field name is scoped to the
            # record type of the inner expression.
            rty = e.children[0].ty
            fname = self.ctx.record_fields[(rty.module, rty.name)][str(e.value)]
            return f"({self.render(e.children[0])}).{fname}"
        if kind == "record":
            # `record { f = e; … }` — children are in declaration order.
            assert e.ty is not None
            fields = self.ctx.record_fields[(e.ty.module, str(e.value))]
            parts = []
            for f, c in zip(e.ty.fields, e.children):
                s = self.render(c)
                s = self._paren(s)
                parts.append(f"{fields[f]} = {s}")
            return "(record { " + "; ".join(parts) + " })"
        if kind == "tonat":
            self.ctx.use("up")
            return f"up ({self.render(e.children[0])})"
        if kind == "ofnat":
            self.ctx.use("of_nat")
            return f"of_nat ({self.render(e.children[0])})"
        if kind == "result":
            args = self.ctx.result_args
            if self.ctx.fuel_name:
                # worker spec: `result` means `f_rec <fuel> <params>`
                args = f"{self.ctx.fuel_name} {args}".rstrip()
            return f"{self.ctx.fn_name} {args}".rstrip()
        if kind == "old":
            return self.render(e.children[0])
        if kind == "neg":
            if e.sort is Sort.FLOAT:
                self.ctx.use("fneg")
                return f"fneg ({self.render(e.children[0])})"
            if e.sort is Sort.RAT:
                self.ctx.use("rneg")
                return f"rneg ({self.render(e.children[0])})"
            self.ctx.use("neg")
            return f"neg ({self.render(e.children[0])})"
        if kind == "ofint":
            self.ctx.use("of_int")
            return f"of_int ({self.render(e.children[0])})"
        if kind == "frac":
            self.ctx.use("fraction")
            return f"fraction ({self.render(e.children[0])}) {e.value}"
        if kind == "rnum":
            self.ctx.use("num")
            return f"num ({self.render(e.children[0])})"
        if kind == "rden":
            self.ctx.use("of_nat")
            self.ctx.use("den")
            return f"of_nat (den ({self.render(e.children[0])}))"
        if kind == "not":
            self.ctx.use("not")
            return f"not ({self.render(e.children[0])})"
        if kind == "binop":
            op = str(e.value)
            if e.sort is Sort.FLOAT:
                fn = _FLOAT_BINOP_FN[op]
                self.ctx.use(fn)
                self.ctx.use("binary64")
                return f"({fn} binary64 ({self.render(e.children[0])}) ({self.render(e.children[1])}))"
            if e.sort is Sort.RAT:
                fn = {"+": "radd", "-": "rsub", "*": "rmul", "/": "rdiv", "**": "rpow"}[op]
                self.ctx.use(fn)
                return f"({fn} ({self.render(e.children[0])}) ({self.render(e.children[1])}))"
            if e.sort is Sort.INT:
                self.ctx.use(_ARITH_OPS[op])
            else:
                self.ctx.use("◌&&◌" if op == "&&" else "◌||◌")
            return f"({self.render(e.children[0])} {_INFIX[op]} {self.render(e.children[1])})"
        if kind == "cmp":
            return self._render_cmp(e)
        if kind == "tuple":
            parts = []
            for c in e.children:
                s = self.render(c)
                s = self._paren(s)
                parts.append(s)
            return "(" + ", ".join(parts) + ")"
        if kind == "some":
            self.ctx.use("some")
            s = self.render(e.children[0])
            s = self._paren(s)
            return f"some {s}"
        if kind == "none":
            self.ctx.use("none")
            return "none"
        if kind == "list":
            self.ctx.use("[]")
            self.ctx.use("◌∷◌")
            if not e.children:
                return "[]"
            parts = []
            for c in e.children:
                s = self.render(c)
                s = self._paren(s)
                parts.append(s)
            # AnTT bracket syntax needs spaces inside: `[ a, b ]`
            return "[ " + ", ".join(parts) + " ]"
        if kind == "append":
            self.ctx.use("◌++◌")
            return f"({self.render(e.children[0])} ++ {self.render(e.children[1])})"
        if kind == "len":
            self.ctx.use("of_nat")
            self.ctx.use("length")
            return f"of_nat (length ({self.render(e.children[0])}))"
        if kind == "getelem":
            # `xs[i]` in contracts: `get_elem? xs (up i)` — Option-sorted
            self.ctx.use("get_elem?")
            self.ctx.use("up")
            return (
                f"get_elem? ({self.render(e.children[0])}) "
                f"(up ({self.render(e.children[1])}))"
            )
        if kind == "getor":
            # last-element read of a recomputed var: `get_or xs (up i) d`
            self.ctx.use("lget_or")
            self.ctx.use("up")
            return (
                f"lget_or ({self.render(e.children[0])}) "
                f"(up ({self.render(e.children[1])})) ({self.render(e.children[2])})"
            )
        if kind == "take":
            # penultimate-prefix `take (up i) xs` (native.List takes ℕ first)
            self.ctx.use("take")
            self.ctx.use("up")
            return (
                f"take (up ({self.render(e.children[1])})) "
                f"({self.render(e.children[0])})"
            )
        if kind == "drop":
            # `match` cons-tail `drop (up k) xs` (native.List takes ℕ first)
            self.ctx.use("drop")
            self.ctx.use("up")
            return (
                f"drop (up ({self.render(e.children[1])})) "
                f"({self.render(e.children[0])})"
            )
        if kind == "lfold":
            # `pa.sum` / generated fold facts — `foldr (λ x a. step)
            # init src` / `foldl (λ a x. step) init src`: `step`'s
            # LFOLD_ELEM/LFOLD_ACC vars render as the λ binders.
            src, init, step = e.children
            ctx = self.ctx
            xb = sanitize("x", self._binder_taken())
            ab = sanitize("a", self._binder_taken() | {xb})
            old_e = ctx.param_names.get(LFOLD_ELEM)
            old_a = ctx.param_names.get(LFOLD_ACC)
            ctx.param_names[LFOLD_ELEM] = xb
            ctx.param_names[LFOLD_ACC] = ab
            try:
                step_s = self.render(step)
            finally:
                if old_e is None:
                    del ctx.param_names[LFOLD_ELEM]
                else:
                    ctx.param_names[LFOLD_ELEM] = old_e
                if old_a is None:
                    del ctx.param_names[LFOLD_ACC]
                else:
                    ctx.param_names[LFOLD_ACC] = old_a
            src_s, init_s = self._app_args((src,)), self._app_args((init,))
            if e.value == "r":
                ctx.use("foldr")
                return f"(foldr (λ {xb} {ab}. {step_s}) {init_s} {src_s})"
            ctx.use("foldl")
            return f"(foldl (λ {ab} {xb}. {step_s}) {init_s} {src_s})"
        if kind == "oget":
            # `get_or o d` — Option payload extraction for the body-level
            # `==` decider; `d` is a dead value read only under `some`.
            self.ctx.use("get_or")
            return f"get_or ({self.render(e.children[0])}) ({self.render(e.children[1])})"
        if kind == "isnone":
            self.ctx.use("Option-elim")
            c = self.render(e.children[0])
            c = self._paren(c)
            self.ctx.use("true")
            self.ctx.use("false")
            if e.value == "is_none":
                return f"Option-elim ({c}) true (λ _a. false)"
            return f"Option-elim ({c}) false (λ _a. true)"
        if kind == "ite":
            self.ctx.use("cond")
            c, t, el = (self.render(x) for x in e.children)
            return f"cond ({c}) ({t}) ({el})"
        if kind == "pand":
            return f"({self.render(e.children[0])} × {self.render(e.children[1])})"
        if kind == "por":
            self.ctx.use("◌⊎◌")
            return f"({self.render(e.children[0])} ⊎ {self.render(e.children[1])})"
        if kind == "pnot":
            return f"¬ ({self.render(e.children[0])})"
        if kind == "coerce":
            self.ctx.use("◌≡◌")
            self.ctx.use("true")
            return f"({self.render(e.children[0])} ≡ true)"
        if kind == "forall":
            # `all(P for i in pa.range(lo, hi))` — bounded quantification
            # is a dependent product: `(i : ℤ) → lo ≤ i → i < hi → P`.
            # The binder scopes over `body` only — lo/hi render in the
            # enclosing scope.
            lo, hi, body = e.children
            key = str(e.value)
            ctx = self.ctx
            lo_s, hi_s = self.render(lo), self.render(hi)
            b = sanitize(key or "i", self._binder_taken())
            old = ctx.param_names.get(key)
            ctx.param_names[key] = b
            try:
                body_s = self.render(body)
            finally:
                if old is None:
                    del ctx.param_names[key]
                else:
                    ctx.param_names[key] = old
            ctx.use("ℤ")
            ctx.use("◌≤◌")
            ctx.use("◌<◌")
            return (
                f"(({b} : ℤ){_ARROW}({lo_s} ≤ {b}){_ARROW}({b} < {hi_s}){_ARROW}({body_s}))"
            )
        if kind == "all":
            parts = [self.render(c) for c in e.children]
            if not parts:
                return "Unit {0}"
            return f"({' × '.join(parts)})"
        if kind == "any":
            parts = [self.render(c) for c in e.children]
            if not parts:
                return "⊥"
            acc = parts[-1]
            self.ctx.use("◌⊎◌")
            for p in reversed(parts[:-1]):
                acc = f"({p} ⊎ {acc})"
            return acc
        raise PyanttError(f"cannot render IR node {kind!r}", e.loc)

    def _binder_taken(self) -> set[str]:
        """Names a `forall` binder must not shadow: everything in scope —
        params, enclosing binders and every emitted decl name (the
        function's own name included: `result` renders as `f args`)."""
        ctx = self.ctx
        assert ctx is not None
        taken = set(ctx.param_names.values())
        for m in (
            ctx.antt_names,
            ctx.spec_names,
            ctx.loop_names,
            ctx.loop_spec_names,
            ctx.spec_abbrev_names,
        ):
            taken.update(m.values())
        taken.update(ctx.shadow_names.values())
        for pair in ctx.shadow_aux_names.values():
            taken.update(n for n in pair if n)
        taken.update(ctx.fold_names.values())
        taken.update(ctx.fold_char_names.values())
        for fam in ctx.lensum_members.values():
            taken.add(fam.name)
        taken.update(ctx.quals)
        taken.add(ctx.fn_name)
        taken.update(ctx.workers.values())
        taken.update(ctx.worker_specs.values())
        taken.discard("")
        return taken

    def _app_args(self, children: tuple[Expr, ...]) -> str:
        """Function-application arguments, space-separated.

        AnTT application binds tight: a non-atomic render (`of_nat 2`,
        `g x`, `neg (y)`) needs parens or `f of_nat 2` would mis-parse as
        `(f of_nat) 2`.
        """
        args = []
        for c in children:
            s = self.render(c)
            s = self._paren(s)
            args.append(s)
        return " ".join(args)

    def _render_cmp(self, e: Expr) -> str:
        assert self.ctx is not None
        op = str(e.value)
        left, right = e.children
        l, r = self.render(left), self.render(right)

        if e.sort is Sort.BOOL:
            # body-level comparison -> Bool
            child_sort = left.sort
            if child_sort is Sort.FLOAT:
                fn = _FLOAT_CMP_FN[op]
                self.ctx.use(fn)
                args = (l, r) if op in ("<", "<=", "==", "!=") else (r, l)
                return f"{fn} ({args[0]}) ({args[1]})"
            if child_sort is Sort.INT:
                test = {"<": "ltb", "<=": "leb", ">": "ltb", ">=": "leb", "==": "eqb", "!=": "eqb"}[op]
                self.ctx.use(test)
                args = (l, r) if op in ("<", "<=", "==", "!=") else (r, l)
                out = f"{test} ({args[0]}) ({args[1]})"
            elif child_sort is Sort.RAT:
                test = {"<": "rltb", "<=": "rleb", ">": "rltb", ">=": "rleb", "==": "reqb", "!=": "reqb"}[op]
                self.ctx.use(test)
                args = (l, r) if op in ("<", "<=", "==", "!=") else (r, l)
                out = f"{test} ({args[0]}) ({args[1]})"
            elif child_sort is Sort.BOOL:
                self.ctx.use("beq")
                out = f"beq ({l}) ({r})"
            else:
                raise PyanttError(
                    f"no Bool-valued equality on sort {child_sort.value} "
                    "(the frontend should have rejected this)",
                    e.loc,
                )
            if op == "!=":
                self.ctx.use("not")
                return f"not ({out})"
            return out

        # contract-level comparison -> proposition
        child_sort = left.sort
        if op in ("<", "<=", ">", ">="):
            if child_sort is Sort.RAT:
                # ℚ `≤`/`<` are `Type 0` props — applied prefix (the
                # aliased `rle`/`rlt` avoid clashing with ℤ's `◌≤◌`).
                fn = "rlt" if op in ("<", ">") else "rle"
                self.ctx.use(fn)
                a, b = (l, r) if op in ("<", "<=") else (r, l)
                return f"{fn} ({a}) ({b})"
            self.ctx.use("◌<◌" if op in ("<", ">") else "◌≤◌")
            sym = "<" if op in ("<", ">") else "≤"
            a, b = (l, r) if op in ("<", "<=") else (r, l)
            return f"({a} {sym} {b})"
        # == / !=
        if child_sort is Sort.PROP:
            self.ctx.use("◌↔◌")
            base = f"({l} ↔ {r})"
        else:
            self.ctx.use("◌≡◌")
            base = f"({l} ≡ {r})"
        if op == "!=":
            return f"¬ {base}"
        return base

    def _ty(self, ty: Ty) -> str:
        if ty.kind == "int" or ty.kind == "bint":
            # `bint` (`class U8(int)`) is nominal in the source model but
            # plain `ℤ` on the AnTT side — its bound lives in the
            # generated contract clauses, never in the sort
            self.ctx.use("ℤ")  # type: ignore[union-attr]
            return "ℤ"
        if ty.kind == "float":
            self.ctx.use("Float")  # type: ignore[union-attr]
            return "Float"
        if ty.kind == "bool":
            self.ctx.use("Bool")  # type: ignore[union-attr]
            return "Bool"
        if ty.kind == "tuple":
            # AnTT `×` is a flat n-ary product — `tuple[tuple[int]]` still
            # needs parens around each element type for legibility.
            return "(" + " × ".join(self._ty(a) for a in ty.args) + ")"
        if ty.kind == "option":
            if not ty.args:
                raise PyanttError(
                    "cannot render `Optional[?]` — the element type is unknown"
                )
            self.ctx.use("Option")  # type: ignore[union-attr]
            inner = self._ty(ty.args[0])
            inner = self._paren(inner)
            return f"Option {inner}"
        if ty.kind == "list" or ty.kind in ("str", "bytes"):
            # `str`/`bytes` are `List ℤ` of code points
            if not ty.args:
                raise PyanttError(
                    "cannot render `list[?]` — the element type is unknown"
                )
            self.ctx.use("List")  # type: ignore[union-attr]
            inner = self._ty(ty.args[0])
            inner = self._paren(inner)
            return f"List {inner}"
        if ty.kind == "rat":
            self.ctx.use("ℚ")  # type: ignore[union-attr]
            return "ℚ"
        if ty.kind == "record":
            name = self.ctx.record_names[(ty.module, ty.name)]  # type: ignore[union-attr]
            return self.ctx.qual(ty.module, name)  # type: ignore[union-attr]
        raise PyanttError(f"cannot render type kind {ty.kind!r}")
