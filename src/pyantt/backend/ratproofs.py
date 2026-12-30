"""`_Renderer` mixin: the rational solver channel — `with ℚ_algebra`
proof terms for ℚ-typed goals.
"""

from __future__ import annotations

import dataclasses

from ..ir import CalleeRef, Expr, Sort
from .sites import (
    _expr_contains,
    _expr_eq,
    _expr_has_kind,
    _expr_uniq,
    _prop_conjuncts,
    _prop_leaf,
    _right_tuple,
    _subst_contract,
)
# Kinds whose rendered heads never occur in a type's computed form:
# clause-compiled definitions elaborate to recursor applications
# (`foldl`/`foldr`, `length`, `get_or`/`lget_or`, `get_elem?`, `take`,
# `drop`, `◌++◌`, `cond`, `Option-elim`, `fraction`), and the generated
# `L`/`E`/`F` loop decls are erased by the spec's `unfolding` line. A
# `with` atom containing one is a pattern `rw` can't find.
_RAT_UNSTABLE_KINDS = frozenset(
    {
        "loopcall",
        "shadowcall",
        "foldcall",
        "lfold",
        "oget",
        "getor",
        "getelem",
        "len",
        "take",
        "drop",
        "append",
        "ite",
        "isnone",
        "frac",
    }
)

# Clause-compiled operator heads — `◌^◌` (recursion on the exponent),
# `◌//◌`/`◌%◌` (Euclidean recursion) — vs `+`/`-`/`*`/`/` on ℚ, which
# are single-rhs abbreviations and stay findable.
_RAT_UNSTABLE_BINOPS = frozenset({"**", "//", "%"})


def _rat_stable(e: Expr) -> bool:
    """Does `e`'s rendered form survive the ▸-applied type's
    computation? `rw` matches a `with` atom's surface form, so the atom
    must reach the computed type unchanged — a var, a `.f`/`.j`
    projection, a contract `call` (`pub` defs unfold only where named),
    or a single-rhs head like `rdiv`/`of_int`/`up` all survive."""
    if e.kind in _RAT_UNSTABLE_KINDS:
        return False
    if e.kind == "binop" and e.value in _RAT_UNSTABLE_BINOPS:
        return False
    return all(_rat_stable(c) for c in e.children)


def _rat_lit(e: Expr) -> bool:
    """A ℚ literal the bridge lemmas turn into a `lit` atom — `of_int`
    of an int literal or `of_nat`-form, `fraction` of a nonnegative int
    literal (`neg_of_nat` numerators have no bridge — they stay atoms)."""
    if e.kind == "ofint":
        return e.children[0].kind in ("const", "ofnat")
    if e.kind == "frac":
        return e.children[0].kind == "const" and int(e.children[0].value) >= 0
    return False


class _RatMixin:

    # -- rational solver channel ------------------------------------------
    #
    # `rle`/`rlt`/`≡`-shaped conjuncts over ℚ are discharged by the
    # bundled `reals` linear solver:
    #
    #   with ℚ_algebra [atoms] λ ρ e0 e1 ….
    #       f_{m-1} ▸ … ▸ f_0 ▸ rw (e0, e1, …)
    #           (simp (reify, fold-// ρ, of_int-of_nat, …) λ q0 … q_{m-1}.
    #              <lin/decide/refute/to_≡ …>)
    #
    # Every ℚ-sorted subterm `reify` can't read — a variable, `of_int`/
    # `fraction` of a nonliteral, `.f`/`.j` of an opaque head, `call`,
    # `ite`, `oget`, `/`, `**` … — is listed as a `with` atom `x_i ≡ eval
    # ρ (var i)`; `rw` rewrites each occurrence in the goal AND in the
    # ▸-fed fact domains, so `(f args).balance` written the same way in
    # an instantiated callee `ensures` shares the atom.
    #
    # Atom order matters: `rw` searches what the goal computes to — a
    # `.balance` of a call computes through the callee's record literal —
    # so `s.balance` occurs inside `(withdraw s a).balance`'s expansion.
    # The containing atom must be rewritten first or the inner rewrite
    # erases the outer's occurrence.

    def _spec_leaf_inst(self, e: Expr) -> Expr:
        """`specref`-chase like `_prop_leaf`, but instantiating the
        abbrev's params at the node's args — atoms live at the applied
        text (`solvent w` is `0 ≤ w.balance`, not `0 ≤ acc.balance`)."""
        seen: set[CalleeRef] = set()
        while e.kind == "specref":
            ref = e.value
            assert isinstance(ref, CalleeRef)
            if ref in seen:
                return e
            seen.add(ref)
            decl = self.ctx.spec_bodies.get(ref)  # type: ignore[union-attr]
            if decl is None:
                return e
            pmap = {p.name: a for p, a in zip(decl.params, e.children)}
            e = _subst_contract(decl.body, pmap, e)
        return e

    def _rat_leaf(self, e: Expr) -> "tuple[str, tuple[Expr, Expr]] | None":
        """The ℚ-comparison shape of a prop leaf — "le"/"lt"/"eq" and
        their `¬`-/`¬¬`-prefixed forms ("nle", "nlt", "neq", "nnle",
        "nneq") — else None (not a ℚ `cmp`). Returns (shape, (l, r))."""
        e = self._spec_leaf_inst(e)
        negs = 0
        while e.kind == "pnot" and len(e.children) == 1:
            negs += 1
            e = self._spec_leaf_inst(e.children[0])
        if e.kind != "cmp" or len(e.children) != 2:
            return None
        if e.children[0].sort is not Sort.RAT:
            return None
        # An `lfold` (`pa.sum`) renders as `foldr`/`foldl` — a library
        # def that computes to its recursor unfolding, so the term never
        # occurs in what the goal computes to and `rw` refuses it as a
        # `with` atom.  Such leaves (and feed props carrying them) stay
        # on the cascade, where `grind`'s congruence closes them from
        # the `let`-bound characterization facts.
        if _expr_has_kind(e, "lfold"):
            return None
        op = str(e.value)
        if op in ("<=", ">="):
            shape = "le"
        elif op in ("<", ">"):
            shape = "lt"
        elif op == "==":
            shape = "eq"
        else:
            shape = "neq"  # `!=` renders `¬ ≡` — a negated atom
        if negs == 1:
            shape = {"le": "nle", "lt": "nlt", "eq": "neq", "neq": "nneq"}[shape]
        elif negs == 2:
            shape = {"le": "nnle", "eq": "nneq"}.get(shape)
            if shape is None:
                return None
        elif negs > 2:
            return None
        # A literal `x ≡ x` (or its `¬`-forms) rewrites both sides to the
        # same `var i` — a normal form `reify`/`simp` have no list entry
        # for.  The cascade closes it by congruence instead.
        if shape in ("eq", "neq", "nneq") and _expr_eq(
            e.children[0], e.children[1]
        ):
            return None
        return shape, (e.children[0], e.children[1])

    def _rat_residue(self, e: Expr, body: Expr | None) -> Expr:
        """The term a `result`-/`attr`-/`proj`-chain computes to once the
        spec's `unfolding f` fires: `result` becomes the body, `.j`/`.f`
        collapse over tuple/record literals. Calls stay calls — an `en`
        fact names them at this same level (`(g args).balance`)."""
        if e.kind == "result" and body is not None:
            return self._rat_residue(body, body)
        if e.kind == "old":
            return self._rat_residue(e.children[0], body)
        if (
            e.kind == "ite"
            and len(e.children) == 3
            and _expr_eq(e.children[1], e.children[2])
        ):
            return self._rat_residue(e.children[1], body)
        if e.kind in ("attr", "proj"):
            h = self._rat_residue(e.children[0], body)
            if h is e.children[0]:
                return e
            r = (
                Expr.attr(h, str(e.value))
                if e.kind == "attr"
                else Expr.proj(h, int(e.value))
            )
            return self._rat_residue(r, body)
        return e

    def _rat_expand(self, e: Expr, body: Expr | None, depth: int = 0) -> Expr:
        """Deep expansion used only for atom ordering: calls unfold into
        (substituted) bodies so a `s.bal` atom is known to sit inside
        `(withdraw s a).balance`'s expansion — `rw` searches computed
        forms, so the container must rewrite first."""
        if depth > 12:
            return e
        if e.kind == "result" and body is not None:
            return self._rat_expand(body, body, depth + 1)
        if e.kind == "old" and e.children:
            return self._rat_expand(e.children[0], body, depth + 1)
        if e.kind == "call":
            callee = self.ctx.module_fns.get(e.value)  # type: ignore[union-attr]
            if callee is None or callee.recursive or callee.in_group:
                return e
            pmap = {p.name: a for p, a in zip(callee.params, e.children)}
            return self._rat_expand(
                _subst_contract(callee.body, pmap, e), body, depth + 1
            )
        if not e.children:
            return e
        children = tuple(
            self._rat_expand(c, body, depth + 1) for c in e.children
        )
        e = dataclasses.replace(e, children=children)
        if e.kind == "attr":
            return Expr.attr(e.children[0], str(e.value))
        if e.kind == "proj":
            return Expr.proj(e.children[0], int(e.value))
        return e

    def _rat_term_atoms(self, t: Expr, body: Expr | None, out: list[Expr]) -> None:
        """Collect the maximal opaque ℚ-sorted subterms — the `with`
        atoms — of one term position. Arith descends; literals are
        bridged to `lit`s; everything else is an atom at this text."""
        t = self._rat_residue(t, body)
        if t.kind == "var":
            out.append(t)
            return
        if t.kind == "binop" and t.value in ("+", "-", "*"):
            self._rat_term_atoms(t.children[0], body, out)
            self._rat_term_atoms(t.children[1], body, out)
            return
        if t.kind in ("neg", "old"):
            self._rat_term_atoms(t.children[0], body, out)
            return
        if _rat_lit(t):
            return
        out.append(t)

    def _rat_order(self, atoms: list[Expr], body: Expr | None) -> list[Expr]:
        """Emit containers before the atoms inside their expansions."""
        exp = [(a, self._rat_expand(a, body)) for a in atoms]
        remaining = list(exp)
        out: list[Expr] = []
        while remaining:
            emitted = False
            for a, ex in remaining:
                if not any(
                    b is not a and _expr_contains(exb, a)
                    for b, exb in remaining
                ):
                    out.append(a)
                    remaining.remove((a, ex))
                    emitted = True
                    break
            if not emitted:
                out.extend(a for a, _ in remaining)
                break
        return out

    def _rat_feeds(
        self, feed_pool: "list[tuple[str, Expr]]", body: Expr | None
    ) -> "tuple[list[tuple[str, str]], list[list[Expr]]]":
        """(▸-feed text, shape) pairs plus each feed's own atoms, for
        every readable ℚ leaf in the pool — `h : A × B × C` contributes
        `h.0`/`h.1.0`/`h.1.1` like `_solver_facts`. `rle` leaves feed
        raw, `rlt`/`¬rle` through `of_<`, `≡` through `of_≡`; the rest
        are unreadable."""
        feeds: list[tuple[str, str]] = []
        fatoms: list[list[Expr]] = []
        for name, prop in feed_pool:
            for leaf, suffix in _prop_conjuncts(prop):
                sh = self._rat_leaf(leaf)
                if sh is None:
                    continue
                shape, (l, r) = sh
                fshape = {"le": "le", "lt": "lt", "nle": "lt", "eq": "eq"}.get(
                    shape
                )
                if fshape is None:
                    continue
                atoms: list[Expr] = []
                self._rat_term_atoms(l, body, atoms)
                self._rat_term_atoms(r, body, atoms)
                feeds.append((name + suffix, fshape))
                fatoms.append(atoms)
        return feeds, fatoms

    @staticmethod
    def _rat_binders(n: int, base: str, taken: set[str]) -> list[str]:
        """Fresh `e0`/`q0`/`g`-style binder names, avoiding anything in
        scope (a ▸-fed `e0` would otherwise capture the param `e0`)."""
        out: list[str] = []
        i = 0
        while len(out) < n:
            cand = f"{base}{i}"
            i += 1
            if cand not in taken:
                out.append(cand)
        return out

    def _rat_leaf_term(
        self,
        shape: str,
        feeds: "list[tuple[str, str]]",
        qs: list[str],
        denier: str,
    ) -> str:
        """The simp-body proof term for one leaf shape — `lin`/`decide`
        for `≤`, `refute` for `¬(≤)`, `to_≡` for `≡`, `of_≡`/`of_<` on
        the goal's own denial binder for `≠`/`≮`."""
        conv = [
            {"le": "", "lt": "of_< ", "eq": "of_≡ "}[s] + q
            for (_, s), q in zip(feeds, qs)
            if s != "skip"
        ]
        fs = " & ".join(conv)
        lin = (
            f"lin ({fs}) unfold follows in tt"
            if conv
            else "decide unfold follows in tt"
        )
        if shape == "le":
            return lin
        if shape in ("lt", "nle"):
            arg = f"{denier} & {fs}" if conv else denier
            return f"λ {denier}. refute ({arg}) unfold follows in tt"
        if shape == "eq":
            return f"to_≡ ({lin})"
        if shape == "neq":
            arg = f"of_≡ {denier} & {fs}" if conv else f"of_≡ {denier}"
            return f"λ {denier}. refute ({arg}) unfold follows in tt"
        if shape == "nlt":
            arg = f"of_< {denier} & {fs}" if conv else f"of_< {denier}"
            return f"λ {denier}. refute ({arg}) unfold follows in tt"
        if shape == "nnle":
            return f"λ {denier}. {denier} ({lin})"
        assert shape == "nneq"
        return f"λ {denier}. {denier} (to_≡ ({lin}))"

    def _rat_with(
        self,
        atoms: list[Expr],
        feeds: "list[tuple[str, str]]",
        shapes: "list[tuple[str, tuple[Expr, Expr]]]",
        taken: set[str],
    ) -> str:
        """Assemble `with ℚ_algebra [atoms] λ ρ e…. feeds ▸ rw (e…)
        (simp rules λ q…. body)` — or the degenerate `simp`/`▸`-only
        forms when the atom/feed lists are empty."""
        ctx = self.ctx
        assert ctx is not None
        # `simp` at `rw`'s argument position only elaborates when its
        # continuation is a `λ` — and a `λ` needs at least one ▸-fed
        # domain. With no real fact to feed, `of_int-of_nat 0` is a
        # concrete-typed stand-in (`tt` leaves `Unit`'s level free and
        # `◌▸◌` can't infer it).
        feed_items = feeds if feeds else [("of_int-of_nat 0", "skip")]
        nconv = sum(1 for _, s in feed_items if s != "skip")
        shape_set = {s for s, _ in shapes}
        fshape_set = {s for _, s in feed_items}
        lin_names = {"with", "◌▸◌"}
        if nconv >= 2 or (
            nconv >= 1 and shape_set & {"lt", "nle", "neq", "nlt"}
        ):
            lin_names.add("◌&◌")
        if shape_set & {"lt", "nle", "neq", "nlt"}:
            lin_names.add("refute")
        if shape_set & {"eq", "nneq"}:
            lin_names.add("to_≡")
        if "neq" in shape_set or "eq" in fshape_set:
            lin_names.add("of_≡")
        if "nlt" in shape_set or "lt" in fshape_set:
            lin_names.add("of_<")
        if shape_set & {"le", "nnle", "eq", "nneq"}:
            lin_names.add("lin" if nconv else "decide")
        for n in sorted(lin_names):
            ctx.use_ext("reals.Solver.Linear", n)
        ctx.use_ext("reals.Solver.Poly", "follows")
        for n in ("reify", "fold-//"):
            ctx.use_ext("reals.Solver.RatSolve", n)
        ctx.use_ext("reals.Rational.RatLaws", "ℚ_algebra")
        for n in ("of_int-of_nat", "of_int-neg", "fraction-of_nat", "neg-fraction"):
            ctx.use_ext("native.Rat", n)
        ctx.use("[]")
        qs = self._rat_binders(len(feed_items), "q", taken)
        denier = self._rat_binders(1, "g", {*taken, *qs})[0]
        body_term = _right_tuple(
            [
                self._rat_leaf_term(s, feed_items, qs, denier)
                for s, _ in shapes
            ]
        )
        rho = "ρ" if atoms else "[]"
        rules = (
            f"(reify, fold-// {rho}, of_int-of_nat, of_int-neg, "
            "fraction-of_nat, neg-fraction)"
        )
        simp = f"simp {rules} λ {' '.join(qs)}. {body_term}"
        chain = "".join(f"{txt} ▸ " for txt, _ in reversed(feed_items))
        if not atoms:
            return chain + simp
        es = self._rat_binders(len(atoms), "e", {*taken, *qs, denier})
        ctx.use("◌∷◌")
        atom_list = "[ " + ", ".join(self.render(a) for a in atoms) + " ]"
        rwt = f"rw ({', '.join(es)}) ({simp})"
        return (
            f"with ℚ_algebra {atom_list} λ ρ {' '.join(es)}. {chain}{rwt}"
        )

    def _rat_prop_proof(
        self,
        e: Expr,
        feed_pool: "list[tuple[str, Expr]]",
        body: Expr | None,
        taken: set[str],
    ) -> "str | None":
        """`with`-term when every leaf of the prop is a ℚ `cmp` — else
        None (the caller keeps its cascade)."""
        shapes = []
        for leaf, _ in _prop_conjuncts(e):
            sh = self._rat_leaf(leaf)
            if sh is None:
                return None
            shapes.append(sh)
        feeds, fatoms = self._rat_feeds(feed_pool, body)
        goal_atoms: list[Expr] = []
        for _, (l, r) in shapes:
            self._rat_term_atoms(l, body, goal_atoms)
            self._rat_term_atoms(r, body, goal_atoms)
        # Every ▸-fed fact is reified inside the `simp` scope, so *all*
        # atoms it mentions must be `with`-listed: a hypothesis whose
        # atoms straddle the list leaves a half-reified domain that
        # can't type as a `Holds` (the ▸-feed TypeMismatch). `rw`
        # searches the whole applied type — the goal *and* each fed
        # domain — so a kept feed's atoms are found in its own domain;
        # `with` can cover them even when the goal never mentions them.
        # The only unfeedable props are the ones whose atoms the
        # computation erases — their `let`s still feed the cascade.
        keep = [all(map(_rat_stable, al)) for al in fatoms]
        feeds = [f for f, k in zip(feeds, keep) if k]
        atoms = self._rat_order(
            _expr_uniq(
                goal_atoms
                + [a for al, k in zip(fatoms, keep) if k for a in al]
            ),
            body,
        )
        return self._rat_with(atoms, feeds, shapes, taken)
