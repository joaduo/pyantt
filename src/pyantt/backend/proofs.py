"""`_Renderer` mixin: the solver channel — call-site proof collection
and `first_of`/`omega`/`grind`/`ring` tactic cascades for int goals.
"""

from __future__ import annotations

from ..ir import (
    LFOLD_ACC,
    LFOLD_ELEM,
    LOOP_ACC,
    LOOP_CAP,
    LOOP_ELEM,
    LOOP_FUEL,
    LOOP_SRC,
    CalleeRef,
    Expr,
    Function,
    ListLoopHelper,
    LoopHelper,
    Sort,
    Ty,
    WhileLoopHelper,
)
from .constants import (
    _ARROW,
    _DIVISION,
    _FIRST_OF,
    _GRIND,
    _LET,
    _LINEAR,
    _OMEGA,
    _RING,
)
from .names import _fresh
from .sites import (
    _bool_prop,
    _call_sites_with_paths,
    _expr_has_kind,
    _grind_budget,
    _has_nonlinear_int,
    _int_cmp,
    _len_eq1,
    _list_psi,
    _list_rulesets,
    _loop_psi,
    _loop_sites_with_paths,
    _prop_conjuncts,
    _prop_leaf,
    _right_tuple,
    _subst_contract,
    _subst_var,
    _tonat_sources,
    _uses_divmod,
)
class _ProofMixin:

    # -- solver channel ---------------------------------------------------
    #
    # Contract conjuncts carrying a nonlinear int product (`a*b`, both
    # sides non-literal) or power (`x**k`) are discharged by the bundled
    # `solver` lib instead of the cascade — `first_of` cannot hold solver
    # calls, so the spec proof becomes a per-conjunct tuple mirroring the
    # goal's `×` structure (right-nested, `infixr 2`). `ring` closes bare
    # `≡` identities; `nlinarith` (a superset of `linarith`) closes
    # order/≠/fact-using ≡ goals with the readable requires binders
    # listed after `over ℤ_linear`. Everything else keeps
    # `first_of (omega (…), grind (…), search positive)` — `search
    # positive` being the only solver entry `first_of` admits, and free
    # here since the module already imports `solver.OrderLaws`.

    def _solver_op(self, e: Expr, body: Expr | None = None) -> str | None:
        """"eq" for a solver-callable `≡` conjunct, "ord" for an order or
        negated one — else None (keeps the cascade). `specref` leaves are
        chased to their abbrev body: an `abbrev` is transparent, so
        `reify` reads the spec's statement, not its name. A `result` leaf
        also triggers through `body` — `unfolding f` exposes it to
        `reify` — but only for a solver-safe body: `ite`/`call`/
        `loopcall`/`shadowcall` hide the case splits and callee facts
        that make the cascade the better proof there."""
        leaf = _prop_leaf(e, self.ctx.spec_bodies)  # type: ignore[union-attr]
        target = leaf
        negated = False
        if leaf.kind == "pnot" and len(leaf.children) == 1:
            negated = True
            target = _prop_leaf(leaf.children[0], self.ctx.spec_bodies)  # type: ignore[union-attr]
        if not _int_cmp(target):
            return None
        nonlinear = _has_nonlinear_int(target)
        if (
            not nonlinear
            and body is not None
            and _expr_has_kind(target, "result")
            and _has_nonlinear_int(body)
            and not _expr_has_kind(body, "ite")
            and not _expr_has_kind(body, "call")
            and not _expr_has_kind(body, "loopcall")
            and not _expr_has_kind(body, "shadowcall")
        ):
            nonlinear = True
        if not nonlinear:
            return None
        if negated:
            return "ord"
        return "eq" if leaf.value == "==" else "ord"

    def _solver_readable(self, e: Expr) -> bool:
        """Whether `reify` reads this prop as a solver fact: an int
        comparison, possibly `¬`-negated (`×`/`⊎`/`↔`/`∀`/Bool-coerced
        hypotheses are not read — they are simply not listed)."""
        leaf = _prop_leaf(e, self.ctx.spec_bodies)  # type: ignore[union-attr]
        if leaf.kind == "pnot" and len(leaf.children) == 1:
            leaf = _prop_leaf(leaf.children[0], self.ctx.spec_bodies)  # type: ignore[union-attr]
        return _int_cmp(leaf)

    def _solver_facts(self, requires: list[Expr], binders: list[str]) -> list[str]:
        """Fact terms for `over ℤ_linear & …`: the requires/path binders
        `reify` can read, flattened over `×` — `(h : A × B × C)`
        contributes `h.0`, `h.1.0`, `h.1.1`."""
        facts: list[str] = []
        for r, h in zip(requires, binders):
            for leaf, suffix in _prop_conjuncts(r):
                if self._solver_readable(leaf):
                    facts.append(h + suffix)
        return facts

    def _solver_call(self, op: str, facts: list[str]) -> str:
        """`ring (reify atoms) tt` for a bare `≡` conjunct; otherwise
        `nlinarith (over ℤ_linear & …) (reify atoms) found tt` — needed
        for `≡` goals that consume requires facts too (`ring` reads none)."""
        ctx = self.ctx
        assert ctx is not None
        if op == "eq" and not facts:
            ctx.use_ext("solver.Ring", "ring")
            ctx.use_ext("solver.Ring", "atoms")
            ctx.use_ext(ctx.solver_mod, "ℤ_setting")
            return f"{_RING} (reify atoms) tt"
        for n in ("nlinarith", "over", "found"):
            ctx.use_ext("solver.Linarith", n)
        ctx.use_ext("solver.Ring", "atoms")
        ctx.use_ext(ctx.solver_mod, "ℤ_linear")
        if facts:
            ctx.use_ext("solver.Linarith", "◌&◌")
        fs = "".join(f" & {f}" for f in facts)
        return f"nlinarith (over ℤ_linear{fs}) (reify atoms) found tt"

    def _use_search_ruleset(self, name: str) -> None:
        """Import a `solver.OrderLaws` ruleset instantiated at `ℤ_ordered`
        (`positive`/`monotone` — the `search` calls `first_of` admits)."""
        ctx = self.ctx
        assert ctx is not None
        ctx.use_ext(ctx.solver_mod, "ℤ_ordered")
        ctx.use_ext("solver.OrderLaws ℤ_ordered", name)

    def _conjunct_proof(
        self,
        e: Expr,
        facts: list[str],
        cascade: str,
        body: Expr | None,
        rfacts: "list[tuple[str, Expr]]" = (),
        taken: "set[str] | None" = None,
        rat_ok: bool = False,
    ) -> str:
        """Proof term for one `×`-conjunct: `all`/`pand` recurse into a
        right-nested tuple matching the goal's `×` shape; a solver
        conjunct gets `ring`/`nlinarith` (ℤ) or a `with ℚ_algebra …`
        term (ℚ, when `rat_ok`); anything else the cascade."""
        if e.kind == "pand" and len(e.children) == 2:
            l = self._conjunct_proof(
                e.children[0], facts, cascade, body, rfacts, taken, rat_ok
            )
            r = self._conjunct_proof(
                e.children[1], facts, cascade, body, rfacts, taken, rat_ok
            )
            return f"({l}, {r})"
        if e.kind == "all":
            if not e.children:
                return "tt"  # `pa.all()` renders `Unit {0}`
            terms = [
                self._conjunct_proof(c, facts, cascade, body, rfacts, taken, rat_ok)
                for c in e.children
            ]
            return _right_tuple(terms)
        if rat_ok:
            p = self._rat_prop_proof(e, rfacts, body, taken or set())
            if p is not None:
                return p
        op = self._solver_op(e, body)
        if op is not None:
            return self._solver_call(op, facts)
        return cascade

    def _solver_spec_proof(
        self,
        clauses: list[Expr],
        facts: list[str],
        cascade: "Callable[[], str]",
        body: Expr | None = None,
        rfacts: "list[tuple[str, Expr]]" = (),
        taken: "set[str] | None" = None,
        rat_ok: bool = False,
        z_ok: bool = True,
    ) -> str:
        """A decl's proof term: `cascade()` unchanged when no conjunct
        triggers the solver channel, else a per-conjunct tuple (solver
        calls where triggered, `cascade()` + `search positive`
        elsewhere). `body` is the function's compiled body — the
        `result` unfolding the solver sees through. `rfacts` is the
        ℚ-channel feed pool: `(binder name, prop)` pairs — requires
        hypotheses plus the `rq`/`en` let-bindings of an instantiated
        callee contract — flattened over `×` and ▸-fed. `z_ok` gates the
        ℤ solver channel: off when `en`/`rq` lets exist, whose facts
        (`of_nat (up …)` spellings, `⊎` premises) `reify` can't read —
        those conjuncts keep the cascade, as before. `cascade` is a
        thunk: building the `first_of` registers its ruleset imports,
        so it is only called when a `first_of` is actually emitted."""
        trig = [
            (rat_ok and self._rat_leaf(l) is not None)
            or (z_ok and self._solver_op(l, body) is not None)
            for e in clauses
            for l, _ in _prop_conjuncts(e)
        ]
        if not any(trig):
            return cascade()
        if all(trig):
            hybrid = ""
        else:
            # mixed goal: `search positive` joins the conjuncts' cascade —
            # only imported when a `first_of` is actually emitted.
            self._use_search_ruleset("positive")
            hybrid = cascade()[:-1] + ", search positive)"
        return _right_tuple(
            [
                self._conjunct_proof(e, facts, hybrid, body, rfacts, taken, rat_ok)
                for e in clauses
            ]
        )

    def _hyp_name(self, taken: set[str]) -> str:
        if "h" not in taken:
            return "h"
        i = 1
        while f"h{i}" in taken:
            i += 1
        return f"h{i}"

    def _proof(
        self, fn: Function, spec_name: str, taken: set[str], req_binders: list[str]
    ) -> str:
        """Proof term: `tt` for empty ensures, else `first_of (omega, grind)`
        — or the solver channel's per-conjunct tuple when a conjunct
        carries a nonlinear int `*`/`**` (`req_binders` are the requires
        hypothesis names, listed as facts after `over ℤ_linear`).

        `omega` is the fast path for linear arithmetic; `grind` adds case
        splits (needed for `cond`/if bodies and Bool tests). Both share the
        `linear` ruleset for ℤ, plus `division` when `/` or `%` appear.

        When the body calls contracted functions the proof is a let-script:
        for each call site (post-order — inner calls first), the callee's
        `requires` instantiated at the call arguments are discharged as `rq`
        subgoals, then `callee_spec args rq…` yields the instantiated
        `ensures` as an `en` hypothesis. Under an `ite` path both take
        implication shape (`P → rq`, `P → en`) — the `while`-site feed —
        so branch-local facts reach the `rq` discharge. Let-bound facts
        are in scope for later tactics, so the final cascade needs no
        explicit arguments — and a callee `requires` that does not follow
        is rejected loudly.

        In holes mode the proof is a named hole `?<spec>` admitted by
        signature under `antt check --allow-holes`; the cascade's imports
        are still recorded so a hand-filled proof can use them.
        """
        contract_trees = [*fn.requires, *fn.ensures]
        sum_lets = any(
            _expr_has_kind(t, "lfold")
            for t in [*contract_trees, *self._spec_bodies(contract_trees)]
        )
        instantiated, loop_lets, loop_goal_exprs, loop_facts = self._collect_sites(
            fn.body, None, taken, sum_lets
        )
        trivial = not fn.ensures or all(
            e.kind == "pconst" and e.value for e in fn.ensures
        )
        if trivial and not instantiated and not loop_lets and fn.tactics is None:
            # goal is `Unit` / `Unit {0}` — `tt` proves it
            return f"?{spec_name}" if self.ctx.holes else "tt"  # type: ignore[union-attr]
        trees = list(fn.ensures) + [fn.body] + list(fn.requires) + loop_goal_exprs
        for _, _, _, reqs, ens in instantiated:
            trees += reqs + ens
        trees += self._spec_bodies(trees)
        if self.ctx.holes:  # type: ignore[union-attr]
            if any(_uses_divmod(t) for t in trees):
                self.ctx.use(_DIVISION)  # type: ignore[union-attr]
            self.ctx.use(_LINEAR)  # type: ignore[union-attr]
            return f"?{spec_name}"
        req_pool = list(zip(req_binders, fn.requires))
        lets: list[str] = []
        rat_pool = [*req_pool, *loop_facts]
        if instantiated:
            # `en`/`rq` lets are ▸-fed into the ℚ channel: the callee's
            # instantiated `ensures` is a fact `reify` reads, unlike the
            # ℤ channel where they stay opaque.
            lets, rat_pool = self._callee_lets(
                instantiated, taken, rat_pool, fn.body
            )
        if trivial:
            # `tt` proves a Unit goal — the en-lets still carry facts but
            # no tactic list is emitted, so no imports are recorded.
            final = "tt"
        elif fn.tactics is not None:
            # `tactics=` on @pa.contract: the verbatim `first_of` argument
            # list replaces the default cascade — or, with `term=`, the
            # whole verbatim proof term (`first_of` holds no raw terms).
            self._register_tactic_imports(fn.tactics)
            final = (
                fn.tactics
                if fn.tactics_term
                else f"{_FIRST_OF} ({fn.tactics})"
            )
        else:
            def _cascade() -> str:
                sets = [_LINEAR]
                sets += self._lemma_entries()
                if any(_uses_divmod(t) for t in trees):
                    sets.append(_DIVISION)
                    self.ctx.use(_DIVISION)  # type: ignore[union-attr]
                self.ctx.use(_LINEAR)  # type: ignore[union-attr]
                rs: set[str] = set()
                for t in trees:
                    _list_rulesets(t, rs)
                for name in sorted(rs):
                    self.ctx.use(name)  # type: ignore[union-attr]
                    sets.append(name)
                # `up`-wrapped fuel sources need `one_part` (the ℤ→ℕ
                # parts lemma) in the tactic list for omega/grind to
                # case-split.
                one_parts: list[Expr] = []
                for t in trees:
                    _tonat_sources(t, one_parts)
                for q in dict.fromkeys(one_parts):
                    self.ctx.use("one_part")  # type: ignore[union-attr]
                    sets.append(f"one_part ({self.render(q)})")
                lst = f"({', '.join(sets)})"
                return (
                    f"{_FIRST_OF} ({_OMEGA} {lst}, "
                    f"{_GRIND} {lst}{_grind_budget(trees)})"
                )

            if instantiated or loop_lets:
                final = self._solver_spec_proof(
                    list(fn.ensures),
                    self._solver_facts(list(fn.requires), req_binders),
                    _cascade,
                    body=fn.body,
                    rfacts=rat_pool,
                    taken=taken,
                    rat_ok=True,
                    z_ok=False,
                )
            else:
                final = self._solver_spec_proof(
                    list(fn.ensures),
                    self._solver_facts(list(fn.requires), req_binders),
                    _cascade,
                    body=fn.body,
                    rfacts=req_pool,
                    taken=taken,
                    rat_ok=True,
                )
        if not instantiated and not loop_lets:
            return final
        return " ".join([*lets, *loop_lets, final])

    def _collect_sites(
        self,
        body: Expr,
        skip: "frozenset[CalleeRef] | None",
        taken: set[str],
        sum_lets: bool = False,
    ) -> tuple[
        list[
            tuple[
                Function,
                Expr,
                tuple[tuple[Expr, bool], ...],
                list[Expr],
                list[Expr],
            ]
        ],
        list[str],
        list[Expr],
        list[tuple[str, Expr]],
    ]:
        """Instantiate callee contracts at `call` sites (post-order) and
        build `en` lets for `loopcall` sites. Each site carries its `ite`
        path (`(cond, polarity)` pairs) so `_callee_lets` can give the
        `rq`/`en` facts the implication shape `P → …` that `while` sites
        already get — a call inside a branch only ran under that
        polarity. A site whose `value` is in `skip` — the recursion
        group's calls, re-encoded as IH entries by the fuel workers — is
        excluded. `sum_lets` (a contract mentions `pa.sum`, an `lfold`
        node) additionally feeds each list helper's fold
        characterizations: `E_j src c… ≡ foldr (λ x a. d + a) 𝟘 src`
        per shadow acc, `F_j src c… a ≡ foldl (λ a x. σ) a src` per
        `"fold"` acc — generated decl names auto-appended as facts,
        never a name the user must know. Returns (instantiated sites,
        loop en-let lines, loop goal exprs for the ruleset scan,
        let-bound `(name, prop)` facts the ℚ channel can ▸-feed)."""
        skip = skip or frozenset()
        instantiated: list[
            tuple[
                Function,
                Expr,
                tuple[tuple[Expr, bool], ...],
                list[Expr],
                list[Expr],
            ]
        ] = []
        for site, site_path in _call_sites_with_paths(body):
            if site.value in skip:
                continue
            callee = self.ctx.module_fns[site.value]  # type: ignore[union-attr]
            pmap = {p.name: a for p, a in zip(callee.params, site.children)}
            instantiated.append(
                (
                    callee,
                    site,
                    site_path,
                    [_subst_contract(r, pmap, site) for r in callee.requires],
                    [_subst_contract(e, pmap, site) for e in callee.ensures],
                )
            )

        # Loop helpers: for each `loopcall` site an `en` let instantiates
        # the helper's invariant at the actual args:
        #   let en : (L fuel args).j ≡ acc_j + of_nat fuel · d_j [× …]
        #         = L_spec fuel args in        (range)
        #   let en : (L xs args).j ≡ acc_j ⊕ Ψ_j [× …]
        #         = L_spec xs args in          (list)
        # Callees inside instantiated Ψs get their own rq/en lets too —
        # under the loop site's `ite` path (`base`), the same polarity the
        # loop itself ran under.
        def instantiate_calls_in(
            psi: Expr, base: tuple[tuple[Expr, bool], ...]
        ) -> None:
            for cs, cs_path in _call_sites_with_paths(psi, base):
                if cs.value in skip:
                    continue
                callee = self.ctx.module_fns[cs.value]  # type: ignore[union-attr]
                cpmap = {p.name: a for p, a in zip(callee.params, cs.children)}
                instantiated.append(
                    (
                        callee,
                        cs,
                        cs_path,
                        [_subst_contract(r, cpmap, cs) for r in callee.requires],
                        [_subst_contract(e, cpmap, cs) for e in callee.ensures],
                    )
                )

        loop_lets: list[str] = []
        loop_goal_exprs: list[Expr] = []
        let_facts: list[tuple[str, Expr]] = []
        seen_lensum: set[str] = set()
        for site, site_path in _loop_sites_with_paths(body):
            h = self.ctx.loop_helpers[str(site.value)]  # type: ignore[union-attr]
            if isinstance(h, WhileLoopHelper):
                # A `while` site yields the entry invariant `rq`, the
                # fuel premise `rqm` (`up m₀ ≤ₙ up m₀`) and the exit fact
                # `en` (invariant ∧ ¬cond at the result state). Under an
                # `ite` path the facts take implication shape `P → …`:
                # the loop only ran under that polarity, and the proof is
                # unconditional (an implication needn't hold to be let).
                ncap = len(h.caps)
                arg_map = {
                    c: site.children[1 + i]
                    for i, (c, _) in enumerate(h.caps)
                }
                arg_map.update(
                    {
                        a: site.children[1 + ncap + j]
                        for j, (a, _) in enumerate(h.accs)
                    }
                )
                i0 = _subst_contract(h.invariant, arg_map, site)
                m0 = _subst_contract(h.measure, arg_map, site)
                post_map = dict(arg_map)
                post_map.update(
                    {
                        a: (site if len(h.accs) == 1 else Expr.proj(site, j, loc=site.loc))
                        for j, (a, _) in enumerate(h.accs)
                    }
                )
                post = Expr(
                    "all", Sort.PROP,
                    children=(
                        _subst_contract(h.invariant, post_map, site),
                        _subst_contract(_bool_prop(h.cond, False), post_map, site),
                    ),
                )
                for t in (i0, m0, post):
                    instantiate_calls_in(t, site_path)
                path_props = [_bool_prop(c, pol) for c, pol in site_path]
                self.ctx.use("up")  # type: ignore[union-attr]
                self.ctx.use("◌≤ₙ◌")  # type: ignore[union-attr]
                site_trees = [i0, m0, post, *path_props]
                sets = self._arith_args(site_trees, [m0])
                rlst = f"({', '.join(sets)})"
                budget = _grind_budget(site_trees)
                rq = _fresh("rq", taken)
                rq_ty = _ARROW.join(
                    [*(f"({self.render(p)})" for p in path_props),
                     f"({self.render(i0)})"]
                )
                loop_lets.append(
                    f"{_LET}{rq} : {rq_ty} = "
                    f"{_FIRST_OF} ({_OMEGA} {rlst}, {_GRIND} {rlst}{budget}) in"
                )
                rqm = _fresh("rq", taken)
                m0s = self.render(m0)
                loop_lets.append(
                    f"{_LET}{rqm} : (up ({m0s}) ≤ₙ up ({m0s})) = "
                    f"{_FIRST_OF} ({_OMEGA} {rlst}, {_GRIND} {rlst}{budget}) in"
                )
                en = _fresh("en", taken)
                post_s = self.render(post)
                app = (
                    f"{self.ctx.loop_spec_names[h.id]} "  # type: ignore[union-attr]
                    f"{self._app_args(site.children)}"
                ).rstrip()
                if not path_props:
                    loop_lets.append(
                        f"{_LET}{en} : ({post_s}) = {app} {rqm} {rq} in"
                    )
                    let_facts.append((en, post))
                else:
                    en_ty = _ARROW.join(
                        [*(f"({self.render(p)})" for p in path_props),
                         f"({post_s})"]
                    )
                    elst = f"({', '.join([*sets, app, rqm, rq])})"
                    loop_lets.append(
                        f"{_LET}{en} : {en_ty} = "
                        f"{_FIRST_OF} ({_OMEGA} {elst}, {_GRIND} {elst}{budget}) in"
                    )
                loop_goal_exprs += [i0, post]
                continue
            ncap = len(h.caps)
            if isinstance(h, LoopHelper):
                pmap = {LOOP_FUEL: site.children[0]}
                psis = [_loop_psi(a, d) for a, d in zip(h.accs, h.deltas)]
            else:
                pmap = {LOOP_SRC: site.children[0]}
                psis = [_list_psi(h, j) for j in range(len(h.accs))]
            pmap.update(
                {LOOP_CAP + c: a for (c, _), a in zip(h.caps, site.children[1:1 + ncap])}
            )
            pmap.update(
                {LOOP_ACC + a: e for a, e in zip(h.accs, site.children[1 + ncap:])}
            )
            en_exprs: list[Expr] = []
            for j, psi_t in enumerate(psis):
                lhs = (
                    site
                    if len(h.accs) == 1
                    else Expr.proj(site, j)
                )
                psi = _subst_contract(psi_t, pmap, site)
                en_exprs.append(
                    Expr("cmp", Sort.PROP, value="==", children=(lhs, psi))
                )
                instantiate_calls_in(psi, site_path)
            loop_goal_exprs.extend(en_exprs)
            en_type = (
                en_exprs[0]
                if len(en_exprs) == 1
                else Expr("all", Sort.PROP, children=tuple(en_exprs))
            )
            en = _fresh("en", taken)
            app = f"{self.ctx.loop_spec_names[h.id]} {self._app_args(site.children)}"  # type: ignore[union-attr]
            loop_lets.append(f"{_LET}{en} : ({self.render(en_type)}) = {app} in")
            let_facts.append((en, en_type))
            if not isinstance(h, ListLoopHelper):
                continue
            # scaffolding facts, let-bound so the final cascade reads
            # them: `len (E src c…)` relations per list shadow — the
            # exact `≡ len src` for ≡1-element deltas (via `E_length`,
            # premise `(λ _a. grind (lengths))`), the `≤ len src` bound
            # for other ≤1-element deltas (via `E_lenle`) — and the
            # family's `Σ len E_j ≡ len src` complementarity sum.
            src_arg, cap_args = site.children[0], site.children[1 : 1 + ncap]
            if sum_lets:
                # `pa.sum` appears in the contract — feed the cascade
                # the `≡ foldr`/`≡ foldl` characterization of every acc
                # that has one (the `x`-element/`a`-accumulator binder
                # keys of the `lfold` node are renamed onto the LFOLD
                # sentinels so each renders as the decl's own step).
                for j in range(len(h.accs)):
                    ty = h.acc_tys[j]
                    ev = Expr(
                        "var", h.elem_ty.sort, value=LFOLD_ELEM, ty=h.elem_ty
                    )
                    av = Expr("var", ty.sort, value=LFOLD_ACC, ty=ty)
                    if h.shadows[j] is not None:
                        d = _subst_var(h.shadows[j], LOOP_ELEM, ev)
                        for (c, _), arg in zip(h.caps, cap_args):
                            d = _subst_var(d, LOOP_CAP + c, arg)
                        step = (
                            Expr("append", ty.sort, children=(d, av), ty=ty)
                            if ty.listish
                            else Expr(
                                "binop", ty.sort, value="+",
                                children=(d, av), ty=ty,
                            )
                        )
                        zero = (
                            Expr.list((), ty=ty)
                            if ty.listish
                            else Expr.const(0)
                        )
                        rhs = Expr(
                            "lfold", ty.sort, value="r",
                            children=(src_arg, zero, step), ty=ty,
                        )
                        lhs = Expr(
                            "shadowcall", ty.sort, value=(h.id, j),
                            children=(src_arg, *cap_args), ty=ty,
                        )
                        char = self.ctx.shadow_aux_names[(h.id, j)][0]  # type: ignore[union-attr]
                        app_args = (src_arg, *cap_args)
                    elif h.acc_ops[j] == "fold":
                        acc_arg = site.children[1 + ncap + j]
                        sigma = _subst_var(
                            h.deltas[j], LOOP_ACC + h.accs[j], av
                        )
                        sigma = _subst_var(sigma, LOOP_ELEM, ev)
                        for (c, _), arg in zip(h.caps, cap_args):
                            sigma = _subst_var(sigma, LOOP_CAP + c, arg)
                        rhs = Expr(
                            "lfold", ty.sort, value="l",
                            children=(src_arg, acc_arg, sigma), ty=ty,
                        )
                        lhs = Expr(
                            "foldcall", ty.sort, value=(h.id, j),
                            children=(src_arg, *cap_args, acc_arg), ty=ty,
                        )
                        char = self.ctx.fold_char_names[(h.id, j)]  # type: ignore[union-attr]
                        app_args = (src_arg, *cap_args, acc_arg)
                    else:
                        continue
                    goal = Expr(
                        "cmp", Sort.PROP, value="==", children=(lhs, rhs)
                    )
                    en = _fresh("en", taken)
                    app = f"{char} {self._app_args(app_args)}"
                    loop_lets.append(
                        f"{_LET}{en} : ({self.render(goal)}) = {app} in"
                    )
                    let_facts.append((en, goal))
            for j, sh in enumerate(h.shadows):
                if sh is None or not h.acc_tys[j].listish:
                    continue
                aux = self.ctx.shadow_aux_names[(h.id, j)]  # type: ignore[union-attr]
                e_app = Expr(
                    "shadowcall", h.acc_tys[j].sort, value=(h.id, j),
                    children=(src_arg, *cap_args), ty=h.acc_tys[j],
                )
                e_len = Expr("len", Sort.INT, children=(e_app,), ty=Ty.INT)
                src_len = Expr("len", Sort.INT, children=(src_arg,), ty=Ty.INT)
                if _len_eq1(sh):
                    goal = Expr(
                        "cmp", Sort.PROP, value="==", children=(e_len, src_len)
                    )
                    en = _fresh("en", taken)
                    app = (
                        f"{aux[1]} {self._app_args((src_arg, *cap_args))} "
                        f"(λ _a. {_GRIND} (linear, lengths){_grind_budget([sh])})"
                    )
                elif aux[2]:
                    goal = Expr(
                        "cmp", Sort.PROP, value="<=", children=(e_len, src_len)
                    )
                    en = _fresh("en", taken)
                    app = f"{aux[2]} {self._app_args((src_arg, *cap_args))}"
                else:
                    continue
                self.ctx.use(_LINEAR)  # type: ignore[union-attr]
                self.ctx.use("lengths")  # type: ignore[union-attr]
                loop_goal_exprs.append(goal)
                loop_lets.append(
                    f"{_LET}{en} : ({self.render(goal)}) = {app} in"
                )
                let_facts.append((en, goal))
            fam = self.ctx.lensum_members.get(h.id)  # type: ignore[union-attr]
            if fam is not None and fam.name not in seen_lensum:
                seen_lensum.add(fam.name)
                terms = [
                    Expr(
                        "len", Sort.INT,
                        children=(
                            Expr(
                                "shadowcall", Sort.LIST, value=(hid, j),
                                children=(src_arg, *cap_args),
                                ty=self.ctx.loop_helpers[hid].acc_tys[j],  # type: ignore[union-attr]
                            ),
                        ),
                        ty=Ty.INT,
                    )
                    for hid, j in fam.members
                ]
                total = terms[0]
                for t in terms[1:]:
                    total = Expr(
                        "binop", Sort.INT, value="+", children=(total, t)
                    )
                goal = Expr(
                    "cmp", Sort.PROP, value="==",
                    children=(total, Expr("len", Sort.INT, children=(src_arg,), ty=Ty.INT)),
                )
                en = _fresh("en", taken)
                app = f"{fam.name} {self._app_args((src_arg, *cap_args))}"
                loop_goal_exprs.append(goal)
                loop_lets.append(
                    f"{_LET}{en} : ({self.render(goal)}) = {app} in"
                )
                let_facts.append((en, goal))
        return instantiated, loop_lets, loop_goal_exprs, let_facts

    def _callee_lets(
        self,
        instantiated: list[
            tuple[
                Function,
                Expr,
                tuple[tuple[Expr, bool], ...],
                list[Expr],
                list[Expr],
            ]
        ],
        taken: set[str],
        pool: "list[tuple[str, Expr]]",
        body: Expr | None,
    ) -> "tuple[list[str], list[tuple[str, Expr]]]":
        """`let rq/en` lines for instantiated callee contracts; also the
        `(name, prop)` feed pool for the ℚ channel, grown by each let —
        a `rq` proven by `with`/`lin` keeps the cascade as fallback.

        Under an `ite` path the facts take the implication shape `P → …`
        that `while` sites already get: the call only ran under that
        polarity, so the `rq` subgoal proves `P → requires` (the path
        conditions are premises the cascade can spend) and the `en` fact
        is `P → ensures` — unconditional lets either way (an implication
        needn't hold to be let). Implication-shaped lets aren't ▸-fed to
        the ℚ channel — like `while` `en`s, they stay cascade-visible."""
        lets: list[str] = []
        for callee, site, site_path, reqs, ens in instantiated:
            path_props = [_bool_prop(c, pol) for c, pol in site_path]
            prefix = [f"({self.render(p)})" for p in path_props]
            rq_names: list[str] = []
            for r in reqs:
                rq = _fresh("rq", taken)
                proof = (
                    self._rat_prop_proof(r, pool, body, taken)
                    if not path_props
                    else None
                )
                if proof is None:
                    trees = [r, *path_props]
                    inner = _LINEAR
                    if _uses_divmod(r) or any(
                        _uses_divmod(b) for b in self._spec_bodies([r])
                    ):
                        inner += ", " + _DIVISION
                        self.ctx.use(_DIVISION)  # type: ignore[union-attr]
                    self.ctx.use(_LINEAR)  # type: ignore[union-attr]
                    entries = self._lemma_entries()
                    if entries:
                        inner += ", " + ", ".join(entries)
                    rlst = f"({inner})"
                    proof = (
                        f"{_FIRST_OF} ({_OMEGA} {rlst}, "
                        f"{_GRIND} {rlst}{_grind_budget(trees)})"
                    )
                rq_ty = _ARROW.join([*prefix, f"({self.render(r)})"])
                lets.append(f"{_LET}{rq} : {rq_ty} = {proof} in")
                rq_names.append(rq)
                if not path_props:
                    pool.append((rq, r))
            if ens:
                en = _fresh("en", taken)
                goal = " × ".join(f"({self.render(e)})" for e in ens)
                app = self.ctx.qual(  # type: ignore[union-attr]
                    callee.module, self.ctx.spec_names[callee.ref]
                )
                if site.children:
                    app += f" {self._app_args(site.children)}"
                if not path_props:
                    if rq_names:
                        app += " " + " ".join(rq_names)
                    lets.append(f"{_LET}{en} : ({goal}) = {app} in")
                    pool.append(
                        (
                            en,
                            ens[0]
                            if len(ens) == 1
                            else Expr("all", Sort.PROP, children=tuple(ens)),
                        )
                    )
                else:
                    en_ty = _ARROW.join([*prefix, f"({goal})"])
                    site_trees = [*reqs, *ens, *path_props]
                    sets = self._arith_args(site_trees, [], site_trees)
                    elst = f"({', '.join([*sets, app, *rq_names])})"
                    lets.append(
                        f"{_LET}{en} : {en_ty} = "
                        f"{_FIRST_OF} ({_OMEGA} {elst}, "
                        f"{_GRIND} {elst}{_grind_budget(site_trees)}) in"
                    )
        return lets, pool
