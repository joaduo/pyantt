"""`_Renderer` mixin: Python-function emission — signatures, clause
bodies, and the fuel-parameterized `while` workers.
"""

from __future__ import annotations

from ..ir import Expr, Function, Sort
from .constants import (
    _ARROW,
    _DIVISION,
    _FIRST_OF,
    _GRIND,
    _LINEAR,
    _OMEGA,
    _UNFOLDING,
)
from .mounts import _ext_decls
from .names import _module_file
from .sites import (
    _bool_prop,
    _deadify,
    _expr_has_kind,
    _grind_budget,
    _group_call_paths,
    _list_rulesets,
    _mod_atoms,
    _subst_contract,
    _tonat_sources,
    _uses_divmod,
)
class _FnMixin:

    # -- functions ------------------------------------------------------

    def render_function(
        self, fn: Function, antt_name: str, spec_name: str, param_names: dict[str, str]
    ) -> str:
        assert self.ctx is not None
        self.ctx.fn_name = antt_name
        self.ctx.param_names = param_names
        self.ctx.result_args = " ".join(param_names.values())
        self.ctx.workers = {}
        self.ctx.worker_specs = {}
        self.ctx.fuel_name = ""

        lines: list[str] = []
        if fn.loc:
            lines.append(f"-- {_module_file(fn.module)}:{fn.loc.line} `{fn.name}`")
        # signature: anonymous telescope of param types -> return type
        tys = [self._ty(p.ty) for p in fn.params]
        tys.append(self._ty(fn.return_ty))
        sig = _ARROW.join(tys) if tys else "Unit"
        lines.append(f"pub {antt_name} : {sig}")
        if fn.params:
            binders = " ".join(param_names[p.name] for p in fn.params)
            lines.append(f"{antt_name} {binders} = {self.render(fn.body)}")
        else:
            lines.append(f"{antt_name} = {self.render(fn.body)}")
        lines.append("")

        # spec: (params) → [requires →]* ensures
        telescope: list[str] = [f"({param_names[p.name]} : {self._ty(p.ty)})" for p in fn.params]
        for req in fn.requires:
            telescope.append(f"({self.render(req)})")
        goal = self._ensures_goal(fn)
        spec_sig = _ARROW.join([*telescope, goal])
        lines.append(f"pub {spec_name} : {spec_sig}")
        unfold_names = [antt_name, *self._loop_unfolds(fn)]
        # `Option-elim` is unfoldable: spec goals reduce through a body's
        # `x is None` test only when it's named on the unfolding line.
        if any(
            _expr_has_kind(t, "isnone")
            for t in (fn.body, *fn.requires, *fn.ensures)
        ):
            unfold_names.append("Option-elim")
            self.ctx.use("Option-elim")
        # `pa.antt` decls are opaque by default: naming them opens them
        # for this spec (they must be declared `unfoldable pub`).
        unfold_names.extend(self._spec_unfolds(fn))
        lines.append(f"{_UNFOLDING}{' '.join(unfold_names)}")
        clause_args = [param_names[p.name] for p in fn.params]
        taken = set(clause_args) | set(self.ctx.antt_names.values()) | set(self.ctx.quals)
        for _ in fn.requires:
            hyp = self._hyp_name(taken)
            taken.add(hyp)
            clause_args.append(hyp)
        proof = self._proof(fn, spec_name, taken, clause_args[len(fn.params):])
        lines.append(f"{spec_name} {' '.join(clause_args)} = {proof}".rstrip())
        lines.append("")
        return "\n".join(lines)

    def render_rec_function(
        self,
        fn: Function,
        antt_name: str,
        spec_name: str,
        worker_name: str,
        worker_spec_name: str,
        size_names: list[str],
        param_names: dict[str, str],
        fuel_name: str,
    ) -> str:
        """Recursive function: fuel recursion on native ℕ (the same
        pattern `render_loop_helper` uses for bounded loops).

        `f p = <body with f(args')>` becomes — with measure `m = fn.decreases`:

        ```antt
        f_rec : ℕ → T… → R
        f_rec zero p     = <body, each self-call ↦ dead const of sort R>
        f_rec (suc k) p  = <body, each self-call ↦ f_rec k args'>

        f : T… → R
        f p = f_rec (up m) p

        f_rec_spec : (k : ℕ) → (p : T)… → (up m ≤ₙ k → req… → ens[f_rec k p/result])
        f_size_i   : (p : T)… → (req…) → (pathcond…) → (m'_i < m)   -- per site
        f_spec     : (p : T)… → (req…) → ens                         -- public contract
        ```

        Running the body (with dead calls) at `zero` is what makes fuel
        `up m` sufficient: `f_rec (up m)` allows `up m` nested calls plus
        one top-level evaluation, exactly matching a chain that decreases
        `m` by ≥ 1 per call. Each `f_rec_spec` IH carries the `up m' ≤ₙ k`
        premise so dead base-clause calls can't fire it.
        """
        assert self.ctx is not None
        m = fn.decreases
        assert m is not None and m.sort is Sort.INT
        ctx = self.ctx
        ctx.fn_name = antt_name
        ctx.param_names = param_names
        ctx.result_args = " ".join(param_names.values())
        ctx.workers = {fn.ref: worker_name}
        ctx.worker_specs = {fn.ref: worker_spec_name}
        ctx.fuel_name = ""

        lines: list[str] = []
        if fn.loc:
            lines.append(
                f"-- {_module_file(fn.module)}:{fn.loc.line} `{fn.name}` "
                f"(recursive, decreases {fn.decreases.kind})"
            )
        binders = " ".join(param_names[p.name] for p in fn.params)
        dead = _deadify(fn.body, {fn.ref: fn.return_ty})
        sites = _group_call_paths(fn.body, frozenset((fn.ref,)))
        ctx.use("ℕ")
        ctx.use("zero")
        ctx.use("suc")

        # worker: `f_rec zero p` evaluates the body with dead self-calls;
        # `f_rec (suc k) p` recurs with `f_rec k` at each site.
        ctx.fn_name = worker_name
        sig_tys = ["ℕ", *(self._ty(p.ty) for p in fn.params), self._ty(fn.return_ty)]
        lines.append(f"{worker_name} : {_ARROW.join(sig_tys)}")
        lines.append(f"{worker_name} zero {binders} = {self.render(dead)}".rstrip())
        ctx.fuel_name = fuel_name
        lines.append(
            f"{worker_name} (suc {fuel_name}) {binders} = {self.render(fn.body)}".rstrip()
        )
        lines.append("")

        # wrapper: `f p = f_rec (up m) p`
        ctx.fn_name = antt_name
        ctx.fuel_name = ""
        lines.extend(self._wrapper(fn, antt_name, worker_name, param_names))

        # worker spec: clause-style recursive proof. `result` renders as
        # `f_rec <fuel> <params>` while `ctx.fuel_name` is set.
        ctx.fn_name = worker_name
        ctx.fuel_name = fuel_name
        ctx.use("◌≤ₙ◌")
        fuel_prem = f"({self.render(Expr('tonat', Sort.NAT, children=(m,)))} ≤ₙ {fuel_name})"
        spec_goal = _ARROW.join(
            [fuel_prem, *(f"({self.render(r)})" for r in fn.requires), f"({self._ensures_goal(fn)})"]
        )
        telescope = [
            f"({fuel_name} : ℕ)",
            *(f"({param_names[p.name]} : {self._ty(p.ty)})" for p in fn.params),
        ]
        lines.append(f"{worker_spec_name} : {_ARROW.join(telescope)}{_ARROW}{spec_goal}")
        unfold_names = [worker_name, *self._loop_unfolds(fn)]
        if any(
            _expr_has_kind(t, "isnone")
            for t in (fn.body, *fn.requires, *fn.ensures)
        ):
            unfold_names.append("Option-elim")
            ctx.use("Option-elim")
        unfold_names.extend(self._spec_unfolds(fn))
        lines.append(f"{_UNFOLDING}{' '.join(unfold_names)}")
        taken = set(param_names.values()) | {fuel_name} | set(ctx.antt_names.values()) | set(ctx.quals)
        zero_proof = self._worker_proof(
            fn, dead, fuel_name, taken, f"{worker_spec_name}_base"
        )
        lines.append(f"{worker_spec_name} zero {binders} = {zero_proof}".rstrip())
        suc_proof = self._worker_proof(
            fn, fn.body, fuel_name, taken, f"{worker_spec_name}_step"
        )
        lines.append(
            f"{worker_spec_name} (suc {fuel_name}) {binders} = {suc_proof}".rstrip()
        )
        lines.append("")

        # public spec: the caller-facing contract, discharged by applying
        # the worker spec at the actual fuel `up m` — `f_rec` stays opaque.
        ctx.fn_name = antt_name
        ctx.fuel_name = ""
        lines.extend(
            self._pub_spec(fn, antt_name, spec_name, worker_spec_name, param_names)
        )

        # size obligations — after `f`/`f_spec` since instantiated measures
        # and path conditions may mention self-calls, rendered via the
        # public `f`.
        for i, (site, path) in enumerate(sites):
            lines.append(self._size_decl(fn, fn, size_names[i], site, path, param_names))
        return "\n".join(lines)

    def _wrapper(
        self,
        fn: Function,
        antt_name: str,
        worker_name: str,
        param_names: dict[str, str],
    ) -> list[str]:
        """`pub f : T… → R` / `f p = f_rec (up m) p` — the public entry
        that seeds the shared fuel with the measure's ℕ-part."""
        ctx = self.ctx
        assert ctx is not None
        m = fn.decreases
        assert m is not None
        binders = " ".join(param_names[p.name] for p in fn.params)
        sig = _ARROW.join(
            [*(self._ty(p.ty) for p in fn.params), self._ty(fn.return_ty)]
        )
        fuel_arg = Expr("tonat", Sort.NAT, children=(m,))
        arg_exprs = (fuel_arg, *(Expr.var(p.name, p.ty) for p in fn.params))
        return [
            f"pub {antt_name} : {sig}",
            f"{antt_name} {binders} = {worker_name} {self._app_args(arg_exprs)}".rstrip(),
            "",
        ]

    def _pub_spec(
        self,
        fn: Function,
        antt_name: str,
        spec_name: str,
        worker_spec_name: str,
        param_names: dict[str, str],
    ) -> list[str]:
        """`pub f_spec`: the caller-facing contract, discharged by
        applying the member's worker spec at the actual fuel `up m` —
        `f_rec` stays opaque."""
        ctx = self.ctx
        assert ctx is not None
        m = fn.decreases
        assert m is not None
        binders = " ".join(param_names[p.name] for p in fn.params)
        lines: list[str] = []
        telescope = [f"({param_names[p.name]} : {self._ty(p.ty)})" for p in fn.params]
        for r in fn.requires:
            telescope.append(f"({self.render(r)})")
        lines.append(f"pub {spec_name} : {_ARROW.join([*telescope, self._ensures_goal(fn)])}")
        pub_unfolds = [antt_name, *self._spec_unfolds(fn)]
        lines.append(f"{_UNFOLDING}{' '.join(pub_unfolds)}")
        clause_args = [param_names[p.name] for p in fn.params]
        taken = set(clause_args) | set(ctx.antt_names.values()) | set(ctx.quals)
        for _ in fn.requires:
            hyp = self._hyp_name(taken)
            taken.add(hyp)
            clause_args.append(hyp)
        if ctx.holes:
            lines.append(f"{spec_name} {' '.join(clause_args)} = ?{spec_name}".rstrip())
        else:
            up_m = self.render(Expr("tonat", Sort.NAT, children=(m,)))
            apply = f"{worker_spec_name} ({up_m}) {binders}".rstrip()
            trees = [m, *fn.requires, *fn.ensures, fn.body]
            sets = self._arith_args(trees, [m], [m]) + [apply]
            lst = f"({', '.join(sets)})"
            lines.append(
                f"{spec_name} {' '.join(clause_args)} = "
                f"{_FIRST_OF} ({_OMEGA} {lst}, "
                f"{_GRIND} {lst}{_grind_budget(trees)})".rstrip()
            )
        lines.append("")
        return lines

    def render_mutual_group(
        self,
        fns: list[Function],
        antt_names: dict[str, str],
        spec_names: dict[str, str],
        worker_names: dict[str, str],
        worker_spec_names: dict[str, str],
        size_names: dict[str, list[str]],
        param_names: dict[str, dict[str, str]],
        fuel_names: dict[str, str],
    ) -> str:
        """A mutual-recursion group (a call-graph SCC of size ≥ 2): one
        shared-fuel encoding over AnTT `mutual` blocks.

        AnTT termination-checks `mutual` clauses: a mutual call may only
        pass a fuel variable bound by the clause's own `suc` pattern, so
        every cross-call consumes exactly one unit of the caller's fuel
        — the shared fuel `up m` bounds the call depth iff every member's
        (scalar) measure strictly decreases at every group call site.
        Lexicographic measures can't be encoded here — each member
        carries its own int `decreases` (explicit or the first-`int`-param
        default) and each site obligates the *callee's* measure below the
        *caller's*:

        ```antt
        mutual
          f_rec : ℕ → T_f → R_f          -- g's fuel is the same binder k
          f_rec zero x = <body, group calls ↦ dead consts>
          f_rec (suc k) x = <body, call g a ↦ g_rec k a>
          g_rec : ℕ → T_g → R_g
          …

        mutual
          unfolding f_rec g_rec …        -- one line, block-wide
          f_rec_spec : (k : ℕ) → (x : T_f)… → up m_f ≤ₙ k → req_f → ens_f[f_rec k x/result]
          f_rec_spec (suc k) x = first_of (…, g_rec_spec k a)   -- sibling IHs
          g_rec_spec : …

        f : T_f → R_f                    -- public wrappers + specs + size
        f x = f_rec (up m_f) x           -- decls, per member, like the
        pub f_spec …                     -- single-function encoding
        f_size_i : … → m_g(args') < m_f
        ```
        """
        ctx = self.ctx
        assert ctx is not None
        group = frozenset(fn.ref for fn in fns)
        ret_tys = {fn.ref: fn.return_ty for fn in fns}
        ctx.workers = {fn.ref: worker_names[fn.name] for fn in fns}
        ctx.worker_specs = {fn.ref: worker_spec_names[fn.name] for fn in fns}
        ctx.use("ℕ")
        ctx.use("zero")
        ctx.use("suc")
        ctx.use("◌≤ₙ◌")

        lines: list[str] = []
        first = fns[0]
        if first.loc:
            cycle = _ARROW.join([*(fn.name for fn in fns), first.name])
            lines.append(
                f"-- {_module_file(first.module)}:{first.loc.line} "
                f"mutual recursion: {cycle}"
            )

        # workers — one `mutual` block; each member's calls into the
        # group pass the clause's own fuel binder to the callee's worker.
        lines.append("mutual")
        for fn in fns:
            worker = worker_names[fn.name]
            pn = param_names[fn.name]
            ctx.fn_name = worker
            ctx.param_names = pn
            ctx.result_args = " ".join(pn.values())
            ctx.fuel_name = ""
            binders = " ".join(pn[p.name] for p in fn.params)
            dead = _deadify(fn.body, ret_tys)
            sig_tys = [
                "ℕ",
                *(self._ty(p.ty) for p in fn.params),
                self._ty(fn.return_ty),
            ]
            lines.append(f"  {worker} : {_ARROW.join(sig_tys)}")
            lines.append(
                f"  {worker} zero {binders} = {self.render(dead)}".rstrip()
            )
            fuel = fuel_names[fn.name]
            ctx.fuel_name = fuel
            lines.append(
                f"  {worker} (suc {fuel}) {binders} = {self.render(fn.body)}".rstrip()
            )
            lines.append("")

        # worker specs — a second `mutual` block whose single `unfolding`
        # line covers every member's needs (the block unfolds as a whole).
        unfold_names: list[str] = [worker_names[fn.name] for fn in fns]
        for fn in fns:
            unfold_names.extend(self._loop_unfolds(fn))
            if any(
                _expr_has_kind(t, "isnone")
                for t in (fn.body, *fn.requires, *fn.ensures)
            ):
                unfold_names.append("Option-elim")
                ctx.use("Option-elim")
            unfold_names.extend(self._spec_unfolds(fn))
        lines.append("mutual")
        lines.append(f"  {_UNFOLDING}{' '.join(dict.fromkeys(unfold_names))}")
        for fn in fns:
            m = fn.decreases
            assert m is not None and m.sort is Sort.INT
            worker = worker_names[fn.name]
            wspec = worker_spec_names[fn.name]
            fuel = fuel_names[fn.name]
            pn = param_names[fn.name]
            ctx.fn_name = worker
            ctx.param_names = pn
            ctx.result_args = " ".join(pn.values())
            ctx.fuel_name = fuel
            binders = " ".join(pn[p.name] for p in fn.params)
            fuel_prem = f"({self.render(Expr('tonat', Sort.NAT, children=(m,)))} ≤ₙ {fuel})"
            spec_goal = _ARROW.join(
                [
                    fuel_prem,
                    *(f"({self.render(r)})" for r in fn.requires),
                    f"({self._ensures_goal(fn)})",
                ]
            )
            telescope = [
                f"({fuel} : ℕ)",
                *(f"({pn[p.name]} : {self._ty(p.ty)})" for p in fn.params),
            ]
            lines.append(f"  {wspec} : {_ARROW.join(telescope)}{_ARROW}{spec_goal}")
            taken = (
                set(pn.values())
                | {fuel}
                | set(ctx.antt_names.values())
                | set(ctx.quals)
            )
            taken |= set(ctx.workers.values()) | set(ctx.worker_specs.values())
            dead = _deadify(fn.body, ret_tys)
            zero_proof = self._worker_proof(
                fn, dead, fuel, taken, f"{wspec}_base"
            )
            lines.append(
                f"  {wspec} zero {binders} = {zero_proof}".rstrip()
            )
            suc_proof = self._worker_proof(
                fn, fn.body, fuel, taken, f"{wspec}_step"
            )
            lines.append(
                f"  {wspec} (suc {fuel}) {binders} = {suc_proof}".rstrip()
            )
            lines.append("")

        # public wrappers + specs + per-site size decls, per member —
        # after the mutual blocks since measures/path conditions may
        # mention group calls, rendered via the public members.
        ctx.fuel_name = ""
        for fn in fns:
            worker = worker_names[fn.name]
            wspec = worker_spec_names[fn.name]
            pn = param_names[fn.name]
            ctx.fn_name = antt_names[fn.name]
            ctx.param_names = pn
            ctx.result_args = " ".join(pn.values())
            lines.extend(self._wrapper(fn, antt_names[fn.name], worker, pn))
            lines.extend(
                self._pub_spec(
                    fn, antt_names[fn.name], spec_names[fn.name], wspec, pn
                )
            )
            sites = _group_call_paths(fn.body, group)
            for i, (site, path) in enumerate(sites):
                callee = ctx.module_fns[site.value]  # type: ignore[index]
                lines.append(
                    self._size_decl(fn, callee, size_names[fn.name][i], site, path, pn)
                )
        ctx.workers = {}
        ctx.worker_specs = {}
        return "\n".join(lines)

    def _size_decl(
        self,
        fn: Function,
        callee: Function,
        size_name: str,
        site: Expr,
        path: tuple[tuple[Expr, bool], ...],
        param_names: dict[str, str],
    ) -> str:
        """One `f_size` decl: under `fn`'s `requires` and the `ite` path
        conditions leading to `site`, the *callee's* measure at the call
        arguments is strictly below `fn`'s measure at its parameters
        (`m' < m`). For a self-call `callee is fn`; in a mutual group it
        is whichever member the site calls."""
        assert self.ctx is not None
        m = fn.decreases
        m_c = callee.decreases
        assert m is not None and m_c is not None
        pmap = {p.name: a for p, a in zip(callee.params, site.children)}
        m_inst = _subst_contract(m_c, pmap, site)
        goal = Expr("cmp", Sort.PROP, value="<", children=(m_inst, m))
        props = [_bool_prop(c, pol) for c, pol in path]

        lines: list[str] = []
        loc = f" at {_module_file(fn.module)}:{site.loc.line}" if site.loc else ""
        lines.append(f"-- decreases check: recursive call{loc}")
        telescope = [f"({param_names[p.name]} : {self._ty(p.ty)})" for p in fn.params]
        for r in fn.requires:
            telescope.append(f"({self.render(r)})")
        for prop in props:
            telescope.append(f"({self.render(prop)})")
        lines.append(f"{size_name} : {_ARROW.join(telescope)}{_ARROW}{self.render(goal)}")
        size_unfolds = _ext_decls(*fn.requires)
        if size_unfolds:
            lines.append(f"{_UNFOLDING}{' '.join(size_unfolds)}")
        clause_args = [param_names[p.name] for p in fn.params]
        taken = set(clause_args) | set(self.ctx.antt_names.values()) | set(self.ctx.quals)
        for _ in range(len(fn.requires) + len(path)):
            hyp = self._hyp_name(taken)
            taken.add(hyp)
            clause_args.append(hyp)
        if self.ctx.holes:
            lines.append(f"{size_name} {' '.join(clause_args)} = ?{size_name}".rstrip())
        else:
            def _size_cascade() -> str:
                trees = [m_inst, m, *props, *fn.requires]
                sets = self._arith_args(trees, [], [m_inst, m])
                lst = f"({', '.join(sets)})"
                return (
                    f"{_FIRST_OF} ({_OMEGA} {lst}, "
                    f"{_GRIND} {lst}{_grind_budget(trees)})"
                )

            proof = self._solver_spec_proof(
                [goal],
                self._solver_facts(
                    [*fn.requires, *props], clause_args[len(fn.params):]
                ),
                _size_cascade,
            )
            lines.append(
                f"{size_name} {' '.join(clause_args)} = {proof}".rstrip()
            )
        lines.append("")
        return "\n".join(lines)

    def _assert_decl(
        self,
        fn: Function,
        name: str,
        cond: Expr,
        path: tuple[tuple[Expr, bool], ...],
        param_names: dict[str, str],
    ) -> str:
        """One `f_assert_i` decl: under `requires` and the `ite` path
        conditions leading to the `assert`, its Bool condition holds —
        the runtime check is a proof obligation here (Python-faithful:
        a program that passes all asserts is the only one the ensures
        talks about).
        """
        ctx = self.ctx
        assert ctx is not None
        ctx.fn_name = name
        ctx.param_names = param_names
        ctx.result_args = " ".join(param_names.values())
        ctx.workers = {}
        ctx.worker_specs = {}
        ctx.fuel_name = ""
        goal = _bool_prop(cond, True)
        props = [_bool_prop(c, pol) for c, pol in path]

        lines: list[str] = []
        loc = f" at {_module_file(fn.module)}:{cond.loc.line}" if cond.loc else ""
        lines.append(f"-- assertion{loc}")
        telescope = [
            f"({param_names[p.name]} : {self._ty(p.ty)})" for p in fn.params
        ]
        for r in fn.requires:
            telescope.append(f"({self.render(r)})")
        for prop in props:
            telescope.append(f"({self.render(prop)})")
        lines.append(f"{name} : {_ARROW.join(telescope)}{_ARROW}{self.render(goal)}")

        clause_args = [param_names[p.name] for p in fn.params]
        taken = set(clause_args) | set(ctx.antt_names.values()) | set(ctx.quals)
        # the condition and the path tests may call contracted functions —
        # instantiate their contracts as tactic entries / en-lets so the
        # obligation discharges against callee specs (self-calls included:
        # they instantiate the public spec, like `f_size` decls do).
        instantiated: list[
            tuple[
                Function,
                Expr,
                tuple[tuple[Expr, bool], ...],
                list[Expr],
                list[Expr],
            ]
        ] = []
        loop_lets: list[str] = []
        loop_goal_exprs: list[Expr] = []
        for t in (cond, *(c for c, _ in path)):
            inst, llets, lgexprs, lfacts = self._collect_sites(t, None, taken)
            instantiated += inst
            loop_lets += llets
            loop_goal_exprs += lgexprs
        unfolds = _ext_decls(
            *fn.requires,
            *(r for _, _, _, reqs, ens in instantiated for r in (*reqs, *ens)),
        )
        if unfolds:
            lines.append(f"{_UNFOLDING}{' '.join(unfolds)}")
        for _ in range(len(fn.requires) + len(path)):
            hyp = self._hyp_name(taken)
            taken.add(hyp)
            clause_args.append(hyp)
        if ctx.holes:
            lines.append(f"{name} {' '.join(clause_args)} = ?{name}".rstrip())
        else:
            entries = [
                f"{ctx.qual(callee.module, ctx.spec_names[callee.ref])} "
                f"{self._app_args(site.children)}".rstrip()
                for callee, site, _, _, _ in instantiated
            ]
            trees = [goal, *props, *fn.requires] + loop_goal_exprs
            for _, _, _, reqs, ens in instantiated:
                trees += reqs + ens
            def _assert_cascade() -> str:
                sets = (
                    self._arith_args(trees, [], [goal, *props]) + entries
                )
                lst = f"({', '.join(sets)})"
                return (
                    f"{_FIRST_OF} ({_OMEGA} {lst}, "
                    f"{_GRIND} {lst}{_grind_budget(trees)})"
                )

            if instantiated or loop_lets:
                # let-bound `en` facts are out of reach for `reify`.
                final = _assert_cascade()
            else:
                final = self._solver_spec_proof(
                    [goal],
                    self._solver_facts(
                        [*fn.requires, *props], clause_args[len(fn.params):]
                    ),
                    _assert_cascade,
                )
            lines.append(
                f"{name} {' '.join(clause_args)} = "
                f"{' '.join([*loop_lets, final])}".rstrip()
            )
        lines.append("")
        return "\n".join(lines)

    def _worker_proof(
        self,
        fn: Function,
        clause_body: Expr,
        fuel_name: str,
        taken: set[str],
        hole: str,
    ) -> str:
        """Proof term for one `f_rec_spec` clause: one IH entry
        `<member>_rec_spec <fuel> <args'>` per call site into the group
        (self-sites of a single recursive fn — `worker_specs[fn.ref]` —
        or every member's sites of a mutual group) and one unapplied
        `callee_spec <args'>` entry per other call site — both are
        implication-shaped hypotheses the goal's tactics fire under the
        in-goal requires/fuel premises (unlike `render_function`'s spec,
        a clause proof can't `let rq` — the function's requires aren't
        binders here). Loop-helper en-lets are unconditional equations and
        stay lets. The `zero` clause's body is deadified — no group sites."""
        assert self.ctx is not None
        ctx = self.ctx
        m = fn.decreases
        assert m is not None
        ctx.fuel_name = fuel_name
        group = frozenset(ctx.workers)
        sites = [s for s, _ in _group_call_paths(clause_body, group)]
        ihs = [
            (
                f"{ctx.worker_specs[s.value]} {fuel_name} "  # type: ignore[index]
                f"{self._app_args(s.children)}"
            ).rstrip()
            for s in sites
        ]
        measures = [m]
        for s in sites:
            callee = ctx.module_fns[s.value]  # type: ignore[index]
            m_c = callee.decreases
            assert m_c is not None
            pmap = {p.name: a for p, a in zip(callee.params, s.children)}
            measures.append(_subst_contract(m_c, pmap, s))
        contract_trees = [*fn.requires, *fn.ensures]
        sum_lets = any(
            _expr_has_kind(t, "lfold")
            for t in [*contract_trees, *self._spec_bodies(contract_trees)]
        )
        instantiated, loop_lets, loop_goal_exprs, _lfacts = self._collect_sites(
            clause_body, group, taken, sum_lets
        )
        entries = [
            f"{self.ctx.qual(callee.module, self.ctx.spec_names[callee.ref])} "
            f"{self._app_args(site.children)}".rstrip()
            for callee, site, _, _, _ in instantiated
        ]
        trees = [clause_body, *fn.requires, *fn.ensures, *measures] + loop_goal_exprs
        for _, _, _, reqs, ens in instantiated:
            trees += reqs + ens
        sets = self._arith_args(trees, measures) + ihs + entries
        if self.ctx.holes:
            return f"?{hole}"
        lst = f"({', '.join(sets)})"
        final = f"{_FIRST_OF} ({_OMEGA} {lst}, {_GRIND} {lst}{_grind_budget(trees)})"
        return " ".join([*loop_lets, final])

    def _arith_args(
        self,
        trees: list[Expr],
        up_atoms: list[Expr],
        mod_trees: list[Expr] | None = None,
    ) -> list[str]:
        """Tactic list entries for arithmetic goals: `linear` [+
        `division`], [`mod-lt-abs`/`mod_nonneg`/`abs_of_nonneg` per `a % b`
        in `mod_trees` (default `up_atoms`)], [`one_part q` per `up q`
        atom], [`lengths`/`elements` when list ops appear], plus the
        module's @pa.lemma proof decls (always-on ruleset entries)."""
        trees = trees + self._spec_bodies(trees)
        sets = [_LINEAR]
        sets += self._lemma_entries()
        self.ctx.use(_LINEAR)  # type: ignore[union-attr]
        if any(_uses_divmod(t) for t in trees):
            sets.append(_DIVISION)
            self.ctx.use(_DIVISION)  # type: ignore[union-attr]
        rs: set[str] = set()
        for t in trees:
            _list_rulesets(t, rs)
        for name in sorted(rs):
            self.ctx.use(name)  # type: ignore[union-attr]
            sets.append(name)
        atoms: list[Expr] = []
        for t in (up_atoms if mod_trees is None else mod_trees):
            _mod_atoms(t, atoms)
        if atoms:
            self.ctx.use("mod-lt-abs")  # type: ignore[union-attr]
            self.ctx.use("mod_nonneg")  # type: ignore[union-attr]
            self.ctx.use("abs_of_nonneg")  # type: ignore[union-attr]
        for a in dict.fromkeys(atoms):
            sets.append(f"mod-lt-abs ({self.render(a)})")
            sets.append(f"mod_nonneg ({self.render(a)})")
        if atoms:
            sets.append("abs_of_nonneg")
        one_parts = list(up_atoms)
        for t in trees:
            _tonat_sources(t, one_parts)
        for q in dict.fromkeys(one_parts):
            self.ctx.use("one_part")  # type: ignore[union-attr]
            sets.append(f"one_part ({self.render(q)})")
        return sets

    def _ensures_goal(self, fn: Function) -> str:
        """Ensures clauses conjoined with `×`; empty -> `Unit {0}`."""
        if not fn.ensures:
            return "Unit {0}"
        parts = [f"({self.render(e)})" for e in fn.ensures]
        return " × ".join(parts)
