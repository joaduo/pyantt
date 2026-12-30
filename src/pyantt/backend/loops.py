"""`_Renderer` mixin: generated loop-helper functions and their spec
declarations (`L`/`E`/`F` families and `while` preservation/decrease
workers).
"""

from __future__ import annotations

from ..ir import (
    LOOP_ACC,
    LOOP_CAP,
    LOOP_ELEM,
    LOOP_FUEL,
    LOOP_REST,
    LOOP_SRC,
    Expr,
    Function,
    ListLoopHelper,
    LoopHelper,
    Sort,
    Ty,
    WhileLoopHelper,
    dead_expr,
)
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
from .names import _WHILE_FUEL, sanitize
from .sites import (
    _LensumFamily,
    _bool_prop,
    _filter_guard,
    _grind_budget,
    _list_psi,
    _loop_psi,
    _subst_contract,
    _subst_var,
    _uses_divmod,
)
class _LoopMixin:

    # -- loop helpers ---------------------------------------------------

    def render_loop_helper(
        self,
        h: LoopHelper,
        antt_name: str,
        spec_name: str,
        param_names: dict[str, str],
    ) -> str:
        """Render a generated loop helper and its spec — clause-style
        recursion on native-ℕ fuel (not the telescope style of
        `render_function`).

        ```antt
        L : ℕ → capTys… → ℤ… → ℤ            -- or ℤ × ℤ for multi-acc
        L zero c… a… = a…                   -- or (a, b) tuple
        L (suc f) c… a… = L f c… (a + d…)

        L_spec : (f : ℕ) → (c : T)… → (a : ℤ)… → L f c a ≡ a + of_nat f * d [× …]
        unfolding L
        L_spec zero c… a… = omega (linear)
        L_spec (suc f) c… a… = omega (linear, L_spec f c… (a + d…))
        ```

        `param_names` maps binder keys (`fuel`, `cap:<n>`, `acc:<n>`) to
        antt names — `var` nodes inside `h.deltas` render through it.
        """
        assert self.ctx is not None
        self.ctx.fn_name = antt_name
        self.ctx.param_names = param_names
        self.ctx.result_args = " ".join(param_names.values())
        self.ctx.workers = {}
        self.ctx.worker_specs = {}
        self.ctx.fuel_name = ""
        f_name = param_names[LOOP_FUEL]
        cap_binders = [param_names[LOOP_CAP + c] for c, _ in h.caps]
        acc_binders = [param_names[LOOP_ACC + a] for a in h.accs]
        binders = " ".join(cap_binders + acc_binders)
        self.ctx.use("zero")
        self.ctx.use("suc")
        self.ctx.use(_LINEAR)

        # steps `a + d` — shared by the suc clause and the IH call
        steps = [
            Expr(
                "binop", Sort.INT, value="+",
                children=(Expr("var", Sort.INT, value=LOOP_ACC + a), d),
            )
            for a, d in zip(h.accs, h.deltas)
        ]
        step_args = " ".join(self.render(s) for s in steps)

        lines: list[str] = []
        if h.loc:
            lines.append(
                f"-- {h.owner} `for {h.i_name} in range` "
                f"(loop {h.index}, line {h.loc.line})"
            )
        self.ctx.use("ℕ")
        sig_tys = ["ℕ"]
        for _, ty in h.caps:
            sig_tys.append(self._ty(ty))
        sig_tys.extend("ℤ" for _ in h.accs)
        self.ctx.use("ℤ")
        ret = "ℤ" if len(h.accs) == 1 else "(" + " × ".join("ℤ" for _ in h.accs) + ")"
        lines.append(f"{antt_name} : {_ARROW.join([*sig_tys, ret])}")
        base_rhs = (
            acc_binders[0] if len(h.accs) == 1 else f"({', '.join(acc_binders)})"
        )
        lines.append(f"{antt_name} zero {binders} = {base_rhs}".rstrip())
        lines.append(
            f"{antt_name} (suc {f_name}) {binders} = "
            f"{antt_name} {f_name} {' '.join([*cap_binders, step_args])}".rstrip()
        )
        lines.append("")

        # spec: clause-style recursive proof of the affine invariant
        telescope = [f"({f_name} : ℕ)"]
        for (c, ty), name in zip(h.caps, cap_binders):
            telescope.append(f"({name} : {self._ty(ty)})")
        for a, name in zip(h.accs, acc_binders):
            telescope.append(f"({name} : ℤ)")
        fuel_v = Expr("var", Sort.NAT, value=LOOP_FUEL)
        lhs_call = Expr(
            "loopcall", Sort.INT, value=h.id,
            children=(
                fuel_v,
                *(Expr("var", t.sort, value=LOOP_CAP + c, ty=t) for c, t in h.caps),
                *(Expr("var", Sort.INT, value=LOOP_ACC + a) for a in h.accs),
            ),
        )
        goal_exprs = [
            Expr(
                "cmp", Sort.PROP, value="==",
                children=(
                    lhs_call
                    if len(h.accs) == 1
                    else Expr.proj(lhs_call, j),
                    _loop_psi(a, d),
                ),
            )
            for j, (a, d) in enumerate(zip(h.accs, h.deltas))
        ]
        goal = (
            self.render(goal_exprs[0])
            if len(goal_exprs) == 1
            else self.render(Expr("all", Sort.PROP, children=tuple(goal_exprs)))
        )
        lines.append(f"{spec_name} : {_ARROW.join([*telescope, goal])}")
        lines.append(f"{_UNFOLDING}{antt_name}")
        holes = self.ctx.holes
        inner = _LINEAR
        if any(_uses_divmod(d) for d in h.deltas):
            inner += ", " + _DIVISION
            self.ctx.use(_DIVISION)
        entries = self._lemma_entries()
        if entries:
            inner += ", " + ", ".join(entries)
        ruleset = f"({inner})"
        if holes:
            lines.append(f"{spec_name} zero {binders} = ?{spec_name}_base".rstrip())
            lines.append(
                f"{spec_name} (suc {f_name}) {binders} = ?{spec_name}_step".rstrip()
            )
        else:
            lines.append(f"{spec_name} zero {binders} = {_OMEGA} {ruleset}".rstrip())
            ih = f"{spec_name} {f_name} {' '.join([*cap_binders, step_args])}".rstrip()
            lines.append(
                f"{spec_name} (suc {f_name}) {binders} = "
                f"{_OMEGA} {ruleset[:-1]}, {ih})".rstrip()
            )
        lines.append("")
        return "\n".join(lines)

    def _loop_unfolds(self, fn: "Function") -> list[str]:
        """`unfolding` names for a function's spec: each loop helper plus
        the `F_j` fold functions its `"fold"` accumulators reduce
        through (a fold's invariant `ψ_j` is `F_j`-applied, so spec
        proofs must open it)."""
        names: list[str] = []
        for h in fn.loops:
            names.append(self.ctx.loop_names[h.id])
            if isinstance(h, ListLoopHelper):
                names.extend(
                    self.ctx.fold_names[(h.id, j)]
                    for j in range(len(h.accs))
                    if h.acc_ops[j] == "fold"
                )
        return names

    def render_list_loop_helper(
        self,
        h: ListLoopHelper,
        antt_name: str,
        spec_name: str,
        shadow_names: dict[int, str],
        shadow_aux: dict[int, tuple[str, str, str, str]],
        fold_names: dict[int, str],
        fold_char_names: dict[int, str],
        param_names: dict[str, str],
        lensum_families: "tuple[_LensumFamily, ...] | list[_LensumFamily]" = (),
    ) -> str:
        """Render a spine-recursive `for x in xs` helper, its shadow
        functions `E_j`, and the spec — clause-style on `[]`/`∷`.

        ```antt
        L : List T → capTys… → accTys… → accTys        -- or (t1 × t2)
        L [] c… a… = a…
        L (x ∷ rest) c… a… = L rest c… (a ⊕ d…)

        E_j : List T → capTys… → accTy_j               -- shadowed accs only
        E_j [] c… = 𝟘 | []
        E_j (x ∷ rest) c… = d_j + E_j rest c…  |  d_j ++ E_j rest c…

        F_j : List T → capTys… → accTy_j → accTy_j     -- "fold" accs only
        F_j [] c… a = a
        F_j (x ∷ rest) c… a = F_j rest c… σ_j          -- σ_j reads a

        F_j_fold : (ys : List T) → (c…) → (a : accTy_j)
                   → F_j ys c… a ≡ foldl (λ a x. σ_j) a ys
        F_j_fold [] c… a = refl
        F_j_fold (x ∷ rest) c… a = F_j_fold rest c… σ_j

        -- induction scaffolding per shadow — both clause-proved
        -- (`?`s under `--holes`):
        E_j_fold : (ys : List T) → (c…) → E_j ys c… ≡ foldr (λ x a. d_j ⊕ a) e₀ ys
        E_j_fold [] c… = refl
        E_j_fold (x ∷ rest) c… = omega (linear, IH) | grind (append_assoc, IH)

        E_j_nonneg : (ys : List T) → (c…) → (h : (x : T) → 𝟘 ≤ d_j) → 𝟘 ≤ E_j ys c…   [int acc]
        E_j_nonneg [] c… h = omega (linear)
        E_j_nonneg (x ∷ rest) c… h = omega (linear, h x, IH)

        E_j_length : (ys : List T) → (c…) → (h : (x : T) → len d_j ≡ 𝟙)
                     → len (E_j ys c…) ≡ len ys                                       [list acc]
        E_j_length [] c… h = omega (linear)
        E_j_length (x ∷ rest) c… h = omega (linear, elements, lengths, h x, IH)

        L_spec : (xs : List T) → (c : T)… → (a : T)… → (L xs c a).j ≡ ψ_j [×…]
        unfolding L E_j…
        L_spec [] c… a… = omega (linear) | sym (append-nil a) [per-acc tuple]
        L_spec (x ∷ rest) c… a… = omega (linear, IH) | grind (append_assoc, IH)
        ```

        `param_names` maps binder keys (`elem`, `rest`, `src`, `cap:<n>`,
        `acc:<n>`) to antt names; `shadow_names` maps acc index -> E name
        for the accs whose deltas depend on the element; `shadow_aux`
        maps acc index -> (fold decl name, property decl name, lenle
        decl name, elems decl name) for the same accs (`""` for decls
        that don't exist); `lensum_families` are the complementary
        families whose `<fn>_lensum` decl this helper's block closes
        with.
        """
        assert self.ctx is not None
        self.ctx.fn_name = antt_name
        self.ctx.param_names = param_names
        self.ctx.result_args = " ".join(param_names.values())
        self.ctx.workers = {}
        self.ctx.worker_specs = {}
        self.ctx.fuel_name = ""

        x = param_names[LOOP_ELEM]
        rest = param_names[LOOP_REST]
        src = param_names[LOOP_SRC]
        cap_binders = [param_names[LOOP_CAP + c] for c, _ in h.caps]
        acc_binders = [param_names[LOOP_ACC + a] for a in h.accs]
        binders = " ".join(cap_binders + acc_binders)
        list_ty = self._ty(Ty.list(h.elem_ty))
        self.ctx.use("[]")
        self.ctx.use("◌∷◌")
        if any(t.kind == "int" for t in h.acc_tys):
            self.ctx.use(_LINEAR)
        if any(op == "++" for op in h.acc_ops):
            self.ctx.use("sym")
            self.ctx.use("append-nil")
            self.ctx.use("append_assoc")

        def acc_var(j: int) -> Expr:
            ty = h.acc_tys[j]
            return Expr("var", ty.sort, value=LOOP_ACC + h.accs[j], ty=ty)

        # steps `a ⊕ d` — shared by the ∷ clause and the spec's IH call;
        # a `"fold"` acc's step is its whole residual σ (which reads
        # `a` itself — `a ↦ σ`)
        steps = []
        for j, (op, d, ty) in enumerate(zip(h.acc_ops, h.deltas, h.acc_tys)):
            v = acc_var(j)
            if op == "fold":
                steps.append(d)
            elif op == "++":
                steps.append(Expr("append", Sort.LIST, children=(v, d), ty=ty))
            else:
                steps.append(Expr("binop", Sort.INT, value=op, children=(v, d), ty=ty))
        step_args = self._app_args(tuple(steps))

        lines: list[str] = []
        if h.loc:
            lines.append(
                f"-- {h.owner} `for {h.x_name} in <list>` "
                f"(loop {h.index}, line {h.loc.line})"
            )
        acc_tys_s = [self._ty(t) for t in h.acc_tys]
        ret = acc_tys_s[0] if len(h.accs) == 1 else "(" + " × ".join(acc_tys_s) + ")"
        lines.append(f"{antt_name} : {_ARROW.join([list_ty, *(self._ty(t) for _, t in h.caps), *acc_tys_s, ret])}")
        base_rhs = acc_binders[0] if len(h.accs) == 1 else f"({', '.join(acc_binders)})"
        lines.append(f"{antt_name} [] {binders} = {base_rhs}".rstrip())
        lines.append(
            f"{antt_name} ({x} ∷ {rest}) {binders} = "
            f"{antt_name} {rest} {' '.join([*cap_binders, step_args])}".rstrip()
        )
        lines.append("")

        # shadow spec-functions `E_j` — one per element-dependent delta —
        # each followed by its induction scaffolding: `E_fold` (foldr
        # characterization) and a named `E_nonneg`/`E_length` conditional
        # property decl — both proved by the same spine recursion as
        # `L_spec` (`?`s under `--holes`, where they are the manual
        # channel's fill targets).
        rest_var = Expr("var", Sort.LIST, value=LOOP_REST, ty=Ty.list(h.elem_ty))
        src_var = Expr("var", Sort.LIST, value=LOOP_SRC, ty=Ty.list(h.elem_ty))
        cap_vars = [
            Expr("var", t.sort, value=LOOP_CAP + c, ty=t) for c, t in h.caps
        ]
        entries = self._lemma_entries()
        lin = _LINEAR + (", " + ", ".join(entries) if entries else "")
        cap_tele = "".join(
            f"({n} : {self._ty(t)}){_ARROW}" for (c, t), n in zip(h.caps, cap_binders)
        )
        for j, e_name in shadow_names.items():
            sh = h.shadows[j]
            assert sh is not None
            ty = h.acc_tys[j]
            sig = _ARROW.join([list_ty, *(self._ty(t) for _, t in h.caps), self._ty(ty)])
            lines.append(f"{e_name} : {sig}")
            zero = Expr.list((), ty=ty) if ty.listish else Expr.const(0)
            lines.append(f"{e_name} [] {' '.join(cap_binders)} = {self.render(zero)}".rstrip())
            e_rec = Expr(
                "shadowcall", ty.sort, value=(h.id, j),
                children=(rest_var, *cap_vars), ty=ty,
            )
            if ty.listish:
                e_step = Expr("append", Sort.LIST, children=(sh, e_rec), ty=ty)
            else:
                e_step = Expr("binop", Sort.INT, value="+", children=(sh, e_rec), ty=ty)
            lines.append(
                f"{e_name} ({x} ∷ {rest}) {' '.join(cap_binders)} = {self.render(e_step)}".rstrip()
            )
            lines.append("")

            # ---- scaffolding ------------------------------------------------
            fold_name, prop_name, lenle_name, elems_name = shadow_aux[j]
            e_app = Expr(
                "shadowcall", ty.sort, value=(h.id, j),
                children=(src_var, *cap_vars), ty=ty,
            )
            e_app_s = self.render(e_app)
            sh_s = self.render(sh)
            aux_taken = self._binder_taken() | {
                n for n in (fold_name, prop_name, lenle_name, elems_name) if n
            }
            a_name = sanitize("a", aux_taken)
            h_name = sanitize("h", aux_taken)
            is_list = ty.listish

            # `E ys c… ≡ foldr (λ x a. d ⊕ a) e₀ ys` — proved by the same
            # spine clauses as `L_spec` (`?`s under `--holes` — `refl`
            # imported anyway so the hand fill can use it).
            self.ctx.use("foldr")
            self.ctx.use("refl")
            self.ctx.use("◌≡◌")
            step_fn = f"(λ {x} {a_name}. {sh_s} {'++' if is_list else '+'} {a_name})"
            lines.append(
                f"{fold_name} : ({src} : {list_ty}){_ARROW}{cap_tele}"
                f"({e_app_s} ≡ foldr {step_fn} {self.render(zero)} {src})"
            )
            lines.append(f"{_UNFOLDING}{e_name}")
            fold_ih = f"{fold_name} {rest} {' '.join(cap_binders)}".rstrip()
            if self.ctx.holes:
                lines.append(f"{fold_name} [] {' '.join(cap_binders)} = ?{fold_name}_base".rstrip())
                lines.append(
                    f"{fold_name} ({x} ∷ {rest}) {' '.join(cap_binders)} = ?{fold_name}_step".rstrip()
                )
            else:
                if is_list:
                    fold_step = (
                        f"{_GRIND} (append_assoc{', ' + ', '.join(entries) if entries else ''}, "
                        f"{fold_ih}){_grind_budget([sh])}"
                    )
                else:
                    fold_step = f"{_OMEGA} ({lin}, {fold_ih})"
                lines.append(f"{fold_name} [] {' '.join(cap_binders)} = refl".rstrip())
                lines.append(
                    f"{fold_name} ({x} ∷ {rest}) {' '.join(cap_binders)} = {fold_step}".rstrip()
                )
            lines.append("")

            # named property decl — the conditional, always-true
            # statement (`∀x. 𝟘 ≤ d → 𝟘 ≤ E ys` / `∀x. len d ≡ 𝟙 →
            # len (E ys) ≡ len ys`), proved by spine induction; under
            # `--holes` its clauses are the manual channel's `?`s.
            self.ctx.use("◌≡◌")
            self.ctx.use(_LINEAR)  # prop proofs are `omega (linear, …)`
            prop_ih = f"{prop_name} {rest} {' '.join(cap_binders)} {h_name}".rstrip()
            if is_list:
                self.ctx.use("𝟙")
                self.ctx.use("elements")
                self.ctx.use("lengths")
                premise = f"({x} : {self._ty(h.elem_ty)}){_ARROW}{self.render(Expr('len', Sort.INT, children=(sh,), ty=Ty.INT))} ≡ 𝟙"
                concl = (
                    f"{self.render(Expr('len', Sort.INT, children=(e_app,), ty=Ty.INT))} ≡ "
                    f"{self.render(Expr('len', Sort.INT, children=(src_var,), ty=Ty.INT))}"
                )
                prop_step = f"{_OMEGA} ({lin}, elements, lengths, {h_name} {x}, {prop_ih})"
            else:
                self.ctx.use("𝟘")
                self.ctx.use("◌≤◌")
                premise = f"({x} : {self._ty(h.elem_ty)}){_ARROW}𝟘 ≤ {sh_s}"
                concl = f"𝟘 ≤ {e_app_s}"
                prop_step = f"{_OMEGA} ({lin}, {h_name} {x}, {prop_ih})"
            lines.append(
                f"{prop_name} : ({src} : {list_ty}){_ARROW}{cap_tele}"
                f"({h_name} : ({premise})){_ARROW}({concl})"
            )
            lines.append(f"{_UNFOLDING}{e_name}")
            if self.ctx.holes:
                lines.append(
                    f"{prop_name} [] {' '.join(cap_binders)} {h_name} = ?{prop_name}_base".rstrip()
                )
                lines.append(
                    f"{prop_name} ({x} ∷ {rest}) {' '.join(cap_binders)} {h_name} = ?{prop_name}_step".rstrip()
                )
            else:
                lines.append(
                    f"{prop_name} [] {' '.join(cap_binders)} {h_name} = {_OMEGA} ({lin})".rstrip()
                )
                lines.append(
                    f"{prop_name} ({x} ∷ {rest}) {' '.join(cap_binders)} {h_name} = {prop_step}".rstrip()
                )
            lines.append("")

            # `len (E ys c…) ≤ len ys` — auto-provable for deltas that
            # append at most one element per step (`cond`-guarded
            # appends, empty appends); unconditional singleton deltas get
            # the stronger `len ≡` from `E_length` instead. Both facts
            # are let into the owner spec's proof at each call site.
            if lenle_name:
                self.ctx.use("◌≤◌")
                lenle_ih = f"{lenle_name} {rest} {' '.join(cap_binders)}".rstrip()
                lines.append(
                    f"{lenle_name} : ({src} : {list_ty}){_ARROW}{cap_tele}"
                    f"({self.render(Expr('len', Sort.INT, children=(e_app,), ty=Ty.INT))} ≤ "
                    f"{self.render(Expr('len', Sort.INT, children=(src_var,), ty=Ty.INT))})"
                )
                lines.append(f"{_UNFOLDING}{e_name}")
                if self.ctx.holes:
                    lines.append(
                        f"{lenle_name} [] {' '.join(cap_binders)} = ?{lenle_name}_base".rstrip()
                    )
                    lines.append(
                        f"{lenle_name} ({x} ∷ {rest}) {' '.join(cap_binders)} = ?{lenle_name}_step".rstrip()
                    )
                else:
                    step = (
                        f"{_FIRST_OF} ({_OMEGA} ({lin}, elements, lengths, {lenle_ih}), "
                        f"{_GRIND} ({lin}, elements, lengths, {lenle_ih})"
                        f"{_grind_budget([sh])})"
                    )
                    lines.append(
                        f"{lenle_name} [] {' '.join(cap_binders)} = {_OMEGA} ({lin})".rstrip()
                    )
                    lines.append(
                        f"{lenle_name} ({x} ∷ {rest}) {' '.join(cap_binders)} = {step}".rstrip()
                    )
                lines.append("")

            # `∀ i < len (E ys). P(E[i])` for a `cond`-filtered
            # element-append (`P` = the guard as a proposition): the
            # pointwise fact sortedness arguments need. The cascade
            # cannot prove it — the induction step's IH is `∀`-typed and
            # neither `omega` nor `grind` instantiates it — so it is
            # emitted only under `--holes` as a named `?` fill target.
            if elems_name and self.ctx.holes:
                g = _filter_guard(sh)
                i_key = "i"
                i_name = sanitize(i_key, self._binder_taken() | {elems_name})
                payload = Expr(
                    "getor", h.elem_ty.sort,
                    children=(
                        e_app,
                        Expr("var", Sort.INT, value=i_key),
                        dead_expr(h.elem_ty),
                    ),
                    ty=h.elem_ty,
                )
                elems_goal = Expr.forall(
                    i_key,
                    Expr.const(0),
                    Expr("len", Sort.INT, children=(e_app,), ty=Ty.INT),
                    _subst_var(_bool_prop(g, True), LOOP_ELEM, payload),
                )
                h1 = sanitize("h1", self._binder_taken() | {i_name})
                h2 = sanitize("h2", self._binder_taken() | {i_name, h1})
                lines.append(
                    f"{elems_name} : ({src} : {list_ty}){_ARROW}{cap_tele}"
                    f"{self.render(elems_goal)}"
                )
                lines.append(f"{_UNFOLDING}{e_name}")
                binders_i = " ".join([*cap_binders, i_name, h1, h2])
                lines.append(
                    f"{elems_name} [] {binders_i} = ?{elems_name}_base".rstrip()
                )
                lines.append(
                    f"{elems_name} ({x} ∷ {rest}) {binders_i} = ?{elems_name}_step".rstrip()
                )
                lines.append("")

        # fold functions `F_j` — one per `"fold"` acc — with the `≡
        # foldl` characterization `F_j_fold` (`?`s under `--holes`). The
        # ∷ clause mirrors the helper's: `F (x ∷ rest) c… a = F rest c…
        # σ`, and the characterization's step is its own IH since
        # `foldl g a (x ∷ rest) = foldl g (g a x) rest` — `g a x` being
        # exactly σ.
        for j, f_name in fold_names.items():
            ty = h.acc_tys[j]
            sigma_s = self.render(h.deltas[j])
            sigma_arg = self._app_args((h.deltas[j],))
            f_binders = " ".join([*cap_binders, acc_binders[j]])
            sig = _ARROW.join(
                [list_ty, *(self._ty(t) for _, t in h.caps), self._ty(ty), self._ty(ty)]
            )
            lines.append(f"{f_name} : {sig}")
            lines.append(f"{f_name} [] {f_binders} = {acc_binders[j]}".rstrip())
            lines.append(
                f"{f_name} ({x} ∷ {rest}) {f_binders} = "
                f"{f_name} {rest} {' '.join([*cap_binders, sigma_arg])}".rstrip()
            )
            lines.append("")

            char_name = fold_char_names[j]
            self.ctx.use("foldl")
            self.ctx.use("refl")
            self.ctx.use("◌≡◌")
            step_fn = f"(λ {acc_binders[j]} {x}. {sigma_s})"
            f_app = f"{f_name} {src} {f_binders}"
            lines.append(
                f"{char_name} : ({src} : {list_ty}){_ARROW}{cap_tele}"
                f"({acc_binders[j]} : {self._ty(ty)}){_ARROW}"
                f"({f_app} ≡ foldl {step_fn} {acc_binders[j]} {src})"
            )
            lines.append(f"{_UNFOLDING}{f_name}")
            if self.ctx.holes:
                lines.append(
                    f"{char_name} [] {f_binders} = ?{char_name}_base".rstrip()
                )
                lines.append(
                    f"{char_name} ({x} ∷ {rest}) {f_binders} = ?{char_name}_step".rstrip()
                )
            else:
                char_ih = (
                    f"{char_name} {rest} {' '.join([*cap_binders, sigma_arg])}"
                ).rstrip()
                lines.append(f"{char_name} [] {f_binders} = refl".rstrip())
                lines.append(
                    f"{char_name} ({x} ∷ {rest}) {f_binders} = {char_ih}".rstrip()
                )
            lines.append("")

        # `Σ_j len (E_j ys c…) ≡ len ys` — one decl per complementary
        # family of `ite`-filtered shadows; the guards' truth vectors
        # over the three order states `(a<b, a≡b, b<a)` sum to one, so
        # `grind`'s `cond` splits close each step after `of_nat-add`
        # reassociates the sum.
        for fam in lensum_families:
            terms = [
                self.render(
                    Expr(
                        "len", Sort.INT,
                        children=(
                            Expr(
                                "shadowcall", Sort.LIST,
                                value=(hid, j),
                                children=(src_var, *cap_vars),
                                ty=self.ctx.loop_helpers[hid].acc_tys[j],
                            ),
                        ),
                        ty=Ty.INT,
                    )
                )
                for hid, j in fam.members
            ]
            sum_s = terms[0]
            for t in terms[1:]:
                sum_s = f"({sum_s} + {t})"
            lines.append(
                f"{fam.name} : ({src} : {list_ty}){_ARROW}{cap_tele}"
                f"({sum_s} ≡ {self.render(Expr('len', Sort.INT, children=(src_var,), ty=Ty.INT))})"
            )
            lines.append(
                f"{_UNFOLDING}{' '.join(self.ctx.shadow_names[m] for m in fam.members)}"
            )
            lensum_ih = f"{fam.name} {rest} {' '.join(cap_binders)}".rstrip()
            if self.ctx.holes:
                lines.append(
                    f"{fam.name} [] {' '.join(cap_binders)} = ?{fam.name}_base".rstrip()
                )
                lines.append(
                    f"{fam.name} ({x} ∷ {rest}) {' '.join(cap_binders)} = ?{fam.name}_step".rstrip()
                )
            else:
                self.ctx.use("of_nat-add")
                deltas = [
                    s
                    for hid, j in fam.members
                    if (s := self.ctx.loop_helpers[hid].shadows[j]) is not None
                ]
                step = (
                    f"{_FIRST_OF} ({_OMEGA} ({lin}, elements, lengths, of_nat-add, {lensum_ih}), "
                    f"{_GRIND} ({lin}, elements, lengths, of_nat-add, {lensum_ih})"
                    f"{_grind_budget(deltas)})"
                )
                lines.append(
                    f"{fam.name} [] {' '.join(cap_binders)} = {_OMEGA} ({lin})".rstrip()
                )
                lines.append(
                    f"{fam.name} ({x} ∷ {rest}) {' '.join(cap_binders)} = {step}".rstrip()
                )
            lines.append("")

        # spec: clause-style recursive proof of `L xs c a ≡ a ⊕ Ψ_j` per acc
        telescope = [f"({src} : {list_ty})"]
        for (c, ty), name in zip(h.caps, cap_binders):
            telescope.append(f"({name} : {self._ty(ty)})")
        for name, tys in zip(acc_binders, acc_tys_s):
            telescope.append(f"({name} : {tys})")
        ret_ty = h.acc_tys[0] if len(h.accs) == 1 else Ty.tuple(*h.acc_tys)
        lhs_call = Expr(
            "loopcall", ret_ty.sort, value=h.id,
            children=(
                Expr("var", Sort.LIST, value=LOOP_SRC, ty=Ty.list(h.elem_ty)),
                *cap_vars,
                *(Expr("var", t.sort, value=LOOP_ACC + a, ty=t) for a, t in zip(h.accs, h.acc_tys)),
            ),
        )
        goal_exprs = [
            Expr(
                "cmp", Sort.PROP, value="==",
                children=(
                    lhs_call if len(h.accs) == 1 else Expr.proj(lhs_call, j),
                    _list_psi(h, j),
                ),
            )
            for j in range(len(h.accs))
        ]
        goal = (
            self.render(goal_exprs[0])
            if len(goal_exprs) == 1
            else self.render(Expr("all", Sort.PROP, children=tuple(goal_exprs)))
        )
        lines.append(f"{spec_name} : {_ARROW.join([*telescope, goal])}")
        lines.append(
            f"{_UNFOLDING}{' '.join([antt_name, *shadow_names.values(), *fold_names.values()])}"
        )
        holes = self.ctx.holes
        if holes:
            lines.append(f"{spec_name} [] {binders} = ?{spec_name}_base".rstrip())
            lines.append(
                f"{spec_name} ({x} ∷ {rest}) {binders} = ?{spec_name}_step".rstrip()
            )
        else:
            ih = f"{spec_name} {rest} {' '.join([*cap_binders, step_args])}".rstrip()
            base_ps, step_ps = [], []
            for j in range(len(h.accs)):
                if h.acc_ops[j] == "fold":
                    # `L` and `F_j` step by the same σ — base is `a ≡ a`
                    # and the step is exactly the IH (its `.j` component
                    # for a tuple result).
                    base_ps.append("refl")
                    step_ps.append(
                        ih if len(h.accs) == 1 else f"({ih}).{j}"
                    )
                elif h.acc_tys[j].listish:
                    base_ps.append(f"sym (append-nil {acc_binders[j]})")
                    deltas = [s for s in (h.shadows[j],) if s is not None]
                    step_ps.append(
                        f"{_GRIND} (append_assoc"
                        + (", " + ", ".join(entries) if entries else "")
                        + f", {ih}){_grind_budget(deltas)}"
                    )
                else:
                    base_ps.append(f"{_OMEGA} ({lin})")
                    step_ps.append(f"{_OMEGA} ({lin}, {ih})")
            base = base_ps[0] if len(base_ps) == 1 else f"({', '.join(base_ps)})"
            step = step_ps[0] if len(step_ps) == 1 else f"({', '.join(step_ps)})"
            lines.append(f"{spec_name} [] {binders} = {base}".rstrip())
            lines.append(
                f"{spec_name} ({x} ∷ {rest}) {binders} = {step}".rstrip()
            )
        lines.append("")
        return "\n".join(lines)

    def render_while_helper(
        self,
        h: WhileLoopHelper,
        antt_name: str,
        spec_name: str,
        pres_name: str,
        dec_name: str,
        param_names: dict[str, str],
        fuel_name: str,
    ) -> str:
        """Render a `while` helper: the fuel-recursive worker `W`, the
        preservation and decrease obligation decls, and `W_spec` — the
        clause-style proof that the invariant plus negated exit condition
        hold of `W k <state>` whenever `k` exceeds the measure.

        ```antt
        W : ℕ → capTys… → accTys… → accTys        -- or (t1 × t2)
        W zero c… a… = (a…)
        W (suc k) c… a… = cond (test) (W k c… σ…) (a…)

        W_pres : state… → I → C → I[a ↦ σ]
        W_dec  : state… → I → C → (𝟙 ≤ m) × (m[a ↦ σ] < m)

        W_spec : (k : ℕ) → state… → (up m ≤ₙ k) → I → (I × ¬C)[a ↦ W k …]
        unfolding W
        W_spec zero c… a…    = first_of (omega (…, W_dec…, W_pres…), grind (…))
        W_spec (suc k) c… a… = first_of (omega (…, IH, …), grind (…))
        ```

        `param_names` maps the python state names (caps and accs — the
        `var` values in `h.cond`/`h.steps`/`h.invariant`/`h.measure`) to
        antt binder names; `param_names[_WHILE_FUEL]` maps the fuel
        binder key.
        """
        assert self.ctx is not None
        ctx = self.ctx
        ctx.fn_name = antt_name
        ctx.param_names = param_names
        ctx.result_args = ""
        ctx.workers = {}
        ctx.worker_specs = {}
        ctx.fuel_name = ""
        param_names[_WHILE_FUEL] = fuel_name
        ctx.use("ℕ")
        ctx.use("zero")
        ctx.use("suc")
        ctx.use("cond")

        cap_binders = [param_names[c] for c, _ in h.caps]
        acc_binders = [param_names[a] for a, _ in h.accs]
        binders = " ".join(cap_binders + acc_binders)
        state_rhs = acc_binders[0] if len(h.accs) == 1 else f"({', '.join(acc_binders)})"
        state_tele = [
            f"({param_names[c]} : {self._ty(t)})" for c, t in h.caps
        ] + [
            f"({param_names[a]} : {self._ty(t)})" for a, t in h.accs
        ]

        # substitutions used by the obligations:
        #   step_map: invariant/measure at the *next* state (accs ↦ σ)
        #   post_map: at the helper's result (accs ↦ (W k state).j)
        step_map: dict[str, Expr] = {
            c: Expr.var(c, t) for c, t in h.caps
        }
        step_map.update(
            {a: s for (a, _), s in zip(h.accs, h.steps)}
        )
        fuel_var = Expr("var", Sort.NAT, value=_WHILE_FUEL)
        ret_ty = (
            h.accs[0][1] if len(h.accs) == 1 else Ty.tuple(*(t for _, t in h.accs))
        )
        w_app = Expr(
            "loopcall", ret_ty.sort, value=h.id,
            children=(
                fuel_var,
                *(Expr.var(c, t) for c, t in h.caps),
                *(Expr.var(a, t) for a, t in h.accs),
            ),
            ty=ret_ty,
        )
        post_map: dict[str, Expr] = {
            c: Expr.var(c, t) for c, t in h.caps
        }
        post_map.update(
            {
                a: (w_app if len(h.accs) == 1 else Expr.proj(w_app, j))
                for j, (a, _) in enumerate(h.accs)
            }
        )
        c_prop = _bool_prop(h.cond, True)
        not_c_prop = _bool_prop(h.cond, False)
        i_step = _subst_contract(h.invariant, step_map, h.cond)
        m_step = _subst_contract(h.measure, step_map, h.cond)
        i_post = _subst_contract(h.invariant, post_map, h.cond)
        exit_post = _subst_contract(not_c_prop, post_map, h.cond)
        post = Expr("all", Sort.PROP, children=(i_post, exit_post))

        lines: list[str] = []
        if h.loc:
            lines.append(
                f"-- {h.owner} `while` `{h.label}` "
                f"(loop {h.index}, line {h.loc.line})"
            )
        acc_tys_s = [self._ty(t) for _, t in h.accs]
        ret = acc_tys_s[0] if len(h.accs) == 1 else "(" + " × ".join(acc_tys_s) + ")"
        sig_tys = ["ℕ", *(self._ty(t) for _, t in h.caps), *acc_tys_s, ret]
        lines.append(f"{antt_name} : {_ARROW.join(sig_tys)}")
        lines.append(f"{antt_name} zero {binders} = {state_rhs}".rstrip())
        step_args = self._app_args(h.steps)
        rec_app = (
            f"{antt_name} {fuel_name} "
            f"{' '.join([*cap_binders, step_args])}".rstrip()
        )
        lines.append(
            f"{antt_name} (suc {fuel_name}) {binders} = "
            f"cond ({self.render(h.cond)}) ({rec_app}) ({state_rhs})".rstrip()
        )
        lines.append("")

        holes = ctx.holes
        inv_unfolds = _ext_decls(h.invariant, h.measure, c_prop)

        # preservation: `I ∧ C ⇒ I[a ↦ σ]`
        h1 = self._hyp_name(set(param_names.values()) | {pres_name})
        h2 = self._hyp_name(set(param_names.values()) | {pres_name, h1})
        lines.append(
            f"{pres_name} : "
            f"{_ARROW.join([*state_tele, f'({self.render(h.invariant)})', f'({self.render(c_prop)})'])}"
            f"{_ARROW}({self.render(i_step)})"
        )
        if inv_unfolds:
            lines.append(f"{_UNFOLDING}{' '.join(inv_unfolds)}")
        if holes:
            lines.append(f"{pres_name} {binders} {h1} {h2} = ?{pres_name}".rstrip())
        else:
            def _pres_cascade() -> str:
                trees = [h.invariant, c_prop, i_step]
                sets = self._arith_args(trees, [])
                lst = f"({', '.join(sets)})"
                return (
                    f"{_FIRST_OF} ({_OMEGA} {lst}, "
                    f"{_GRIND} {lst}{_grind_budget(trees)})"
                )

            proof = self._solver_spec_proof(
                [i_step],
                self._solver_facts([h.invariant, c_prop], [h1, h2]),
                _pres_cascade,
            )
            lines.append(
                f"{pres_name} {binders} {h1} {h2} = {proof}".rstrip()
            )
        lines.append("")

        # decrease: `I ∧ C ⇒ 1 ≤ m ∧ m[a ↦ σ] < m`
        dec_goal = Expr(
            "all", Sort.PROP,
            children=(
                Expr("cmp", Sort.PROP, value="<=",
                     children=(Expr.const(1), h.measure)),
                Expr("cmp", Sort.PROP, value="<",
                     children=(m_step, h.measure)),
            ),
        )
        lines.append(
            f"{dec_name} : "
            f"{_ARROW.join([*state_tele, f'({self.render(h.invariant)})', f'({self.render(c_prop)})'])}"
            f"{_ARROW}({self.render(dec_goal)})"
        )
        if inv_unfolds:
            lines.append(f"{_UNFOLDING}{' '.join(inv_unfolds)}")
        if holes:
            lines.append(f"{dec_name} {binders} {h1} {h2} = ?{dec_name}".rstrip())
        else:
            def _dec_cascade() -> str:
                trees = [h.invariant, c_prop, h.measure, m_step, dec_goal]
                sets = self._arith_args(trees, [])
                lst = f"({', '.join(sets)})"
                return (
                    f"{_FIRST_OF} ({_OMEGA} {lst}, "
                    f"{_GRIND} {lst}{_grind_budget(trees)})"
                )

            proof = self._solver_spec_proof(
                [dec_goal],
                self._solver_facts([h.invariant, c_prop], [h1, h2]),
                _dec_cascade,
            )
            lines.append(
                f"{dec_name} {binders} {h1} {h2} = {proof}".rstrip()
            )
        lines.append("")

        # worker spec: fuel premise + invariant in, invariant ∧ ¬cond out
        ctx.use("up")
        ctx.use("◌≤ₙ◌")
        fuel_prem = f"(up ({self.render(h.measure)}) ≤ₙ {fuel_name})"
        lines.append(
            f"{spec_name} : ({fuel_name} : ℕ){_ARROW}"
            f"{_ARROW.join(state_tele)}{_ARROW}{fuel_prem}{_ARROW}"
            f"({self.render(h.invariant)}){_ARROW}({self.render(post)})"
        )
        lines.append(
            f"{_UNFOLDING}{' '.join([antt_name, *inv_unfolds])}"
        )
        pres_app = f"{pres_name} {binders}".rstrip()
        dec_app = f"{dec_name} {binders}".rstrip()
        ih = (
            f"{spec_name} {fuel_name} "
            f"{' '.join([*cap_binders, step_args])}".rstrip()
        )
        if holes:
            lines.append(
                f"{spec_name} zero {binders} = ?{spec_name}_base".rstrip()
            )
            lines.append(
                f"{spec_name} (suc {fuel_name}) {binders} = "
                f"?{spec_name}_step".rstrip()
            )
        else:
            spec_trees = [h.invariant, c_prop, not_c_prop, h.measure, m_step, post]
            sets = self._arith_args(
                spec_trees, [h.measure, m_step],
            ) + [dec_app, pres_app]
            budget = _grind_budget(spec_trees)
            lines.append(
                f"{spec_name} zero {binders} = "
                f"{_FIRST_OF} ({_OMEGA} ({', '.join(sets)}), "
                f"{_GRIND} ({', '.join(sets)}){budget})".rstrip()
            )
            step_sets = [*sets, ih]
            lines.append(
                f"{spec_name} (suc {fuel_name}) {binders} = "
                f"{_FIRST_OF} ({_OMEGA} ({', '.join(step_sets)}), "
                f"{_GRIND} ({', '.join(step_sets)}){budget})".rstrip()
            )
        lines.append("")
        return "\n".join(lines)
