"""`_Renderer` mixin: `@pa.spec`/`@pa.lemma` declaration emission."""

from __future__ import annotations

import re

from ..ir import CalleeRef, Expr, Function, SpecDecl, SpecKind
from .constants import _ARROW, _FIRST_OF, _GRIND, _OMEGA
from .mounts import _ext_refs
from .names import (
    _IMPORT_ALIAS,
    _MODULE_OF,
    _OPERATOR_INNERS,
    _module_file,
    sanitize,
)
from .sites import _expr_has_kind, _grind_budget
class _SpecMixin:

    # -- spec declarations ----------------------------------------------

    def _spec_unfolds(self, fn: Function) -> list[str]:
        """`pa.antt` decls to name on this spec's `unfolding` line:
        direct references plus references inside called functions'
        contracts (callee requires/ensures are instantiated into this
        spec's `let` bindings) and inside applied @pa.spec bodies —
        plus the function's own `unfolds=` names (emitted verbatim:
        `lib.mod.decl` resolves through the mounts; a bare name already
        known to the name tables gets its `use` import — and a name
        spelling an already-referenced `pa.antt` decl, bare or
        mount-qualified, is dropped rather than doubled)."""
        trees = [*fn.requires, *fn.ensures]
        for callee in fn.calls:
            cf = self.ctx.module_fns.get(callee)
            if cf is not None:
                trees += [*cf.requires, *cf.ensures]
        trees += self._spec_bodies(trees)
        refs = _ext_refs(*trees)
        out = sorted({(r.asname or r.decl) for r in refs})
        # An `unfolds=` name that spells an already-referenced `pa.antt`
        # decl — bare or mount-qualified (`specs.root.root_spec`) — is a
        # no-op, not a second `unfolding` entry (antt: "named twice").
        covered = set(out)
        for r in refs:
            covered.add(r.decl)
            covered.add(f"{self.ctx.antt_ref_mods[r.path]}.{r.decl}")
        for name in fn.unfolds:
            self.ctx.use(name)  # type: ignore[union-attr]
            if name not in covered:
                out.append(name)
        return out

    def _spec_bodies(self, trees: list[Expr]) -> list[Expr]:
        """Bodies of the @pa.spec/@pa.lemma abbrevs applied in `trees`
        (transitively — a spec may apply another spec)."""
        out: list[Expr] = []
        seen: set[CalleeRef] = set()

        def walk(e: Expr) -> None:
            if e.kind == "specref":
                ref = e.value
                assert isinstance(ref, CalleeRef)
                if ref not in seen:
                    seen.add(ref)
                    decl = self.ctx.spec_bodies.get(ref)
                    if decl is not None:
                        out.append(decl.body)
                        walk(decl.body)
            for c in e.children:
                walk(c)

        for t in trees:
            walk(t)
        return out

    def _lemma_entries(self) -> list[str]:
        """Tactic-list entries contributed by the module's @pa.lemma decls:
        proof-decl names — generated `x_proof` decls or `proof=` externals
        (whose module is imported via `use_ext`)."""
        out: list[str] = []
        for name, mod in self.ctx.lemmas:
            if mod is not None:
                self.ctx.use_ext(mod, name)
            out.append(name)
        return out

    def _register_tactic_imports(self, text: str) -> None:
        """`tactics=` text is emitted verbatim — scan it for names that
        need a `use` line: bundled-lib rulesets/lemmas (`_MODULE_OF`),
        external @pa.lemma proof decls (`ctx.lemmas`), and the solver's
        `search` rulesets (`positive`/`monotone` — the only solver-lib
        entries `first_of` admits)."""
        lemma_mods = {name: mod for name, mod in self.ctx.lemmas}
        for tok in re.split(r"[^\w'\-]+", text):
            if not tok:
                continue
            if tok in _MODULE_OF or tok in _IMPORT_ALIAS:
                self.ctx.use(tok)
            if tok in ("positive", "monotone"):
                self._use_search_ruleset(tok)
            mod = lemma_mods.get(tok)
            if mod is not None:
                self.ctx.use_ext(mod, tok)
        # Operator infix spellings (`a ∙ b`, `x ≤ y`): the token loop
        # above drops non-word characters, so scan for the inner parts
        # of `◌…◌` names separately.
        for inner, name in _OPERATOR_INNERS.items():
            if re.search(
                rf"(?<![\w'\-]){re.escape(inner)}(?![\w'\-])", text
            ):
                self.ctx.use(name)

    def render_spec_decl(
        self,
        decl: "SpecDecl",
        abbrev_name: str,
        proof_name: str | None,
        param_names: dict[str, str],
    ) -> str:
        """Emit the `abbrev pub <name>` proposition decl — and for a lemma
        without `proof=`, its `<name>_proof` decl proven by the cascade
        (earlier lemmas are available to it as tactic entries)."""
        assert self.ctx is not None
        self.ctx.param_names = param_names
        self.ctx.result_args = " ".join(param_names.values())
        lines: list[str] = []
        if decl.loc:
            lines.append(f"-- {_module_file(decl.module)}:{decl.loc.line} @pa.{decl.kind}")
        tys = [self._ty(p.ty) for p in decl.params]
        tys.append("Type 0")
        lines.append(f"abbrev pub {abbrev_name} : {_ARROW.join(tys)}")
        self.ctx.fn_name = abbrev_name  # `pa.var.result` can't appear (frontend rejects)
        binders = " ".join(param_names[p.name] for p in decl.params)
        lines.append(f"{abbrev_name} {binders} = ({self.render(decl.body)})".rstrip())
        lines.append("")
        if decl.kind == SpecKind.LEMMA and proof_name is not None:
            telescope = [
                f"({param_names[p.name]} : {self._ty(p.ty)})" for p in decl.params
            ]
            app = f"{abbrev_name} {binders}".rstrip()
            lines.append(f"pub {proof_name} : {_ARROW.join(telescope)}{_ARROW}{app}" if telescope
                         else f"pub {proof_name} : {app}")
            # a list-typed param gives the proof spine-induction
            # scaffolding — `[]`/`∷` clauses with the IH available to the
            # step's cascade (except for `forall` bodies, whose IH makes
            # grind instantiate the same ∀-prop unboundedly — pointwise
            # props don't need it anyway).
            list_idx = next(
                (i for i, p in enumerate(decl.params) if p.ty.listish),
                None,
            )
            if list_idx is None:
                if self.ctx.holes:
                    lines.append(f"{proof_name} {binders} = ?{proof_name}".rstrip())
                else:
                    trees = [decl.body]

                    def _lemma_cascade() -> str:
                        lst = f"({', '.join(self._arith_args(trees, []))})"
                        return (
                            f"{_FIRST_OF} ({_OMEGA} {lst}, "
                            f"{_GRIND} {lst}{_grind_budget(trees)})"
                        )

                    proof = self._solver_spec_proof(
                        [decl.body], [], _lemma_cascade
                    )
                    lines.append(f"{proof_name} {binders} = {proof}".rstrip())
            else:
                self.ctx.use("[]")
                self.ctx.use("◌∷◌")
                binder_names = [param_names[p.name] for p in decl.params]
                taken = self._binder_taken() | {proof_name}
                xb = sanitize("x", taken)
                rb = sanitize("rest", taken)
                pre = " ".join(binder_names[:list_idx])
                post = " ".join(binder_names[list_idx + 1:])
                base_lhs = " ".join(s for s in (pre, "[]", post) if s)
                step_lhs = " ".join(s for s in (pre, f"({xb} ∷ {rb})", post) if s)
                if self.ctx.holes:
                    lines.append(f"{proof_name} {base_lhs} = ?{proof_name}_base")
                    lines.append(f"{proof_name} {step_lhs} = ?{proof_name}_step")
                else:
                    trees = [decl.body]
                    ih = " ".join(
                        [proof_name, *binder_names[:list_idx], rb,
                         *binder_names[list_idx + 1:]]
                    )
                    ih_ok = not _expr_has_kind(decl.body, "forall") and not any(
                        _expr_has_kind(t, "forall") for t in self._spec_bodies(trees)
                    )

                    def _lemma_cascade(extra: str = "") -> str:
                        args = self._arith_args(trees, [])
                        if extra:
                            args = [*args, extra]
                        lst = f"({', '.join(args)})"
                        return (
                            f"{_FIRST_OF} ({_OMEGA} {lst}, "
                            f"{_GRIND} {lst}{_grind_budget(trees)})"
                        )

                    base = self._solver_spec_proof(
                        [decl.body], [], lambda: _lemma_cascade()
                    )
                    step = self._solver_spec_proof(
                        [decl.body], [],
                        lambda: _lemma_cascade(ih if ih_ok else ""),
                    )
                    lines.append(f"{proof_name} {base_lhs} = {base}")
                    lines.append(f"{proof_name} {step_lhs} = {step}")
            lines.append("")
        return "\n".join(lines)
