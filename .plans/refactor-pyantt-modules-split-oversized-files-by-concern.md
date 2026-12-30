<!-- project: pyantt -->

# Refactor pyantt modules: split oversized files by concern

# Refactor pyantt modules: split oversized files by concern

**Status: completed** — all five stages landed on
`refactor-pyantt-modules-split-oversized`, tests green at every commit
(678 full suite), and `pyantt emit` output is byte-identical to the
pre-split baseline across all `examples/` projects. Largest module is
now `contracts.py` at 1103 lines.

## Context

Audit of `src/pyantt/` at main (see conversation plan
`audit-module-size-readability.md` for the full tables): `backend.py`
is 5341 lines — the real problem is `_Renderer`, a single 3445-line
class mixing five emission concerns, plus ~960 lines of module-level
helpers and a 574-line `render_project`. `body.py` 2049, `contracts.py`
2016, `frontend.py` 1715, `loops.py` 1227. Bar: no module over 1500
lines, ideally ≤ 1000; legibility and named concepts over compactness.
Prerequisite: the "named constants for IR kinds and protocol tags"
plan lands first (this branch chains on it) — kind/tag literals will
already be constants, making the moves more readable.

Public surface is tiny: only `backend.render_project` is used outside
the module (`verify.py`, tests via `from pyantt import backend`).
`body.py` imports several `contracts` privates (`_translate`,
`_fraction_attr`, `_fraction_name`) — keep re-exports or update the
import list. Tests (673, incl. e2e asserting on emitted `.antt`
text) are the safety net: generated output must stay byte-identical.

## Target layout

### backend becomes a package

`backend/` package; `__init__.py` re-exports `render_project` (and
`sanitize`/`ANTT_KEYWORDS` only if something external needs them —
check first). Submodules by emission concern; `_Renderer` splits into
mixins on one class so `self.*` calls keep working — do NOT convert
to free functions taking ctx.

- `backend/names.py` (~400): `ANTT_KEYWORDS`, `_MODULE_OF`,
  `_IMPORT_ALIAS`, `_OPERATOR_INNERS`, float maps, `sanitize`,
  `_antt_mod_name`, `_module_file`, `_RenderCtx`, `_SOLVER_Z`.
- `backend/constants.py`: AnTT-syntax/proof-template constants —
  cascade templates (`first_of (omega …`, `, grind `), tactic names
  (`linear`, `division`, `omega`, `grind`, `ring`, `normal`,
  `ideal`, `apart`), repeated syntax fragments (`unfolding `, `let `,
  ` : `, ` → `). Surface names (`of_nat`, `up`, `length`, …) stay as
  `_MODULE_OF`/`_IMPORT_ALIAS` keys — do not double-name them.
- `backend/expr.py` (~750): `_ExprMixin` — `render` (the ~80-branch
  kind dispatch), `_render_cmp`, `_app_args`, `_binder_taken`, `_ty`,
  plus a `_paren` helper absorbing the repeated
  `if " " in s and not s.startswith("(")` idiom (~8 sites).
- `backend/specs.py` (~350): `_SpecMixin` — `render_spec_decl`,
  `_spec_unfolds`, `_spec_bodies`, `_lemma_entries`,
  `_register_tactic_imports`.
- `backend/loops.py` (~950): `_LoopMixin` — `render_loop_helper`,
  `render_list_loop_helper` (509), `render_while_helper` (238),
  `_loop_unfolds`. Consider a shared decl header/footer helper — the
  three renderers duplicate spec-signature/unfolding/param-binder
  scaffolding (~100+ lines).
- `backend/fns.py` (~750): `_FnMixin` — `render_function`,
  `render_rec_function`, `render_mutual_group`, `_wrapper`,
  `_pub_spec`, `_size_decl`, `_assert_decl`, `_worker_proof`,
  `_arith_args`, `_ensures_goal`.
- `backend/proofs.py` (~1250, or split `_rat_*` into `ratproofs.py`
  ~350 if it stays >1000): `_ProofMixin` — `_solver_*`,
  `_use_search_ruleset`, `_conjunct_proof`, `_solver_spec_proof`,
  `_hyp_name`, `_proof`, `_collect_sites`, `_callee_lets`,
  `_uses_divmod`.
- `backend/sites.py` (~450): pure helpers — call/loop site paths
  (`_call_sites_with_paths`, `_group_call_paths`,
  `_loop_sites_with_paths`, `_loop_psi`, `_list_rulesets`,
  `_list_psi`), prop-leaf analysis (`_bool_prop`, `_prop_leaf`,
  `_prop_conjuncts`, `_mod_atoms`, `_expr_*` predicates), topo
  ordering.
- `backend/mounts.py` (~350): pure helpers — antt-ref resolution
  (`_ext_refs`, `_ext_decls`, `_fn_antt_refs`, `_decl_antt_refs`,
  `_resolve_antt_ref`, `_ensure_lib_mounts`, `_find_ieee`,
  `_project_uses_float`, `_expr_uses_float`).
- `backend/__init__.py` / slim entry: `class _Renderer` composed of
  the mixins, `render_project` (name-table pass + emission
  orchestration + mounts), re-exports. Optional inside this stage: a
  `NameTable` helper for the ~230-line `sanitize(...)` bookkeeping
  in pass 1 — only if it stays readable.

### Other modules

- `body.py` → `body.py` + `body_expr.py`: statements stay;
  `_term` (255), `_call` family, `_eq_decider`, `_compare`,
  `_bool_test`, `_expect`, `_list_comp`, `_none_test` move to a
  `BodyExprMixin`. ~1050 + ~1000.
- `contracts.py` → `contracts.py` + `contracts_types.py` +
  `contracts_numeric.py`: annotation→Ty machinery (`_annotation_ty`,
  `field_access`, `record_literal`, `bound_clauses`,
  `bounded_literal`, `list_slice`, `tuple_index`, `ContractContext`,
  `translate_contract`, `as_prop`) → types; `power_expr`…`promote_pair`
  → numeric; `_translate` + spec-call machinery stays.
  ~950 + ~630 + ~330. `contracts_types` must not import `body`.
- `frontend.py` → `frontend.py` + `frontend_pkg.py` +
  `frontend_types.py` + `frontend_specs.py`: loader
  (`_Unit`/`_Package`/`_build_unit`/`parse_*`), record/bint registry,
  spec-decl parsing move out; call-graph + `_extract_function` and
  clause/tactic parsing stay. ~500 + ~350 + ~360 + ~620.
- `loops.py` → `loops.py` + `list_loops.py`: range/affine engine
  (`_Form`, `analyze_for`, `_eval`) stays; spine/fold/append analysis
  (`analyze_list_for` and helpers) moves. ~650 + ~600.

## Migration order (one stage per commit/PR-sized chunk, tests green)

1. `contracts_types.py` + `contracts_numeric.py` (pure functions,
   lowest coupling).
2. `body_expr.py` mixin (mechanical `self.` moves).
3. `frontend_pkg/types/specs`.
4. `list_loops.py`.
5. backend, smallest-risk first: `names` → `constants` → `sites` +
   `mounts` (pure helpers) → `expr` → `specs` → `loops` → `fns` →
   `proofs` (largest; `_collect_sites`/`_proof` call `self.render`,
   so it must come after `expr` exists) → package `__init__` + slim
   entry last.

## Rules

- Move-only: no behavior changes; generated `.antt` byte-identical.
- `uv run pytest tests/ -q` green at every commit; commit per stage.
- Keep AnTT syntax knowledge inside `backend/` — split by emission
  concern, not by AnTT-vs-not (per audit).
- Mixin methods keep calling each other via `self`; shared state
  stays in `_RenderCtx`.
- Update `AGENTS.md` layout block and `docs/architecture.md` in the
  final backend stage.

## Acceptance

- Every `src/pyantt/*.py` module ≤ 1500 lines (target ≤ 1000 where
  the split allows); `backend/` is a package re-exporting
  `render_project`.
- Full suite green; `pyantt.__init__` public surface unchanged.
- Repeated literals introduced by the split (syntax fragments,
  tactic names) live in `backend/constants.py`.
- Docs updated.
