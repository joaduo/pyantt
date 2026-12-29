<!-- project: pyantt -->

# stage-b-named-loop-shadows-and-forall-instantiation

# Stage B — name loop shadows and instantiate ∀ in the cascade

## Context

Parent plan: `expressiveness-stages-from-sorting-poc` (gap items 2 + 3).
PoC source: `pyantt-programs` `examples/advanced/sorting.py` /
`docs/poc-sorting.md` on branch
`personal/poc-verified-sorting-insertion-sort-and`.

`for x in xs` accumulators with element-dependent deltas emit generated
AnTT decls: the spine helper `L`, shadow folds `E_j`
(`_RenderCtx.shadow_names` / `shadow_aux_names` in `backend.py`),
`E_fold`, `E_nonneg`/`E_length`, and `L_spec`. Names are sanitized from
`loop<N>` indices — stable only within one emit, not nameable from
Python or from a stable external `.antt` file.

`Expr.forall` renders bounded `all(...)` as a dependent product, but the
default cascade `first_of (omega …, grind …)` does not instantiate
`∀`-requires at goal witnesses and does not reason compositionally
through `++` over opaque shadow outputs.

The PoC needs facts such as `∀ e ∈ lo. e ≤ x`, `∀ e ∈ hi. e > x`,
`len lo + len hi = len ys`, "filter of sorted is sorted", `sorted eq`,
`lo ≤ p ≤ hi`, and `len lo + len eq + len hi = len xs`.

## Goal

Give users a stable, documented way to state pointwise/list facts about
generated loop folds, and improve proof emission enough that
`insert_spec` and `partition_sort_rec_spec` either verify or the
remaining blocker is identified precisely.

## Proposed work

1. **Shadow naming/stability — design first, implement the smallest
   sufficient surface.** Inventory what must be nameable: the shadow
   fold `E_j`, its `fold` characterization, the conditional property
   decls, and the `loopcall` result / `L_spec`. Evaluate:
   - source-derived stable AnTT names (`<fn>_<loop>_<acc>_fold`, etc.)
     with a documented stability guarantee;
   - a `pa.*` surface that binds a name to a loop artifact inside
     contracts (`@pa.spec` / `pa.lemma` arguments);
   - `pa.antt` symbolic paths resolved at emit time.
   Reject designs that make raw `loop_N_eJ` indices part of the public
   contract. Keep `--holes` manual mode working: stable aliases must be
   fillable `?`s or stable external decls.
2. **Emit only always-true scaffolding automatically.** Where the delta
   shape determines a fact (e.g. guarded singleton appends), generated
   property decls may state it; user-specific facts go through the
   stable surface, not per-site tactics.
3. **∀ instantiation / list reasoning.** Reproduce the
   `insert_spec` / `partition_sort_rec_spec` failures with
   `pyantt emit -o` + `antt check --goals` on the sorting PoC branch;
   capture the exact open goals. In `backend.py` proof emission, try
   minimal tactics first: extra rulesets/lemmas for
   `elements`/`lengths`/`get_elem?`/`lget_or`/`++`, explicit `let`
   instantiations of `forall` hypotheses at goal witnesses, or
   `grind`/`search` rulesets that can split `∀`-props. Change IR only if
   emission is insufficient.
4. **Stable list lemmas.** If a needed fact is general (filter of
   sorted, partition complementarity), prove it once in a stable lib —
   the `examples/specs` / `poc/specs` pattern — and reference it via
   `pa.antt` / `pa.lemma` rather than duplicating per-site tactics.

## Constraints

- Preserve the invariant: generated `.antt` is ephemeral; hand proofs
  live in the Python surface or stable external files. No required
  dependence on volatile decl names.
- English-only artifacts; document new surface in `docs/subset.md`
  (§3.3 too if user-visible semantics change).
- Do not weaken strict `check`; `--allow-holes` stays opt-in.
- Keep the solver channel (`ring` / `nlinarith`) behavior unchanged
  unless a conjunct genuinely needs it.

## Done when

- A documented stable handle exists for at least one list-loop
  accumulator's shadow fold + fold-char + property decls, with tests.
- On the sorting PoC, `insert_spec` and `partition_sort_rec_spec`
  verify, or `--goals` names the exact remaining unproved fact and
  which channel (naming vs tactics) still lacks it.
- `uv run pytest tests/ -q` is green; new tests cover the naming surface
  and at least one ∀-instantiation regression.

## Status: done

- **Naming**: source-derived stable names throughout — helper
  `<fn>_loop_<elem-var>` (`tally_loop_i`), shadow `<fn>_<acc>`
  (`sumsq_s`, `insert_lo`/`insert_hi`; comprehension accs take the
  element var, collisions `_1`/`_2`), aux `<E>_fold`, `<E>_nonneg`/
  `<E>_length`, plus new `<E>_lenle`, `--holes`-only `<E>_elems`, and
  `<fn>_lensum`. Documented in `docs/subset.md` §2 "Generated-name
  stability" and `AGENTS.md`.
- **Scaffolding**: `<E>_lenle` (proved `len E ≤ len src`), per-family
  `<fn>_lensum` (proved `Σ len E_j ≡ len src`, spans sibling helpers),
  `<E>_elems` (`∀`-pointwise guard fact, `?`-fill only), all injected
  as `en` lets at owner-spec `loopcall` sites.
- **PoC outcome**: 33 → 40 admitted, still 3 rejected
  (`insert_spec`, `partition_sort_rec_spec`, `partition_sort_spec`
  downstream). `insert_spec`'s `len` conjunct now closes via the
  injected lets (verified by an isolated `insert_spec_len` probe);
  the residual blocker on both is the `sorted` ∀-conjunct — it needs
  pointwise shadow facts (`∀ e ∈ lo. e ≤ x`, "filter of sorted is
  sorted", `sorted eq`, `lo ≤ p ≤ hi`) that are now nameable as
  `<E>_elems` `?`-fills under `--holes` but cannot be proved by the
  cascade: `grind` won't attack a `∀`-headed spine induction and
  nothing instantiates the `∀`-typed IH. `partition_sort_rec_spec`'s
  `len` conjunct additionally needs per-path IH instantiation: the
  fuel-encoded IH `partition_sort_rec_spec k <args>` is unreadable as
  an entry; hand-tested `rq`/`ih` lets (fuel premise `first_of`-proved
  under `ite` path props, `×` split into `.0`/`.1` lets) discharge
  but the goal atom `partition_sort_rec (suc k) xs` stays stuck for
  `omega` — bridging `len (rec (suc k) xs)` to `len lo + len eq +
  len hi` needs `ite`-case reasoning `grind` can't reach within
  limits. Left as documented avenue; IH emission unchanged.
- **Tests**: naming surface +
  `lenle`/`lensum`/`elems`/`en`-injection coverage in
  `tests/test_frontend.py`; `test_list_shadow_partition_lensum_verifies`
  (the partition `len` spec verifies end-to-end) in
  `tests/test_e2e.py`. `uv run pytest tests/ -q` — 582 green.
