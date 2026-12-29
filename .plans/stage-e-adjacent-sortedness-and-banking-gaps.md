<!-- project: pyantt -->

# stage-e-adjacent-sortedness-and-banking-gaps

# Stage E — adjacent-pair sortedness and banking-PoC gaps

## Context

Parent plan: `expressiveness-stages-from-sorting-poc` (gap item 8 plus
banking-PoC fallout). PoC sources: `pyantt-programs`
`examples/advanced/sorting.py` / `docs/poc-sorting.md` and the landed
`docs/poc-banking.md` on `poc-banking-module-accounts-with-fractio` —
fully green (`pyantt check banking/` → 18 functions verified, 0
rejected) but with a concrete compiler-gap list.

The working `sorted` spec is pairwise —
`∀ i. ∀ j ∈ [i, len). xs[i] ≤ xs[j]` — because `xs[i + 1]` under a bound
`i` lowers to `get_elem?` (an `Option`) while a bare bound-var subscript
reads the `get_or` payload (`contracts.py` subscript handling). The
natural adjacent-pairs form
`all(xs[i] <= xs[i+1] for i in pa.range(len(xs)-1))` is rejected.

## Goal

Let the natural adjacent-pairs sortedness spec state and verify, and
fold the banking-PoC gap list into the expressiveness roadmap or
implemented fixes as appropriate.

## Proposed work

1. **Contract indexing.** Allow `xs[i + k]` / `xs[i - k]` under a
   quantifier binder when `i` is the bound var and `k` is a small
   non-negative literal (start with `+1`), reading the `get_or` payload
   with the same dead-default discipline as bare `xs[i]`; or accept
   `Option` comparisons via an explicit default. Reject unbounded or
   complex offsets loudly. Update `docs/subset.md` contract-indexing
   rules and §3.3 if semantics change.
2. **Rewrite `sorted`.** Move the PoC spec to adjacent pairs
   (`all(xs[i] <= xs[i+1] for i in pa.range(len(xs)-1))` or the landed
   syntax) and confirm `sort_trivial` / `sort_pair` still verify; keep
   the pairwise form working.
3. **Banking gaps.** `docs/poc-banking.md` exposes six compiler gaps:
   (a) `rle`/ℚ order goals are invisible to the default cascade —
   `omega` refuses ℚ goals and `grind` cannot instantiate
   `add_mono`/`≤_trans`, so rational reasoning currently requires
   hand-proved `.antt` lemmas; (b) `unfolding`/`computes` cannot be
   extended from Python-side `tactics=` or `pa.tactics`; (c)
   `for x in xs` accumulators reject ℚ/`Fraction`, blocking list sums
   such as `net_flow`; (d) call-site `rq` subgoals run a fixed cascade
   and cannot derive callee requires such as `amount + fee >= 0`,
   forcing callers to restate them; (e) contract `≡` congruence is
   syntactic, so reassociated arithmetic must be spelled identically;
   (f) shipped `examples/specs`/`poc/specs` mounts reference a missing
   `lib` directory. Implement the small frontend/docs items here; for
   the large proof-side items, either implement if scoped or create
   explicit follow-up plans and record the rationale.

## Constraints

- English-only artifacts; no semantic delta without docs.
- Preserve `get_elem?` `Option` behavior for general contract indexing;
  only the bounded-offset case changes.
- Do not regress `bint` bound clauses or `forall` binder freshness.

## Done when

- Adjacent-pair `sorted` verifies in the sorting PoC; the pairwise form
  still works.
- The banking-PoC gap list is implemented or explicitly triaged into
  follow-up plans with rationale.
- `uv run pytest tests/ -q` is green.

## Status — done

1. **Contract indexing** — implemented: `xs[i ± k]` / `xs[k + i]` under
   a bound var `i` lowers to `getor` with the offset index; any other
   bound-mentioning index shape is a loud `PyanttError`
   (`_bounded_index`/`_uses_bound`, `contracts.py`). Docs + tests added.
2. **`sorted` rewritten** — adjacent-pair form verifies (40 admitted,
   same 3 pre-existing open goals); `docs/poc-sorting.md` updated.
3. **Banking gaps** —
   - (a) `rle` cascade: still open → follow-up plan
     `stage-f-rational-cascade-and-congruence`.
   - (b) `unfolding` extension: implemented — `unfolds=`/`pa.unfolds`
     plus `pa.tactics(term=…)` for raw proof terms; `subst`/`ap`/`∙`
     nameable with auto `use` imports. Verified end-to-end (inline
     `subst`-chain closes `0 ≤ a + f`).
   - (c) Fraction accumulators: already landed (stage-C folds);
     `net_flow` now lives in `banking/ledger.py`.
   - (d) `rq` lemma entries: already landed; verified — `pay`'s
     `amount + fee >= 0` boilerplate deleted.
   - (e) `≡` congruence: open → same follow-up plan (with the Σ/fold
     naming question).
   - (f) `lib` mount: implemented `_ensure_lib_mounts`; graph-wide
     mount unification makes it benign anyway.
   - PoC fix: `scale`'s `tactics=` named a stale helper
     (`scale_loop_1_e1_length` → `scale_t_length`).
- `uv run pytest tests/ -q`: 645 passed. Banking: 19 functions green.
  Sorting PoC: 40 admitted / 3 rejected (pre-existing).
