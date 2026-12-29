<!-- project: pyantt -->

# Gap: deep sum-type case splits vs grind

# Gap: deep `⊎`-of-`⊎` exceeds grind's case-split depth

## Context

Found by the auth PoC in `pyantt-programs` (`docs/poc-auth.md`). When
a spec's hypotheses form deeply nested `⊎` (sum/option case splits —
e.g. several `Option`/`⊎` binders combined), `grind` refuses or fails
to case-split deep enough, so goals that are provable in principle
stay open. The PoC worked around it by restating hypotheses as shallow
per-failure-mode clauses; `register`'s `reject ⇒ ¬holds` consequence
remained unstatable.

## Goal

Either (a) teach the proof pipeline to flatten/split deep `⊎`
hypotheses into per-case lets the cascade can consume, or (b)
establish that this is an AnTT/grind limitation and encode the
workaround as a supported spec-authoring pattern.

## Steps

1. Build a minimal repro: contract with 3+ nested `⊎`/`Option`
   hypotheses and a goal needing the cross-product case split. Find
   the exact grind failure (refusal vs timeout vs wrong split order).
2. Investigate what grind/anTT expose: case-split depth limits,
   `cases`/`split` tactics, or whether emitting flattened `⊎`-free
   hypotheses (one let per case) at the backend level is feasible.
3. If a backend fix is viable: emit per-case hypothesis lets for deep
   `⊎` chains in `backend.py` spec proofs; measure on the repro and
   the auth PoC.
4. If not viable in scope: document the shallow-clause pattern in
   `docs/subset.md` and add a `warnings.py` semantic-delta warning
   when a generated spec would exceed the depth (so users learn the
   workaround instead of hitting a bare grind failure).
5. `uv run pytest tests/ -q` green + regression coverage for whichever
   path is taken.

## Notes

- Target repo: **pyantt**. Decide early whether this is a compiler
  fix or a documented limitation — the plan allows either outcome.

## Status — DONE (path b)

Reproduced the exact auth-PoC refusal (`grind stopped at its own limit
of depth for a case split`, past the 12.8M-step cap) in a faithful
standalone clone. Bisection found the real driver is not `⊎`-depth per
se — it is **`¬`-headed and `×`-of-`¬` disjuncts inside `⊎` goals**:
two `req × ¬P` disjuncts (or ~5 bare `¬P`s) exhaust the budget, while
the identical spine restated with positive props (`x ≤ 0` for `¬(1 ≤
x)`; a `no_*` prop for `¬ has_*`) verifies — confirmed end-to-end on
the auth package: the original deep `⊎`-of-`⊎` `satisfies_policy_spec`
passes once `no_range`/`no_symbol` are `range_count ≤ 𝟘`/`symbol_count
≤ 𝟘`. No emitted-proof restructure rescued the negated form (conjunct
pair-split, `grind only`, `grind_qf`, `search`, `dite`/`Bool-discrete`
pre-splits, steps 40K–12.8M all failed), and the `¬` lives inside
user-authored spec vocabulary pyantt cannot rewrite — so this is an
AnTT/grind limitation, documented:

- `docs/subset.md` §3.2 — new bullet "Wide `or` clauses with negated
  disjuncts" covering the mechanism and both workarounds (positive
  restatement; shallow per-failure-mode clauses).
- `warnings.py` — new `deep-disjunction` warning in `warn_deltas`:
  an `or` clause with ≥2 `and`-nested-`not` disjuncts or ≥5 bare `not`
  disjuncts (both measured-failing shapes; fires on the real auth
  clause, quiet on the PoCs' workaround shapes and the examples).
- `tests/test_frontend.py` — 5 regression tests; `uv run pytest
  tests/ -q` → 678 passed.

