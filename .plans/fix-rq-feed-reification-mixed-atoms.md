<!-- project: pyantt -->

# fix-rq-feed-reification-mixed-atoms

**Status: done.**

# Fix — ▸-feed reification `TypeMismatch` on mixed-atom hypotheses

## Context

Found by the PoC refresh (`pyantt-programs` `docs/poc-banking.md`,
"Upstream bug found" section — read it first, it has the full
mechanism and a minimal repro). Two banking specs
(`transfer_spec`, `pay_spec`) are rejected at callee-requires `rq`
discharge:

```
TypeMismatch: expected type `Holds {?ℓ7} (?4 src dst amount h h1 … ρ
  e0 q0 q1 q2 q3) …`
```

Mechanism: each callee-requires clause is proved by a `with ℚ_algebra
[atoms-of-that-clause] λ ρ e…. h3 ▸ h2 ▸ h1 ▸ h ▸ rw (e0) (simp (reify,
…) λ q…. lin (q0 & …) …)` term. The `with` list covers only the
clause's own atoms, but the ▸-feed pushes **every** requires
hypothesis — including ones like `h3 : amount ≤ src.balance` that
mix a listed atom (`src.balance`) with an unlisted one (`amount`).
`simp(reify …)` maps `amount` to a `Poly.var` index the one-atom `ρ`
environment doesn't cover, so the `q`-conjunct can't type as `Holds`
and `lin` fails with `TypeMismatch`.

Bisect already done: a single `rle` clause passes; two clauses over
independent atoms pass; the trigger is a fed hypothesis whose atoms
straddle the `with` list. `pytest tests/` is green at `34c8026` —
untested configuration, not a known failure.

## Fix directions (investigate, pick the sound one)

1. **Filter the feed**: when emitting the ▸-chain for an `rq` clause,
   only feed hypotheses whose atom set is covered by the clause's
   `with` list (or whose atoms are all reifiable in `ρ`). Hypotheses
   that can't reify shouldn't be pushed into a `simp(reify)` scope
   that can't represent them.
2. **Widen the `with` list**: include every atom appearing in the fed
   hypotheses, not just the clause's. Risk: larger `ρ` environments,
   possible perf/atomization issues — measure against the e2e suite.
3. Hybrid: widen for feedable hypotheses, drop the rest — likely the
   right shape if (1) alone loses needed facts.

The emission site is the `rq`/`with`-term generation in
`src/pyantt/backend.py` (the ℚ-channel work from stage F —
`_rat_prop_proof`, `_rat_feeds`, `_collect_sites`).

## Work

1. Reproduce with the minimal repro from `docs/poc-banking.md`
   (Box/take/use_take shape) as a new e2e test — it must fail before
   the fix.
2. Implement the chosen fix; re-check `transfer_spec`/`pay_spec` in
   the banking PoC verify (path dep or vendored check — the PoC repo
   is `pyantt-programs`, but the fix lands here; verifying against
   `../pyantt` checkout is fine).
3. Regression: `uv run pytest tests/ -q` green; no admitted program
   changes verdict.
4. Docs: `docs/subset.md` only if user-visible semantics shift (they
   shouldn't — this is a bug fix); note the fix in the commit message.

## Constraints

- English-only artifacts; no weakening of specs.
- The fix must not silently drop hypotheses the solver *could* have
  used — if filtering, log/keep the unfeedable ones out of the `with`
  scope only, not out of the proof entirely where another tactic could
  read them.

## Done when

- The minimal repro verifies; `transfer_spec` and `pay_spec` admit in
  the banking PoC; full test suite green.

## Outcome

Hybrid (direction 3): `_rat_feeds` now reports each feed's atoms;
`_rat_prop_proof` keeps a feed only when every atom survives the
applied type's computation (`_rat_stable` — clause-compiled heads
`foldl`/`length`/`get_or`/`cond`/`fraction`/`◌^◌`/`◌//◌`/`◌%◌` and the
`unfolding`-lined `L`/`E`/`F` decls erase their rendered form, so `rw`
can't list them), and lists all kept-feed atoms — `rw` searches the
fed domains too, so a feed's own domain covers its atoms (verified:
the repro's `rq1` now emits `with ℚ_algebra [ a, (b).amount ]` and
admits). Dropped feeds stay `let`-bound for the cascade. New e2e test
`test_fraction_rq_feed_mixed_atoms_verifies` (Box/take/use_take);
banking PoC: `account.antt` 14/0, `ledger.antt` 37/0; suite 655 green.
