<!-- project: pyantt -->

# stage-f-rational-cascade-and-congruence

**Status: done** — ℚ channel landed in `backend.py`; banking PoC
verifies with the `rat_*` `@pa.lemma`s removed; 645/645 tests green.
Σ/fold naming (item 4) deferred to its own plan — the `E_length`/`E`
decl family interaction is a frontend contract-surface feature, not a
proof-channel one.

# Stage F — rational-order reasoning in the cascade + ≡-congruence normalization

## Context

Parent plan: `stage-e-adjacent-sortedness-and-banking-gaps` (banking-PoC
gap triage). `docs/poc-banking.md` in `pyantt-programs` keeps two
proof-side gaps open after stage-E landed `unfolds=`/`pa.unfolds`,
`pa.tactics(term=…)`, `rq` lemma entries, and mount repair:

1. **`rle` goals are cascade-invisible.** `omega` refuses any goal with
   a ℚ `≡`/`rle` conjunct ("a path with ends in ℚ") and reads `rle`
   *hypotheses* not at all; `grind` can't invent the `neg`-witness for
   `add_mono` instantiation; `search` can't split `×` goals. Every
   `solvent`-shaped goal today is closed by the `@pa.lemma(proof=…)`
   external-decl channel (or could now be a `pa.tactics(term=…)`
   subst-chain under `unfolds=computes`) — the user must hand-apply
   `≤_trans`/`add_mono` per shape.
2. **Contract `≡` congruence is syntactic.** `pay` must state
   `src.balance - (amount + fee)`, not `src.balance - amount - fee`:
   `≡`-congruence needs the identical term shape — no β/ι-normalizing
   compare, no associativity. A `sum`/`Σ` prim or shadow-`E` binding
   for fold totals (so `result ≡ acc.balance + Σtxns` is statable) is
   the same family: the contract surface can't name computed
   aggregates.

## Goal

Make *linear rational* goals closable by the generated cascade, and
make `≡`-shaped ensures matching tolerant of the rewrites AnTT itself
treats as judgmental or ruleset-covered.

## Proposed work (open)

1. **Survey what the bundled libs offer.** `reals/src/Solver` and
   `solver/` (`nlinarith`, `ring`, `grind_qf`, `order` instances) — is
   there a `ℚ_ordered`/`Rat.linear` instance the `SolverZ.antt` shim
   pattern could mirror (`SolverQ.antt`)? Does `reify` read ℚ terms?
   This decides between "mount a ℚ solver like the ℤ channel" and
   "generate `subst`-chain lemmas per requires-shape" — the former is
   far better if it exists.
2. **`rle` in the cascade.** Whichever mechanism: `rle`-conjunct specs
   (`solvent`, `0 ≤ a + f`, `a ≤ b → 0 ≤ b − a`) should close without
   `@pa.lemma`/`tactics=` when hypotheses suffice. The `en`/requires
   `rle` hypotheses must reach the solver as facts (cf.
   `_solver_facts`), not just lemma entries.
3. **`≡` ensures normalization.** Options: (a) emit a `simp`-ruleset
   step (`native.Rat`'s add/neg lemmas) between body-instantiated
   ensures and the stated ensures; (b) try both assoc directions via
   `first_of` entries; (c) document as permanent and drop it. Decide by
   testing whether `simp`/`grind` under `unfolds=computes` bridges
   `s.b − a − f ≡ s.b − (a+f)`.
4. **Σ/fold naming (maybe split into its own plan).** A `pa.sum(xs)`
   contract prim mapping to the generated fold spec, or naming the
   shadow `E` in ensures. Scope-check first — it interacts with the
   invariant engine's `E_length`/`E` decl family.

## Constraints

- No weakening of what verifies: everything admitted today stays
  admitted; new automation may only add closed goals.
- `Fraction` zero spellings (`of_int 𝟘` vs `fraction 𝟙 2`-style literals)
  are a known trap — `computes` unfolding reconciles them; whatever
  mechanism lands must not regress the codomain-spelling trick.
- English-only artifacts; docs with semantic deltas (docs/subset.md).

## Done when

- A `solvent`-shaped `rle` spec (or `𝟘 ≤ a + f` from `𝟘 ≤ a`, `𝟘 ≤ f`)
  closes on the default cascade with no `tactics=`/`proof=` — or the
  survey shows no ℚ solver exists and the plan records the designed
  workaround as final.
- `s.b − a − f ≡ s.b − (a+f)`-shape ensures verify, or the gap is
  documented as permanent.
- `uv run pytest tests/ -q` green; banking PoC re-verified.
