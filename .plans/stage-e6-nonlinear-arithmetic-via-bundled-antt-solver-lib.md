<!-- project: pyantt -->

# Stage E6 — nonlinear arithmetic via bundled antt solver lib

**Status: COMPLETE.** Landed as designed, with three refinements over
the plan text:

- The `solver` mount + `SolverZ.antt` emission is **conditional** on an
  actual solver import (or `--holes` mode when the lib exists) —
  unconditional emission would break `check` for linear-only projects
  on homes lacking `lib/solver`.
- `result` leaves trigger through the function body
  (`ensures=result >= 0` on `x * y` routes to `nlinarith`) — but only
  for solver-safe bodies (no `ite`/`call`/`loopcall`/`shadowcall`) and
  only when the spec is not a let-script (`en`/`rq` lets are out of
  `reify`'s reach — the let case keeps the cascade).
- The same channel also serves `@pa.lemma` proofs, `assert` decls,
  `f_size` decls, and `while` `_pres`/`_dec` — the `2s ≡ i(i+1)`
  triangular-sum invariant now verifies end-to-end.
- No `square`/`✕` hints emitted in v1 (plain `nlinarith` covers the
  tested surface).

# Stage E6 — nonlinear arithmetic via the bundled AnTT `solver` lib

## Context

Research spike complete: `docs/nonlinear-arithmetic-solver-spike.md`
(in the pyantt repo) proves the bundled `lib/solver` closes the
nonlinear-arithmetic gap for the `int` sort — polynomial identities
(`ring`), ordered-ring consequences incl. products and sums of
squares (`linarith`/`nlinarith`), equation consequences via Gröbner
(`ideal`), and sign-of-term goals inside `first_of` (`search
positive`/`monotone`). All verified on native `ℤ` with a ~70-line
record-instance shim that needs zero new proofs.

Structural constraints discovered (must respect in codegen):

- `first_of` rejects solver calls — each takes non-list arguments.
  Only `search <ruleset>` calls are first_of-legal.
- `×`-conjunction goals/hypotheses are not read by `reify`: emit
  per-conjunct proof tuples; list requires binders individually
  after `over ℤ_linear`.
- `linarith` < `nlinarith`: fact-product/square-hint needs require
  `nlinarith` + explicit `square L e` hints — emitter heuristics.
- `field`/`field_simp` need a `Field` carrier (ℚ/ℝ only) — out of
  scope for `int`. `tauto`/`order` need `Logic`/`Coded` build-out —
  separate future stage.
- Solvers can't see through `up`, `cond`, `getelem`, calls — keep
  `omega (linear)`/`grind (linear)` first in every hybrid.

## Implementation

Per the spike's "smallest change" recommendation:

1. `backend.py`: emit the `solver` mount in `antt-project.json`
   (`<home>/lib/solver`; for `ANTT_HOME` pointing at a rattle
   checkout the same relative path exists) and emit the instances
   module (e.g. `src/SolverZ.antt`, `pub mod SolverZ`) — the §3
   record assembly verbatim from the spike doc. Unconditional is
   fine (unused mount costs nothing; imports are per-file).
2. Proof-term alternative: when a tactic override (`tactics=` —
   Stage E3, if landed; otherwise a marker) or detected
   `*`/`^`-between-variables in the goal is present, emit
   per-conjunct proof tuples with `nlinarith`/`linarith`/`ring`
   calls instead of the single `first_of`. Requires binders go
   after `over ℤ_linear`.
3. Optionally add `search positive` to the default `first_of` —
   cheap, first_of-legal, covers sign goals `grind` misses.
4. Keep `omega (linear)`/`grind (linear)` first in all hybrids.

Heuristic scope for v1: trigger the solver channel on contract goals
containing multiplication/power of non-constant int subterms; fall
back to the existing cascade otherwise. Document that `✕`-products
and `square` hints are emitter-chosen, not inferred — start with
`square` hints only for simple difference patterns if at all; plain
`nlinarith` already covers the common cases.

## Tests

- E2E (`test_e2e.py`): contracts that failed before and now verify —
  e.g. `ensures=result == (a+b)*(a+b)` style polynomial identity,
  `x*x >= 0`-style sign goal, `a<=b → c>=0 → a*c <= b*c` monotonicity.
- Regression: existing suite stays green (cascade unchanged for
  linear goals).
- Unit (`test_frontend.py`): whatever IR/marker surface is added.

## Verification

`uv run pytest tests/ -q` green; `uv run pyantt check` on new
examples under `examples/`.

