<!-- project: pyantt -->

# Research — nonlinear arithmetic and the bundled antt solver lib

Status: **done** — findings in `docs/nonlinear-arithmetic-solver-spike.md`
(inventory, invocation, experiment matrix, recommendation). No `src/`
changes.

# Research — nonlinear arithmetic: what the bundled AnTT `solver` lib actually buys us

## Context

PyAnTT's proof cascade is fixed: `first_of (omega (linear[, division]),
grind (linear[, division]))`. Nonlinear facts (`x*x`, `n^2`, `x*x >= 0`)
are rejected or unprovable today (expressiveness-gaps §6). The bundled
AnTT lib at `~/.local/share/pyantt/lib/` ships a `solver/` directory
with decision-procedure theories — field, lattice, linear arithmetic,
Gröbner bases — that MIGHT shrink this gap. Nobody has verified
whether `antt check` can actually use them from a generated project.

This is a **read-only research task**: produce a findings document;
no changes to `src/`.

## Questions to answer

1. **What is in `solver/`?** Inventory the bundled
   `~/.local/share/pyantt/lib/solver/` (and any `solver`-adjacent
   modules): what theories exist, what `pub` decls/rulesets they
   export, what sorts they cover (ℤ? ℚ/Rat? reals?).
2. **How are they invoked?** Does `antt check` pick them up
automatically via `antt-project.json` mounts/imports, or must the
generated spec name them (tactic arguments, `use`/import lines,
`unfolding` entries)? Find real usage examples — check
   `/private/tmp/rattle-research/rattle/` (specs/, proofs/, tests/)
   for any solver usage, and the antt sources if present.
3. **Do they close nonlinear goals?** Construct minimal `.antt`
   specs (in /tmp, not the repo) with goals like `x*x >= 0`,
   `(a+b)^2` expansions, `n^2` facts over ℤ/ℚ and see which
   tactic/ruleset combinations discharge them — `grind` variants,
   `omega`, explicit solver imports, hand `apply`/`exact` if needed.
   Record exactly what worked and what didn't.
4. **Implications for pyantt.** Given findings: does the fixed
   cascade need new tactic arguments (a `tactics=` override already
   planned in Stage E3), new ruleset imports in generated specs, or
   is nonlinear still lemma/manual-channel only? Recommend the
   smallest pyantt change that captures whatever the solver buys.

## Deliverable

A findings doc at `docs/nonlinear-arithmetic-solver-spike.md` (or
`.plans/` if docs/ is deemed too user-facing — decide by convention)
with: solver inventory, invocation mechanism, the experiment matrix
(goal × tactic → verdict), and a concrete recommendation for the
next expressiveness stage. English. No `src/` changes; `uv run
pytest tests/ -q` must stay green (it will — nothing changes).

## Notes

- The antt binary: bundled `~/.local/share/pyantt/bin/antt` or
  `ANTT_BIN`; `--allow-holes`, `--goals`, `--step-limit` flags exist.
- Experiment projects can live in /tmp — `pyantt emit -o DIR` +
  `check --project DIR` is the manual-proof workflow already
  documented in AGENTS.md.
- If `/private/tmp/rattle-research` is gone, note it and rely on the
  bundled lib + antt binary alone.

