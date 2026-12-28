<!-- project: pyantt -->

# Stage E14 — semantic-delta warnings at check time

Status: completed

## Context

User decision (this session): proofs reuse Rattle/AnTT semantics for
mapped types; where Python and AnTT diverge, `pyantt check` should
**warn** — making the translation honest instead of silently
documented. Long-term debt (proofs faithful to real Python type
behavior) stays deferred; this stage is the warning layer.

Known divergences to cover (extend `docs/subset.md` §3.3 as the
canonical list):

- `//` and `%` — Euclidean (AnTT) vs floor (Python) on negative
  operands; `x // 0 == 0` convention.
- `Fraction` ↔ `float` comparisons/arithmetic mixing (E12).
- `bytes` element bounds 0–255 (E12/E13).
- Fixed-width wrapper overflow/wrap semantics vs Python ints (E13).
- `str` → code-point list: no Unicode normalization, no
  grapheme/encoding semantics.
- `assert` → proof obligation (E2): assert that can't be proved
  fails verification rather than warning — check interplay.
- `raise` → `none` discards the exception value (E11).
- `==` on floats is exact IEEE compare (already faithful — verify
  no warning needed).

## Implementation notes

- Warning machinery: `verify.py`/`cli.py` — collect warnings during
  frontend/backend lowering (each IR node that maps a divergent
  construct records a warning with source loc), print to stderr in a
  consistent format (`warning: <file>:<line>: <message>`), exit code
  stays 0/1/2 semantics unchanged (warnings never fail the check).
- `--warnings-as-errors` flag optional if trivial; otherwise skip.
- Precision matters: warn only when the divergent corner is actually
  exercised (e.g. `//` where the divisor *might* be negative or zero
  — if types/ranges prove nonneg, no warning). Reuse whatever range
  info contracts provide; conservative approximation is fine for v1.
- Each warning should name the delta and point at the docs section.

## Tests

- Unit: warning collection per construct.
- CLI-level: `check` output contains expected warnings on a fixture
  exercising each delta; clean file produces none.

## Verification

`uv run pytest tests/ -q` green; manual `pyantt check` on examples
showing warnings.

