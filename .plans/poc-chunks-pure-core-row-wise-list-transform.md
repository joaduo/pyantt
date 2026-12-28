<!-- project: pyantt -->

# PoC — chunks pure core: row-wise list transform

# PoC — chunks pure core: row-wise list transform in verified Python

## Context

Proof-of-concept port (debt #13): Rattle's `examples/chunks` is
threads/mutation/IO-heavy and can't port wholesale — but its pure
computational core can. `number_rows` sets each pixel to its row
number: `ensures (i : ℕ) → i < length pixels.old →
specs.get_or pixels.new i 0 ≡ i / width`.

This PoC reimplements that idea in the pyantt subset: a pure function
over `list[int]` computing per-element values, with contracts using
the features landed in stages E1–E14.

## Task

Create `poc/chunks_rows.py` in the pyantt repo implementing, in
verified Python:

```python
@pa.contract(...)
def number_rows(pixels: list[int], width: int) -> list[int]:
    # returns a list where result[i] == i // width for i < len(pixels)
```

- Use `for x in xs` / comprehension / append as landed (E11) —
  whichever the subset supports best.
- Contract should express the per-element property using E4
  quantifiers (`all(...)` over indices) — this is exactly what
  quantifiers were built for.
- Requires: `width > 0` (and `len(pixels) % width == 0` or document
  the tail behavior — pick the cleaner spec).
- If full verification fails, iterate: try `pa.antt` for hard lemmas,
  `@pa.spec`/`@pa.lemma` for reusable facts, solver channel for
  arithmetic. Record every rejection/failure.

## Deliverable

- `poc/chunks_rows.py` (best achievable verification state).
- `docs/poc-chunks-rows.md` — findings: what verified cleanly, what
  needed `pa.antt`/lemmas/manual channel, what was impossible and
  why. This is the real output — the PoC measures the surface.

## Verification

`uv run pytest tests/ -q` stays green; `uv run pyantt check
poc/chunks_rows.py` result documented (verified / holes / rejected).

## Status — done

Result: **rejected, 10/12** — best achievable without a backend hole.
`poc/chunks_rows.py` + `poc/specs` lib (17/17): all generated decls
admit except `number_rows_loop_spec`'s `suc` clause (the `cond`
case-split needs an `elim`+`subst` term the generated `first_of`
cascade can't express) and the dependent `number_rows_spec`. The
~20-line hand proof closes the emitted project to 12/12 — exact patch
and all encoding-attempt verdicts in `docs/poc-chunks-rows.md`.

