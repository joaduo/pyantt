"""PoC: Rattle `chunks.number_rows` — every pixel set to its row number.

`result[i] == i // width` needs an index-dependent list accumulation.
Neither `for` engine can express it (`out.append` under `for i in range`
is rejected; `for x in xs` can't couple `out` to a counter or to
`len out`), so the loop is an explicit `while` with a stated invariant.

The invariant is the external prop `specs/src/rows.antt`'s `rows_inv`:
`i ≤ len pixels ∧ len out ≡ i ∧ rows_invE i out w`, where `rows_invE`
is the pointwise field `∀j<i. out[j] ≡ j/w` kept *opaque* to the
generated cascade (a ∀ in a position `grind` reads makes it burn its
lemma-instance limit).  Six facts — base/step/exit for both the whole
invariant and its pointwise field — are hand-proved in that lib and
registered as always-on tactic entries via `@pa.lemma(proof=)`, so the
generated `_pres`/`_spec` goals close by lemma application.
"""

import pyantt as pa

v = pa.var


@pa.lemma(proof="specs/src/rows.antt#rows_start")
def lem_start(pixels: list[int], width: int):
    """Base case: `rows_inv` holds of `(0, [])`."""
    return pa.antt("specs/src/rows.antt", "rows_start_p")(v.pixels, v.width)


@pa.lemma(proof="specs/src/rows.antt#rows_startE")
def lem_start_e(width: int):
    """Base case, pointwise field: `rows_invE 0 [] w` (vacuously)."""
    return pa.antt("specs/src/rows.antt", "rows_startE_p")(v.width)


@pa.lemma(proof="specs/src/rows.antt#rows_step")
def lem_step(pixels: list[int], width: int, i: int, out: list[int]):
    """Step: `rows_inv i out` and `i < len pixels` give
    `rows_inv (i+1) (out ++ [i/w])`."""
    return pa.antt("specs/src/rows.antt", "rows_step_p")(
        v.pixels, v.width, v.i, v.out
    )


@pa.lemma(proof="specs/src/rows.antt#rows_stepE")
def lem_step_e(out: list[int], i: int, width: int):
    """Step, pointwise field: `rows_invE i out` and `len out ≡ i` give
    `rows_invE (i+1) (out ++ [i/w])` — the `j < i ⊎ j ≡ i` split."""
    return pa.antt("specs/src/rows.antt", "rows_stepE_p")(
        v.out, v.i, v.width
    )


@pa.lemma(proof="specs/src/rows.antt#rows_done")
def lem_done(pixels: list[int], width: int, r: list[int], i: int):
    """Exit: `rows_inv i r` plus `len pixels ≤ i` imply the
    postcondition (length + per-element value)."""
    return pa.antt("specs/src/rows.antt", "rows_done_p")(
        v.pixels, v.width, v.r, v.i
    )


@pa.lemma(proof="specs/src/rows.antt#rows_doneE")
def lem_done_e(pixels: list[int], width: int, r: list[int], i: int):
    """Exit, pointwise field: `rows_invE i r` at `i ≡ len pixels` gives
    `∀j<len pixels. r[j] ≡ j/w`."""
    return pa.antt("specs/src/rows.antt", "rows_doneE_p")(
        v.pixels, v.width, v.r, v.i
    )


@pa.contract(
    requires=v.width > 0,
    ensures=pa.len(v.result) == pa.len(v.pixels)
        and all(v.result[i] == i // v.width for i in pa.range(pa.len(v.pixels))),
    invariants={
        "loop": pa.antt("specs/src/rows.antt", "rows_inv")(
            v.i, v.out, v.pixels, v.width
        ),
    },
    measure=pa.len(v.pixels) - v.i,
)
def number_rows(pixels: list[int], width: int) -> list[int]:
    out: list[int] = []
    i = 0
    while i < len(pixels):
        out.append(i // width)
        i += 1
    return out
