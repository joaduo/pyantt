"""Stage E9 — list element facts: shadow induction scaffolding + list lemmas.

A `for x in xs` loop whose accumulator's delta depends on the element
(`s += x * x`, `out += [x * x]`) generates an opaque *shadow* spec-function
`E_j` — `E_j (x ∷ rest) = d + E_j rest` — that the caller's spec only sees
as `a + E xs`.  E9 emits, next to every `E_j`, its induction scaffolding:

- `<L>_eJ_fold` — the proved fold characterization
  `E ys c… ≡ foldr (λ x a. d ⊕ a) e₀ ys`;
- `<L>_eJ_nonneg` (int accs) — the proved conditional
  `(∀x. 𝟘 ≤ d) → 𝟘 ≤ E ys c…`;
- `<L>_eJ_length` (list accs) — the proved conditional
  `(∀x. len d ≡ 𝟙) → len (E ys c…) ≡ len ys`.

The structure is proved; what remains for the caller's spec is to *name
the premise* (e.g. `x*x ≥ 0` — a @pa.lemma here) and *apply the lemma* —
via `tactics=` below, a `?` hole under `emit --holes`, or `pa.antt`.
"""

import pyantt as pa

v = pa.var


# B: @pa.lemma over list params — spine-recursive proofs land clause-style
# (`[]`/`∷` clauses, the IH in the step's tactic entries). Pointwise
# `∀ x ∈ xs` props close without needing the induction.


@pa.lemma
def sq_nonneg(x: int):
    """x*x >= 0 — the premise `E_nonneg` needs, proved once."""
    return v.x * v.x >= 0


@pa.lemma
def all_sq_nonneg(xs: list[int]):
    """∀ x ∈ xs, x*x ≥ 0 — the canonical list-param lemma; the plain
    cascade discharges the element-bound goal in both clauses."""
    return all(v.xs[i] * v.xs[i] >= 0 for i in pa.range(pa.len(v.xs)))


@pa.lemma
def len_nonneg(xs: list[int]):
    """A spine-decomposable prop — the `∷` clause's cascade lists the IH
    `len_nonneg_proof rest` as an entry."""
    return pa.len(v.xs) >= 0


# `s += x*x` ⇒ `result ≡ E xs` with `E` opaque — `sumsq_spec`'s plain
# cascade can't connect `𝟘 ≤ E xs` to the elements. `tactics=` applies the
# generated `E_nonneg` lemma with `sq_nonneg_proof` as the premise.


@pa.contract(
    ensures=v.result >= 0,
    tactics=pa.tactics(
        "omega (linear, sumsq_loop_1_e1_nonneg xs sq_nonneg_proof)",
    ),
)
def sumsq(xs: list[int]) -> int:
    """Sum of squares is nonneg: `𝟘 ≤ sumsq_loop_1_e1 xs` by the generated
    `E_nonneg` induction, its premise discharged by `sq_nonneg`."""
    s = 0
    for x in xs:
        s += x * x
    return s


# `out += [x*x]` ⇒ `result ≡ out ++ E xs` — `len result ≡ len xs` needs the
# `E_length` lemma plus `ap length en1` (the en-let's list-`≡` lifted
# through `length` — `en1` is the first en-let's generated name).


@pa.contract(
    ensures=pa.len(v.result) == pa.len(v.xs),
    tactics=pa.tactics(
        "omega (linear, lengths, ap length en1, "
        "map_sq_loop_1_e1_length xs (λ x. refl))",
        "grind (linear, elements, lengths, "
        "map_sq_loop_1_e1_length xs (λ x. refl))",
    ),
)
def map_sq(xs: list[int]) -> list[int]:
    """A singleton-delta `++` map preserves length: `len (E xs) ≡ len xs`
    by the generated `E_length` (its `len d ≡ 𝟙` premise is `refl` —
    `[x*x]` is one element)."""
    out = []
    for x in xs:
        out += [x * x]
    return out
