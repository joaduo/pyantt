"""Stage E12 example — exact rational arithmetic with `fractions.Fraction`.

`Fraction` maps to `native.Rat`'s `ℚ`: exact rational arithmetic with no
rounding — the financial-math use case (a price is a price, not a float
that might be off by an ulp).

What verifies:
- `halve`/`split_bill` — refl-level `≡` goals close on the default cascade
  once the body unfolds.
- `add_commutes` — commutativity isn't definitional on the `Frac`
  representation, so the spec names `radd_comm` (native.Rat's `add_comm`)
  in `tactics=`.
- `accrued` — `int` quantities promote exactly through `of_int`.
- `strip`/`count` — `str`/`bytes` lower to `List ℤ` of code points, so
  `pa.len` and `for c in s` reuse the list machinery (`lengths` closes
  the append-length goal).

Not shown: `x / 0` is a junk `𝟘`, not a raise — a nonzero denominator is
a `requires` fact, not an exception (see docs/subset.md §3.3).
"""

from fractions import Fraction

import pyantt as pa


@pa.contract(ensures=pa.var.result == pa.var.price / 2)
def halve(price: Fraction) -> Fraction:
    """A 50% discount — exact, never rounded."""
    return price / 2


@pa.contract(ensures=pa.var.result == pa.var.total / pa.var.n)
def split_bill(total: Fraction, n: Fraction) -> Fraction:
    """Split a bill — `total / 0` is junk, callers guard `n != 0` themselves."""
    return total / n


@pa.contract(
    ensures=pa.var.result == pa.var.b + pa.var.a,
    tactics=pa.tactics("grind (linear, radd_comm)"),
)
def add_commutes(a: Fraction, b: Fraction) -> Fraction:
    """`x + y ≡ y + x` — a lemma application, not definitional equality."""
    return a + b


@pa.contract(ensures=pa.var.result == pa.var.principal + pa.var.principal * pa.var.rate * pa.var.days / 360)
def accrued(principal: Fraction, rate: Fraction, days: int) -> Fraction:
    """Interest accrual — `days` promotes to `of_int days` exactly."""
    return principal + principal * rate * days / 360


@pa.contract(ensures=pa.len(pa.var.result) == 2 * pa.len(pa.var.s))
def doubled(s: str) -> str:
    """`len (s ++ s) ≡ 2 · len s` via the `lengths` ruleset."""
    return s + s


@pa.contract(ensures=pa.var.result == pa.len(pa.var.data))
def count(data: bytes) -> int:
    """Iterate `bytes` — the const-delta closed form `of_nat (length data)`."""
    t = 0
    for b in data:
        t += 1
    return t
