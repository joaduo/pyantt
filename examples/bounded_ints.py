"""Stage E13 — bounded-int wrappers: `class U8(int)` with `__pa_bounds__`.

An `int` subclass carrying `__pa_bounds__ = (lo, hi)` is a bounded-int
newtype: values stay unbounded `ℤ`, and the half-open range `lo ≤ x < hi`
surfaces as generated boundary clauses — `requires` on parameters,
`ensures` on the return — which callers must discharge at each call site.
`U8(e)` narrows an int term to the wrapper (a no-op at runtime — the bound
is verified, not checked); arithmetic on a wrapper is plain int
arithmetic whose result re-wraps at the next boundary.

Nested positions contribute accessor-level clauses: `tuple[U8, …]`
components, `Optional[U8]` payloads (`(x ≡ none) ⊎ …`), `list[U8]`
elements (a `∀ i ∈ [0, len)` bound — statable like `all(…)` requires;
goals that need to instantiate it go to the manual channel).
"""

import pyantt as pa

v = pa.var


class U8(int):
    __pa_bounds__ = (0, 256)


class I8(int):
    __pa_bounds__ = (-128, 128)


# Parameter bounds are premises; the `a + b < 256` user clause is what
# makes the `-> U8` bound ensures provable.


@pa.contract(requires=v.a + v.b < 256)
def add(a: U8, b: U8) -> U8:
    return a + b


# Callers discharge bound requires for every argument — `U8(3)`/`U8(250)`
# literals are checked in range statically, `3 + 250 < 256` by omega.


@pa.contract()
def use() -> int:
    return add(U8(3), U8(250))


# Saturation: `int` arithmetic, then re-wrap the clamped result.


@pa.contract()
def saturating_add(a: U8, b: U8) -> U8:
    s = a + b
    if s > 255:
        return 255
    return s


# Euclidean halving shrinks a U8 — the `division` ruleset closes the bound.


@pa.contract()
def halve(x: U8) -> U8:
    return x // 2


# The checked-conversion pattern: guard, then wrap — the bound obligations
# are proved under the else-path conditions.


@pa.contract()
def mk_ok(x: int) -> U8:
    if x < 0 or x > 255:
        return 0
    return U8(x)


# A signed wrapper renders its negative bound as `neg_of_nat`; `p + 128`
# shifts an I8 into the nonnegative int range.


@pa.contract()
def shift(p: I8) -> int:
    return p + 128


# A `bint` param is the default `decreases` measure — recursion on `U8`
# works without an explicit `decreases=`.


@pa.contract()
def countdown(n: U8) -> U8:
    if n == 0:
        return 0
    return countdown(U8(n - 1))
