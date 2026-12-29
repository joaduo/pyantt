import pyantt as pa

v = pa.var


# `all(P for i in pa.range(lo, hi))` in a contract is bounded
# quantification: it lowers to the dependent product
# `(i : ℤ) → lo ≤ i → i < hi → P`. `omega`/`grind` intro the binders,
# so pure-arithmetic goals under a bound index close automatically.


@pa.contract(
    requires=v.n >= 0,
    ensures=(
        v.result == v.n,
        all(v.result >= i for i in pa.range(v.result)),
    ),
)
def ident(n: int) -> int:
    """`∀ i. 0 ≤ i < n → result ≥ i` — the returned `n` dominates every
    index below it."""
    return n


# Indexing `xs[i]` under the bound index reads the element payload
# (`get_or`, not `get_elem?`), so same-list element equalities close via
# the `elements` ruleset.


@pa.contract(
    ensures=all(v.xs[i] == v.xs[i] for i in pa.range(pa.len(v.xs))),
)
def selfeq(xs: list[int]) -> int:
    return 0


# The element form `all(P for x in xs)` is sugar for the same thing over
# `pa.range(0, pa.len(xs))` with `x` bound to the `get_or` payload.


@pa.contract(
    ensures=all(v.x == v.x for v.x in v.xs),
)
def selfeq2(xs: list[int]) -> int:
    return 0


# A quantified `requires` is a stateable hypothesis; the tactics won't
# instantiate it automatically — goals needing it go to the manual
# channel (`?` holes, `tactics=`, `@pa.lemma`, `pa.antt`).


@pa.contract(
    requires=all(v.xs[i] >= 0 for i in pa.range(pa.len(v.xs))),
    ensures=v.result == 0,
)
def nonzero_sum(xs: list[int]) -> int:
    return 0


# `result[i]` for a `++`-built clone verifies because the loop's `en`
# fact rewrites the helper to `[] ++ xs` — but element-dependent
# builders (`out += [x * x]`) are beyond the cascade.


@pa.contract(
    ensures=(
        pa.len(v.result) == pa.len(v.xs),
        all(v.result[i] == v.xs[i] for i in pa.range(pa.len(v.xs))),
    ),
)
def clone(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        out += [x]
    return out
