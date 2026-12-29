"""`list.append`, list comprehensions, `raise` → `none`.

- `acc.append(x)` inside a `for x in xs` body (or as a plain statement)
  is sugar for `acc = acc + [x]` — it lands on the same `++`-delta spine
  analysis, so `acc.append(x)` gets the no-shadow `acc ++ xs` spec and
  element-dependent appends get the shadow-`E` scaffolding.
- A single-generator list comprehension `[f(x) for x in xs (if p(x))]`
  desugars to `out = []; for x in xs: out.append(f(x))` — same IR, same
  provable surface. Set/dict comprehensions and multi-`for`/`range`
  comprehensions are rejected.
- `raise` inside a function returning `T | None` lowers to `none` — the
  exception is opaque, so only the "does this path produce a value"
  distinction survives. `raise` in a non-Optional return is rejected.
"""

import pyantt as pa

v = pa.var


# Comprehension lowering: `[x for x in xs]` is the `[x]`-singleton delta,
# so `length` is provable with no scaffolding.

@pa.contract(
    ensures=(
        pa.len(v.result) == pa.len(v.xs),
        all(v.result[i] == v.xs[i] for i in pa.range(pa.len(v.xs))),
    ),
)
def identity(xs: list[int]) -> list[int]:
    """`[x for x in xs]` ≡ `xs` — the singleton `++` delta specializes the
    spec to `[] ++ xs`, so even elementwise equality is provable."""
    return [x for x in xs]


@pa.contract(ensures=pa.len(v.result) >= 0)
def doubled(xs: list[int]) -> list[int]:
    """`[x * 2 for x in xs]` maps over a shadow `E` — same provable
    surface as the hand-written `out += [x * 2]` loop."""
    return [x * 2 for x in xs]


@pa.contract(ensures=pa.len(v.result) >= 0)
def positives(xs: list[int]) -> list[int]:
    """`if` filters desugar to a guarded delta `ite p [x] []` — the
    length bound is all the opaque shadow gives the caller."""
    return [x for x in xs if x > 0]


# `acc.append` in a `for x in xs` body is the same `++` delta, written
# the way Python programmers actually write it.

@pa.contract(ensures=pa.len(v.result) == pa.len(v.xs))
def copy(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        out.append(x)
    return out


# `raise` → `none`: the Option-returning parse pattern.

@pa.contract(
    requires=v.x <= 0,
    ensures=pa.is_none(v.result),
)
def parse_nonzero(x: int) -> int | None:
    """Every `raise` site is a `none` — under `x ≤ 0` the `return` is
    unreachable, so `result` is provably `none`."""
    if x == 0:
        raise ValueError("zero is not allowed")
    if x < 0:
        raise ValueError("negative")
    return x
