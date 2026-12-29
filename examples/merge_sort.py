"""Verified merge sort — Stage D's two new primitives in one program.

- `merge` traverses two lists at once with *nested `match`*: the outer
  `case [x, *arest]` destructures `a`, the inner `case [y, *brest]`
  destructures `b`, and the recursion drops one side per call —
  `decreases=pa.len(a) + pa.len(b)`.
- `merge_sort` splits with *list slicing*: `xs[: len(xs) // 2]` lowers
  to `take`, `xs[len(xs) // 2 :]` to `drop`; the recursive calls are
  guarded by `len(xs) >= 2`, so the `…_size` goals close by
  `length-take`/`length-drop` plus `division` — termination verifies.

What verifies: termination (both `…_size` decls) and length
preservation — `len (merge a b) ≡ len a + len b` and
`len (merge_sort xs) ≡ len xs`, the latter through `merge`'s spec and
`len left + len right ≡ len xs` (`length-take` + `length-drop`).

What stays open: *sortedness* — `sorted (merge a b)` needs pointwise
facts (`sorted` of a `drop` tail, elementwise separation of the
interleave) that are the Stage-B gap; even stating
`requires=sorted(a) and sorted(b)` blocks the worker IH at
`merge_rec_spec`, whose `suc` clause is the exact open goal (the
`--goals` blocker named by the Stage-D plan).
"""

import pyantt as pa

v = pa.var


@pa.spec
def sorted(xs: list[int]):
    """Sortedness: `∀ i. ∀ j ∈ [i, len xs). xs[i] ≤ xs[j]` — the
    pairwise form the subset can state (see the sorting PoC)."""
    return all(
        all(v.xs[i] <= v.xs[j] for j in pa.range(i, pa.len(v.xs)))
        for i in pa.range(pa.len(v.xs))
    )


@pa.contract(
    ensures=pa.len(v.result) == pa.len(v.a) + pa.len(v.b),
    decreases=pa.len(v.a) + pa.len(v.b),
)
def merge(a: list[int], b: list[int]) -> list[int]:
    """Two-list traversal by nested `match`: each clause of the fuel
    worker `merge_rec` carries three nested `cond`s — the generated
    spec proof scales grind's `steps` budget to fit them."""
    match a:
        case [x, *arest]:
            match b:
                case [y, *brest]:
                    if x <= y:
                        return [x] + merge(arest, b)
                    return [y] + merge(a, brest)
                case _:
                    return a
        case _:
            return b


@pa.contract(
    ensures=pa.len(v.result) == pa.len(v.xs),
    decreases=pa.len(v.xs),
)
def merge_sort(xs: list[int]) -> list[int]:
    """Halving split by slicing: `xs[:k]`/`xs[k:]` lower onto the
    `take`/`drop` IR the `match` machinery already emits."""
    if len(xs) <= 1:
        return xs
    left = xs[: len(xs) // 2]
    right = xs[len(xs) // 2 :]
    return merge(merge_sort(left), merge_sort(right))
