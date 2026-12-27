import pyantt as pr

v = pr.var


@pr.contract(
    requires=v.n >= 0,
    ensures=v.result == 2 * v.n,
)
def tally(n: int) -> int:
    """`for i in range(n)` lowers to a generated recursive helper on
    native-ℕ fuel; its spec is the affine invariant `s ≡ s₀ + n·2`."""
    s = 0
    for i in range(n):
        s += 2
    return s


@pr.contract(
    requires=v.n >= 0,
    ensures=v.result == 0,
)
def countdown(n: int) -> int:
    x = n
    for i in range(n):
        x -= 1
    return x


@pr.contract(
    requires=v.n >= 0,
    ensures=v.result >= v.n - 1,
)
def last_i(n: int) -> int:
    """Recomputed variables get a closed form — no helper needed."""
    j = 0
    for i in range(n):
        j = i
    return j
