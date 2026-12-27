import pyantt as pr

v = pr.var


@pr.contract(
    requires=v.n >= 0,
    ensures=v.result >= 1,
)
def fact(n: int) -> int:
    """Self-recursion lowers to a native-ℕ fuel worker: `fact_rec k`
    runs the body with self-calls rewired to `fact_rec (k-1)`, and
    `fact n` supplies fuel `up n`. The `decreases` measure defaults to
    the first `int` parameter — here `n`."""
    if n == 0:
        return 1
    return n * fact(n - 1)


@pr.contract(
    requires=v.n >= 0,
    ensures=v.result >= 0,
)
def fib(n: int) -> int:
    """Two self-call sites: each gets its own `fib_size` obligation and
    its own induction hypothesis in the worker spec."""
    if n <= 1:
        return n
    return fib(n - 1) + fib(n - 2)


@pr.contract(
    requires=(v.a >= 0, v.b >= 0),
    ensures=v.result >= 0,
    decreases=v.b,
)
def gcd(a: int, b: int) -> int:
    """The measure need not be the first parameter or predecessor-shaped
    — here it is `b`, and the call argument `a % b` is discharged by the
    `mod-lt-abs`/`mod_nonneg` lemmas of `native.Int`."""
    if b == 0:
        return a
    return gcd(b, a % b)
