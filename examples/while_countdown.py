import pyantt as pa

v = pa.var


@pa.contract(
    requires=v.n >= 0,
    ensures=v.result == 0,
    invariants={"loop": v.n >= 0},
    measure=v.n,
)
def countdown(n: int) -> int:
    """A `while` loop needs a user-written invariant and a termination
    measure on the contract — here `n >= 0` and `n`. The invariant is a
    contract expression over the pre-loop variables; `result` is out of
    scope, like `requires`."""
    while n > 0:
        n -= 1
    return n


@pa.contract(
    requires=v.n >= 0,
    ensures=2 * v.result == v.n * (v.n - 1),
    invariants={"sum": (2 * v.s == v.i * (v.i - 1), v.i >= 0, v.i <= v.n)},
    measure=v.n - v.i,
)
def sum_to(n: int) -> int:
    """Multi-variable loop state: `i` and `s` are accumulators, `n` a
    captured constant. A tuple-valued invariant is the conjunction of
    its clauses. The measure `n - i` strictly decreases each pass. The
    invariant `2·s = i·(i-1)` is nonlinear — `nlinarith` closes the
    preservation step."""
    s = 0
    i = 0
    while i < n:
        s += i
        i += 1
    return s
