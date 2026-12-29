import pyantt as pa

v = pa.var


# Mutual recursion: a call cycle of length ≥ 2 is detected as a
# strongly-connected component of the call graph and lowered to an AnTT
# `mutual` block of fuel workers — `evenish_rec`/`oddish_rec` share the
# clause's fuel binder, so every cross-call consumes exactly one fuel
# unit. Each member needs a scalar `int` measure (explicit `decreases=`
# or the auto-default first `int` parameter), and every call site inside
# the group must decrease the *callee's* measure below the *caller's* —
# a joint `f_size` obligation per site.


@pa.contract(
    requires=v.n >= 0,
    ensures=v.result == v.n,
)
def walk_down(n: int) -> int:
    """`walk_down`/`hop_back` ping-pong down from `n`: each member's
    measure is its own `n`, and both call sites pass `n - 1`, so the
    shared fuel `up n` covers the descent."""
    if n == 0:
        return 0
    return hop_back(n - 1) + 1


@pa.contract(
    requires=v.n >= 0,
    ensures=v.result == v.n,
)
def hop_back(n: int) -> int:
    if n == 0:
        return 0
    return walk_down(n - 1) + 1


# Measures may differ per member and per arity — `merge`'s measure is
# the explicit `n + m`, while `split`'s defaults to `k`.


@pa.contract(
    requires=(v.n >= 0, v.m >= 0),
    ensures=v.result == v.n + v.m,
    decreases=v.n + v.m,
)
def merge(n: int, m: int) -> int:
    if n + m == 0:
        return 0
    return split(n + m - 1) + 1


@pa.contract(
    requires=v.k >= 0,
    ensures=v.result == v.k,
)
def split(k: int) -> int:
    if k == 0:
        return 0
    return merge(k - 1, 0) + 1
