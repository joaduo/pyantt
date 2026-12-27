import pyantt as pr

v = pr.var


@pr.contract(
    requires=v.b != 0,
    ensures=(v.result[0] == v.a // v.b, v.result[1] == v.a % v.b),
)
def divmod2(a: int, b: int) -> tuple[int, int]:
    """`tuple[int, int]` lowers to AnTT's flat product `ℤ × ℤ`; `result[j]`
    in a contract is the `.j` projection."""
    q = a // b
    r = a % b
    return (q, r)


@pr.contract(ensures=v.result == 6)
def eleven_halved() -> int:
    """Tuple unpacking `q, r = f()` binds names to projections of the
    callee's returned pair."""
    q, r = divmod2(11, 2)
    return q + r
