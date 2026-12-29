import pyantt as pa

v = pa.var


@pa.contract(
    pa.requires(v.x == v.x),  # not NaN: IEEE `eq` is reflexive off NaN
    pa.ensures((v.result == v.x) or (v.result == -v.x)),
)
def magnitude(x: float) -> float:
    return abs(x)


@pa.contract(
    pa.requires(v.x >= 0, v.y >= 0),
    ensures=(v.result == v.x - v.y) or (v.result == v.y - v.x),
)
def gap(x: int, y: int) -> int:
    lo = min(x, y)
    assert lo <= x
    hi = max(x, y)
    return abs(hi - lo)


@pa.contract(
    pa.requires(v.a[0] == v.b[0], v.a[1] == v.b[1]),
    ensures=v.result,
)
def pair_eq(a: tuple[int, int], b: tuple[int, int]) -> bool:
    return a == b


@pa.contract(
    pa.requires(v.a == v.b),
    ensures=v.result,
)
def opt_eq(a: int | None, b: int | None) -> bool:
    return a == b
