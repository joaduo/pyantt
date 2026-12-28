import pyantt as pa

v = pa.var


@pa.contract(
    pa.requires(v.x >= 0, v.y >= 0),
    pa.ensures(v.result >= v.x),
    pa.ensures(v.result >= v.y),
    ensures=v.result <= v.x + v.y,
)
def max_of(x: int, y: int) -> int:
    if x > y:
        return x
    else:
        return y
