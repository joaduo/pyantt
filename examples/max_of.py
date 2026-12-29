import pyantt as pa

v = pa.var


@pa.contract(
    pa.ensures(v.result >= v.x),
    pa.ensures(v.result >= v.y),
    pa.ensures(
        (v.result == v.x) or (v.result == v.y)
    ),
)
def max_of(x: int, y: int) -> int:
    if x > y:
        return x
    else:
        return y


@pa.contract(
    pa.ensures(v.result >= v.x),
    pa.ensures(v.result >= v.y),
    pa.ensures(
        (v.result == v.x) or (v.result == v.y)
    ),
)
def max_of_ternary(x: int, y: int) -> int:
    return x if x > y else y
