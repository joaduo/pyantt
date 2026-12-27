import pyrattle as pr

v = pr.var


@pr.contract(
    pr.requires(v.x >= 0, v.y >= 0),
    pr.ensures(v.result >= v.x),
    pr.ensures(v.result >= v.y),
    ensures=v.result <= v.x + v.y,
)
def max_of(x: int, y: int) -> int:
    if x > y:
        return x
    else:
        return y
