import pyrattle as pr


@pr.contract(
    requires=pr.x >= 0 and pr.y >= 0,
    ensures=pr.result >= pr.x and pr.result >= pr.y,
)
def max_of(x: int, y: int) -> int:
    if x > y:
        return x
    else:
        return y
