import pyrattle as pr


@pr.contract(
    requires=pr.x >= 0,
    ensures=pr.result >= pr.x + 5,
)
def increment(x: int) -> int:
    return x + 1
