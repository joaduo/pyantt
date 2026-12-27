import pyrattle as pr


@pr.contract(
    requires=pr.var.x >= 0,
    ensures=pr.var.result >= pr.var.x + 5,
)
def increment(x: int) -> int:
    return x + 1
