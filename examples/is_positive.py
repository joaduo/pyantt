import pyrattle as pr


@pr.contract(
    requires=pr.var.x > 0,
    ensures=pr.var.result,
)
def is_positive(x: int) -> bool:
    return x > 0
