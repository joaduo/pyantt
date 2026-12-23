import pyrattle as pr


@pr.contract(
    requires=pr.x > 0,
    ensures=pr.result,
)
def is_positive(x: int) -> bool:
    return x > 0
