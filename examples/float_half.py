import pyantt as pr


@pr.contract(
    pr.requires(pr.var.x >= 0.0),
    pr.ensures(pr.var.result >= 0.0),
)
def half_nonneg(x: float) -> float:
    return x * 0.5
