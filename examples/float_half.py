import pyantt as pa


@pa.contract(
    pa.requires(pa.var.x >= 0.0),
    pa.ensures(pa.var.result == pa.var.x * 0.5),
)
def half_nonneg(x: float) -> float:
    return x * 0.5
