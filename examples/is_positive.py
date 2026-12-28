import pyantt as pa


@pa.contract(
    requires=pa.var.x > 0,
    ensures=pa.var.result,
)
def is_positive(x: int) -> bool:
    return x > 0
