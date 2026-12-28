import pyantt as pa


@pa.contract(
    requires=pa.var.x >= 0,
    ensures=pa.var.result >= pa.var.x + 5,
)
def increment(x: int) -> int:
    return x + 1
