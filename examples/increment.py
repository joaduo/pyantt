import pyantt as pa


@pa.contract(
    ensures=pa.var.result == pa.var.x + 1,
)
def increment(x: int) -> int:
    return x + 1
