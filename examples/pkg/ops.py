"""Contract functions used by `app.py` — plus the spec import."""

import pyantt as pa
from specs import nonneg


@pa.contract(requires=nonneg(pa.var.x), ensures=pa.var.result == 2 * pa.var.x)
def twice_nonneg(x: int) -> int:
    return x + x


@pa.contract(ensures=pa.var.result == pa.var.x + 1)
def inc(x: int) -> int:
    return x + 1
