"""Cross-module contracts — check the whole package at once:

    pyantt check examples/pkg

`ops.twice_nonneg`'s requires is discharged from the caller's contract;
`specs.nonneg` applies across the import boundary.
"""

import pyantt as pa
import ops


@pa.contract(
    requires=pa.var.x >= 0,
    ensures=(pa.var.result == 4 * pa.var.x, pa.var.result >= 0),
)
def quad_nonneg(x: int) -> int:
    return ops.twice_nonneg(ops.twice_nonneg(x))


@pa.contract(ensures=pa.var.result == pa.var.x + 2)
def inc2(x: int) -> int:
    return ops.inc(ops.inc(x))
