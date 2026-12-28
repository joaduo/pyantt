"""Shared propositions for the package example.

`@pa.spec` declarations are importable like functions: other modules
use them in `requires=`/`ensures=` clauses by name.
"""

import pyantt as pa


@pa.spec
def nonneg(x: int):
    return pa.var.x >= 0
