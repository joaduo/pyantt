import pyantt as pa


@pa.contract(
    requires=pa.antt("specs/src/root.antt", "root_pre")(pa.var.x, pa.var.x + 1),
    ensures=pa.antt("specs/src/root.antt", "root_spec")(pa.var.x, pa.var.x + 1, pa.var.result),
)
def inc(x: int) -> int:
    """Same shape as increment.py, but the propositions are decls in a
    hand-written .antt library (examples/specs/) referenced through the
    pa.antt escape hatch instead of generated Python syntax."""
    return x + 1
