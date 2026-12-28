"""Stage E3 example — named spec/lemma libraries.

`@pa.spec` names a reusable contract proposition (emitted as an AnTT
`abbrev pub`); `@pa.lemma` additionally proves its statement and
registers the proof as a tactic entry in every generated spec of the
module — the solver can then instantiate it wherever needed.

`fourth` is the payoff: `0 <= x*x*x*x` is a nonlinear-product goal the
default `omega`/`grind` cascade cannot close alone; the `sq_nonneg`
lemma gives `grind` the rule it instantiates at `x*x`.
"""

import pyantt as pa


@pa.spec
def nonneg(x: int):
    """x is non-negative — reusable across contracts and other specs."""
    return pa.var.x >= 0


@pa.lemma
def sq_nonneg(x: int):
    """x*x >= 0 — proven once, then available to every spec proof below."""
    return pa.var.x * pa.var.x >= 0


@pa.contract(requires=nonneg(pa.var.x), ensures=nonneg(pa.var.result))
def bump(x: int) -> int:
    return x + 1


@pa.contract(ensures=nonneg(pa.var.result))
def fourth(x: int) -> int:
    """Needs the lemma: grind instantiates `sq_nonneg` at `x*x`."""
    return x * x * x * x


@pa.contract(
    ensures=nonneg(pa.var.result),
    tactics=pa.tactics("omega (linear)", "grind (linear, sq_nonneg_proof)"),
)
def fourth_custom(x: int) -> int:
    """Same proof, but with a hand-picked tactic cascade via `tactics=`."""
    return x * x * x * x
