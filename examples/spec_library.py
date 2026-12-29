"""Named spec/lemma libraries.

`@pa.spec` names a reusable contract proposition (emitted as an AnTT
`abbrev pub`); `@pa.lemma` additionally proves its statement and
registers the proof as a tactic entry in every generated spec of the
module — the solver can then instantiate it wherever needed.

The nonlinear channel proves `fourth` directly
(`nlinarith` closes `0 <= x*x*x*x`); the `sq_nonneg` lemma remains as
an always-on cascade entry — the payoff mechanism for goals outside
every solver's reach — and `fourth_custom` shows `tactics=` picking
the cascade by hand.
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


@pa.contract(
    requires=nonneg(pa.var.x),
    ensures=(nonneg(pa.var.result), pa.var.result == pa.var.x + 1),
)
def bump(x: int) -> int:
    return x + 1


@pa.contract(ensures=nonneg(pa.var.result))
def fourth(x: int) -> int:
    """`nlinarith` closes `0 <= x*x*x*x` via the solver channel."""
    return x * x * x * x


@pa.contract(
    ensures=nonneg(pa.var.result),
    tactics=pa.tactics("omega (linear)", "grind (linear, sq_nonneg_proof)"),
)
def fourth_custom(x: int) -> int:
    """Same proof, but with a hand-picked tactic cascade via `tactics=`."""
    return x * x * x * x
