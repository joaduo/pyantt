"""Stage E6 example — nonlinear arithmetic via the bundled solver library.

Contract conjuncts containing `*`/`**` between non-constant ints route to
the solver library (`ring` for pure identities, `nlinarith` for
in/equalities under facts) instead of the `omega`/`grind` cascade, which
cannot multiply terms out. Requires clauses are fed to `nlinarith` as
facts after `over ℤ_linear`.
"""

import pyantt as pa

v = pa.var


@pa.contract(
    ensures=v.result == v.a * v.a + 2 * v.a * v.b + v.b * v.b,
)
def square_expand(a: int, b: int) -> int:
    # `ring (reify atoms) tt` — a pure polynomial identity.
    return (a + b) * (a + b)


@pa.contract(
    pa.requires(v.x >= 0, v.y >= 0),
    pa.ensures(v.result >= 0),
)
def prod_nonneg(x: int, y: int) -> int:
    # `nlinarith (over ℤ_linear & h & h1) …` — pairs the requires facts.
    return x * y


@pa.contract(
    requires=v.a >= 0 and v.a <= v.b,
    ensures=v.result >= 0,
)
def diff_of_squares(a: int, b: int) -> int:
    # `(b-a)(b+a) = b² - a² ≥ 0` — the `pand` requires binder is fed to
    # nlinarith as the projections `h.0`/`h.1`.
    return (b - a) * (b + a)


@pa.contract(ensures=v.result >= 0)
def square_itself(x: int) -> int:
    return x * x


@pa.contract(
    pa.requires(v.a <= v.b, v.c >= 0),
    pa.ensures(v.a * v.c <= v.b * v.c),
)
def mul_mono(a: int, b: int, c: int) -> int:
    # `(b-a)·c ≥ 0` — nlinarith pairs the requires facts itself.
    return a * c


v2 = pa.var


@pa.contract(
    requires=v2.n >= 0,
    invariants={"loop": (2 * v2.s == v2.i * (v2.i + 1), v2.i <= v2.n)},
    measure=v2.n - v2.i,
    ensures=2 * v2.result == v2.n * (v2.n + 1),
)
def triangular(n: int) -> int:
    # A nonlinear *while* invariant: `nlinarith` closes the
    # `tri_loop_pres` step (2·s = i(i+1) ⇒ 2(s+i+1) = (i+1)(i+2));
    # the outer spec keeps the let-script cascade.
    i = 0
    s = 0
    while i < n:
        i = i + 1
        s = s + i
    return s
