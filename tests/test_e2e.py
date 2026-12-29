"""End-to-end tests: Python source -> generated AnTT project -> `antt check`.

Skipped unless ANTT_HOME (or PYANTT_ANTT_HOME) points at an antt checkout
and ANTT_BIN (or PYANTT_ANTT_BIN, or `antt` on PATH) finds the binary.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from pyantt.errors import PyanttError
from pyantt.verify import resolve_antt_bin, resolve_antt_home, verify


def _e2e_available() -> bool:
    try:
        resolve_antt_home()
        resolve_antt_bin()
        return True
    except PyanttError:
        return False


pytestmark = pytest.mark.skipif(
    not _e2e_available(),
    reason="needs an antt lib (ANTT_HOME or bundled) and binary (ANTT_BIN/PATH/bundled)",
)


def _src(tmp_path: Path, text: str) -> Path:
    p = tmp_path / "prog.py"
    p.write_text(text)
    return p


def test_increment_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.x >= 0, ensures=pa.var.result >= pa.var.x)
def increment(x: int) -> int:
    return x + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_false_postcondition_rejected(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.x >= 0, ensures=pa.var.result >= pa.var.x + 5)
def increment(x: int) -> int:
    return x + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_max_of_if_else_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=pa.var.x >= 0 and pa.var.y >= 0,
    ensures=pa.var.result >= pa.var.x and pa.var.result >= pa.var.y,
)
def max_of(x: int, y: int) -> int:
    if x > y:
        return x
    else:
        return y
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_multiple_clauses_verifies(tmp_path):
    """pa.requires/pa.ensures calls and kwargs mix into separate clauses."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    pa.requires(v.y >= 0, v.y <= v.x + 10),
    pa.ensures(v.result >= v.y, v.result <= v.x + 10),
    requires=v.x >= 0,
    ensures=v.result >= v.x,
)
def max_of(x: int, y: int) -> int:
    if x > y:
        return x
    else:
        return y
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_bool_result_contract(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.x > 0, ensures=pa.var.result)
def is_positive(x: int) -> bool:
    return x > 0
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_pow_body(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.x ** 2)
def square(x: int) -> int:
    return x ** 2
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_unsatisfiable_requires_still_checks(tmp_path):
    """A contradictory requires makes any ensures vacuously true."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.x > 0 and pa.var.x < 0, ensures=pa.var.result >= pa.var.x)
def weird(x: int) -> int:
    return x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    # vacuous truth: omega should discharge it (or grind); either way it must not crash
    assert result.returncode in (0, 1)


def test_emit_project_writes_files(tmp_path):
    from pyantt.verify import collect_functions, emit_project

    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    return x
""")
    fns = collect_functions([src])
    out = tmp_path / "out"
    emit_project(fns, out, resolve_antt_home())
    assert (out / "antt-project.json").is_file()
    assert (out / "src" / "Lib.antt").is_file()
    assert list((out / "src").glob("*.antt"))


# -- floats (RattleIeee IEEE-754 binary64) ---------------------------------


def test_float_trivial_contract_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def half(x: float) -> float:
    return x * 0.5
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_float_literal_computation_verifies(tmp_path):
    """`0.1 + 0.2 == 0.30000000000000004` — closed IEEE terms compute."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == 0.30000000000000004)
def sum01() -> float:
    return 0.1 + 0.2
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_float_guarded_bool_result_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    pa.requires(pa.var.x > 0.0),
    pa.ensures(pa.var.result),
)
def positive(x: float) -> bool:
    return x > 0.0
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_float_nonneg_mul_verifies(tmp_path):
    """grind reasons through the IEEE definitions: x >= 0 -> x*0.5 >= 0."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    pa.requires(pa.var.x >= 0.0),
    pa.ensures(pa.var.result >= 0.0),
)
def half_nonneg(x: float) -> float:
    return x * 0.5
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_float_division_with_guard_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    pa.requires(pa.var.y != 0.0),
    pa.ensures(True),
)
def divide(x: float, y: float) -> float:
    return x / y
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_float_nan_eq_rejected(tmp_path):
    """`result == x` is FALSE for NaN under IEEE `==` (nan != nan) —
    the model is faithful, so this contract must be rejected."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.x)
def ident(x: float) -> float:
    return x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


# -- manual proofs: holes + verify_project ---------------------------------


def _trichotomy(tmp_path: Path) -> Path:
    """True but beyond omega/grind: x <= y -> (x < y) | (x == y)."""
    return _src(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=pa.var.x <= pa.var.y,
    ensures=pa.var.x < pa.var.y or pa.var.x == pa.var.y,
)
def cmp(x: int, y: int) -> int:
    return x
""")


def test_trichotomy_rejected_strict(tmp_path):
    src = _trichotomy(tmp_path)
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_hand_hole_admitted_by_allow_holes(tmp_path):
    """Emit, replace the failing tactic proof with `?cmp_spec`, recheck."""
    from pyantt.verify import collect_functions, emit_project, verify_project

    src = _trichotomy(tmp_path)
    out = tmp_path / "build"
    emit_project(collect_functions([src]), out, resolve_antt_home())
    antt_file = out / "src" / "prog.antt"
    text = antt_file.read_text()
    assert "first_of (omega (linear), grind (linear))" in text
    antt_file.write_text(
        text.replace("first_of (omega (linear), grind (linear))", "?cmp_spec")
    )

    home, binary = resolve_antt_home(), resolve_antt_bin()
    r = verify_project(out, antt_home=home, antt_bin=binary, antt_args=["--allow-holes"])
    assert r.returncode == 0, r.stdout + r.stderr

    r = verify_project(out, antt_home=home, antt_bin=binary)
    assert r.returncode == 1

    r = verify_project(out, antt_home=home, antt_bin=binary, antt_args=["--goals"])
    assert r.returncode == 1
    assert "goal ?cmp_spec" in r.stdout
    assert "⊢" in r.stdout


def test_holes_emit_all_specs(tmp_path):
    """--holes mode: every spec proof is `?<spec>`; --allow-holes admits it."""
    from pyantt.verify import collect_functions, emit_project, verify_project

    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.x >= 0, ensures=pa.var.result >= pa.var.x)
def inc(x: int) -> int:
    return x + 1
""")
    out = tmp_path / "out"
    emit_project(collect_functions([src]), out, resolve_antt_home(), holes=True)
    text = (out / "src" / "prog.antt").read_text()
    assert "inc_spec x h = ?inc_spec" in text
    assert "first_of" not in text

    r = verify_project(
        out,
        antt_home=resolve_antt_home(),
        antt_bin=resolve_antt_bin(),
        antt_args=["--allow-holes"],
    )
    assert r.returncode == 0, r.stdout + r.stderr


def test_manual_proof_fillin(tmp_path):
    """Fill the hole with a real proof term: strict check then passes."""
    from pyantt.verify import collect_functions, emit_project, verify_project

    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.x >= 0, ensures=pa.var.result >= pa.var.x)
def inc(x: int) -> int:
    return x + 1
""")
    out = tmp_path / "out"
    emit_project(collect_functions([src]), out, resolve_antt_home(), holes=True)
    antt_file = out / "src" / "prog.antt"
    antt_file.write_text(antt_file.read_text().replace("?inc_spec", "omega (linear)"))

    r = verify_project(out, antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert r.returncode == 0, r.stdout + r.stderr


# -- calls between contracted functions --------------------------------------


def test_quad_verifies(tmp_path):
    """Exit criterion: `quad x = twice (twice x)` proves `result == 4x`
    from the callee's spec alone — the body stays opaque."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == 4 * pa.var.x)
def quad(x: int) -> int:
    return twice(twice(x))

@pa.contract(ensures=pa.var.result == 2 * pa.var.x)
def twice(x: int) -> int:
    return x + x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_callee_requires_undischarged_fails(tmp_path):
    """The callee's `requires` is a subgoal: no hypothesis to discharge it
    -> antt exits 1 with the obligation printed."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.y > 0, ensures=pa.var.result == 2 * pa.var.y)
def twice_pos(y: int) -> int:
    return y + y

@pa.contract(ensures=pa.var.result == 2 * pa.var.x)
def caller(x: int) -> int:
    return twice_pos(x)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_callee_multi_ensures_usable(tmp_path):
    """Both conjuncts of a ×-ensures are hypotheses: `result == 2*x` gives
    the equation, `result >= 0` the bound the caller's spec needs."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=pa.var.x >= 0,
    ensures=(pa.var.result == 2 * pa.var.x, pa.var.result >= 0),
)
def twice_nn(x: int) -> int:
    return x + x

@pa.contract(
    requires=pa.var.x >= 0,
    ensures=(pa.var.result == 4 * pa.var.x, pa.var.result >= 0),
)
def quad_nn(x: int) -> int:
    return twice_nn(twice_nn(x))
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_call_result_feeds_call_and_compare(tmp_path):
    """A call result can feed another call's argument and a comparison."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.x + 1)
def incr(x: int) -> int:
    return x + 1

@pa.contract(ensures=pa.var.result > pa.var.x)
def f(x: int) -> int:
    return incr(incr(x)) + incr(x) - x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_call_requires_discharged_by_caller_hypothesis(tmp_path):
    """The caller's own `requires` discharges the callee's."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.y > 0, ensures=pa.var.result == 2 * pa.var.y)
def twice_pos(y: int) -> int:
    return y + y

@pa.contract(requires=pa.var.x > 0, ensures=pa.var.result == 4 * pa.var.x)
def quad_pos(x: int) -> int:
    return twice_pos(twice_pos(x))
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_call_requires_discharged_under_if_branch(tmp_path):
    """A call inside an `if` arm: the `ite` path condition feeds the `rq`
    subgoal (emitted `P → requires`, like `while` sites) — and the
    path-gated `en` fact still closes the caller's ensures."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.y > 0, ensures=pa.var.result == 2 * pa.var.y)
def twice_pos(y: int) -> int:
    return y + y

@pa.contract(ensures=pa.var.result >= 0)
def caller(x: int) -> int:
    if x > 0:
        return twice_pos(x)
    return 0
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_call_requires_discharged_under_else_branch(tmp_path):
    """The else arm feeds the negated condition (`x <= 0` under
    `not (x > 0)`)."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.y <= 0, ensures=pa.var.result == 2 * pa.var.y)
def twice_nonpos(y: int) -> int:
    return y + y

@pa.contract(ensures=pa.var.result <= 0)
def caller(x: int) -> int:
    if x > 0:
        return 0
    return twice_nonpos(x)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_call_requires_under_if_branch_still_checked(tmp_path):
    """The `P → requires` implication isn't vacuous: `x > -5` gives no
    `x > 0`, so the `rq` subgoal still refuses."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.y > 0, ensures=pa.var.result == 2 * pa.var.y)
def twice_pos(y: int) -> int:
    return y + y

@pa.contract(ensures=pa.var.result >= 0)
def caller(x: int) -> int:
    if x > -5:
        return twice_pos(x)
    return 0
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


# -- bounded `for i in range(…)` loops ------------------------------------------


def test_for_tally_verifies(tmp_path):
    """The canonical class-A accumulator: `s += k` over `range(n)` gives
    `s ≡ s₀ + n·k` from the generated helper's spec."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result == 2 * pa.var.n)
def tally(n: int) -> int:
    s = 0
    for i in range(n):
        s += 2
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_for_countdown_verifies(tmp_path):
    """Negative delta: `x -= 1` n times from `x = n` gives `x = 0`."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result == 0)
def countdown(n: int) -> int:
    x = n
    for i in range(n):
        x -= 1
    return x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_for_param_delta_verifies(tmp_path):
    """A captured variable as the residual step (`s += k`)."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result == pa.var.n * pa.var.k)
def f(n: int, k: int) -> int:
    s = 0
    for i in range(n):
        s += k
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_for_multi_acc_verifies(tmp_path):
    """Two accumulators share one tuple-valued helper; the caller reads
    `.0`/`.1` projections of its result."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result == 2 * pa.var.n)
def f(n: int) -> int:
    a = 0
    b = 0
    for i in range(n):
        a += 1
        b += 1
    return a + b
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_for_recompute_verifies(tmp_path):
    """Class-B: `x = i` lowers to a closed form under a `cond` on the
    range's emptiness — no helper involved."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result >= pa.var.n - 1)
def last_i(n: int) -> int:
    x = 0
    for i in range(n):
        x = i
    return x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_for_step_range_verifies(tmp_path):
    """`range(0, n, 2)` runs `⌈n/2⌉` times: fuel is the Euclidean
    quotient `(n - 0 + 1) // 2` and `division` joins the ruleset."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result == 2 * ((pa.var.n + 1) // 2))
def stepped(n: int) -> int:
    s = 0
    for i in range(0, n, 2):
        s += 2
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_for_negative_range_clamps_verifies(tmp_path):
    """No sign requirement on `n`: `up (n)` saturates negative fuel at 0,
    so `s` stays nonneg."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= 0)
def clamped(n: int) -> int:
    s = 0
    for i in range(n):
        s += 1
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_for_acc_and_recompute_verifies(tmp_path):
    """A class-A accumulator and a recomputed variable in one loop."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n > 0, ensures=pa.var.result == 3 * pa.var.n - 1)
def mixed(n: int) -> int:
    s = 0
    j = 0
    for i in range(n):
        s += 2
        j = i
    return s + j
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_for_sequential_loops_verify(tmp_path):
    """Two loops in sequence get two helpers."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result == 3 * pa.var.n)
def f(n: int) -> int:
    s = 0
    for i in range(n):
        s += 1
    for j in range(n):
        s += 2
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_for_false_postcondition_rejected(tmp_path):
    """`s += 2` n times is `2n`, not `2n + 1` — antt refuses."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result == 2 * pa.var.n + 1)
def tally(n: int) -> int:
    s = 0
    for i in range(n):
        s += 2
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_while_countdown_verifies(tmp_path):
    """`while` with a user invariant and measure: worker `W`, its
    pres/dec obligations, and `W_spec` all check."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    requires=v.n >= 0,
    ensures=v.result == 0,
    invariants={"loop": v.n >= 0},
    measure=v.n,
)
def countdown(n: int) -> int:
    while n > 0:
        n -= 1
    return n
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_while_multi_acc_verifies(tmp_path):
    """Two accumulators and a captured bound; tuple-valued invariant."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    requires=v.n >= 0,
    ensures=v.result >= 0,
    invariants={"sum": (v.i >= 0, v.i <= v.n, v.s >= 0)},
    measure=v.n - v.i,
)
def sum_to(n: int) -> int:
    s = 0
    i = 0
    while i < n:
        s += i
        i += 1
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_while_under_if_verifies(tmp_path):
    """A `while` inside an `if` branch: the loop's facts are conditional
    on the path, and the entry obligation is discharged under it."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    requires=True,
    ensures=v.result >= 0,
    invariants={"loop": v.n >= 0},
    measure=v.n,
)
def f(n: int) -> int:
    if n > 0:
        while n > 0:
            n -= 1
    else:
        n = 0
    return n
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_while_bad_invariant_rejected(tmp_path):
    """`n >= 5` is not preserved by `n -= 1` — `f_loop_pres` refuses."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    requires=v.n >= 0,
    ensures=True,
    invariants={"loop": v.n >= 5},
    measure=v.n,
)
def f(n: int) -> int:
    while n > 0:
        n -= 1
    return n
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


# -- tuples and Optional -------------------------------------------


def test_divmod2_tuple_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=pa.var.b != 0,
    ensures=(pa.var.result[0] == pa.var.a // pa.var.b,
             pa.var.result[1] == pa.var.a % pa.var.b),
)
def divmod2(a: int, b: int) -> tuple[int, int]:
    q = a // b
    r = a % b
    return (q, r)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_tuple_unpack_and_subscript_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=pa.var.b != 0,
    ensures=(pa.var.result[0] == pa.var.a // pa.var.b,
             pa.var.result[1] == pa.var.a % pa.var.b),
)
def divmod2(a: int, b: int) -> tuple[int, int]:
    return (a // b, a % b)

@pa.contract(ensures=pa.var.result == 6)
def use_it() -> int:
    q, r = divmod2(11, 2)
    return q + r
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_option_sign_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=pa.var.x > 0,
    ensures=pa.is_some(pa.var.result),
)
def sign(x: int) -> int | None:
    if x > 0:
        return 1
    if x < 0:
        return -1
    return None
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_option_is_none_body_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=pa.is_none(pa.var.o),
    ensures=pa.var.result == 7,
)
def absent(o: int | None) -> int:
    if o is None:
        return 7
    return 3
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_option_roundtrip_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.o)
def roundtrip(o: int | None) -> int | None:
    if o is not None:
        return o
    return None
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_raise_none_verifies(tmp_path):
    """`raise` in a `T | None` body lowers to `none`."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=pa.var.x <= 0,
    ensures=pa.is_none(pa.var.result),
)
def parse(x: int) -> int | None:
    if x < 0:
        raise ValueError("negative")
    if x == 0:
        raise ValueError
    return x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_raise_dead_branch_verifies(tmp_path):
    """A `raise` under a condition falsified by `requires` is dead code;
    the some-path spec still holds."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=pa.var.x >= 0,
    ensures=pa.is_some(pa.var.result),
)
def parse(x: int) -> int | None:
    if x < 0:
        raise ValueError("negative")
    return x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_tuple_eq_contract_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == (pa.var.a, pa.var.b))
def mk(a: int, b: int) -> tuple[int, int]:
    return (a, b)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_false_option_contract_rejected(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.is_none(pa.var.result))
def f(x: int) -> int | None:
    return Some(x)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_false_tuple_contract_rejected(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result[0] == pa.var.b)
def f(a: int, b: int) -> tuple[int, int]:
    return (a, b)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


# -- recursion ------------------------------------------------------------


def test_recursion_fact_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result >= 1)
def fact(n: int) -> int:
    if n == 0:
        return 1
    return n * fact(n - 1)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_recursion_fib_two_sites_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result >= 0)
def fib(n: int) -> int:
    if n <= 1:
        return n
    return fib(n - 1) + fib(n - 2)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_if_without_else_early_return_verifies(tmp_path):
    """Regression: the nested `if` without `else` used to drop its
    returning branch — the continuation fills the missing `else`."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    ensures=pa.var.result == 1 or pa.var.result == 2 or pa.var.result == 3,
)
def f(x: int, y: int) -> int:
    if x > 0:
        if y > 0:
            return 1
    else:
        return 2
    return 3
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_recursion_gcd_decreases_kwarg_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=(pa.var.a >= 0, pa.var.b >= 0),
    ensures=pa.var.result >= 0,
    decreases=pa.var.b,
)
def gcd(a: int, b: int) -> int:
    if b == 0:
        return a
    return gcd(b, a % b)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_recursion_compound_measure_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=(pa.var.n >= 0, pa.var.m >= 0), ensures=pa.var.result >= 0,
             decreases=pa.var.n - pa.var.m)
def countdown(n: int, m: int) -> int:
    if n <= m:
        return 0
    return 1 + countdown(n - 1, m)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_recursion_non_decreasing_rejected(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def bad(n: int) -> int:
    return bad(n) + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_recursion_increases_rejected(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0)
def bad(n: int) -> int:
    if n <= 0:
        return 0
    return bad(n + 1)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_mutual_recursion_pair_verifies(tmp_path):
    """A mutual pair shares one fuel binder: each call consumes one unit
    of the caller's fuel, so each member's scalar measure must strictly
    decrease at every group call site."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result >= 0)
def countdown(n: int) -> int:
    if n == 0:
        return 0
    return bounce(n - 1) + 1

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result >= 0)
def bounce(n: int) -> int:
    if n == 0:
        return 0
    return countdown(n - 1) + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_mutual_recursion_distinct_measures_verifies(tmp_path):
    """Each member carries its own scalar measure — `merge`'s is `n + m`
    (explicit), `split`'s is `k` (auto-default first int param) — and
    each call site must decrease the *callee's* measure."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=(pa.var.n >= 0, pa.var.m >= 0),
    ensures=pa.var.result >= 0,
    decreases=pa.var.n + pa.var.m,
)
def merge(n: int, m: int) -> int:
    if n + m == 0:
        return 0
    return split(n + m - 1) + 1

@pa.contract(requires=pa.var.k >= 0, ensures=pa.var.result >= 0)
def split(k: int) -> int:
    if k == 0:
        return 0
    return merge(k - 1, 0) + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_mutual_recursion_broken_measure_rejected(tmp_path):
    """`f` calls `g` without decreasing — the `f_size` obligation fails."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int) -> int:
    if n <= 0:
        return 0
    return g(n) + 1

@pa.contract(ensures=True)
def g(n: int) -> int:
    if n <= 0:
        return 0
    return f(n - 1) + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_mutual_recursion_three_cycle_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result >= 0)
def a(n: int) -> int:
    if n <= 0:
        return 0
    return b(n - 1) + 1

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result >= 0)
def b(n: int) -> int:
    if n <= 0:
        return 0
    return c(n - 1) + 1

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result >= 0)
def c(n: int) -> int:
    if n <= 0:
        return 0
    return a(n - 1) + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_mutual_recursion_caller_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result >= 0)
def countdown(n: int) -> int:
    if n == 0:
        return 0
    return bounce(n - 1) + 1

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result >= 0)
def bounce(n: int) -> int:
    if n == 0:
        return 0
    return countdown(n - 1) + 1

@pa.contract(ensures=pa.var.result >= 0)
def main() -> int:
    return countdown(3)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_recursion_calls_other_contract(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.x >= 0, ensures=pa.var.result >= 0)
def square(x: int) -> int:
    return x * x

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result >= 0)
def sumsq(n: int) -> int:
    if n <= 0:
        return 0
    return square(n) + sumsq(n - 1)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_recursion_tuple_and_option_returns(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0)
def probe(n: int) -> int | None:
    if n <= 0:
        return None
    return probe(n - 1)

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result[0] >= 0)
def pair(n: int) -> tuple[int, int]:
    if n <= 0:
        return (0, 0)
    a, b = pair(n - 1)
    return (a + 1, b)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


# -- lists -------------------------------------------------------


def test_list_sum_verifies(tmp_path):
    """`s += x` — element-dependent delta over a shadow `E`. The helper,
    its spec induction, and the caller en-let all discharge; `E xs`
    itself stays opaque to the caller in 6a, so the ensures is `True`."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def sum(xs: list[int]) -> int:
    s = 0
    for x in xs:
        s += x
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_list_sum_nonneg_rejected(tmp_path):
    """`sum`'s result can be negative — a genuinely false contract."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= 0)
def sum(xs: list[int]) -> int:
    s = 0
    for x in xs:
        s += x
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_list_shadow_nonneg_unprovable(tmp_path):
    """`s += x * x` gives `result == E xs` with `E xs >= 0` true but
    requiring a per-`E` induction — the 6b boundary; 6a rejects it."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= 0)
def sumsq(xs: list[int]) -> int:
    s = 0
    for x in xs:
        s += x * x
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_list_count_len_verifies(tmp_path):
    """`c += 1` — the const-delta closed form `c + of_nat (length xs)`."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.len(pa.var.xs))
def count(xs: list[int]) -> int:
    c = 0
    for x in xs:
        c += 1
    return c
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_pa_sum_int_verifies(tmp_path):
    """`result == pa.sum(xs)` names the `s += x` loop's aggregate — the
    `E`-shadow `≡ foldr` characterization lets the default cascade close
    it with no manual tactics."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.sum(pa.var.xs))
def sum(xs: list[int]) -> int:
    s = 0
    for x in xs:
        s += x
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_pa_sum_fraction_verifies(tmp_path):
    """The Fraction variant — a ℚ acc is a general `F` fold, equated to
    its `foldl (λ a x. radd a x)` characterization."""
    src = _src(tmp_path, """
import pyantt as pa
from fractions import Fraction

@pa.contract(ensures=pa.var.result == pa.sum(pa.var.amounts))
def total(amounts: list[Fraction]) -> Fraction:
    s = Fraction(0)
    for x in amounts:
        s += x
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_pa_sum_non_sum_loop_rejected(tmp_path):
    """A loop computing something else (`s += x * x`) must not equate to
    `pa.sum(xs)` — the goal is genuinely false, so it stays open."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.sum(pa.var.xs))
def sumsq(xs: list[int]) -> int:
    s = 0
    for x in xs:
        s += x * x
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_pa_sum_off_by_one_rejected(tmp_path):
    """`pa.sum(xs)` is the loop's actual aggregate — `sum + 1` is false."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.sum(pa.var.xs) + 1)
def sum(xs: list[int]) -> int:
    s = 0
    for x in xs:
        s += x
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_list_identity_len_verifies(tmp_path):
    """`out += [x]` — the `[x]`-singleton delta, spec `out ++ xs`."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.len(pa.var.result) == pa.len(pa.var.xs))
def ident(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        out += [x]
    return out
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_list_map_len_verifies(tmp_path):
    """A shadowed list accumulator `out ++ E xs`: `length (E xs)` is an
    opaque Nat to the caller, so `>= 0` is the provable 6a spec
    (`== pa.len(xs)` needs a `length E` lemma — 6b)."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.len(pa.var.result) >= 0)
def double(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        out += [x * 2]
    return out
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_list_comp_identity_len_verifies(tmp_path):
    """`[x for x in xs]` desugars to `acc.append(x)` — the `[x]`-singleton
    delta — so `length` is provable."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.len(pa.var.result) == pa.len(pa.var.xs))
def ident(xs: list[int]) -> list[int]:
    return [x for x in xs]
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_list_comp_map_len_verifies(tmp_path):
    """`[x * 2 for x in xs]` gets a shadow acc — same provable surface as
    the explicit `out += [x * 2]` loop."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.len(pa.var.result) >= 0)
def double(xs: list[int]) -> list[int]:
    return [x * 2 for x in xs]
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_list_comp_filter_verifies(tmp_path):
    """`[x for x in xs if x > 0]` — the filtered delta still verifies."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.len(pa.var.result) >= 0)
def positives(xs: list[int]) -> list[int]:
    return [x for x in xs if x > 0]
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_list_append_loop_len_verifies(tmp_path):
    """`out.append(x)` in a `for` body is the singleton `++` delta —
    `length result == length xs` verifies."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.len(pa.var.result) == pa.len(pa.var.xs))
def copy(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        out.append(x)
    return out
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_list_concat_len_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.len(pa.var.result) == pa.len(pa.var.xs) + pa.len(pa.var.ys))
def cat(xs: list[int], ys: list[int]) -> list[int]:
    return xs + ys
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_list_sub_and_recomputed_verifies(tmp_path):
    """`-=` and the cond-guarded last-element read."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result <= 0)
def negpenult(xs: list[int]) -> int:
    s = 0
    v = 0
    for x in xs:
        s -= 1
        v = s
    return v
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_list_tuple_elem_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def sumsquares(pairs: list[tuple[int, int]]) -> int:
    s = 0
    for a, b in pairs:
        s += (a - b) * (a - b)
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_list_false_contract_rejected(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.len(pa.var.result) == pa.len(pa.var.xs) + 1)
def ident(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        out += [x]
    return out
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_list_false_elem_contract_rejected(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.len(pa.var.xs) >= 1, ensures=pa.var.xs[0] == 5)
def f(xs: list[int]) -> int:
    return 0
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


# -- general folds (`a = step(a, x)`) and `match` destructuring ---------------


def test_list_fold_min_verifies(tmp_path):
    """`m = min(m, x)` — a general-fold accumulator. The helper steps
    `a ↦ σ`, `F_m` names the fold, `F_m_fold_char` gives the `foldl`
    characterization, and `L_spec` discharges by clause."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def fold_min(xs: list[int]) -> int:
    m = 0
    for x in xs:
        m = min(m, x)
    return m
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_list_fold_product_verifies(tmp_path):
    """`p *= x` — a nonlinear step is a fold, not a rejection."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def prod(xs: list[int]) -> int:
    p = 1
    for x in xs:
        p *= x
    return p
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_list_fold_prepend_verifies(tmp_path):
    """`out = [x] + out` — a prepend (acc not at the `++` spine head) is
    a fold over `list`."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def rev(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        out = [x] + out
    return out
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_list_fold_mixed_accs_verify(tmp_path):
    """An affine acc and a fold acc in one loop: `s += x` keeps its
    `E`-shadow spec while `m = min(m, x)` gets `F_m`."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def sums_min(xs: list[int]) -> int:
    s = 0
    m = 0
    for x in xs:
        s += x
        m = min(m, x)
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_match_recursion_verifies(tmp_path):
    """Structural recursion through `match` — `count_down` recurs on
    `t` (`drop (up 1) xs`); `decreases=pa.len(v.xs)` discharges via
    `length-drop` (the `lengths` ruleset)."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=v.result >= 0, decreases=pa.len(v.xs))
def count_down(xs: list[int]) -> int:
    match xs:
        case []:
            return 0
        case [h, *t]:
            return 1 + count_down(t)
        case _:
            return 0
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_match_sum_recursion_verifies(tmp_path):
    """`match` arm values fold into the return term — `total` sums via
    head/tail destructuring."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=True, decreases=pa.len(v.xs))
def total(xs: list[int]) -> int:
    match xs:
        case [h, *t]:
            return h + total(t)
        case _:
            return 0
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_match_fallthrough_verifies(tmp_path):
    """A non-exhaustive `match` falls through to the continuation like
    Python — `first` reads `xs[0]` under `len ≥ 1`, else 0."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def first(xs: list[int]) -> int:
    match xs:
        case [h, *t]:
            return h
    return 0
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_insert_structural_recursion_verifies(tmp_path):
    """`insert` — an `if`-guarded self-call under a `match` cons arm:
    the shape insertion sort needs."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=True, decreases=pa.len(v.xs))
def insert(x: int, xs: list[int]) -> list[int]:
    match xs:
        case []:
            return [x]
        case [h, *t]:
            if x <= h:
                return [x, h] + t
            return [h] + insert(x, t)
        case _:
            return [x]
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_insertion_sort_fold_verifies(tmp_path):
    """Insertion sort as a fold — `out = insert(x, out)` reads the
    accumulator through a contract call."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=True, decreases=pa.len(v.xs))
def insert(x: int, xs: list[int]) -> list[int]:
    match xs:
        case []:
            return [x]
        case [h, *t]:
            if x <= h:
                return [x, h] + t
            return [h] + insert(x, t)
        case _:
            return [x]

@pa.contract(ensures=True)
def insertion_sort(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        out = insert(x, out)
    return out
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


# -- bounded quantification: all(... for i in pa.range(...)) ------------------


def test_forall_index_domain_verifies(tmp_path):
    """`all(P for i in pa.range(hi))` — a pure-arithmetic quantified goal
    that omega closes after intro-ing the binders."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    requires=v.n >= 0,
    ensures=all(v.result >= i for i in pa.range(v.result)),
)
def ident(n: int) -> int:
    return n
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_forall_list_payload_verifies(tmp_path):
    """`xs[i]` under the bound index is the `get_or` element payload —
    `∀ i < len xs. xs[i] ≡ xs[i]` discharges by the `elements` ruleset."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=all(v.xs[i] == v.xs[i] for i in pa.range(pa.len(v.xs))),
)
def selfeq(xs: list[int]) -> int:
    return 0
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_forall_element_form_verifies(tmp_path):
    """`all(P for x in xs)` — the element form desugars to the same
    `get_or` payload quantification."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=all(v.x == v.x for v.x in v.xs),
)
def selfeq(xs: list[int]) -> int:
    return 0
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_forall_in_requires_verifies(tmp_path):
    """A quantified `requires` is a pi-typed hypothesis — stateable and
    checkable; the tactics don't instantiate it automatically."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    requires=all(v.xs[i] >= 0 for i in pa.range(pa.len(v.xs))),
    ensures=v.result == 0,
)
def f(xs: list[int]) -> int:
    return 0
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_forall_list_clone_verifies(tmp_path):
    """`result[i] ≡ xs[i]` for a `++`-only clone verifies: the loop's
    `en` fact rewrites the helper to `[] ++ xs` and `elements` closes
    `get_or ([] ++ xs) (up i) ≡ get_or xs (up i)`."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=all(v.result[i] == v.xs[i] for i in pa.range(pa.len(v.xs))),
)
def ident(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        out += [x]
    return out
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_forall_shadowed_builder_unprovable(tmp_path):
    """`∀ i. result[i] ≥ 0` where `result` is built by an
    element-dependent delta (`x * x`) is true — squares are nonneg —
    but discharging it needs an induction over the shadow spec-function
    `E_j`, beyond the omega/grind cascade. This is the documented
    automation boundary: such goals go through `?` holes, `tactics=`,
    `@pa.lemma` or `pa.antt` (the manual channel)."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=all(v.result[i] >= 0 for i in pa.range(pa.len(v.result))),
)
def nonneg(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        out += [x * x]
    return out
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


# -- shadow induction scaffolding — E_fold / E_nonneg / E_length ---------


_SUMSQ = """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= 0)
def sumsq(xs: list[int]) -> int:
    s = 0
    for x in xs:
        s += x * x
    return s
"""


def test_list_shadow_scaffold_emitted_and_proved(tmp_path):
    """The shadow `E` gets a proved `E_fold` + conditional `E_nonneg`;
    only the function spec stays unprovable — the boundary moved from
    "opaque E" to "apply the generated lemma"."""
    from pyantt.verify import collect_functions, emit_project, verify_project

    src = _src(tmp_path, _SUMSQ)
    out = tmp_path / "out"
    emit_project(collect_functions([src]), out, resolve_antt_home())
    text = (out / "src" / "prog.antt").read_text()
    assert "sumsq_s_fold" in text
    assert "sumsq_s_nonneg" in text
    r = verify_project(out, antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    # scaffolding admitted; only `sumsq_spec` rejected
    assert "6 declaration(s) admitted, 1 rejected" in r.stdout + r.stderr
    assert r.returncode == 1


_PARTITION = """
import pyantt as pa

@pa.contract(ensures=pa.len(pa.var.result) == pa.len(pa.var.xs) + 1)
def f(xs: list[int]) -> list[int]:
    lo: list[int] = []
    hi: list[int] = []
    for y in xs:
        if y <= 0:
            lo.append(y)
        else:
            hi.append(y)
    return lo + [0] + hi
"""


def test_list_shadow_partition_lensum_verifies(tmp_path):
    """Two complementary guarded append shadows emit `E_lenle` +
    `<fn>_lensum` and the owner spec's injected `en` lets discharge
    `len result ≡ len xs + 1` — complementarity closed by the cascade."""
    from pyantt.verify import collect_functions, emit_project, verify_project

    src = _src(tmp_path, _PARTITION)
    out = tmp_path / "out"
    emit_project(collect_functions([src]), out, resolve_antt_home())
    text = (out / "src" / "prog.antt").read_text()
    assert "f_lo_lenle" in text
    assert "f_hi_lenle" in text
    assert "f_lensum" in text
    assert "= f_lensum xs in" in text
    r = verify_project(out, antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert r.returncode == 0, r.stdout + r.stderr


def test_list_shadow_nonneg_manual_fill(tmp_path):
    """Manual channel: fill the generated `?`-holes in --holes mode and
    the property lemma discharges the spec under strict `check`."""
    from pyantt.verify import collect_functions, emit_project, verify_project

    src = _src(tmp_path, _SUMSQ)
    out = tmp_path / "out"
    emit_project(collect_functions([src]), out, resolve_antt_home(), holes=True)
    antt_file = out / "src" / "prog.antt"
    text = antt_file.read_text()
    assert "?sumsq_s_nonneg_base" in text
    text = text.replace(
        "?sumsq_s_nonneg_base", "omega (linear)"
    ).replace(
        "?sumsq_s_nonneg_step",
        "omega (linear, h x, sumsq_s_nonneg rest  h)",
    ).replace(
        "?sumsq_s_fold_base", "refl"
    ).replace(
        "?sumsq_s_fold_step",
        "omega (linear, sumsq_s_fold rest)",
    ).replace(
        "?sumsq_loop_x_spec_base", "omega (linear)"
    ).replace(
        "?sumsq_loop_x_spec_step",
        "omega (linear, sumsq_loop_x_spec rest (s + (x * x)))",
    ).replace(
        "?sumsq_spec",
        "let en1 : ((sumsq_loop_x xs 𝟘 ≡ (𝟘 + sumsq_s xs))) = "
        "sumsq_loop_x_spec xs 𝟘 in "
        "omega (linear, sumsq_s_nonneg xs sq_pos)",
    )
    antt_file.write_text(text.replace(
        "pub sumsq : List ℤ → ℤ",
        """sq_pos : (x : ℤ) → 𝟘 ≤ (x * x)
sq_pos x = grind (linear)

pub sumsq : List ℤ → ℤ""",
    ))
    r = verify_project(out, antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert r.returncode == 0, r.stdout + r.stderr


def test_list_shadow_nonneg_lemma_tactics(tmp_path):
    """B lands: a `@pa.lemma` premise + the generated `E_nonneg` +
    `tactics=` discharges `E xs ≥ 0` with no manual .antt edits."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.lemma
def sq_nonneg(x: int):
    return v.x * v.x >= 0

@pa.contract(
    ensures=pa.var.result >= 0,
    tactics=pa.tactics(
        "omega (linear, sumsq_s_nonneg xs sq_nonneg_proof)"
    ),
)
def sumsq(xs: list[int]) -> int:
    s = 0
    for x in xs:
        s += x * x
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_list_shadow_length_lemma_tactics(tmp_path):
    """`E_length` discharges the canonical `len result ≡ len xs` for a
    `++`-accumulator — the ap-congruence through `en1` connects the
    loopcall's list-`≡` to the `length` goal."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=pa.len(pa.var.result) == pa.len(pa.var.xs),
    tactics=pa.tactics(
        "omega (linear, lengths, ap length en1, "
        "map_sq_out_length xs (λ x. refl)), "
        "grind (linear, elements, lengths, "
        "map_sq_out_length xs (λ x. refl))"
    ),
)
def map_sq(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        out += [x * x]
    return out
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_list_lemma_spine_induction_verifies(tmp_path):
    """A @pa.lemma over a list param proves by spine induction: the `∷`
    clause's cascade gets the IH entry."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.lemma
def len_nonneg(xs: list[int]):
    return pa.len(v.xs) >= 0

@pa.contract(ensures=pa.var.result >= 0)
def f(xs: list[int]) -> int:
    return 0
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_list_lemma_forall_verifies(tmp_path):
    """The canonical B example — `∀ x ∈ xs` element props prove
    pointwise (no IH needed; clause skeleton still emitted)."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.lemma
def all_sq_nonneg(xs: list[int]):
    return all(v.xs[i] * v.xs[i] >= 0 for i in pa.range(pa.len(v.xs)))

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    return 0
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


# -- pa.antt: external .antt declaration references ---------------------------


def _spec_lib(tmp_path: Path, decls: str, mod: str = "root", name: str = "specs") -> Path:
    """A hand-written spec library: antt-project.json + Lib.antt + one
    module. The decls must be `unfoldable pub` for the generated specs'
    `unfolding` lines to open them."""
    import json
    home = resolve_antt_home()
    lib = tmp_path / name
    (lib / "src").mkdir(parents=True)
    (lib / "antt-project.json").write_text(json.dumps({
        "name": name,
        "mounts": {
            "std": str(home / "lib"),
            "native": str(home / "lib" / "native"),
        },
        "native-extensions": ["nat"],
    }))
    (lib / "src" / "Lib.antt").write_text(f"pub mod {mod}\n")
    (lib / "src" / f"{mod}.antt").write_text(decls)
    return lib


def test_pa_antt_external_spec_verifies(tmp_path):
    """`pa.antt(path, decl)(args)` mounts the file's library and emits the
    decl application verbatim — requires and ensures positions."""
    _spec_lib(tmp_path, """
from native.Int use ℤ, ◌≤◌
from std.Path use ◌≡◌

unfoldable pub root_pre : ℤ → ℤ → Type 0
root_pre a b = (a ≤ b)

unfoldable pub root_spec : ℤ → ℤ → ℤ → Type 0
root_spec a b r = (b ≤ r)
""")
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=pa.antt("specs/src/root.antt", "root_pre")(pa.var.x, pa.var.x + 1),
    ensures=pa.antt("specs/src/root.antt", "root_spec")(pa.var.x, pa.var.x + 1, pa.var.result),
)
def inc(x: int) -> int:
    return x + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_pa_antt_false_via_external_spec_rejected(tmp_path):
    """A false instantiated external decl is still a real rejection."""
    _spec_lib(tmp_path, """
from native.Int use ℤ, ◌≤◌

unfoldable pub root_spec : ℤ → ℤ → ℤ → Type 0
root_spec a b r = (b ≤ r)
""")
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    ensures=pa.antt("specs/src/root.antt", "root_spec")(pa.var.x, pa.var.x + 2, pa.var.result),
)
def inc(x: int) -> int:
    return x + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_pa_antt_missing_decl_rejected(tmp_path):
    """A decl the file does not export fails in `antt check` (the
    generated `from specs.root use absent` import can't resolve)."""
    _spec_lib(tmp_path, """
from native.Int use ℤ

unfoldable pub root_spec : ℤ → ℤ → Type 0
root_spec a b = (a ≤ b)
""")
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    ensures=pa.antt("specs/src/root.antt", "absent")(pa.var.x, pa.var.result),
)
def inc(x: int) -> int:
    return x + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_pa_antt_missing_file_rejected(tmp_path):
    """A reference to a file that doesn't exist is a PyanttError at emit."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.antt("specs/src/nope.antt", "p")(pa.var.x))
def inc(x: int) -> int:
    return x + 1
""")
    with pytest.raises(PyanttError, match="does not exist"):
        verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())


def test_pa_antt_as_rename_verifies(tmp_path):
    """`as_=` renames the imported decl (`from <mod> use decl as alias`)
    — how two libraries exporting the same decl name coexist."""
    for name, mod in (("specs", "x"), ("specs2", "y")):
        _spec_lib(tmp_path, """
from native.Int use ℤ, ◌≤◌

unfoldable pub bounds : ℤ → ℤ → Type 0
bounds a r = (a ≤ r)
""", mod=mod, name=name)
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    ensures=pa.antt("specs/src/x.antt", "bounds")(pa.var.x, pa.var.result),
)
def inc(x: int) -> int:
    return x + 1

@pa.contract(
    ensures=pa.antt("specs2/src/y.antt", "bounds", as_="y_bounds")(pa.var.x, pa.var.result),
)
def inc2(x: int) -> int:
    return x + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_pa_antt_unfolds_qualified_dedup_verifies(tmp_path):
    """`unfolds=` naming an already-referenced `pa.antt` decl — here the
    mount-qualified spelling — is deduped off the `unfolding` line (a
    second entry is a `Scope` "named twice" error)."""
    _spec_lib(tmp_path, """
from native.Int use ℤ, ◌≤◌

unfoldable pub root_spec : ℤ → ℤ → ℤ → Type 0
root_spec a b r = (b ≤ r)
""")
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    ensures=pa.antt("specs/src/root.antt", "root_spec")(pa.var.x, pa.var.x + 1, pa.var.result),
    unfolds=pa.unfolds("specs.root.root_spec"),
)
def inc(x: int) -> int:
    return x + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_pa_antt_native_list_length_verifies(tmp_path):
    """Hand libs interoperating with generated code count lengths with
    `native.List.length` (`Prim.Native.Nat.ℕ`) — `std.List.length`
    returns `std.Nat.ℕ`, which `of_nat` rejects. This is the canonical
    vocabulary."""
    _spec_lib(tmp_path, """
from native.Int use ℤ, of_nat, ◌≤◌
from native.List use length
from std.List use List

unfoldable pub len_at_least : List ℤ → ℤ → Type 0
len_at_least xs n = (n ≤ of_nat (length xs))
""")
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    ensures=pa.antt("specs/src/root.antt", "len_at_least")(pa.var.xs, pa.var.result),
)
def count(xs: list[int]) -> int:
    return len(xs)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_builtins_abs_min_max_verify(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(pa.requires(v.x == v.x), pa.ensures(v.result >= 0.0))
def magnitude(x: float) -> float:
    return abs(x)

@pa.contract(
    pa.requires(v.x >= 0, v.y >= 0),
    pa.ensures(v.result >= 0),
)
def gap(x: int, y: int) -> int:
    lo = min(x, y)
    assert lo <= x
    hi = max(x, y)
    return abs(hi - lo)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_assert_true_obligation_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(pa.requires(v.n >= 0), ensures=v.result >= 0, decreases=v.n)
def countdown(n: int) -> int:
    if n == 0:
        return 0
    m = countdown(n - 1)
    assert m >= 0
    return m
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_assert_false_obligation_rejected(tmp_path):
    """The assert is a proof obligation: `x >= 0` does not give `x > 0`."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(pa.requires(v.x >= 0), ensures=True)
def f(x: int) -> int:
    assert x > 0
    return x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_compound_eq_deciders_verify(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    pa.requires(v.a[0] == v.b[0], v.a[1] == v.b[1]),
    ensures=v.result,
)
def pair_eq(a: tuple[int, int], b: tuple[int, int]) -> bool:
    return a == b

@pa.contract(pa.requires(v.a == v.b), ensures=v.result)
def opt_eq(a: int | None, b: int | None) -> bool:
    return a == b
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_compound_eq_false_rejected(tmp_path):
    """`a == b` returning true does not follow from just one component."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(pa.requires(v.a[0] == v.b[0]), ensures=v.result)
def pair_eq(a: tuple[int, int], b: tuple[int, int]) -> bool:
    return a == b
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_pa_spec_in_contract_verifies(tmp_path):
    """@pa.spec proposition applied in a contract."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.spec
def nonneg(x: int):
    return pa.var.x >= 0

@pa.contract(requires=nonneg(pa.var.x), ensures=nonneg(pa.var.result))
def bump(x: int) -> int:
    return x + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_pa_lemma_payoff_verifies(tmp_path):
    """The canonical lemma payoff: `0 ≤ x⁴` is a nonlinear-product goal
    the fixed cascade cannot close; a one-line @pa.lemma gives `grind`
    the rule it instantiates at `x*x`."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.lemma
def sq_nonneg(x: int):
    return pa.var.x * pa.var.x >= 0

@pa.contract(ensures=pa.var.result >= 0)
def fourth(x: int) -> int:
    return x * x * x * x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_fourth_power_verifies_without_lemma(tmp_path):
    """Same goal, no lemma — the nonlinear channel
    (`nlinarith`) closes it directly."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= 0)
def fourth(x: int) -> int:
    return x * x * x * x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_tactics_override_verifies(tmp_path):
    """`tactics=` replaces the cascade — `omega (linear)` alone closes a
    linear goal."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= pa.var.x, tactics=pa.tactics("omega (linear)"))
def ident(x: int) -> int:
    return x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_tactics_override_insufficient_rejected(tmp_path):
    """A user cascade that cannot close the goal is refused — the
    override is verbatim, no hidden fallback to the default cascade."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= 0, tactics=pa.tactics("omega (linear)"))
def fourth(x: int) -> int:
    return x * x * x * x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


# -- nonlinear arithmetic via the bundled solver lib -----------------


def test_square_expand_ring_verifies(tmp_path):
    """`(a+b)²` expansion — a pure `≡` identity proved by `ring`."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.a * pa.var.a + 2 * pa.var.a * pa.var.b + pa.var.b * pa.var.b)
def sq(a: int, b: int) -> int:
    return (a + b) * (a + b)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_nonneg_product_nlinarith_verifies(tmp_path):
    """`x ≥ 0 ∧ y ≥ 0 ⊢ x·y ≥ 0` — nlinarith pairs the requires facts."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    pa.requires(pa.var.x >= 0, pa.var.y >= 0),
    pa.ensures(pa.var.result >= 0),
)
def prod_nn(x: int, y: int) -> int:
    return x * y
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_diff_of_squares_nlinarith_verifies(tmp_path):
    """`0 ≤ a ≤ b ⊢ (b-a)(b+a) ≥ 0` — nlinarith over projected `×` facts."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=pa.var.a >= 0 and pa.var.a <= pa.var.b,
    ensures=pa.var.result >= 0,
)
def diff_sq(a: int, b: int) -> int:
    return (b - a) * (b + a)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_mixed_solver_and_cascade_conjuncts_verify(tmp_path):
    """A `×` goal mixing a ring identity with a linear conjunct: the
    tuple is `(ring …, first_of (omega, grind, search positive))`."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=(
    pa.var.result == pa.var.a * pa.var.a + 2 * pa.var.a * pa.var.b + pa.var.b * pa.var.b,
    pa.var.a + 1 >= pa.var.a,
))
def sq(a: int, b: int) -> int:
    return (a + b) * (a + b)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_false_nonlinear_goal_rejected(tmp_path):
    """A false `≡` goal under a product is refused by `ring`/`nlinarith`."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.x * pa.var.x)
def off_by_one(x: int) -> int:
    return x * x + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_lemma_nonlinear_proof_verifies(tmp_path):
    """`@pa.lemma` statements that are nonlinear route through the same
    solver channel: `x*x ≥ 0` proves via nlinarith."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.lemma
def sq_nonneg(x: int):
    return pa.var.x * pa.var.x >= 0

@pa.contract(requires=sq_nonneg(pa.var.x), ensures=pa.var.result >= pa.var.x)
def ident(x: int) -> int:
    return x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_while_nonlinear_invariant_verifies(tmp_path):
    """Triangular sum: `2·s ≡ i·(i+1)` invariant step discharges via
    nlinarith at `_pres`; the outer spec keeps the let-script cascade."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    requires=v.n >= 0,
    invariants={"loop": (2 * v.sum_ == v.i * (v.i + 1), v.i <= v.n)},
    measure=v.n - v.i,
    ensures=2 * v.result == v.n * (v.n + 1),
)
def tri(n: int) -> int:
    i = 0
    sum_ = 0
    while i < n:
        i = i + 1
        sum_ = sum_ + i
    return sum_
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_mul_monotonicity_verifies(tmp_path):
    """`a ≤ b ∧ c ≥ 0 ⊢ a·c ≤ b·c` — nlinarith pairs the two facts."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    pa.requires(v.a <= v.b, v.c >= 0),
    pa.ensures(v.a * v.c <= v.b * v.c),
)
def mul_mono(a: int, b: int, c: int) -> int:
    return a * c
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_namedtuple_verifies(tmp_path):
    """`class Point(NamedTuple)` — field access lowers to `.0`/`.1`."""
    src = _src(tmp_path, """
from typing import NamedTuple
import pyantt as pa

class Point(NamedTuple):
    x: int
    y: int

@pa.contract(ensures=pa.var.result == pa.var.p.x + pa.var.p.y)
def norm(p: Point) -> int:
    return p.x + p.y
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_frozen_dataclass_verifies(tmp_path):
    """`@dataclass(frozen=True)` — record literal + named projection,
    in bodies and in contracts."""
    src = _src(tmp_path, """
from dataclasses import dataclass
import pyantt as pa

@dataclass(frozen=True)
class Account:
    balance: int
    frozen: bool

@pa.contract(
    requires=pa.var.acc.balance >= 0,
    ensures=pa.var.result.balance >= 0,
)
def credit(acc: Account, amt: int) -> Account:
    return Account(acc.balance + abs(amt), acc.frozen)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_dataclass_ctor_literal_in_ensures(tmp_path):
    """A record literal in `ensures` compares `≡` against the result."""
    src = _src(tmp_path, """
from dataclasses import dataclass
import pyantt as pa

@dataclass(frozen=True)
class Account:
    balance: int
    frozen: bool

@pa.contract(ensures=pa.var.result == Account(0, True))
def mk() -> Account:
    return Account(balance=0, frozen=True)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


# -- cross-module packages ----------------------------------------


def test_package_dir_verifies(tmp_path):
    """A directory argument checks every module under it: `helper.twice`'s
    spec discharges the caller's obligation across the `use` boundary."""
    pkg = tmp_path / "pkg"
    pkg.mkdir()
    (pkg / "helper.py").write_text("""
import pyantt as pa

@pa.contract(ensures=pa.var.result == 2 * pa.var.x)
def twice(x: int) -> int:
    return x + x
""")
    (pkg / "top.py").write_text("""
import pyantt as pa
import helper

@pa.contract(ensures=pa.var.result == 4 * pa.var.x)
def quad(x: int) -> int:
    return helper.twice(helper.twice(x))
""")
    result = verify([pkg], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_package_file_list_verifies(tmp_path):
    """Passing files (not the dir) also assembles the package — the
    common parent becomes the checked root."""
    (tmp_path / "helper.py").write_text("""
import pyantt as pa

@pa.contract(ensures=pa.var.result == 2 * pa.var.x)
def twice(x: int) -> int:
    return x + x
""")
    (tmp_path / "top.py").write_text("""
import pyantt as pa
import helper

@pa.contract(ensures=pa.var.result == 4 * pa.var.x)
def quad(x: int) -> int:
    return helper.twice(helper.twice(x))
""")
    result = verify(
        [tmp_path / "helper.py", tmp_path / "top.py"],
        antt_home=resolve_antt_home(),
        antt_bin=resolve_antt_bin(),
    )
    assert result.returncode == 0, result.stdout + result.stderr


def test_cross_module_false_postcondition_rejected(tmp_path):
    """`quad` claims `4x + 1` — false, must be refused across modules."""
    pkg = tmp_path / "pkg"
    pkg.mkdir()
    (pkg / "helper.py").write_text("""
import pyantt as pa

@pa.contract(ensures=pa.var.result == 2 * pa.var.x)
def twice(x: int) -> int:
    return x + x
""")
    (pkg / "top.py").write_text("""
import pyantt as pa
import helper

@pa.contract(ensures=pa.var.result == 4 * pa.var.x + 1)
def quad(x: int) -> int:
    return helper.twice(helper.twice(x))
""")
    result = verify([pkg], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_cross_module_requires_undischarged_rejected(tmp_path):
    """The imported callee's `requires` is still a subgoal — with no
    caller hypothesis to discharge it, antt refuses."""
    pkg = tmp_path / "pkg"
    pkg.mkdir()
    (pkg / "helper.py").write_text("""
import pyantt as pa

@pa.contract(requires=pa.var.y > 0, ensures=pa.var.result == 2 * pa.var.y)
def twice_pos(y: int) -> int:
    return y + y
""")
    (pkg / "top.py").write_text("""
import pyantt as pa
import helper

@pa.contract(ensures=pa.var.result == 2 * pa.var.x)
def caller(x: int) -> int:
    return helper.twice_pos(x)
""")
    result = verify([pkg], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_subpackage_and_records_verify(tmp_path):
    """Subpackages, relative imports, and a shared record type all
    survive the package pipeline."""
    pkg = tmp_path / "pkg"
    (pkg / "sub").mkdir(parents=True)
    (pkg / "core.py").write_text("""
import pyantt as pa
from dataclasses import dataclass

@dataclass(frozen=True)
class Point:
    x: int
    y: int

@pa.contract(ensures=pa.var.result == pa.var.p.x + 1)
def bump(p: Point) -> int:
    return p.x + 1
""")
    (pkg / "sub" / "deep.py").write_text("""
import pyantt as pa
from ..core import Point, bump

@pa.contract(ensures=pa.var.result == pa.var.p.x + 1)
def shift(p: Point) -> int:
    return bump(p)
""")
    (pkg / "top.py").write_text("""
import pyantt as pa
import sub.deep
from core import Point

@pa.contract(ensures=pa.var.result == 4)
def f() -> int:
    return sub.deep.shift(Point(3, 0))
""")
    result = verify([pkg], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


# -- fractions.Fraction / str / bytes ------------------------------------


def test_fraction_arith_refl_verifies(tmp_path):
    """Refl-level ℚ specs close on the default cascade."""
    src = _src(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.x * Fraction(2, 3))
def two_thirds(x: Fraction) -> Fraction:
    return x * Fraction(2, 3)

@pa.contract(ensures=pa.var.result == pa.var.x / pa.var.d)
def split(x: Fraction, d: Fraction) -> Fraction:
    return x / d
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_fraction_comm_tactics_verifies(tmp_path):
    """`x + y ≡ y + x` isn't definitional on the Frac rep — `grind`
    instantiates the aliased `native.Rat.add_comm` (`radd_comm`)."""
    src = _src(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(
    ensures=pa.var.result == pa.var.y + pa.var.x,
    tactics=pa.tactics("grind (linear, radd_comm)"),
)
def add(x: Fraction, y: Fraction) -> Fraction:
    return x + y
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_fraction_le_search_verifies(tmp_path):
    """A `≤` chain over Fractions: `search` backward-applies `rle_trans`
    (native.Rat's `≤_trans`) onto the requires binders."""
    src = _src(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(
    requires=(
        pa.var.a <= pa.var.b,
        pa.var.b <= pa.var.c,
    ),
    ensures=pa.var.a <= pa.var.c,
    tactics=pa.tactics("search rle_trans"),
)
def trans(a: Fraction, b: Fraction, c: Fraction) -> Fraction:
    return a
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_fraction_int_promotion_verifies(tmp_path):
    """`days` (int) promotes through `of_int` inside a formula."""
    src = _src(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.p + pa.var.p * pa.var.r * pa.var.days / 360)
def accrued(p: Fraction, r: Fraction, days: int) -> Fraction:
    return p + p * r * days / 360
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_fraction_num_den_verifies(tmp_path):
    """`q.numerator`/`q.denominator` -> `num`/`of_nat (den …)` (`ℤ`-sorted —
    `ring` discharges the product spec through the solver channel)."""
    src = _src(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.q.numerator * pa.var.q.denominator)
def num_den(q: Fraction) -> int:
    return q.numerator * q.denominator
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_str_concat_len_verifies(tmp_path):
    """`len (s ++ s) ≡ 2·len s` via the `lengths` ruleset."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.len(pa.var.result) == 2 * pa.len(pa.var.s))
def doubled(s: str) -> str:
    return s + s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_str_literal_verifies(tmp_path):
    """`"hi"` lowers to the code-point list `[104, 105]` — refl `≡`."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == "hi")
def greet() -> str:
    return "hi"
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_bytes_iteration_verifies(tmp_path):
    """`for b in data` — const delta `t += 1` closes to `of_nat (length …)`."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.len(pa.var.data))
def count(data: bytes) -> int:
    t = 0
    for b in data:
        t += 1
    return t
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_bytes_forall_requires_verifies(tmp_path):
    """Byte-bounds requires on `bytes` — the index-domain `all` premise
    proves the element-read ensures (`v.data[i]` under the bound index
    is the `get_or` payload)."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    requires=(
        pa.len(v.data) > 0,
        all(0 <= v.data[i] and v.data[i] <= 255 for i in pa.range(pa.len(v.data))),
    ),
    ensures=all(0 <= v.data[i] for i in pa.range(pa.len(v.data))),
)
def first(data: bytes) -> int:
    return 0
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_fraction_false_rejected(tmp_path):
    """A wrong commutativity order — a genuinely false ℚ contract."""
    src = _src(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.x - pa.var.y)
def sub(x: Fraction, y: Fraction) -> Fraction:
    return y - x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_fraction_rq_feed_mixed_atoms_verifies(tmp_path):
    """▸-fed requires whose atoms straddle the rq goal's `with` list:
    `a <= b.amount` mixes listed `a` with feed-only `b.amount`. The
    `with` environment must cover every atom a fed hypothesis reifies,
    or the half-reified `q` can't type as a `Holds` (TypeMismatch)."""
    pkg = tmp_path / "pkg"
    pkg.mkdir()
    (pkg / "core.py").write_text("""
from dataclasses import dataclass
from fractions import Fraction

import pyantt as pa

v = pa.var


@dataclass(frozen=True)
class Box:
    amount: Fraction


@pa.contract(
    requires=(v.a >= 0, v.a <= v.b.amount),
    ensures=v.result.amount == v.b.amount - v.a,
)
def take(b: Box, a: Fraction) -> Box:
    return Box(b.amount - a)
""")
    (pkg / "user.py").write_text("""
from fractions import Fraction

import pyantt as pa
from core import Box, take

v = pa.var


@pa.contract(
    requires=(v.a >= 0, v.a <= v.b.amount),
    ensures=v.result.amount == v.b.amount - v.a,
)
def use_take(b: Box, a: Fraction) -> Box:
    return take(b, a)
""")
    result = verify([pkg], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


# ---------------------------------------------------------------------------
# bounded-int wrappers — `class X(int)` with `__pa_bounds__`
# ---------------------------------------------------------------------------

_BINT_E2E = """
import pyantt as pa
v = pa.var

class U8(int):
    __pa_bounds__ = (0, 256)

class I8(int):
    __pa_bounds__ = (-128, 128)
"""


def test_bint_add_verifies(tmp_path):
    """Generated bound requires feed the `-> U8` ensures."""
    src = _src(tmp_path, _BINT_E2E + """
@pa.contract(requires=v.a + v.b < 256)
def add(a: U8, b: U8) -> U8:
    return a + b
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_bint_saturating_verifies(tmp_path):
    src = _src(tmp_path, _BINT_E2E + """
@pa.contract()
def saturating_add(a: U8, b: U8) -> U8:
    s = a + b
    if s > 255:
        return 255
    return s
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_bint_halve_division_verifies(tmp_path):
    src = _src(tmp_path, _BINT_E2E + """
@pa.contract()
def halve(x: U8) -> U8:
    return x // 2
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_bint_signed_bounds_verify(tmp_path):
    src = _src(tmp_path, _BINT_E2E + """
@pa.contract()
def shift(p: I8) -> int:
    return p + 128
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_bint_call_site_bounds_discharged(tmp_path):
    """Calling `add` with constructor-wrapped literals discharges both the
    generated bound requires and the user clause."""
    src = _src(tmp_path, _BINT_E2E + """
@pa.contract(requires=v.a + v.b < 256)
def add(a: U8, b: U8) -> U8:
    return a + b

@pa.contract()
def use() -> int:
    return add(U8(3), U8(250))
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_bint_call_site_bound_rejected(tmp_path):
    """`add(U8(200), U8(200))` — the user clause `a + b < 256` fails."""
    src = _src(tmp_path, _BINT_E2E + """
@pa.contract(requires=v.a + v.b < 256)
def add(a: U8, b: U8) -> U8:
    return a + b

@pa.contract()
def use() -> int:
    return add(U8(200), U8(200))
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_bint_unbounded_arg_rejected(tmp_path):
    """`-> U8` wrapping an unbounded int cannot prove the ensures."""
    src = _src(tmp_path, _BINT_E2E + """
@pa.contract()
def mk(x: int) -> U8:
    return U8(x)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_bint_guarded_wrap_verifies(tmp_path):
    """The checked-conversion pattern: bounds proved under the else path."""
    src = _src(tmp_path, _BINT_E2E + """
@pa.contract()
def mk_ok(x: int) -> U8:
    if x < 0 or x > 255:
        return 0
    return U8(x)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_bint_option_param_verifies(tmp_path):
    src = _src(tmp_path, _BINT_E2E + """
@pa.contract()
def ident_opt(x: U8 | None) -> U8 | None:
    return x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_bint_list_return_verifies(tmp_path):
    src = _src(tmp_path, _BINT_E2E + """
@pa.contract()
def zeroes() -> list[U8]:
    return [0, 0, 0]
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_bint_recursion_auto_measure_verifies(tmp_path):
    src = _src(tmp_path, _BINT_E2E + """
@pa.contract()
def countdown(n: U8) -> U8:
    if n == 0:
        return 0
    return countdown(U8(n - 1))
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_bint_tuple_component_bounds_verify(tmp_path):
    src = _src(tmp_path, _BINT_E2E + """
@pa.contract()
def pair(x: U8) -> tuple[U8, int]:
    return (x, x + 300)
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr

# semantic-delta warnings (docs/subset.md §3.3)
# ---------------------------------------------------------------------------

_DIV_SRC = """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int, y: int) -> int:
    return x // y
"""


def test_check_collects_delta_warnings(tmp_path):
    src = _src(tmp_path, _DIV_SRC)
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr
    deltas = [w.delta for w in result.warnings]
    assert "int-division" in deltas


def test_check_clean_source_no_warnings(tmp_path):
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.x >= 0, ensures=pa.var.result >= pa.var.x)
def increment(x: int) -> int:
    return x + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr
    assert result.warnings == []


def test_cli_check_prints_warnings(tmp_path):
    from typer.testing import CliRunner

    from pyantt.cli import app

    src = _src(tmp_path, _DIV_SRC)
    result = CliRunner().invoke(app, ["check", str(src)])
    assert result.exit_code == 0, result.output
    assert f"warning: {src}:" in result.stderr
    assert "Euclidean" in result.stderr


def test_cli_check_clean_no_warnings(tmp_path):
    from typer.testing import CliRunner

    from pyantt.cli import app

    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.x >= 0, ensures=pa.var.result >= pa.var.x)
def increment(x: int) -> int:
    return x + 1
""")
    result = CliRunner().invoke(app, ["check", str(src)])
    assert result.exit_code == 0, result.output
    assert "warning:" not in result.stderr


def test_cli_warnings_as_errors(tmp_path):
    from typer.testing import CliRunner

    from pyantt.cli import app

    src = _src(tmp_path, _DIV_SRC)
    result = CliRunner().invoke(app, ["check", str(src), "--warnings-as-errors"])
    assert result.exit_code == 1
    assert "semantic-delta" in result.stderr


def test_list_slices_verify(tmp_path):
    """`xs[:k]`/`xs[k:]`/`xs[a:b]` lower onto take/drop and verify —
    including the `take ++ drop ≡ xs` round trip."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=pa.len(v.result) == pa.len(v.xs))
def halves_copy(xs: list[int]) -> list[int]:
    left = xs[: len(xs) // 2]
    right = xs[len(xs) // 2 :]
    return left + right

@pa.contract(ensures=v.result[:2] == v.xs[:2])
def keep_head(xs: list[int]) -> list[int]:
    return xs

@pa.contract(ensures=pa.len(v.result) <= pa.len(v.xs))
def tail(xs: list[int]) -> list[int]:
    return xs[1 : len(xs)]
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_slice_clamp_warning_e2e(tmp_path):
    """An unguarded slice bound warns about the `up`-clamp delta."""
    src = _src(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int], k: int) -> list[int]:
    return xs[k:]
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr
    assert [w.delta for w in result.warnings] == ["slice-clamp"]


def test_merge_and_merge_sort_verify(tmp_path):
    """Stage D's goal program: nested-`match` two-list traversal plus
    slicing halves — termination and length preservation verify."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.spec
def sorted(xs: list[int]):
    return all(
        all(v.xs[i] <= v.xs[j] for j in pa.range(i, pa.len(v.xs)))
        for i in pa.range(pa.len(v.xs))
    )

@pa.contract(
    ensures=pa.len(v.result) == pa.len(v.a) + pa.len(v.b),
    decreases=pa.len(v.a) + pa.len(v.b),
)
def merge(a: list[int], b: list[int]) -> list[int]:
    match a:
        case [x, *arest]:
            match b:
                case [y, *brest]:
                    if x <= y:
                        return [x] + merge(arest, b)
                    return [y] + merge(a, brest)
                case _:
                    return a
        case _:
            return b

@pa.contract(
    ensures=pa.len(v.result) == pa.len(v.xs),
    decreases=pa.len(v.xs),
)
def merge_sort(xs: list[int]) -> list[int]:
    if len(xs) <= 1:
        return xs
    left = xs[: len(xs) // 2]
    right = xs[len(xs) // 2 :]
    return merge(merge_sort(left), merge_sort(right))
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_merge_sortedness_goal_is_the_stage_b_blocker(tmp_path):
    """The honest sorted spec on `merge` fails at exactly
    `merge_rec_spec`'s `suc` clause — the IH needs `sorted` of a
    `drop` tail (a Stage-B pointwise fact)."""
    src = _src(tmp_path, """
import pyantt as pa

v = pa.var

@pa.spec
def sorted(xs: list[int]):
    return all(
        all(v.xs[i] <= v.xs[j] for j in pa.range(i, pa.len(v.xs)))
        for i in pa.range(pa.len(v.xs))
    )

@pa.contract(
    requires=sorted(v.a) and sorted(v.b),
    ensures=sorted(v.result) and pa.len(v.result) == pa.len(v.a) + pa.len(v.b),
    decreases=pa.len(v.a) + pa.len(v.b),
)
def merge(a: list[int], b: list[int]) -> list[int]:
    match a:
        case [x, *arest]:
            match b:
                case [y, *brest]:
                    if x <= y:
                        return [x] + merge(arest, b)
                    return [y] + merge(a, brest)
                case _:
                    return a
        case _:
            return b
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1
    assert "merge_rec_spec" in result.stdout + result.stderr


# -- trusted I/O wrappers (examples/io_demo.py + examples/io_specs/) ----------


_IO_DEMO = Path(__file__).resolve().parent.parent / "examples" / "io_demo.py"


def test_io_demo_verifies_under_allow_holes():
    """The io-demo package checks under --allow-holes: only the trusted
    wrapper spec (`?trusted_read_file`) and the library oracle
    (`io.specs.file_at`) are admitted; the caller's spec is proven."""
    result = verify(
        [_IO_DEMO],
        antt_home=resolve_antt_home(),
        antt_bin=resolve_antt_bin(),
        antt_args=["--allow-holes"],
    )
    assert result.returncode == 0, result.stdout + result.stderr


def test_io_demo_strict_check_refuses_the_hole():
    """Without --allow-holes the trusted wrapper's hole is refused —
    strict check stays the gate."""
    result = verify(
        [_IO_DEMO],
        antt_home=resolve_antt_home(),
        antt_bin=resolve_antt_bin(),
    )
    assert result.returncode == 1
