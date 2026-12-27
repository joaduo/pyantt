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
import pyantt as pr

@pr.contract(requires=pr.var.x >= 0, ensures=pr.var.result >= pr.var.x)
def increment(x: int) -> int:
    return x + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_false_postcondition_rejected(tmp_path):
    src = _src(tmp_path, """
import pyantt as pr

@pr.contract(requires=pr.var.x >= 0, ensures=pr.var.result >= pr.var.x + 5)
def increment(x: int) -> int:
    return x + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_max_of_if_else_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pr

@pr.contract(
    requires=pr.var.x >= 0 and pr.var.y >= 0,
    ensures=pr.var.result >= pr.var.x and pr.var.result >= pr.var.y,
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
    """pr.requires/pr.ensures calls and kwargs mix into separate clauses."""
    src = _src(tmp_path, """
import pyantt as pr

v = pr.var

@pr.contract(
    pr.requires(v.y >= 0, v.y <= v.x + 10),
    pr.ensures(v.result >= v.y, v.result <= v.x + 10),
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
import pyantt as pr

@pr.contract(requires=pr.var.x > 0, ensures=pr.var.result)
def is_positive(x: int) -> bool:
    return x > 0
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_pow_body(tmp_path):
    src = _src(tmp_path, """
import pyantt as pr

@pr.contract(ensures=pr.var.result == pr.var.x ** 2)
def square(x: int) -> int:
    return x ** 2
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_unsatisfiable_requires_still_checks(tmp_path):
    """A contradictory requires makes any ensures vacuously true."""
    src = _src(tmp_path, """
import pyantt as pr

@pr.contract(requires=pr.var.x > 0 and pr.var.x < 0, ensures=pr.var.result >= pr.var.x)
def weird(x: int) -> int:
    return x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    # vacuous truth: omega should discharge it (or grind); either way it must not crash
    assert result.returncode in (0, 1)


def test_emit_project_writes_files(tmp_path):
    from pyantt.verify import collect_functions, emit_project

    src = _src(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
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
import pyantt as pr

@pr.contract(ensures=True)
def half(x: float) -> float:
    return x * 0.5
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_float_literal_computation_verifies(tmp_path):
    """`0.1 + 0.2 == 0.30000000000000004` — closed IEEE terms compute."""
    src = _src(tmp_path, """
import pyantt as pr

@pr.contract(ensures=pr.var.result == 0.30000000000000004)
def sum01() -> float:
    return 0.1 + 0.2
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_float_guarded_bool_result_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pr

@pr.contract(
    pr.requires(pr.var.x > 0.0),
    pr.ensures(pr.var.result),
)
def positive(x: float) -> bool:
    return x > 0.0
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_float_nonneg_mul_verifies(tmp_path):
    """grind reasons through the IEEE definitions: x >= 0 -> x*0.5 >= 0."""
    src = _src(tmp_path, """
import pyantt as pr

@pr.contract(
    pr.requires(pr.var.x >= 0.0),
    pr.ensures(pr.var.result >= 0.0),
)
def half_nonneg(x: float) -> float:
    return x * 0.5
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_float_division_with_guard_verifies(tmp_path):
    src = _src(tmp_path, """
import pyantt as pr

@pr.contract(
    pr.requires(pr.var.y != 0.0),
    pr.ensures(True),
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
import pyantt as pr

@pr.contract(ensures=pr.var.result == pr.var.x)
def ident(x: float) -> float:
    return x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


# -- manual proofs: holes + verify_project ---------------------------------


def _trichotomy(tmp_path: Path) -> Path:
    """True but beyond omega/grind: x <= y -> (x < y) | (x == y)."""
    return _src(tmp_path, """
import pyantt as pr

@pr.contract(
    requires=pr.var.x <= pr.var.y,
    ensures=pr.var.x < pr.var.y or pr.var.x == pr.var.y,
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
import pyantt as pr

@pr.contract(requires=pr.var.x >= 0, ensures=pr.var.result >= pr.var.x)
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
import pyantt as pr

@pr.contract(requires=pr.var.x >= 0, ensures=pr.var.result >= pr.var.x)
def inc(x: int) -> int:
    return x + 1
""")
    out = tmp_path / "out"
    emit_project(collect_functions([src]), out, resolve_antt_home(), holes=True)
    antt_file = out / "src" / "prog.antt"
    antt_file.write_text(antt_file.read_text().replace("?inc_spec", "omega (linear)"))

    r = verify_project(out, antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert r.returncode == 0, r.stdout + r.stderr
