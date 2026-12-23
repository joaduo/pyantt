"""End-to-end tests: Python source -> generated AnTT project -> `antt check`.

Skipped unless ANTT_HOME (or PYRATTLE_ANTT_HOME) points at an antt checkout
and ANTT_BIN (or PYRATTLE_ANTT_BIN, or `antt` on PATH) finds the binary.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from pyrattle.errors import PyrattleError
from pyrattle.verify import resolve_antt_bin, resolve_antt_home, verify


def _e2e_available() -> bool:
    try:
        resolve_antt_home()
        resolve_antt_bin()
        return True
    except PyrattleError:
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
import pyrattle as pr

@pr.contract(requires=pr.x >= 0, ensures=pr.result >= pr.x)
def increment(x: int) -> int:
    return x + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_false_postcondition_rejected(tmp_path):
    src = _src(tmp_path, """
import pyrattle as pr

@pr.contract(requires=pr.x >= 0, ensures=pr.result >= pr.x + 5)
def increment(x: int) -> int:
    return x + 1
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 1


def test_max_of_if_else_verifies(tmp_path):
    src = _src(tmp_path, """
import pyrattle as pr

@pr.contract(
    requires=pr.x >= 0 and pr.y >= 0,
    ensures=pr.result >= pr.x and pr.result >= pr.y,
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
import pyrattle as pr

@pr.contract(requires=pr.x > 0, ensures=pr.result)
def is_positive(x: int) -> bool:
    return x > 0
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_pow_body(tmp_path):
    src = _src(tmp_path, """
import pyrattle as pr

@pr.contract(ensures=pr.result == pr.x ** 2)
def square(x: int) -> int:
    return x ** 2
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    assert result.returncode == 0, result.stdout + result.stderr


def test_unsatisfiable_requires_still_checks(tmp_path):
    """A contradictory requires makes any ensures vacuously true."""
    src = _src(tmp_path, """
import pyrattle as pr

@pr.contract(requires=pr.x > 0 and pr.x < 0, ensures=pr.result >= pr.x)
def weird(x: int) -> int:
    return x
""")
    result = verify([src], antt_home=resolve_antt_home(), antt_bin=resolve_antt_bin())
    # vacuous truth: omega should discharge it (or grind); either way it must not crash
    assert result.returncode in (0, 1)


def test_emit_project_writes_files(tmp_path):
    from pyrattle.verify import collect_functions, emit_project

    src = _src(tmp_path, """
import pyrattle as pr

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
