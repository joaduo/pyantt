"""Frontend tests: Python AST -> verification IR. No AnTT needed."""

from __future__ import annotations

import pytest

from pyrattle import backend
from pyrattle.errors import PyrattleError
from pyrattle.frontend import parse_file
from pyrattle.ir import Sort


def write(tmp_path, source: str, name: str = "example.py"):
    p = tmp_path / name
    p.write_text(source)
    return p


def test_simple_contract(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(requires=pr.x >= 0, ensures=pr.result >= pr.x + 5)
def increment(x: int) -> int:
    return x + 1
"""))
    assert len(fns) == 1
    fn = fns[0]
    assert fn.name == "increment"
    assert fn.return_ty.value == "int"
    assert fn.requires is not None and fn.requires.sort is Sort.PROP
    assert fn.ensures is not None and fn.ensures.sort is Sort.PROP
    assert fn.body.sort is Sort.INT


def test_from_import_contract(tmp_path):
    fns = parse_file(write(tmp_path, """
from pyrattle import contract
import pyrattle as pr

@contract(ensures=pr.result == pr.x)
def ident(x: int) -> int:
    return x
"""))
    assert len(fns) == 1


def test_no_contract_no_function(tmp_path):
    fns = parse_file(write(tmp_path, """
def plain(x: int) -> int:
    return x
"""))
    assert fns == []


def test_requires_rejects_result(tmp_path):
    with pytest.raises(PyrattleError, match="pr.result"):
        parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(requires=pr.result >= 0, ensures=True)
def f(x: int) -> int:
    return x
"""))


def test_unknown_pr_symbol(tmp_path):
    with pytest.raises(PyrattleError, match="pr.bogus"):
        parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(ensures=pr.bogus > 0)
def f(x: int) -> int:
    return x
"""))


def test_unsupported_statement(tmp_path):
    with pytest.raises(PyrattleError, match="unsupported statement"):
        parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(ensures=True)
def f(x: int) -> int:
    for i in range(3):
        pass
    return x
"""))


def test_missing_return(tmp_path):
    with pytest.raises(PyrattleError, match="missing return"):
        parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(ensures=True)
def f(x: int) -> int:
    y = x + 1
"""))


def test_return_type_mismatch(tmp_path):
    with pytest.raises(PyrattleError, match="return type"):
        parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(ensures=True)
def f(x: int) -> int:
    return x > 0
"""))


def test_bool_contract_and_body(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(requires=pr.x > 0, ensures=pr.result)
def is_pos(x: int) -> bool:
    return x > 0
"""))
    fn = fns[0]
    assert fn.return_ty.value == "bool"
    assert fn.body.sort is Sort.BOOL


def test_if_else_body(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(ensures=pr.result >= pr.x and pr.result >= pr.y)
def mx(x: int, y: int) -> int:
    if x > y:
        return x
    else:
        return y
"""))
    assert fns[0].body.kind == "ite"


def test_pow_literal_exponent(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(ensures=pr.result == pr.x ** 2)
def sq(x: int) -> int:
    return x ** 2
"""))
    assert fns


def test_pow_variable_exponent_rejected(tmp_path):
    with pytest.raises(PyrattleError, match="exponent"):
        parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(ensures=True)
def f(x: int, y: int) -> int:
    return x ** y
"""))


def test_pow_negative_exponent_rejected(tmp_path):
    with pytest.raises(PyrattleError, match="exponent"):
        parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(ensures=True)
def f(x: int) -> int:
    return x ** -1
"""))


def test_unsupported_type_annotation(tmp_path):
    with pytest.raises(PyrattleError, match="only `int` and `bool`"):
        parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(ensures=True)
def f(x: str) -> int:
    return 0
"""))


def test_nested_function_rejected(tmp_path):
    with pytest.raises(PyrattleError, match="module-level"):
        parse_file(write(tmp_path, """
import pyrattle as pr

def outer(x: int) -> int:
    @pr.contract(ensures=True)
    def inner(y: int) -> int:
        return y
    return inner(x)
"""))


def test_missing_antt_home_error(monkeypatch, tmp_path):
    import pyrattle.verify as verify_mod
    from pyrattle.errors import PyrattleError

    monkeypatch.delenv("ANTT_HOME", raising=False)
    monkeypatch.delenv("PYRATTLE_ANTT_HOME", raising=False)
    monkeypatch.setattr(verify_mod, "_bundled_dir", lambda: tmp_path / "nope")
    with pytest.raises(PyrattleError, match="cannot locate"):
        verify_mod.resolve_antt_home()


def test_render_smoke(tmp_path):
    """The generated .antt text contains the expected declarations."""
    fns = parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(requires=pr.x >= 0, ensures=pr.result >= pr.x)
def inc(x: int) -> int:
    return x + 1
"""))
    files = backend.render_project(fns, antt_home="/tmp/antt")
    antt = files["src/example.antt"]
    assert "inc : ℤ → ℤ" in antt
    assert "inc_spec" in antt
    assert "first_of (omega (linear), grind (linear))" in antt
    assert "pub mod example" in files["src/Lib.antt"]
