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

@pr.contract(requires=pr.var.x >= 0, ensures=pr.var.result >= pr.var.x + 5)
def increment(x: int) -> int:
    return x + 1
"""))
    assert len(fns) == 1
    fn = fns[0]
    assert fn.name == "increment"
    assert fn.return_ty.value == "int"
    assert len(fn.requires) == 1 and fn.requires[0].sort is Sort.PROP
    assert len(fn.ensures) == 1 and fn.ensures[0].sort is Sort.PROP
    assert fn.body.sort is Sort.INT


def test_from_import_contract(tmp_path):
    fns = parse_file(write(tmp_path, """
from pyrattle import contract
import pyrattle as pr

@contract(ensures=pr.var.result == pr.var.x)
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
    with pytest.raises(PyrattleError, match="result"):
        parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(requires=pr.var.result >= 0, ensures=True)
def f(x: int) -> int:
    return x
"""))


def test_bare_pr_param_rejected(tmp_path):
    """`pr.x` no longer resolves parameters — they live under `pr.var`."""
    with pytest.raises(PyrattleError, match="pr.x"):
        parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(requires=pr.x >= 0, ensures=True)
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


def test_unknown_var_symbol(tmp_path):
    with pytest.raises(PyrattleError, match="bogus"):
        parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(ensures=pr.var.bogus > 0)
def f(x: int) -> int:
    return x
"""))


def test_var_namespace_is_not_a_value(tmp_path):
    with pytest.raises(PyrattleError, match="namespace"):
        parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(ensures=pr.var > 0)
def f(x: int) -> int:
    return x
"""))


def test_multiple_clauses(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(
    pr.requires(pr.var.y > 0, pr.var.y < 10),
    pr.ensures(pr.var.result >= pr.var.y),
    requires=pr.var.x >= 0,
    ensures=pr.var.result >= pr.var.x,
)
def f(x: int, y: int) -> int:
    return x
"""))
    fn = fns[0]
    assert len(fn.requires) == 3
    assert len(fn.ensures) == 2
    assert all(c.sort is Sort.PROP for c in fn.requires + fn.ensures)


def test_clause_tuple_sugar(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(requires=(pr.var.x >= 0, pr.var.y >= 0), ensures=True)
def f(x: int, y: int) -> int:
    return x
"""))
    assert len(fns[0].requires) == 2


def test_bare_positional_arg_rejected(tmp_path):
    with pytest.raises(PyrattleError, match="pr.requires"):
        parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(pr.var.x >= 0, ensures=True)
def f(x: int) -> int:
    return x
"""))


def test_empty_clause_call_rejected(tmp_path):
    with pytest.raises(PyrattleError, match="at least one"):
        parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(pr.requires(), ensures=True)
def f(x: int) -> int:
    return x
"""))


def test_clause_call_inside_expression_rejected(tmp_path):
    with pytest.raises(PyrattleError, match="contract"):
        parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(ensures=pr.ensures(pr.var.result > 0))
def f(x: int) -> int:
    return x
"""))


def test_var_alias(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyrattle as pr

v = pr.var

@pr.contract(requires=v.x >= 0, ensures=v.result >= v.x)
def inc(x: int) -> int:
    return x + 1
"""))
    fn = fns[0]
    assert len(fn.requires) == 1 and len(fn.ensures) == 1


def test_var_alias_must_precede_function(tmp_path):
    with pytest.raises(PyrattleError, match="v.x"):
        parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(requires=v.x >= 0, ensures=True)
def f(x: int) -> int:
    return x

v = pr.var
"""))


def test_var_alias_conflicting_name_rejected(tmp_path):
    with pytest.raises(PyrattleError, match="conflicts"):
        parse_file(write(tmp_path, """
import pyrattle as pr

pr = pr.var

@pr.contract(ensures=True)
def f(x: int) -> int:
    return x
"""))


def test_param_named_result_rejected(tmp_path):
    with pytest.raises(PyrattleError, match="result"):
        parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(ensures=True)
def f(result: int) -> int:
    return result
"""))


def test_param_named_old_reachable(tmp_path):
    """Combinator names are free for parameters under `pr.var`."""
    fns = parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(requires=pr.var.old >= 0, ensures=pr.var.result >= pr.var.old)
def f(old: int) -> int:
    return old
"""))
    assert len(fns[0].requires) == 1


def test_true_clause_dropped(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(pr.requires(pr.var.x > 0), requires=True, ensures=True)
def f(x: int) -> int:
    return x
"""))
    fn = fns[0]
    assert len(fn.requires) == 1
    assert fn.ensures == ()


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

@pr.contract(requires=pr.var.x > 0, ensures=pr.var.result)
def is_pos(x: int) -> bool:
    return x > 0
"""))
    fn = fns[0]
    assert fn.return_ty.value == "bool"
    assert fn.body.sort is Sort.BOOL


def test_if_else_body(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(ensures=pr.var.result >= pr.var.x and pr.var.result >= pr.var.y)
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

@pr.contract(ensures=pr.var.result == pr.var.x ** 2)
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

@pr.contract(requires=pr.var.x >= 0, ensures=pr.var.result >= pr.var.x)
def inc(x: int) -> int:
    return x + 1
"""))
    files = backend.render_project(fns, antt_home="/tmp/antt")
    antt = files["src/example.antt"]
    assert "inc : ℤ → ℤ" in antt
    assert "inc_spec" in antt
    assert "first_of (omega (linear), grind (linear))" in antt
    assert "pub mod example" in files["src/Lib.antt"]


def test_render_multiple_clauses(tmp_path):
    """Each requires clause gets its own spec binder; ensures conjoin."""
    fns = parse_file(write(tmp_path, """
import pyrattle as pr

@pr.contract(
    pr.requires(pr.var.x >= 0, pr.var.y >= 0),
    pr.ensures(pr.var.result >= pr.var.x, pr.var.result >= pr.var.y),
)
def mx(x: int, y: int) -> int:
    return x if x > y else y
"""))
    files = backend.render_project(fns, antt_home="/tmp/antt")
    antt = files["src/example.antt"]
    assert "mx_spec : (x : ℤ) (y : ℤ) →" in antt or "mx_spec" in antt
    # two requires binders + conjoined ensures goal
    assert antt.count("→") >= 4
    assert " × " in antt
