"""Frontend tests: Python AST -> verification IR. No AnTT needed."""

from __future__ import annotations

import pytest

from pyantt import backend
from pyantt.errors import PyanttError
from pyantt.frontend import parse_file
from pyantt.ir import Sort


def write(tmp_path, source: str, name: str = "example.py"):
    p = tmp_path / name
    p.write_text(source)
    return p


def test_simple_contract(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pr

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
from pyantt import contract
import pyantt as pr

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
    with pytest.raises(PyanttError, match="result"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(requires=pr.var.result >= 0, ensures=True)
def f(x: int) -> int:
    return x
"""))


def test_bare_pr_param_rejected(tmp_path):
    """`pr.x` no longer resolves parameters — they live under `pr.var`."""
    with pytest.raises(PyanttError, match="pr.x"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(requires=pr.x >= 0, ensures=True)
def f(x: int) -> int:
    return x
"""))


def test_unknown_pr_symbol(tmp_path):
    with pytest.raises(PyanttError, match="pr.bogus"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=pr.bogus > 0)
def f(x: int) -> int:
    return x
"""))


def test_unknown_var_symbol(tmp_path):
    with pytest.raises(PyanttError, match="bogus"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=pr.var.bogus > 0)
def f(x: int) -> int:
    return x
"""))


def test_var_namespace_is_not_a_value(tmp_path):
    with pytest.raises(PyanttError, match="namespace"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=pr.var > 0)
def f(x: int) -> int:
    return x
"""))


def test_multiple_clauses(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pr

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
import pyantt as pr

@pr.contract(requires=(pr.var.x >= 0, pr.var.y >= 0), ensures=True)
def f(x: int, y: int) -> int:
    return x
"""))
    assert len(fns[0].requires) == 2


def test_bare_positional_arg_rejected(tmp_path):
    with pytest.raises(PyanttError, match="pr.requires"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(pr.var.x >= 0, ensures=True)
def f(x: int) -> int:
    return x
"""))


def test_empty_clause_call_rejected(tmp_path):
    with pytest.raises(PyanttError, match="at least one"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(pr.requires(), ensures=True)
def f(x: int) -> int:
    return x
"""))


def test_clause_call_inside_expression_rejected(tmp_path):
    with pytest.raises(PyanttError, match="contract"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=pr.ensures(pr.var.result > 0))
def f(x: int) -> int:
    return x
"""))


def test_var_alias(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pr

v = pr.var

@pr.contract(requires=v.x >= 0, ensures=v.result >= v.x)
def inc(x: int) -> int:
    return x + 1
"""))
    fn = fns[0]
    assert len(fn.requires) == 1 and len(fn.ensures) == 1


def test_var_alias_must_precede_function(tmp_path):
    with pytest.raises(PyanttError, match="v.x"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(requires=v.x >= 0, ensures=True)
def f(x: int) -> int:
    return x

v = pr.var
"""))


def test_var_alias_conflicting_name_rejected(tmp_path):
    with pytest.raises(PyanttError, match="conflicts"):
        parse_file(write(tmp_path, """
import pyantt as pr

pr = pr.var

@pr.contract(ensures=True)
def f(x: int) -> int:
    return x
"""))


def test_param_named_result_rejected(tmp_path):
    with pytest.raises(PyanttError, match="result"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(result: int) -> int:
    return result
"""))


def test_param_named_old_reachable(tmp_path):
    """Combinator names are free for parameters under `pr.var`."""
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(requires=pr.var.old >= 0, ensures=pr.var.result >= pr.var.old)
def f(old: int) -> int:
    return old
"""))
    assert len(fns[0].requires) == 1


def test_true_clause_dropped(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(pr.requires(pr.var.x > 0), requires=True, ensures=True)
def f(x: int) -> int:
    return x
"""))
    fn = fns[0]
    assert len(fn.requires) == 1
    assert fn.ensures == ()


def test_unsupported_statement(tmp_path):
    with pytest.raises(PyanttError, match="unsupported statement"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(x: int) -> int:
    del x
    return x
"""))


def test_missing_return(tmp_path):
    with pytest.raises(PyanttError, match="missing return"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(x: int) -> int:
    y = x + 1
"""))


def test_return_type_mismatch(tmp_path):
    with pytest.raises(PyanttError, match="return type"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(x: int) -> int:
    return x > 0
"""))


def test_bool_contract_and_body(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(requires=pr.var.x > 0, ensures=pr.var.result)
def is_pos(x: int) -> bool:
    return x > 0
"""))
    fn = fns[0]
    assert fn.return_ty.value == "bool"
    assert fn.body.sort is Sort.BOOL


def test_if_else_body(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pr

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
import pyantt as pr

@pr.contract(ensures=pr.var.result == pr.var.x ** 2)
def sq(x: int) -> int:
    return x ** 2
"""))
    assert fns


def test_pow_variable_exponent_rejected(tmp_path):
    with pytest.raises(PyanttError, match="exponent"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(x: int, y: int) -> int:
    return x ** y
"""))


def test_pow_negative_exponent_rejected(tmp_path):
    with pytest.raises(PyanttError, match="exponent"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(x: int) -> int:
    return x ** -1
"""))


def test_unsupported_type_annotation(tmp_path):
    with pytest.raises(PyanttError, match="only `int`, `float` and `bool`"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(x: str) -> int:
    return 0
"""))


def test_nested_function_rejected(tmp_path):
    with pytest.raises(PyanttError, match="module-level"):
        parse_file(write(tmp_path, """
import pyantt as pr


def outer(x: int) -> int:
    @pr.contract(ensures=True)
    def inner(y: int) -> int:
        return y
    return inner(x)
"""))


def test_missing_antt_home_error(monkeypatch, tmp_path):
    import pyantt.verify as verify_mod
    from pyantt.errors import PyanttError

    monkeypatch.delenv("ANTT_HOME", raising=False)
    monkeypatch.delenv("PYANTT_ANTT_HOME", raising=False)
    monkeypatch.setattr(verify_mod, "_bundled_dir", lambda: tmp_path / "nope")
    with pytest.raises(PyanttError, match="cannot locate"):
        verify_mod.resolve_antt_home()


def test_render_smoke(tmp_path):
    """The generated .antt text contains the expected declarations."""
    fns = parse_file(write(tmp_path, """
import pyantt as pr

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
import pyantt as pr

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


# -- floats ---------------------------------------------------------------


def test_float_signature_and_literal(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def half(x: float) -> float:
    return x * 0.5
"""))
    fn = fns[0]
    assert fn.params[0].ty.value == "float"
    assert fn.return_ty.value == "float"
    assert fn.body.sort is Sort.FLOAT
    # `x * 0.5`: int literal `0.5` is already a float const
    mul = fn.body
    assert mul.kind == "binop" and mul.value == "*" and mul.sort is Sort.FLOAT
    lit = mul.children[1]
    assert lit.kind == "const" and lit.sort is Sort.FLOAT and lit.value == 0.5


def test_float_int_literal_promotes(tmp_path):
    """`x * 2` where x is float: the int literal promotes to 2.0."""
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def double(x: float) -> float:
    return x * 2
"""))
    lit = fns[0].body.children[1]
    assert lit.sort is Sort.FLOAT and lit.value == 2.0


def test_float_mixed_int_var_rejected(tmp_path):
    with pytest.raises(PyanttError, match="int expression"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(x: float, y: int) -> float:
    return x + y
"""))


def test_float_pow_rejected(tmp_path):
    with pytest.raises(PyanttError, match="\\*\\*"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(x: float) -> float:
    return x ** 2.0
"""))


def test_float_floordiv_mod_rejected(tmp_path):
    with pytest.raises(PyanttError, match="not supported on floats"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(x: float) -> float:
    return x // 2.0
"""))
    with pytest.raises(PyanttError, match="not supported on floats"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(x: float, y: float) -> float:
    return x % y
"""))


def test_float_contract_comparison_coerces(tmp_path):
    """`x > 0.0` in a contract -> Bool cmp wrapped in `≡ true`."""
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(pr.requires(pr.var.x > 0.0), pr.ensures(pr.var.result))
def positive(x: float) -> bool:
    return x > 0.0
"""))
    fn = fns[0]
    assert fn.requires[0].kind == "coerce"
    cmp_ = fn.requires[0].children[0]
    assert cmp_.kind == "cmp" and cmp_.sort is Sort.BOOL and cmp_.value == ">"
    assert fn.return_ty.value == "bool"
    assert fn.body.sort is Sort.BOOL


def test_float_unary_minus(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def negv(x: float) -> float:
    return -x
"""))
    assert fns[0].body.kind == "neg" and fns[0].body.sort is Sort.FLOAT


def test_float_condition(tmp_path):
    """`if x:` on a float -> `x != 0.0` (IEEE truthiness, nan is truthy)."""
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(x: float) -> float:
    if x:
        return 1.0
    return 0.0
"""))
    test = fns[0].body.children[0]
    assert test.kind == "cmp" and test.value == "!=" and test.sort is Sort.BOOL


def test_float_render_smoke(tmp_path, monkeypatch):
    monkeypatch.setattr(backend, "_find_ieee", lambda home: __import__("pathlib").Path("/x/ieee"))
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def half(x: float) -> float:
    return x * 0.5
"""))
    files = backend.render_project(fns, antt_home="/tmp/antt")
    antt = files["src/example.antt"]
    assert "half : Float → Float" in antt
    assert "of_bits binary64 4602678819172646912" in antt  # 0.5 bits
    assert "mul binary64" in antt
    assert "from RattleIeee.Arithmetic use mul" in antt
    import json
    mounts = json.loads(files["antt-project.json"])["mounts"]
    assert mounts["RattleIeee"] == "/x/ieee"


def test_int_project_has_no_ieee_mount(tmp_path):
    """Projects without floats don't mount RattleIeee."""
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def inc(x: int) -> int:
    return x + 1
"""))
    import json
    mounts = json.loads(backend.render_project(fns, antt_home="/tmp/antt")["antt-project.json"])["mounts"]
    assert not any(k.startswith("RattleI") for k in mounts)


# -- manual proofs (holes) -------------------------------------------------


def test_render_holes(tmp_path):
    """holes=True emits `?name` proof holes instead of the tactic cascade."""
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(requires=pr.var.x >= 0, ensures=pr.var.result >= pr.var.x)
def inc(x: int) -> int:
    return x + 1
"""))
    files = backend.render_project(fns, antt_home="/tmp/antt", holes=True)
    antt = files["src/example.antt"]
    assert "inc_spec x h = ?inc_spec" in antt
    assert "first_of" not in antt
    # the cascade's imports stay: a hand-filled proof can use them
    assert "from native.Int use linear" in antt


def test_verify_project_missing_dir(tmp_path):
    from pyantt.verify import verify_project

    with pytest.raises(PyanttError, match="no such project directory"):
        verify_project(tmp_path / "nope")


def test_verify_project_not_a_project(tmp_path):
    from pyantt.verify import verify_project

    with pytest.raises(PyanttError, match="not an AnTT project"):
        verify_project(tmp_path)


def test_cli_project_rejects_file_args(tmp_path):
    from typer.testing import CliRunner

    from pyantt.cli import app

    result = CliRunner().invoke(app, ["check", "x.py", "--project", str(tmp_path)])
    assert result.exit_code == 2


def test_cli_project_rejects_output(tmp_path):
    from typer.testing import CliRunner

    from pyantt.cli import app

    result = CliRunner().invoke(
        app, ["check", "--project", str(tmp_path), "-o", str(tmp_path / "o")]
    )
    assert result.exit_code == 2


def test_cli_check_no_inputs(tmp_path):
    from typer.testing import CliRunner

    from pyantt.cli import app

    result = CliRunner().invoke(app, ["check"])
    assert result.exit_code == 2


# -- calls between contracted functions -------------------------------------


def test_call_node(tmp_path):
    """`g(e)` -> a `call` IR node carrying the callee name and arg Exprs."""
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=pr.var.result == 2 * pr.var.x)
def twice(x: int) -> int:
    return x + x

@pr.contract(ensures=pr.var.result == 4 * pr.var.x)
def quad(x: int) -> int:
    return twice(twice(x))
"""))
    quad = next(f for f in fns if f.name == "quad")
    outer = quad.body
    assert outer.kind == "call" and outer.value == "twice" and outer.sort is Sort.INT
    inner = outer.children[0]
    assert inner.kind == "call" and inner.value == "twice" and inner.sort is Sort.INT
    assert quad.calls == ("twice",)


def test_call_forward_reference(tmp_path):
    """Calls work before the callee's definition (signature pass sees all)."""
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(x: int) -> int:
    return g(x)

@pr.contract(ensures=True)
def g(x: int) -> int:
    return x
"""))
    assert fns[0].body.kind == "call"


def test_unknown_callee_rejected(tmp_path):
    with pytest.raises(PyanttError, match="unknown function `g`.*@pyantt.contract"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(x: int) -> int:
    return g(x)
"""))


def test_call_uncontracted_def_rejected(tmp_path):
    with pytest.raises(PyanttError, match="only same-module @pyantt.contract"):
        parse_file(write(tmp_path, """
import pyantt as pr

def helper(x: int) -> int:
    return x

@pr.contract(ensures=True)
def f(x: int) -> int:
    return helper(x)
"""))


def test_self_call_rejected(tmp_path):
    with pytest.raises(PyanttError, match="recursion.*Stage 5.*decreases"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(x: int) -> int:
    return f(x - 1)
"""))


def test_mutual_recursion_rejected(tmp_path):
    with pytest.raises(PyanttError, match="mutual recursion"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(x: int) -> int:
    return g(x)

@pr.contract(ensures=True)
def g(x: int) -> int:
    return f(x)
"""))


def test_call_arity_mismatch_rejected(tmp_path):
    with pytest.raises(PyanttError, match="takes 1 argument"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def g(x: int) -> int:
    return x

@pr.contract(ensures=True)
def f(x: int) -> int:
    return g(x, x)
"""))


def test_call_arg_sort_mismatch_rejected(tmp_path):
    with pytest.raises(PyanttError, match="expects int, got bool"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def g(x: int) -> int:
    return x

@pr.contract(ensures=True)
def f(b: bool) -> int:
    return g(b)
"""))


def test_call_keyword_arg_rejected(tmp_path):
    with pytest.raises(PyanttError, match="keyword"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def g(x: int) -> int:
    return x

@pr.contract(ensures=True)
def f(x: int) -> int:
    return g(x=x)
"""))


def test_call_starred_arg_rejected(tmp_path):
    with pytest.raises(PyanttError, match="\\*args"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def g(x: int) -> int:
    return x

@pr.contract(ensures=True)
def f(x: int) -> int:
    return g(*[x])
"""))


def test_call_attribute_rejected(tmp_path):
    with pytest.raises(PyanttError, match="only calls to same-module"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(x: int) -> int:
    return obj.m(x)
"""))


def test_call_builtin_rejected(tmp_path):
    with pytest.raises(PyanttError, match="unknown function `len`"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(x: int) -> int:
    return len(x)
"""))


def test_call_in_contract_still_rejected(tmp_path):
    with pytest.raises(PyanttError, match="only `pr.old"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def g(x: int) -> int:
    return x

@pr.contract(ensures=pr.var.result == g(pr.var.x))
def f(x: int) -> int:
    return g(x)
"""))


def test_call_in_condition_and_ifexp(tmp_path):
    """Calls in `if` tests and ternary expressions compile (sort-driven)."""
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def g(x: int) -> int:
    return x

@pr.contract(ensures=True)
def f(x: int) -> int:
    y = g(x) if g(x) > 0 else x
    if g(y):
        return y
    return 0
"""))
    assert fns[0].body is not None


def test_call_return_sort_mismatch(tmp_path):
    """`return g(x)` type-checks via the callee's return sort."""
    with pytest.raises(PyanttError, match="return type"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def g(x: int) -> bool:
    return x > 0

@pr.contract(ensures=True)
def f(x: int) -> int:
    return g(x)
"""))


def test_call_render_smoke(tmp_path):
    """Emission: callee before caller, application syntax, let-script proof."""
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=pr.var.result == 4 * pr.var.x)
def quad(x: int) -> int:
    return twice(twice(x))

@pr.contract(ensures=pr.var.result == 2 * pr.var.x)
def twice(x: int) -> int:
    return x + x
"""))
    files = backend.render_project(fns, antt_home="/tmp/antt")
    antt = files["src/example.antt"]
    assert "quad x = twice (twice x)" in antt
    assert "let en1 :" in antt and "let en2 :" in antt
    assert "= twice_spec x" in antt
    assert "= twice_spec (twice x)" in antt
    # callee textually precedes caller (AnTT sees only what's above)
    assert antt.index("twice : ℤ → ℤ") < antt.index("quad : ℤ → ℤ")
    assert antt.index("twice_spec") < antt.index("quad_spec :")


def test_call_render_requires_lets(tmp_path):
    """Callee `requires` become `let rq` subgoals feeding `<callee>_spec`."""
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(requires=pr.var.y > 0, ensures=pr.var.result == 2 * pr.var.y)
def twice_pos(y: int) -> int:
    return y + y

@pr.contract(requires=pr.var.x > 0, ensures=pr.var.result == 2 * pr.var.x)
def caller(x: int) -> int:
    return twice_pos(x)
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "let rq1 : (" in antt
    assert "= twice_pos_spec x rq1" in antt


def test_call_spec_name_no_collision(tmp_path):
    """A python `foo_spec` function cannot collide with `foo`'s spec."""
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def foo(x: int) -> int:
    return x

@pr.contract(ensures=True)
def foo_spec(x: int) -> int:
    return x
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert antt.count("foo_spec : ") == 1  # only the fn decl keeps the name
    assert "foo_spec_1" in antt  # foo's spec renamed out of the way
    assert "foo_spec_spec" in antt  # foo_spec's own spec


# -- bounded `for i in range(…)` loops ------------------------------------------


def test_for_loop_helper_ir(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(requires=pr.var.n >= 0, ensures=pr.var.result == 2 * pr.var.n)
def tally(n: int) -> int:
    s = 0
    for i in range(n):
        s += 2
    return s
"""))
    fn = fns[0]
    assert len(fn.loops) == 1
    h = fn.loops[0]
    assert h.accs == ("s",)
    assert h.i_name == "i"
    # `s`'s post-loop value is the helper applied to `up` fuel
    assert fn.body.kind == "loopcall"
    assert fn.body.children[0].kind == "tonat"


def test_for_param_delta_is_cap(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(requires=pr.var.n >= 0, ensures=pr.var.result == pr.var.n * pr.var.k)
def f(n: int, k: int) -> int:
    s = 0
    for i in range(n):
        s += k
    return s
"""))
    h = fns[0].loops[0]
    assert [c for c, _ in h.caps] == ["k"]


def test_for_multi_acc_projects(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(requires=pr.var.n >= 0, ensures=pr.var.result == 2 * pr.var.n)
def f(n: int) -> int:
    a = 0
    b = 0
    for i in range(n):
        a += 1
        b += 1
    return a + b
"""))
    fn = fns[0]
    assert len(fn.loops) == 1
    assert fn.loops[0].accs == ("a", "b")
    kinds = [fn.body.children[0].kind, fn.body.children[1].kind]
    assert kinds == ["proj", "proj"]


def test_for_recompute_gets_cond_no_helper(tmp_path):
    """`x = i` is recomputed per iteration — a closed form under `cond`
    guards the empty range; no helper is generated."""
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(requires=pr.var.n >= 0, ensures=pr.var.result >= pr.var.n - 1)
def f(n: int) -> int:
    x = 0
    for i in range(n):
        x = i
    return x
"""))
    fn = fns[0]
    assert fn.loops == ()
    assert fn.body.kind == "ite"
    assert fn.body.children[0].children[0].kind == "ofnat"  # eqb (of_nat (up …))


def test_while_rejected(tmp_path):
    with pytest.raises(PyanttError, match="`while`"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(n: int) -> int:
    while n > 0:
        n -= 1
    return n
"""))


def test_for_iterable_rejected(tmp_path):
    with pytest.raises(PyanttError, match="range"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for x in [1, 2, 3]:
        s += 1
    return s
"""))


def test_for_break_rejected(tmp_path):
    with pytest.raises(PyanttError, match="`break`"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for i in range(n):
        s += 1
        if i > 3:
            break
    return s
"""))


def test_for_else_rejected(tmp_path):
    with pytest.raises(PyanttError, match="else"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for i in range(n):
        s += 1
    else:
        s += 10
    return s
"""))


def test_for_nested_rejected(tmp_path):
    with pytest.raises(PyanttError, match="nested"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for i in range(n):
        for j in range(i):
            s += 1
    return s
"""))


def test_for_return_inside_rejected(tmp_path):
    with pytest.raises(PyanttError, match="`return` inside `for`"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for i in range(n):
        return s
    return s
"""))


def test_for_conditional_update_rejected(tmp_path):
    with pytest.raises(PyanttError, match="conditional updates"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for i in range(n):
        if i > 2:
            s += 1
    return s
"""))


def test_for_i_dependent_acc_rejected(tmp_path):
    with pytest.raises(PyanttError, match="induction variable"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for i in range(n):
        s += i
    return s
"""))


def test_for_geometric_acc_rejected(tmp_path):
    with pytest.raises(PyanttError, match="nonlinear accumulator"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(n: int) -> int:
    x = 1
    for i in range(n):
        x *= 2
    return x
"""))


def test_for_coupled_acc_rejected(tmp_path):
    with pytest.raises(PyanttError, match="loop-carried"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    y = 0
    for i in range(n):
        y += 1
        s += y
    return s
"""))


def test_for_loop_var_scoped(tmp_path):
    """`i` cannot be read after the loop (semantic delta vs Python)."""
    with pytest.raises(PyanttError, match="scoped to its loop"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for i in range(n):
        s += 1
    return s + i
"""))


def test_for_fresh_var_unbound_after(tmp_path):
    """A name bound only inside the loop may not exist afterwards."""
    with pytest.raises(PyanttError, match="unbound"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(n: int) -> int:
    for i in range(n):
        last = i
    return last
"""))


def test_for_negative_step_rejected(tmp_path):
    with pytest.raises(PyanttError, match="step"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for i in range(n, 0, -1):
        s += 1
    return s
"""))


def test_for_nonliteral_step_rejected(tmp_path):
    with pytest.raises(PyanttError, match="step"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(n: int, s: int) -> int:
    t = 0
    for i in range(0, n, s):
        t += 1
    return t
"""))


def test_for_loop_renders_helper_and_en_let(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(requires=pr.var.n >= 0, ensures=pr.var.result == 2 * pr.var.n)
def tally(n: int) -> int:
    s = 0
    for i in range(n):
        s += 2
    return s
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "tally_loop_1 : ℕ → ℤ → ℤ" in antt
    assert "tally_loop_1 zero s = s" in antt
    assert "tally_loop_1 (suc f) s = tally_loop_1 f (s + of_nat 2)" in antt
    assert "unfolding tally_loop_1" in antt
    assert "tally_loop_1_spec zero s = omega (linear)" in antt
    assert "let en1 : (" in antt
    assert "one_part" in antt


def test_for_tuple_target_rejected(tmp_path):
    with pytest.raises(PyanttError, match="plain name"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for i, j in range(n):
        s += 1
    return s
"""))


def test_for_continue_rejected(tmp_path):
    with pytest.raises(PyanttError, match="`continue`"):
        parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for i in range(n):
        if i > 2:
            continue
        s += 1
    return s
"""))


def test_for_affine_recompute_allowed(tmp_path):
    """`x = 2 * i + n` is affine in `i` — class-B, no helper."""
    fns = parse_file(write(tmp_path, """
import pyantt as pr

@pr.contract(requires=pr.var.n > 0, ensures=pr.var.result == 3 * pr.var.n - 2)
def f(n: int) -> int:
    x = 0
    for i in range(n):
        x = 2 * i + n
    return x
"""))
    assert fns[0].loops == ()
    assert fns[0].body.kind == "ite"
