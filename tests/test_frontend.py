"""Frontend tests: Python AST -> verification IR. No AnTT needed."""

from __future__ import annotations

import json

import pytest

from pyantt import backend
from pyantt.errors import PyanttError
from pyantt.frontend import parse_file
from pyantt.ir import (
    CalleeRef,
    ListLoopHelper,
    Sort,
    Ty,
    WhileLoopHelper,
    tys_compatible,
)


def write(tmp_path, source: str, name: str = "example.py"):
    p = tmp_path / name
    p.write_text(source)
    return p


def test_simple_contract(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.x >= 0, ensures=pa.var.result >= pa.var.x + 5)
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
import pyantt as pa

@contract(ensures=pa.var.result == pa.var.x)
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
import pyantt as pa

@pa.contract(requires=pa.var.result >= 0, ensures=True)
def f(x: int) -> int:
    return x
"""))


def test_bare_pa_param_rejected(tmp_path):
    """`pa.x` no longer resolves parameters — they live under `pa.var`."""
    with pytest.raises(PyanttError, match="pa.x"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.x >= 0, ensures=True)
def f(x: int) -> int:
    return x
"""))


def test_unknown_pa_symbol(tmp_path):
    with pytest.raises(PyanttError, match="pa.bogus"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.bogus > 0)
def f(x: int) -> int:
    return x
"""))


def test_unknown_var_symbol(tmp_path):
    with pytest.raises(PyanttError, match="bogus"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.bogus > 0)
def f(x: int) -> int:
    return x
"""))


def test_var_namespace_is_not_a_value(tmp_path):
    with pytest.raises(PyanttError, match="namespace"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var > 0)
def f(x: int) -> int:
    return x
"""))


def test_multiple_clauses(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(
    pa.requires(pa.var.y > 0, pa.var.y < 10),
    pa.ensures(pa.var.result >= pa.var.y),
    requires=pa.var.x >= 0,
    ensures=pa.var.result >= pa.var.x,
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
import pyantt as pa

@pa.contract(requires=(pa.var.x >= 0, pa.var.y >= 0), ensures=True)
def f(x: int, y: int) -> int:
    return x
"""))
    assert len(fns[0].requires) == 2


def test_bare_positional_arg_rejected(tmp_path):
    with pytest.raises(PyanttError, match="pa.requires"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(pa.var.x >= 0, ensures=True)
def f(x: int) -> int:
    return x
"""))


def test_empty_clause_call_rejected(tmp_path):
    with pytest.raises(PyanttError, match="at least one"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(pa.requires(), ensures=True)
def f(x: int) -> int:
    return x
"""))


def test_clause_call_inside_expression_rejected(tmp_path):
    with pytest.raises(PyanttError, match="contract"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.ensures(pa.var.result > 0))
def f(x: int) -> int:
    return x
"""))


def test_var_alias(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(requires=v.x >= 0, ensures=v.result >= v.x)
def inc(x: int) -> int:
    return x + 1
"""))
    fn = fns[0]
    assert len(fn.requires) == 1 and len(fn.ensures) == 1


def test_var_alias_must_precede_function(tmp_path):
    with pytest.raises(PyanttError, match="v.x"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(requires=v.x >= 0, ensures=True)
def f(x: int) -> int:
    return x

v = pa.var
"""))


def test_var_alias_conflicting_name_rejected(tmp_path):
    with pytest.raises(PyanttError, match="conflicts"):
        parse_file(write(tmp_path, """
import pyantt as pa

pa = pa.var

@pa.contract(ensures=True)
def f(x: int) -> int:
    return x
"""))


def test_param_named_result_rejected(tmp_path):
    with pytest.raises(PyanttError, match="result"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(result: int) -> int:
    return result
"""))


def test_param_named_old_reachable(tmp_path):
    """Combinator names are free for parameters under `pa.var`."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.old >= 0, ensures=pa.var.result >= pa.var.old)
def f(old: int) -> int:
    return old
"""))
    assert len(fns[0].requires) == 1


def test_true_clause_dropped(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(pa.requires(pa.var.x > 0), requires=True, ensures=True)
def f(x: int) -> int:
    return x
"""))
    fn = fns[0]
    assert len(fn.requires) == 1
    assert fn.ensures == ()


def test_unsupported_statement(tmp_path):
    with pytest.raises(PyanttError, match="unsupported statement"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    del x
    return x
"""))


def test_missing_return(tmp_path):
    with pytest.raises(PyanttError, match="missing return"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    y = x + 1
"""))


def test_return_type_mismatch(tmp_path):
    with pytest.raises(PyanttError, match="return type"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    return x > 0
"""))


def test_bool_contract_and_body(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.x > 0, ensures=pa.var.result)
def is_pos(x: int) -> bool:
    return x > 0
"""))
    fn = fns[0]
    assert fn.return_ty.value == "bool"
    assert fn.body.sort is Sort.BOOL


def test_contract_bitwise_or_prop_rejected(tmp_path):
    with pytest.raises(PyanttError, match="use `or`"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(requires=(pa.var.x > 0) | (pa.var.y > 0), ensures=True)
def f(x: int, y: int) -> int:
    return x
"""))


def test_contract_bitwise_and_bool_rejected(tmp_path):
    with pytest.raises(PyanttError, match="use `and`"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.a & pa.var.b, ensures=True)
def f(a: bool, b: bool) -> int:
    return 0
"""))


def test_contract_bitwise_xor_prop_rejected(tmp_path):
    with pytest.raises(PyanttError, match="no boolean keyword"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == ((pa.var.x > 0) ^ (pa.var.y > 0)))
def f(x: int, y: int) -> int:
    return x
"""))


def test_contract_bitwise_int_rejected(tmp_path):
    for op in ("|", "&", "^"):
        with pytest.raises(PyanttError, match="is a bitwise operator"):
            parse_file(write(tmp_path, f"""
import pyantt as pa

@pa.contract(ensures=pa.var.result == (pa.var.x {op} pa.var.y))
def f(x: int, y: int) -> int:
    return x
"""))


def test_if_else_body(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= pa.var.x and pa.var.result >= pa.var.y)
def mx(x: int, y: int) -> int:
    if x > y:
        return x
    else:
        return y
"""))
    assert fns[0].body.kind == "ite"


def _const(e) -> int | None:
    return e.value if e.kind == "const" else None


def _walk(e):
    yield e
    for c in e.children:
        yield from _walk(c)


def test_if_without_else_return_keeps_branch(tmp_path):
    """Regression: an `if` without `else` ending a block dropped a
    returning branch — `return 1` vanished, leaving `ite(x>0, 3, 2)`.
    The fallthrough continuation must fill the missing `else`."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int, y: int) -> int:
    if x > 0:
        if y > 0:
            return 1
    else:
        return 2
    return 3
"""))
    body = fns[0].body
    assert body.kind == "ite"
    then, other = body.children[1], body.children[2]
    assert _const(other) == 2
    # then-branch: `ite(y>0, 1, <continuation 3>)`
    assert then.kind == "ite"
    assert _const(then.children[1]) == 1 and _const(then.children[2]) == 3


def test_if_without_else_fallthrough_elif_chain(tmp_path):
    """Both sides of an `if`/`elif` may carry partial returns; the
    shared continuation fills each branch's hole."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    if x > 0:
        if x > 10:
            return 1
    elif x < 0:
        if x < -10:
            return 2
    return 3
"""))
    body = fns[0].body
    assert body.kind == "ite"
    then, other = body.children[1], body.children[2]
    # `ite(x>10, 1, 3)` on the x>0 path
    assert then.kind == "ite"
    assert _const(then.children[1]) == 1 and _const(then.children[2]) == 3
    # elif desugars to a nested `if` in the else slot:
    # `ite(x<0, ite(x<-10, 2, 3), 3)`
    assert other.kind == "ite"
    ethen, eelse = other.children[1], other.children[2]
    assert ethen.kind == "ite"
    assert _const(ethen.children[1]) == 2 and _const(ethen.children[2]) == 3
    assert _const(eelse) == 3


def test_if_without_else_missing_return_still_rejected(tmp_path):
    """A hole left unfilled at top level is a falling-off-the-end path —
    still `missing return`, not a silently dropped branch."""
    with pytest.raises(PyanttError, match="missing return"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    if x > 0:
        if x > 10:
            return 1
"""))


def test_if_without_else_call_preserved(tmp_path):
    """PoC regression: a `call` inside the previously dropped branch must
    survive into the emitted term."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= 0)
def g(x: int) -> int:
    return x + 1

@pa.contract(ensures=True)
def f(x: int) -> int:
    if x > 0:
        if x > 10:
            return g(x)
    return 0
"""))
    body = fns[1].body
    assert body.kind == "ite"
    calls = [e for e in _walk(body) if e.kind == "call"]
    assert [c.value.name for c in calls] == ["g"]


def test_if_without_else_recursion_preserved(tmp_path):
    """The sorting-PoC shape: a recursive call under a nested
    early-return `if` must not vanish."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int) -> int:
    if n > 0:
        if n > 1:
            return f(n - 1) + f(n - 2)
    else:
        return 0
    return n
"""))
    body = fns[0].body
    calls = [e for e in _walk(body) if e.kind == "call"]
    assert len(calls) == 2


def test_if_without_else_raise_optional(tmp_path):
    """`raise` → `none` in an Optional function composes with the merge:
    the continuation fills the missing `else` of the raising `if`."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int | None:
    if x > 0:
        if x > 10:
            raise ValueError()
    return x
"""))
    body = fns[0].body
    assert body.kind == "ite"
    then = body.children[1]
    assert then.kind == "ite"
    assert then.children[1].kind == "none"   # raise → none
    assert then.children[2].kind == "some"   # continuation `return x`
    assert body.children[2].kind == "some"


def test_assert_after_nested_early_return_path(tmp_path):
    """Asserts after an inner early-return `if` keep both path-condition
    polarities: the enclosing `if`'s True and the inner `if`'s False."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int, y: int) -> int:
    if x > 0:
        if y > 0:
            return 1
        assert y <= 0
    return 0
"""))
    assert len(fns[0].asserts) == 1
    _, path = fns[0].asserts[0]
    assert [pol for _, pol in path] == [True, False]


def test_pow_literal_exponent(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.x ** 2)
def sq(x: int) -> int:
    return x ** 2
"""))
    assert fns


def test_pow_variable_exponent_rejected(tmp_path):
    with pytest.raises(PyanttError, match="exponent"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int, y: int) -> int:
    return x ** y
"""))


def test_pow_negative_exponent_rejected(tmp_path):
    with pytest.raises(PyanttError, match="exponent"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    return x ** -1
"""))


def test_unsupported_type_annotation(tmp_path):
    with pytest.raises(PyanttError, match="unsupported type `dict`"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: dict) -> int:
    return 0
"""))


def test_nested_function_rejected(tmp_path):
    with pytest.raises(PyanttError, match="module-level"):
        parse_file(write(tmp_path, """
import pyantt as pa


def outer(x: int) -> int:
    @pa.contract(ensures=True)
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
    monkeypatch.setattr(verify_mod, "_pkg_native_dir", lambda: tmp_path / "no-native")
    with pytest.raises(PyanttError, match="cannot locate"):
        verify_mod.resolve_antt_home()


def test_vendored_antt_home_resolution(monkeypatch, tmp_path):
    """A `pyantt/_native` payload resolves ahead of ~/.local/share/pyantt."""
    import pyantt.verify as verify_mod

    vendored = tmp_path / "_native"
    (vendored / "lib").mkdir(parents=True)
    (vendored / "lib" / "antt-project.json").write_text("{}")
    bundled = tmp_path / "bundled"
    (bundled / "lib").mkdir(parents=True)
    (bundled / "lib" / "antt-project.json").write_text("{}")

    monkeypatch.delenv("ANTT_HOME", raising=False)
    monkeypatch.delenv("PYANTT_ANTT_HOME", raising=False)
    monkeypatch.setattr(verify_mod, "_pkg_native_dir", lambda: vendored)
    monkeypatch.setattr(verify_mod, "_bundled_dir", lambda: bundled)
    assert verify_mod.resolve_antt_home() == vendored

    # without the payload the user-data bundled copy still wins
    monkeypatch.setattr(verify_mod, "_pkg_native_dir", lambda: tmp_path / "gone")
    assert verify_mod.resolve_antt_home() == bundled

    # an explicit --antt-home still outranks both
    own = tmp_path / "own"
    (own / "lib").mkdir(parents=True)
    (own / "lib" / "antt-project.json").write_text("{}")
    assert verify_mod.resolve_antt_home(str(own)) == own


def test_vendored_antt_bin_resolution(monkeypatch, tmp_path):
    """The vendored binary resolves ahead of the bundled-dir binary."""
    import pyantt.verify as verify_mod
    import shutil

    vendored = tmp_path / "_native" / "bin" / "antt"
    vendored.parent.mkdir(parents=True)
    vendored.write_text("x")
    bundled = tmp_path / "bundled" / "bin" / "antt"
    bundled.parent.mkdir(parents=True)
    bundled.write_text("x")

    monkeypatch.delenv("PYANTT_ANTT_BIN", raising=False)
    monkeypatch.delenv("ANTT_BIN", raising=False)
    monkeypatch.delenv("PYANTT_ANTT_HOME", raising=False)
    monkeypatch.delenv("ANTT_HOME", raising=False)
    monkeypatch.setattr(verify_mod, "_pkg_native_dir", lambda: vendored.parent.parent)
    monkeypatch.setattr(verify_mod, "_bundled_dir", lambda: bundled.parent.parent)
    monkeypatch.setattr(shutil, "which", lambda name: None)
    assert verify_mod.resolve_antt_bin() == str(vendored)


def test_render_smoke(tmp_path):
    """The generated .antt text contains the expected declarations."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.x >= 0, ensures=pa.var.result >= pa.var.x)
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
import pyantt as pa

@pa.contract(
    pa.requires(pa.var.x >= 0, pa.var.y >= 0),
    pa.ensures(pa.var.result >= pa.var.x, pa.var.result >= pa.var.y),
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
import pyantt as pa

@pa.contract(ensures=True)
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
import pyantt as pa

@pa.contract(ensures=True)
def double(x: float) -> float:
    return x * 2
"""))
    lit = fns[0].body.children[1]
    assert lit.sort is Sort.FLOAT and lit.value == 2.0


def test_float_mixed_int_var_rejected(tmp_path):
    with pytest.raises(PyanttError, match="int expression"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: float, y: int) -> float:
    return x + y
"""))


def test_float_pow_rejected(tmp_path):
    with pytest.raises(PyanttError, match="\\*\\*"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: float) -> float:
    return x ** 2.0
"""))


def test_float_floordiv_mod_rejected(tmp_path):
    with pytest.raises(PyanttError, match="not supported on floats"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: float) -> float:
    return x // 2.0
"""))
    with pytest.raises(PyanttError, match="not supported on floats"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: float, y: float) -> float:
    return x % y
"""))


def test_float_contract_comparison_coerces(tmp_path):
    """`x > 0.0` in a contract -> Bool cmp wrapped in `≡ true`."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(pa.requires(pa.var.x > 0.0), pa.ensures(pa.var.result))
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
import pyantt as pa

@pa.contract(ensures=True)
def negv(x: float) -> float:
    return -x
"""))
    assert fns[0].body.kind == "neg" and fns[0].body.sort is Sort.FLOAT


def test_float_condition(tmp_path):
    """`if x:` on a float -> `x != 0.0` (IEEE truthiness, nan is truthy)."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: float) -> float:
    if x:
        return 1.0
    return 0.0
"""))
    test = fns[0].body.children[0]
    assert test.kind == "cmp" and test.value == "!=" and test.sort is Sort.BOOL


def test_float_render_smoke(tmp_path, monkeypatch):
    monkeypatch.setattr("pyantt.backend.project._find_ieee", lambda home: __import__("pathlib").Path("/x/ieee"))
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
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
import pyantt as pa

@pa.contract(ensures=True)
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
import pyantt as pa

@pa.contract(requires=pa.var.x >= 0, ensures=pa.var.result >= pa.var.x)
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
import pyantt as pa

@pa.contract(ensures=pa.var.result == 2 * pa.var.x)
def twice(x: int) -> int:
    return x + x

@pa.contract(ensures=pa.var.result == 4 * pa.var.x)
def quad(x: int) -> int:
    return twice(twice(x))
"""))
    quad = next(f for f in fns if f.name == "quad")
    outer = quad.body
    assert outer.kind == "call" and outer.value == CalleeRef("example", "twice") and outer.sort is Sort.INT
    inner = outer.children[0]
    assert inner.kind == "call" and inner.value == CalleeRef("example", "twice") and inner.sort is Sort.INT
    assert quad.calls == (CalleeRef("example", "twice"),)


def test_call_forward_reference(tmp_path):
    """Calls work before the callee's definition (signature pass sees all)."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    return g(x)

@pa.contract(ensures=True)
def g(x: int) -> int:
    return x
"""))
    assert fns[0].body.kind == "call"


def test_unknown_callee_rejected(tmp_path):
    with pytest.raises(PyanttError, match="unknown function `g`.*@pyantt.contract"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    return g(x)
"""))


def test_call_uncontracted_def_rejected(tmp_path):
    with pytest.raises(PyanttError, match="is not a @pyantt.contract function"):
        parse_file(write(tmp_path, """
import pyantt as pa

def helper(x: int) -> int:
    return x

@pa.contract(ensures=True)
def f(x: int) -> int:
    return helper(x)
"""))


def test_self_call_rejected_without_measure(tmp_path):
    # no `decreases=` and no int parameter to auto-default to
    with pytest.raises(PyanttError, match="decreasing measure"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: bool) -> bool:
    return f(x)
"""))


def test_self_call_auto_decreases_first_int_param(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    if x <= 0:
        return 0
    return f(x - 1)
"""))
    (fn,) = fns
    assert fn.recursive
    assert fn.decreases is not None
    assert fn.decreases.kind == "var" and fn.decreases.value == "x"


def test_decreases_kwarg_parsed(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, decreases=pa.var.b)
def gcd(a: int, b: int) -> int:
    if b == 0:
        return a
    return gcd(b, a % b)
"""))
    (fn,) = fns
    assert fn.recursive
    assert fn.decreases is not None
    assert fn.decreases.kind == "var" and fn.decreases.value == "b"


def test_decreases_compound_measure(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, decreases=pa.var.n - pa.var.m)
def f(n: int, m: int) -> int:
    if n <= m:
        return 0
    return f(n - 1, m) + 1
"""))
    (fn,) = fns
    assert fn.decreases is not None
    assert fn.decreases.kind == "binop" and fn.decreases.value == "-"
    assert fn.decreases.sort is Sort.INT


def test_decreases_non_int_rejected(tmp_path):
    with pytest.raises(PyanttError, match="int-sorted measure"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, decreases=pa.var.ok)
def f(n: int, ok: bool) -> int:
    if n <= 0:
        return 0
    return f(n - 1, ok)
"""))


def test_decreases_result_rejected(tmp_path):
    with pytest.raises(PyanttError):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, decreases=pa.var.result)
def f(n: int) -> int:
    if n <= 0:
        return 0
    return f(n - 1)
"""))


def test_decreases_tuple_rejected(tmp_path):
    with pytest.raises(PyanttError, match="single expression"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, decreases=(pa.var.n, pa.var.m))
def f(n: int, m: int) -> int:
    return f(n, m)
"""))


def test_decreases_on_nonrecursive_function(tmp_path):
    # stored on the Function but ignored by the backend (no self-calls)
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, decreases=pa.var.n)
def f(n: int) -> int:
    return n + 1
"""))
    (fn,) = fns
    assert not fn.recursive
    assert fn.decreases is not None


def test_recursive_call_in_for_loop_rejected(tmp_path):
    with pytest.raises(PyanttError, match="recursive calls inside `for`"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for i in range(n):
        s += f(0)
    return s
"""))


def test_recursion_render_smoke(tmp_path):
    """Recursive functions emit the worker/wrapper/spec/size encoding."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result >= 1)
def fact(n: int) -> int:
    if n == 0:
        return 1
    return n * fact(n - 1)
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "fact_rec : ℕ → ℤ → ℤ" in antt
    assert "fact_rec zero n" in antt
    assert "fact_rec (suc k) n" in antt
    assert "fact n = fact_rec (up (n)) n" in antt
    assert "fact_rec_spec : (k : ℕ)" in antt
    assert "≤ₙ" in antt
    assert "fact_rec_spec k (n - 𝟙)" in antt
    assert "fact_size_1" in antt
    assert "(n - 𝟙) < n" in antt


def test_mutual_recursion_group_tagged(tmp_path):
    """A call cycle of length ≥ 2 becomes a mutual group; members get
    the auto-default first-`int`-param measure."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.x >= 0, ensures=pa.var.result >= 0)
def f(x: int) -> int:
    if x == 0:
        return 0
    return g(x - 1) + 1

@pa.contract(requires=pa.var.x >= 0, ensures=pa.var.result >= 0)
def g(x: int) -> int:
    if x == 0:
        return 0
    return f(x - 1) + 1
"""))
    f, g = fns
    assert f.in_group and g.in_group
    assert f.group == g.group == (f.ref, g.ref)
    assert not f.recursive and not g.recursive  # no self-calls
    assert f.fueled and g.fueled
    assert f.decreases is not None and g.decreases is not None
    assert f.decreases.kind == "var" and f.decreases.value == "x"


def test_mutual_recursion_three_cycle(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, decreases=pa.var.n)
def a(n: int) -> int:
    return b(n - 1)

@pa.contract(ensures=True, decreases=pa.var.n)
def b(n: int) -> int:
    return c(n)

@pa.contract(ensures=True, decreases=pa.var.n)
def c(n: int) -> int:
    return a(n)
"""))
    a, b, c = fns
    for fn in fns:
        assert fn.in_group
        assert fn.group == (a.ref, b.ref, c.ref)


def test_mutual_member_needs_measure(tmp_path):
    with pytest.raises(PyanttError, match="mutually recursive"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(b: bool) -> int:
    return g(b)

@pa.contract(ensures=True)
def g(b: bool) -> int:
    return f(b)
"""))


def test_mutual_recursion_for_delta_rejected(tmp_path):
    """A call back into the group inside a member's `for` delta — the
    loop helper is emitted before the group's workers."""
    with pytest.raises(PyanttError, match="recursive calls inside `for`"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for i in range(n):
        s += g(0)
    return s

@pa.contract(ensures=True)
def g(n: int) -> int:
    return f(n - 1)
"""))


def test_mutual_recursion_tactics_rejected(tmp_path):
    with pytest.raises(PyanttError, match="not supported on mutually"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, tactics="omega (linear)")
def f(n: int) -> int:
    return g(n - 1)

@pa.contract(ensures=True)
def g(n: int) -> int:
    return f(n - 1)
"""))


def test_mutual_render_smoke(tmp_path):
    """Mutual functions emit `mutual` worker/spec blocks sharing one
    fuel binder per clause."""
    fns = parse_file(write(tmp_path, """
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
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "mutual\n" in antt
    assert "  countdown_rec : ℕ → ℤ → ℤ" in antt
    assert "  bounce_rec : ℕ → ℤ → ℤ" in antt
    assert "countdown_rec (suc k) n = cond (eqb (n) (𝟘)) (𝟘) ((bounce_rec k (n - 𝟙) + 𝟙))" in antt
    assert "unfolding countdown_rec bounce_rec" in antt
    assert "bounce_rec_spec k (n - 𝟙)" in antt
    assert "countdown_rec_spec k (n - 𝟙)" in antt
    assert "pub countdown : ℤ → ℤ" in antt
    assert "countdown n = countdown_rec (up (n)) n" in antt
    assert "countdown_size_1" in antt and "bounce_size_1" in antt
    assert "(n - 𝟙) < n" in antt


def test_mutual_member_self_recursion(tmp_path):
    """A group member may also call itself — self- and cross-calls share
    the clause's fuel binder."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, decreases=pa.var.n)
def f(n: int) -> int:
    if n <= 0:
        return 0
    return f(n - 1) + g(n - 1)

@pa.contract(ensures=True, decreases=pa.var.n)
def g(n: int) -> int:
    return f(n - 1)
"""))
    f, g = fns
    assert f.recursive and f.in_group
    assert not g.recursive and g.in_group
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "f_rec k (n - 𝟙)" in antt
    assert "g_rec k (n - 𝟙)" in antt
    # one size decl per group call site: f has two (self + g), g has one
    assert "f_size_1" in antt and "f_size_2" in antt and "g_size_1" in antt


def test_mutual_caller_uses_public_spec(tmp_path):
    """A function outside the group calls members through their public
    wrappers/specs and emits after the group's `mutual` blocks."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= 0)
def f(n: int) -> int:
    if n <= 0:
        return 0
    return g(n - 1) + 1

@pa.contract(ensures=pa.var.result >= 0)
def g(n: int) -> int:
    if n <= 0:
        return 0
    return f(n - 1) + 1

@pa.contract(ensures=pa.var.result >= 0)
def h() -> int:
    return f(3)
"""))
    f, g, h = fns
    assert f.in_group and g.in_group and not h.in_group
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert antt.index("mutual") < antt.index("pub h")
    assert "h_spec" in antt


def test_call_arity_mismatch_rejected(tmp_path):
    with pytest.raises(PyanttError, match="takes 1 argument"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def g(x: int) -> int:
    return x

@pa.contract(ensures=True)
def f(x: int) -> int:
    return g(x, x)
"""))


def test_call_arg_sort_mismatch_rejected(tmp_path):
    with pytest.raises(PyanttError, match="expects int, got bool"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def g(x: int) -> int:
    return x

@pa.contract(ensures=True)
def f(b: bool) -> int:
    return g(b)
"""))


def test_call_keyword_arg_rejected(tmp_path):
    with pytest.raises(PyanttError, match="keyword"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def g(x: int) -> int:
    return x

@pa.contract(ensures=True)
def f(x: int) -> int:
    return g(x=x)
"""))


def test_call_starred_arg_rejected(tmp_path):
    with pytest.raises(PyanttError, match="\\*args"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def g(x: int) -> int:
    return x

@pa.contract(ensures=True)
def f(x: int) -> int:
    return g(*[x])
"""))


def test_call_attribute_rejected(tmp_path):
    with pytest.raises(PyanttError, match="only calls to @pyantt.contract functions in the checked package"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    return obj.m(x)
"""))


def test_call_builtin_rejected(tmp_path):
    with pytest.raises(PyanttError, match="`len` requires a list"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    return len(x)
"""))


def test_call_in_contract_still_rejected(tmp_path):
    with pytest.raises(PyanttError, match="unknown contract call `g"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def g(x: int) -> int:
    return x

@pa.contract(ensures=pa.var.result == g(pa.var.x))
def f(x: int) -> int:
    return g(x)
"""))


def test_call_in_condition_and_ifexp(tmp_path):
    """Calls in `if` tests and ternary expressions compile (sort-driven)."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def g(x: int) -> int:
    return x

@pa.contract(ensures=True)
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
import pyantt as pa

@pa.contract(ensures=True)
def g(x: int) -> bool:
    return x > 0

@pa.contract(ensures=True)
def f(x: int) -> int:
    return g(x)
"""))


def test_call_render_smoke(tmp_path):
    """Emission: callee before caller, application syntax, let-script proof."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == 4 * pa.var.x)
def quad(x: int) -> int:
    return twice(twice(x))

@pa.contract(ensures=pa.var.result == 2 * pa.var.x)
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
import pyantt as pa

@pa.contract(requires=pa.var.y > 0, ensures=pa.var.result == 2 * pa.var.y)
def twice_pos(y: int) -> int:
    return y + y

@pa.contract(requires=pa.var.x > 0, ensures=pa.var.result == 2 * pa.var.x)
def caller(x: int) -> int:
    return twice_pos(x)
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "let rq1 : (" in antt
    assert "= twice_pos_spec x rq1" in antt


def test_call_render_requires_lets_under_ite(tmp_path):
    """A call inside an `if` arm: `rq`/`en` take the `P → …` implication
    shape `while` sites get, so branch-local facts reach the callee's
    requires proof."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.y > 0, ensures=pa.var.result == 2 * pa.var.y)
def twice_pos(y: int) -> int:
    return y + y

@pa.contract(ensures=pa.var.result >= 0)
def caller(x: int) -> int:
    if x > 0:
        return twice_pos(x)
    return 0
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "let rq1 : ((𝟘 < x)) → ((𝟘 < x))" in antt
    assert "let en1 : ((𝟘 < x)) →" in antt
    # the en proof composes the callee spec with the path-gated rq
    assert "twice_pos_spec x, rq1" in antt


def test_call_spec_name_no_collision(tmp_path):
    """A python `foo_spec` function cannot collide with `foo`'s spec."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def foo(x: int) -> int:
    return x

@pa.contract(ensures=True)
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
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result == 2 * pa.var.n)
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
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result == pa.var.n * pa.var.k)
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
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result == 2 * pa.var.n)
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
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result >= pa.var.n - 1)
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
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int) -> int:
    while n > 0:
        n -= 1
    return n
"""))


def test_while_helper_ir(tmp_path):
    fns = parse_file(write(tmp_path, """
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
"""))
    fn = fns[0]
    assert len(fn.loops) == 1
    h = fn.loops[0]
    assert isinstance(h, WhileLoopHelper)
    assert h.label == "loop"
    assert h.accs == (("n", Ty.INT),)
    assert h.caps == ()
    # post-loop `n` is the helper applied to `up` fuel at entry values
    assert fn.body.kind == "loopcall"
    assert fn.body.children[0].kind == "tonat"


def test_while_multi_acc_projects(tmp_path):
    fns = parse_file(write(tmp_path, """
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
"""))
    fn = fns[0]
    h = fn.loops[0]
    assert [a for a, _ in h.accs] == ["i", "s"]
    assert [c for c, _ in h.caps] == ["n"]
    assert fn.body.kind == "proj"
    assert fn.body.value == 1  # `s`


def test_while_missing_measure_rejected(tmp_path):
    with pytest.raises(PyanttError, match="termination measure"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=True,
    invariants={"loop": v.n >= 0},
)
def f(n: int) -> int:
    while n > 0:
        n -= 1
    return n
"""))


def test_while_measure_without_invariants_rejected(tmp_path):
    with pytest.raises(PyanttError, match="`invariants=`"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=True, measure=v.n)
def f(n: int) -> int:
    while n > 0:
        n -= 1
    return n
"""))


def test_while_invariants_without_while_rejected(tmp_path):
    with pytest.raises(PyanttError, match="`invariants=`"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=True,
    invariants={"loop": v.n >= 0},
    measure=v.n,
)
def f(n: int) -> int:
    return n
"""))


def test_while_measure_dict(tmp_path):
    """Several `while` loops take a per-label measure dict."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    requires=(v.a >= 0, v.b >= 0),
    ensures=v.result == 0,
    invariants={"down": v.a >= 0, "up": v.b >= 0},
    measure={"down": v.a, "up": v.b},
)
def f(a: int, b: int) -> int:
    while a > 0:
        a -= 1
    while b > 0:
        b -= 1
    return a + b
"""))
    assert len(fns[0].loops) == 2
    assert [h.label for h in fns[0].loops] == ["down", "up"]


def test_while_measure_dict_bad_label_rejected(tmp_path):
    with pytest.raises(PyanttError, match="no matching"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=True,
    invariants={"loop": v.n >= 0},
    measure={"oops": v.n},
)
def f(n: int) -> int:
    while n > 0:
        n -= 1
    return n
"""))


def test_while_break_rejected(tmp_path):
    with pytest.raises(PyanttError, match="`break`"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=True,
    invariants={"loop": v.n >= 0},
    measure=v.n,
)
def f(n: int) -> int:
    while n > 0:
        if n == 1:
            break
        n -= 1
    return n
"""))


def test_while_return_rejected(tmp_path):
    with pytest.raises(PyanttError, match="`return`"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=True,
    invariants={"loop": v.n >= 0},
    measure=v.n,
)
def f(n: int) -> int:
    while n > 0:
        if n == 1:
            return n
        n -= 1
    return n
"""))


def test_while_nested_rejected(tmp_path):
    with pytest.raises(PyanttError, match="nested"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=True,
    invariants={"loop": v.n >= 0},
    measure=v.n,
)
def f(n: int) -> int:
    while n > 0:
        while n > 1:
            n -= 1
        n -= 1
    return n
"""))


def test_while_else_rejected(tmp_path):
    with pytest.raises(PyanttError, match="`while … else`"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=True,
    invariants={"loop": v.n >= 0},
    measure=v.n,
)
def f(n: int) -> int:
    while n > 0:
        n -= 1
    else:
        n = 0
    return n
"""))


def test_while_call_inside_rejected(tmp_path):
    with pytest.raises(PyanttError, match="may not call"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(requires=v.x >= 1, ensures=v.result >= 0)
def dec(x: int) -> int:
    return x - 1

@pa.contract(
    ensures=True,
    invariants={"loop": v.n >= 0},
    measure=v.n,
)
def f(n: int) -> int:
    while n > 0:
        n = dec(n)
    return n
"""))


def test_while_fresh_var_unbound_after(tmp_path):
    """A name bound only inside the loop may not exist afterwards."""
    with pytest.raises(PyanttError, match="unbound"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=True,
    invariants={"loop": v.n >= 0},
    measure=v.n,
)
def f(n: int) -> int:
    while n > 0:
        last = n
        n -= 1
    return last
"""))


def test_while_renders(tmp_path):
    fns = parse_file(write(tmp_path, """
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
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "countdown_loop : ℕ → ℤ → ℤ" in antt
    assert "countdown_loop zero n = n" in antt
    assert "cond (ltb (𝟘) (n)) (countdown_loop k (n - 𝟙)) (n)" in antt
    assert "countdown_loop_pres" in antt
    assert "countdown_loop_dec" in antt
    assert "up (n) ≤ₙ k" in antt  # fuel premise instantiates the measure
    assert "unfolding countdown_loop" in antt
    assert "let rq1" in antt and "let en1" in antt


def test_for_iterable_rejected(tmp_path):
    with pytest.raises(PyanttError, match="range"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for x in n:
        s += 1
    return s
"""))


def test_for_break_rejected(tmp_path):
    with pytest.raises(PyanttError, match="`break`"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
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
import pyantt as pa

@pa.contract(ensures=True)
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
import pyantt as pa

@pa.contract(ensures=True)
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
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for i in range(n):
        return s
    return s
"""))


def test_for_conditional_update_rejected(tmp_path):
    with pytest.raises(PyanttError, match="conditional updates"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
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
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for i in range(n):
        s += i
    return s
"""))


def test_for_geometric_acc_rejected(tmp_path):
    with pytest.raises(PyanttError, match="nonlinear accumulator"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int) -> int:
    x = 1
    for i in range(n):
        x *= 2
    return x
"""))


def test_for_coupled_acc_rejected(tmp_path):
    with pytest.raises(PyanttError, match="loop-carried"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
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
import pyantt as pa

@pa.contract(ensures=True)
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
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int) -> int:
    for i in range(n):
        last = i
    return last
"""))


def test_for_negative_step_rejected(tmp_path):
    with pytest.raises(PyanttError, match="step"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for i in range(n, 0, -1):
        s += 1
    return s
"""))


def test_for_nonliteral_step_rejected(tmp_path):
    with pytest.raises(PyanttError, match="step"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int, s: int) -> int:
    t = 0
    for i in range(0, n, s):
        t += 1
    return t
"""))


def test_for_loop_renders_helper_and_en_let(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result == 2 * pa.var.n)
def tally(n: int) -> int:
    s = 0
    for i in range(n):
        s += 2
    return s
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "tally_loop_i : ℕ → ℤ → ℤ" in antt
    assert "tally_loop_i zero s = s" in antt
    assert "tally_loop_i (suc f) s = tally_loop_i f (s + of_nat 2)" in antt
    assert "unfolding tally_loop_i" in antt
    assert "tally_loop_i_spec zero s = omega (linear)" in antt
    assert "let en1 : (" in antt
    assert "one_part" in antt


def test_for_tuple_target_rejected(tmp_path):
    with pytest.raises(PyanttError, match="plain name"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for i, j in range(n):
        s += 1
    return s
"""))


def test_for_continue_rejected(tmp_path):
    with pytest.raises(PyanttError, match="`continue`"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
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
import pyantt as pa

@pa.contract(requires=pa.var.n > 0, ensures=pa.var.result == 3 * pa.var.n - 2)
def f(n: int) -> int:
    x = 0
    for i in range(n):
        x = 2 * i + n
    return x
"""))
    assert fns[0].loops == ()
    assert fns[0].body.kind == "ite"


# -- tuples and Optional -------------------------------------------


def test_tuple_annotation(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(t: tuple[int, bool]) -> tuple[int, bool]:
    return t
"""))
    fn = fns[0]
    assert fn.params[0].ty.value == "tuple[int, bool]"
    assert fn.return_ty.value == "tuple[int, bool]"
    assert fn.return_ty.sort is Sort.TUPLE


def test_optional_annotations(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int | None) -> int:
    return 0

@pa.contract(ensures=True)
def g(x: int) -> Optional[int]:
    return 0

@pa.contract(ensures=True)
def h(x: int) -> None | bool:
    return True
"""))
    assert fns[0].params[0].ty.value == "Optional[int]"
    assert fns[0].params[0].ty.sort is Sort.OPTION
    assert fns[1].return_ty.value == "Optional[int]"
    assert fns[2].return_ty.value == "Optional[bool]"


def test_nested_tuple_annotation(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(t: tuple[tuple[int, int], bool]) -> int:
    return t[0][0]
"""))
    assert fns[0].params[0].ty.value == "tuple[tuple[int, int], bool]"


def test_bad_annotations_rejected(tmp_path):
    for ann, msg in [
        ("list", "bare `list`"),
        ("int | str", "unions other than"),
        ("tuple[int, ...]", "ellipsis"),
        ("Optional", "unsupported type `Optional`"),
        ("tuple[int]", "1-tuples"),
        ("None", "`None` is not a type"),
    ]:
        with pytest.raises(PyanttError, match=msg):
            parse_file(write(tmp_path, f"""
import pyantt as pa

@pa.contract(ensures=True)
def f(x: {ann}) -> int:
    return 0
"""))


def test_return_none_rejected(tmp_path):
    with pytest.raises(PyanttError, match="`None` is not a type"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> None:
    return 0
"""))


def test_tuple_literal_body(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> tuple[int, int]:
    return (1, x)
"""))
    body = fns[0].body
    assert body.kind == "tuple" and body.ty.value == "tuple[int, int]"
    assert body.children[0].kind == "const"


def test_one_tuple_rejected(tmp_path):
    with pytest.raises(PyanttError, match="1-tuples"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    return (x,)
"""))


def test_tuple_unpacking(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> tuple[int, int]:
    return (x, x + 1)

@pa.contract(ensures=True)
def g(x: int) -> int:
    a, b = f(x)
    return a
"""))
    proj = fns[1].body
    # `a` binds to `(f x).0`
    assert proj.kind == "proj" and proj.value == 0
    assert proj.children[0].kind == "call" and proj.children[0].value == CalleeRef("example", "f")
    assert proj.ty.value == "int"


def test_tuple_unpacking_literal(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    a, b = (x, x * 2)
    return b
"""))
    # proj-of-literal collapses: `b` is `x * 2` directly
    assert fns[0].body.kind == "binop" and fns[0].body.value == "*"


def test_tuple_swap_unpacking(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(a: int, b: int) -> int:
    a, b = b, a
    return a
"""))
    assert fns[0].body.kind == "var" and fns[0].body.value == "b"


def test_unpack_arity_mismatch(tmp_path):
    with pytest.raises(PyanttError, match="cannot unpack 2 values into 3"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> tuple[int, int]:
    return (x, x)

@pa.contract(ensures=True)
def g(x: int) -> int:
    a, b, c = f(x)
    return a
"""))


def test_tuple_subscript(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(t: tuple[int, bool]) -> int:
    return t[0]
"""))
    assert fns[0].body.kind == "proj" and fns[0].body.value == 0
    assert fns[0].body.ty.value == "int"


def test_tuple_subscript_rejections(tmp_path):
    for sub, msg in [
        ("t[i]", "integer literals"),
        ("t[-1]", "negative"),
        ("t[2]", "out of range"),
    ]:
        with pytest.raises(PyanttError, match=msg):
            parse_file(write(tmp_path, f"""
import pyantt as pa

@pa.contract(ensures=True)
def f(t: tuple[int, bool], i: int) -> int:
    return {sub}
"""))


def test_subscript_on_non_tuple_rejected(tmp_path):
    with pytest.raises(PyanttError, match="tuple-typed"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    return x[0]
"""))


def test_return_none_in_optional(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int | None:
    return None
"""))
    assert fns[0].body.kind == "none" and fns[0].body.ty.value == "Optional[int]"


def test_bare_none_rejected(tmp_path):
    with pytest.raises(PyanttError, match="cannot infer the Optional type"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    y = None
    return x
"""))


def test_annotated_none_assign(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int | None:
    y: Optional[int] = None
    return y
"""))
    assert fns[0].body.kind == "none"


def test_some_node(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int | None:
    return Some(x)
"""))
    body = fns[0].body
    assert body.kind == "some" and body.ty.value == "Optional[int]"
    assert body.children[0].kind == "var"


def test_implicit_some_wrap(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int | None:
    return 5
"""))
    body = fns[0].body
    assert body.kind == "some" and body.children[0].kind == "const"


def test_optional_type_mismatch_rejected(tmp_path):
    with pytest.raises(PyanttError, match="return type mismatch"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int | None:
    y: Optional[bool] = Some(True)
    return y
"""))


def test_is_none_nodes(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(o: int | None) -> int:
    if o is None:
        return 0
    return 1
"""))
    ite = fns[0].body
    assert ite.kind == "ite"
    test = ite.children[0]
    assert test.kind == "isnone" and test.value == "is_none"


def test_is_not_none_and_eq_none(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(o: int | None) -> int:
    if o is not None:
        return 1
    if o == None:
        return 0
    return 2
"""))
    ite = fns[0].body
    assert ite.children[0].kind == "isnone" and ite.children[0].value == "is_not_none"
    inner_ite = ite.children[2]
    assert inner_ite.children[0].kind == "isnone" and inner_ite.children[0].value == "is_none"


def test_is_none_on_non_optional_rejected(tmp_path):
    with pytest.raises(PyanttError, match="Optional-typed"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    if x is None:
        return 0
    return 1
"""))


def test_body_eq_on_tuples_decider(tmp_path):
    """`a == b` on tuples generates a structural decider: `&&` over the
    component `eqb`s (here through `ite` since it's an `if` test)."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(a: tuple[int, int], b: tuple[int, int]) -> int:
    if a == b:
        return 1
    return 0
"""))
    test = fns[0].body.children[0]  # the ite's condition
    assert test.kind == "binop" and test.value == "&&"
    l, r = test.children
    for side, j in ((l, 0), (r, 1)):
        assert side.kind == "cmp" and side.value == "=="
        assert side.children[0].kind == "proj" and side.children[0].value == j
        assert side.children[1].kind == "proj" and side.children[1].value == j


def test_body_ne_on_tuples_decider(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(a: tuple[int, int], b: tuple[int, int]) -> bool:
    return a != b
"""))
    assert fns[0].body.kind == "not"
    assert fns[0].body.children[0].kind == "binop"


def test_body_option_eq_decider(tmp_path):
    """`a == b` on Optionals: `(none a && none b) || (some a && some b &&
    eq (get_or a d) (get_or b d))` — the dead default is only read under
    `some` guards."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(a: int | None, b: int | None) -> int:
    if a == b:
        return 1
    return 0
"""))
    test = fns[0].body.children[0]
    assert test.kind == "binop" and test.value == "||"
    both_none, both_some = test.children
    assert both_none.value == "&&"
    assert all(c.kind == "isnone" and c.value == "is_none" for c in both_none.children)
    some_l, rest = both_some.children
    assert some_l.kind == "isnone" and some_l.value == "is_not_none"
    some_r, pay = rest.children
    assert some_r.kind == "isnone" and some_r.value == "is_not_none"
    assert pay.kind == "cmp" and pay.value == "=="
    assert pay.children[0].kind == "oget" and pay.children[1].kind == "oget"
    assert pay.children[0].children[1].value == 0  # dead default


def test_body_eq_on_lists_rejected(tmp_path):
    with pytest.raises(PyanttError, match="== / != on lists"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(a: list[int], b: list[int]) -> int:
    if a == b:
        return 1
    return 0
"""))


def test_body_ordering_on_tuples_rejected(tmp_path):
    with pytest.raises(PyanttError, match="ordering comparisons are not supported"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(a: tuple[int, int], b: tuple[int, int]) -> int:
    if a < b:
        return 1
    return 0
"""))


def test_contract_result_eq_none(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == None)
def f(x: int) -> int | None:
    return None
"""))
    clause = fns[0].ensures[0]
    assert clause.kind == "cmp" and clause.value == "=="
    assert clause.children[1].kind == "none"


def test_contract_is_some_is_none(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=pa.is_none(pa.var.o),
    ensures=pa.is_some(pa.var.result),
)
def f(o: int | None) -> int | None:
    return Some(0)
"""))
    req = fns[0].requires[0]
    assert req.kind == "cmp" and req.value == "=="
    ens = fns[0].ensures[0]
    assert ens.kind == "cmp" and ens.value == "!="


def test_contract_pa_some_pa_none(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.some(5) or pa.var.result == pa.none)
def f(x: int) -> int | None:
    return Some(x)
"""))
    clause = fns[0].ensures[0]
    assert clause.kind == "por"


def test_contract_tuple_eq(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == (pa.var.a, pa.var.b))
def f(a: int, b: int) -> tuple[int, int]:
    return (a, b)
"""))
    clause = fns[0].ensures[0]
    assert clause.kind == "cmp" and clause.children[1].kind == "tuple"


def test_contract_tuple_ty_mismatch_rejected(tmp_path):
    with pytest.raises(PyanttError, match="cannot compare tuple"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == (True, pa.var.b))
def f(b: int) -> tuple[int, int]:
    return (b, b)
"""))


def test_contract_result_subscript(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result[0] == pa.var.a)
def f(a: int, b: int) -> tuple[int, int]:
    return (a, b)
"""))
    clause = fns[0].ensures[0]
    assert clause.children[0].kind == "proj" and clause.children[0].value == 0


def test_render_tuple_option(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result[0] == pa.var.a)
def f(a: int, b: bool) -> tuple[int, bool]:
    return (a, b)

@pa.contract(ensures=True)
def g(x: int) -> int | None:
    return None

@pa.contract(ensures=True)
def h(o: int | None) -> int:
    if o is None:
        return 7
    return 3
"""))
    files = backend.render_project(fns, antt_home="/tmp/antt")
    antt = files["src/example.antt"]
    assert "f : ℤ → Bool → (ℤ × Bool)" in antt
    assert "g : ℤ → Option ℤ" in antt
    assert "from std.Option use" in antt
    assert "Option-elim (o) true (λ _a. false)" in antt
    assert "unfolding h Option-elim" in antt
    assert "(f a b).0" in antt


# -- lists -------------------------------------------------------


def test_list_annotation(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    return 0
"""))
    assert fns[0].params[0].ty.value == "list[int]"


def test_list_nested_annotation(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[tuple[int, bool]]) -> int:
    return 0
"""))
    assert fns[0].params[0].ty.value == "list[tuple[int, bool]]"


def test_list_literal(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f() -> list[int]:
    return [1, 2, 3]
"""))
    body = fns[0].body
    assert body.kind == "list" and len(body.children) == 3


def test_list_empty_literal(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f() -> list[int]:
    return []
"""))
    body = fns[0].body
    assert body.kind == "list" and body.ty is not None and body.ty.value == "list[int]"


def test_list_concat(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int], ys: list[int]) -> list[int]:
    return xs + ys
"""))
    assert fns[0].body.kind == "append"


def test_list_star_rejected(tmp_path):
    with pytest.raises(PyanttError, match="concatenation"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    return xs * 2
"""))


def test_list_body_subscript_rejected(tmp_path):
    with pytest.raises(PyanttError, match="indexing a list/str/bytes value is a proposition"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    return xs[0]
"""))


def test_list_len_call(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    return len(xs)
"""))
    body = fns[0].body
    assert body.kind == "len" and body.sort is Sort.INT


def test_for_list_helper(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    s = 0
    for x in xs:
        s += x
    return s
"""))
    assert len(fns[0].loops) == 1
    h = fns[0].loops[0]
    assert isinstance(h, ListLoopHelper)
    assert h.accs == ("s",)
    assert fns[0].body.kind == "loopcall"


def test_for_list_shadow(tmp_path):
    """An element-dependent delta gets a shadow spec-function."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    s = 0
    for x in xs:
        s += x
    return s
"""))
    h = fns[0].loops[0]
    assert h.shadows[0] is not None


def test_for_list_const_delta_no_shadow(tmp_path):
    """A const (`+= 1`) delta uses the closed form — no shadow."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    c = 0
    for x in xs:
        c += 1
    return c
"""))
    h = fns[0].loops[0]
    assert h.shadows[0] is None


def test_for_list_append_acc(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        out += [x * 2]
    return out
"""))
    h = fns[0].loops[0]
    assert h.acc_ops == ("++",)
    assert h.acc_tys[0].value == "list[int]"


def test_for_list_coupled_rejected(tmp_path):
    with pytest.raises(PyanttError, match="coupled"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    s = 0
    t = 0
    for x in xs:
        s += x
        t += s
    return t
"""))


def test_for_list_fold_acc(tmp_path):
    """`a = <expr reading a>` that is not an affine `a ⊕ d` spine is a
    general fold: `acc_ops` is ``"fold"``, `deltas` keeps the whole
    residual σ (which may read the acc itself), `shadows` stays None."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    p = 1
    for x in xs:
        p *= x
    return p
"""))
    h = fns[0].loops[0]
    assert h.acc_ops == ("fold",)
    assert h.shadows == (None,)
    assert h.deltas[0].kind == "binop" and h.deltas[0].value == "*"


def test_for_list_fold_min(tmp_path):
    """`m = min(m, x)` lowers to an `ite` reading `m` — a fold acc."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    m = 0
    for x in xs:
        m = min(m, x)
    return m
"""))
    h = fns[0].loops[0]
    assert h.acc_ops == ("fold",)
    assert h.deltas[0].kind == "ite"


def test_for_list_fold_prepend(tmp_path):
    """`out = [x] + out` (a prepend — acc not at spine head) is a fold,
    not a `++` accumulator."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        out = [x] + out
    return out
"""))
    h = fns[0].loops[0]
    assert h.acc_ops == ("fold",)
    assert h.acc_tys[0].value == "list[int]"


def test_for_list_fold_mixed_accs(tmp_path):
    """An affine acc and a fold acc coexist; each gets its own op."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    s = 0
    m = 0
    for x in xs:
        s += x
        m = min(m, x)
    return s
"""))
    h = fns[0].loops[0]
    assert h.accs == ("m", "s")
    assert h.acc_ops == ("fold", "+")
    assert h.shadows[0] is None
    assert h.shadows[1] is not None


def test_for_list_fold_coupled_rejected(tmp_path):
    """A fold residual may read only its own acc — another
    loop-carried var stays rejected."""
    with pytest.raises(PyanttError, match="coupled"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    s = 0
    m = 0
    for x in xs:
        s += x
        m = min(m, s)
    return m
"""))


def test_for_list_fold_type_change_rejected(tmp_path):
    with pytest.raises(PyanttError, match="must keep its type"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    m = 0
    for x in xs:
        m = [x] + [m]
    return m
"""))


def test_for_list_recomputed_var(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    v = 0
    for x in xs:
        v = x
    return v
"""))
    body = fns[0].body
    assert body.kind == "ite"
    assert body.children[2].kind == "getor"


# -- `match` on `list[T]` ----------------------------------------


def test_match_list_shape(tmp_path):
    """`match xs: case []: …; case [h, *t]: …` lowers to nested `ite`s
    over `len` tests; `t` binds to `drop (up 1) xs`."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    match xs:
        case []:
            return 0
        case [h, *t]:
            return h
        case _:
            return -1
"""))
    body = fns[0].body
    assert body.kind == "ite"
    # [] arm test: `len xs == 0`
    t0 = body.children[0]
    assert t0.kind == "cmp" and t0.value == "=="
    assert t0.children[0].kind == "len"
    # cons arm test: `len xs >= 1`
    inner = body.children[2]
    assert inner.kind == "ite"
    t1 = inner.children[0]
    assert t1.kind == "cmp" and t1.value == ">="
    # `h` renders as `getor xs 0 <dead>`
    h_expr = inner.children[1]
    assert h_expr.kind == "getor" and h_expr.children[1].value == 0


def test_match_list_rest_binds_drop(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    match xs:
        case [h, *t]:
            return t
        case _:
            return xs
"""))
    body = fns[0].body
    assert body.kind == "ite"
    t_arm = body.children[1]
    assert t_arm.kind == "drop"
    assert t_arm.children[0].kind == "var" and t_arm.children[0].value == "xs"
    assert t_arm.children[1].value == 1


def test_match_list_fixed_width(tmp_path):
    """`case [x, y]` (no star) tests `len == 2` and binds via getor."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    match xs:
        case [a, b]:
            return a + b
        case _:
            return 0
"""))
    body = fns[0].body
    assert body.children[0].value == "=="
    assert body.children[0].children[1].value == 2


def test_match_arm_scoped_names(tmp_path):
    """A name bound only inside an arm is not visible after the match."""
    with pytest.raises(PyanttError):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    match xs:
        case [h, *t]:
            y = h
        case _:
            pass
    return y
"""))


def test_match_merged_assign(tmp_path):
    """A name assigned on every arm merges through the `ite`s."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    match xs:
        case []:
            y = 0
        case [h, *t]:
            y = h
        case _:
            y = -1
    return y
"""))
    body = fns[0].body
    assert body.kind == "ite"


def test_match_nonlist_rejected(tmp_path):
    with pytest.raises(PyanttError, match="list"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int) -> int:
    match n:
        case _:
            return 0
"""))


def test_match_guard_rejected(tmp_path):
    with pytest.raises(PyanttError, match="guards"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    match xs:
        case [h, *t] if h > 0:
            return h
        case _:
            return 0
"""))


def test_match_unreachable_case_rejected(tmp_path):
    with pytest.raises(PyanttError, match="unreachable"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    match xs:
        case _:
            return 0
        case []:
            return 1
"""))


def test_match_pattern_rejected(tmp_path):
    with pytest.raises(PyanttError, match="pattern"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    match xs:
        case 0:
            return 0
        case _:
            return 1
"""))


def test_match_all_arms_return(tmp_path):
    """An exhaustive all-return `match` contributes an `ite` of terms
    and rejects trailing statements."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    match xs:
        case []:
            return 0
        case _:
            return 1
"""))
    body = fns[0].body
    assert body.kind == "ite"
    assert body.children[1].value == 0 and body.children[2].value == 1

    with pytest.raises(PyanttError, match="unreachable"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    match xs:
        case []:
            return 0
        case _:
            return 1
    return 2
"""))


# -- list slicing ----------------------------------------------------


def test_body_slice_lowers_to_take_drop(tmp_path):
    """`xs[:k]` -> `take`, `xs[k:]` -> `drop`, `xs[a:b]` -> `take (b-a)
    (drop a)` — each node marked `("slice", lo, hi)` for the up-clamp
    delta warning."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int], a: int, b: int) -> list[int]:
    left = xs[:b]
    right = xs[a:]
    mid = xs[a:b]
    return left + right + mid
"""))
    takes_drops = []

    def collect(e):
        if e.kind in ("take", "drop"):
            takes_drops.append(e)
        for c in e.children:
            collect(c)

    collect(fns[0].body)
    kinds = sorted(e.kind for e in takes_drops)
    # take(xs[:b]), drop(xs[a:]), take+drop(xs[a:b] — the inner `drop`
    # carries no marker, only the user-written outer node does)
    assert kinds == ["drop", "drop", "take", "take"]
    marked = [e for e in takes_drops if isinstance(e.value, tuple)]
    assert len(marked) == 3 and all(e.value[0] == "slice" for e in marked)
    # the `xs[a:b]` take's count is `b - a` over `drop a xs`
    mid_take = next(
        e for e in takes_drops
        if e.kind == "take" and e.children[0].kind == "drop"
    )
    assert mid_take.children[1].kind == "binop"
    assert mid_take.children[1].value == "-"


def test_body_slice_full_copy(tmp_path):
    """`xs[:]` lowers to `xs` itself — no take/drop node."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    return xs[:]
"""))
    assert fns[0].body.kind == "var"


def test_body_slice_on_str(tmp_path):
    """`str`/`bytes` slice like lists (they are `list`-sorted)."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(s: str, b: bytes) -> str:
    t = b[:2]
    return s[1:]
"""))
    drops = []

    def collect(e):
        if e.kind == "drop":
            drops.append(e)
        for c in e.children:
            collect(c)

    collect(fns[0].body)
    assert drops and drops[0].children[0].value == "s"


def test_body_slice_rejects_step(tmp_path):
    with pytest.raises(PyanttError, match="steps"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    return xs[::2]
"""))


def test_body_slice_rejects_negative_literal(tmp_path):
    for bad in ("xs[-1:]", "xs[:-1]", "xs[-3:-1]"):
        with pytest.raises(PyanttError, match="negative slice"):
            parse_file(write(tmp_path, f"""
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    return {bad}
"""))


def test_body_index_still_rejected(tmp_path):
    """Plain `xs[i]` (non-slice) stays a contract-only proposition."""
    with pytest.raises(PyanttError):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int], i: int) -> int:
    return xs[i]
"""))


def test_body_slice_nonlistish_rejected(tmp_path):
    with pytest.raises(PyanttError):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    return x[1:]
"""))


def test_body_slice_bound_must_be_int(tmp_path):
    with pytest.raises(PyanttError, match="int"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int], s: str) -> list[int]:
    return xs[:s]
"""))


def test_contract_slice(tmp_path):
    """`v.xs[a:b]`/`v.xs[:b]`/`v.xs[a:]` in contract clauses lower to the
    same take/drop nodes."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    pa.ensures(
        v.result[:2] == v.xs[:2],
        v.result[1:] == v.xs[1:],
        v.result[1:3] == v.xs[1:3],
    ),
)
def f(xs: list[int]) -> list[int]:
    return xs
"""))
    kinds = []

    def collect(e):
        if e.kind in ("take", "drop"):
            kinds.append(e.kind)
        for c in e.children:
            collect(c)

    for ens in fns[0].ensures:
        collect(ens)
    # [:2] -> take; [1:] -> drop; [1:3] -> take + drop, each side
    assert sorted(kinds) == ["drop"] * 4 + ["take"] * 4


def test_contract_slice_rejects_negative(tmp_path):
    with pytest.raises(PyanttError, match="negative slice"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=v.xs[-1:] == v.xs)
def f(xs: list[int]) -> bool:
    return True
"""))


def test_nested_match_two_lists(tmp_path):
    """Two-list traversal: `match a` / `match b` nesting — the merge
    pattern — compiles to nested `ite`s."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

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
"""))
    fn = fns[0]
    assert fn.body.kind == "ite"
    sites = []

    def calls(e):
        if e.kind == "call":
            sites.append(e)
        for c in e.children:
            calls(c)

    calls(fn.body)
    assert len(sites) == 2


def test_grind_steps_scaled_by_ite_count(tmp_path):
    """`grind (…)` gets a ` steps N` suffix when the goal trees carry
    ≥2 `ite`s — nested `match` overflows grind's 4M default."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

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
"""))
    files = backend.render_project(fns, antt_home="/tmp/antt")
    antt = files["src/example.antt"]
    assert "merge_rec_spec (suc k) a b = first_of" in antt
    suc = next(l for l in antt.splitlines() if l.startswith("merge_rec_spec (suc k)"))
    assert " steps 9000000" in suc


def test_grind_steps_unscaled_below_two_ites(tmp_path):
    """Bodies under 2 `ite`s keep the default 4M budget — no suffix."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.x)
def f(x: int) -> int:
    return x
"""))
    files = backend.render_project(fns, antt_home="/tmp/antt")
    antt = files["src/example.antt"]
    assert " steps " not in antt


# -- append / comprehensions / raise ----------------------------


def test_append_statement(tmp_path):
    """`xs.append(v)` is sugar for `xs = xs + [v]`."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    xs.append(4)
    return xs
"""))
    body = fns[0].body
    assert body.kind == "append"
    assert body.children[1].kind == "list" and len(body.children[1].children) == 1


def test_append_in_list_for(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        out.append(x * 2)
    return out
"""))
    h = fns[0].loops[0]
    assert h.accs == ("out",)
    assert h.acc_ops == ("++",)
    assert h.acc_tys[0].value == "list[int]"
    assert h.shadows[0] is not None


def test_append_elem_singleton_no_shadow(tmp_path):
    """`out.append(x)` is the `[x]`-singleton delta — no shadow, spec
    `out ++ xs` directly."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        out.append(x)
    return out
"""))
    h = fns[0].loops[0]
    assert h.acc_ops == ("++",)
    assert h.shadows[0] is None


def test_append_under_if_is_conditional_delta(tmp_path):
    """`if p: out.append(x)` lowers to the `ite`-guarded `++` delta."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        if x > 0:
            out.append(x)
    return out
"""))
    h = fns[0].loops[0]
    assert h.acc_ops == ("++",)
    d = h.deltas[0]
    assert d.kind == "ite" and d.sort is Sort.LIST
    assert d.children[1].kind == "list" and d.children[2].kind == "list"


def test_append_under_if_else(tmp_path):
    """Both branches may append — each is guarded by its polarity."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        if x > 0:
            out.append(x)
        else:
            out.append(0 - x)
    return out
"""))
    h = fns[0].loops[0]
    d = h.deltas[0]
    # appended delta = `ite p [x] [] ++ ite ¬p [-x] []`
    assert d.kind == "append"
    assert d.children[0].kind == "ite"
    assert d.children[0].children[0].kind == "cmp"
    assert d.children[1].kind == "ite"
    assert d.children[1].children[0].kind == "not"


def test_append_in_range_for_rejected(tmp_path):
    with pytest.raises(PyanttError, match="for x in xs"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int) -> list[int]:
    out = []
    for i in range(n):
        out.append(i)
    return out
"""))


def test_append_non_list_rejected(tmp_path):
    with pytest.raises(PyanttError, match="needs a list target"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(s: int) -> int:
    s.append(3)
    return s
"""))


def test_append_unbound_rejected(tmp_path):
    with pytest.raises(PyanttError, match="not bound before the loop"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    for x in xs:
        missing.append(x)
    return xs
"""))


def test_append_on_loop_var_rejected(tmp_path):
    with pytest.raises(PyanttError, match="assignment to the loop variable"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        x.append(1)
    return out
"""))


def test_append_coupled_rejected(tmp_path):
    """An append whose element reads another accumulator is coupled."""
    with pytest.raises(PyanttError, match="coupled"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    out = []
    s = 0
    for x in xs:
        s += x
        out.append(s)
    return out
"""))


def test_append_if_non_append_rejected(tmp_path):
    """`if`s inside `for` may only guard append calls."""
    with pytest.raises(PyanttError, match="only `<list>.append"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        if x > 0:
            len(xs)
    return out
"""))


def test_bare_expr_statement_rejected(tmp_path):
    with pytest.raises(PyanttError, match="only `<list>.append"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    xs.extend([1])
    return xs
"""))


def test_list_comp_is_for_plus_append(tmp_path):
    """`[e for x in xs]` desugars to a generated acc + `for` + append."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    return [x * 2 for x in xs]
"""))
    h = fns[0].loops[0]
    assert isinstance(h, ListLoopHelper)
    assert h.acc_ops == ("++",)
    assert h.acc_tys[0].value == "list[int]"
    assert fns[0].body.kind == "loopcall"


def test_list_comp_identity(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    return [x for x in xs]
"""))
    h = fns[0].loops[0]
    assert h.shadows[0] is None  # `[x]`-singleton: spec `a ++ xs`


def test_list_comp_filter(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    return [x for x in xs if x > 0]
"""))
    h = fns[0].loops[0]
    assert h.deltas[0].kind == "ite"


def test_list_comp_multi_if(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    return [x for x in xs if x > 0 if x < 10]
"""))
    h = fns[0].loops[0]
    d = h.deltas[0]
    assert d.kind == "ite" and d.children[0].kind == "binop"
    assert d.children[0].value == "&&"


def test_list_comp_var_scoped(tmp_path):
    """Comprehension targets don't leak — Python scoping."""
    with pytest.raises(PyanttError, match="scoped to its loop"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    ys = [x for x in xs]
    return x
"""))


def test_list_comp_var_shadows_outer(tmp_path):
    """A comp target may shadow an outer name — the binding survives."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int, xs: list[int]) -> int:
    ys = [x for x in xs]
    return x + 1
"""))
    assert fns[0].body.kind == "binop"  # `x + 1` — the outer `x`


def test_list_comp_range_iter_rejected(tmp_path):
    with pytest.raises(PyanttError, match="`range"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int) -> list[int]:
    return [i for i in range(n)]
"""))


def test_list_comp_multi_generator_rejected(tmp_path):
    with pytest.raises(PyanttError, match="multiple `for`"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int], ys: list[int]) -> list[int]:
    return [x + y for x in xs for y in ys]
"""))


def test_set_comp_rejected(tmp_path):
    with pytest.raises(PyanttError, match="set comprehensions"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    return {x for x in xs}
"""))


def test_dict_comp_rejected(tmp_path):
    with pytest.raises(PyanttError, match="dict comprehensions"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    return len({x: x for x in xs})
"""))


def test_raise_lowers_to_none(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(s: int) -> int | None:
    if s < 0:
        raise ValueError
    return s
"""))
    body = fns[0].body
    assert body.kind == "ite" and body.sort is Sort.OPTION
    assert body.children[1].kind == "none"
    assert body.children[1].ty == Ty.option(Ty.INT)
    assert body.children[2].kind == "some"


def test_raise_terminal(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(s: int) -> int | None:
    raise ValueError
"""))
    assert fns[0].body.kind == "none"


def test_raise_non_option_rejected(tmp_path):
    with pytest.raises(PyanttError, match="only supported in functions returning"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(s: int) -> int:
    if s < 0:
        raise ValueError
    return s
"""))


def test_raise_in_for_rejected(tmp_path):
    with pytest.raises(PyanttError, match="unsupported inside `for`: Raise"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int | None:
    for x in xs:
        raise ValueError
    return 0
"""))


def test_contract_pa_len(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.len(pa.var.result) == pa.len(pa.var.xs))
def f(xs: list[int]) -> list[int]:
    return xs
"""))
    ens = fns[0].ensures[0]
    assert ens.kind == "cmp"
    assert ens.children[0].kind == "len" and ens.children[0].sort is Sort.INT


def test_contract_list_subscript(tmp_path):
    """`v.xs[i] == v` -> `get_elem? xs (up i) ≡ some v`."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.xs[0] == pa.var.xs[0])
def f(xs: list[int]) -> list[int]:
    return xs
"""))
    cmp_node = fns[0].ensures[0]
    assert cmp_node.kind == "cmp" and cmp_node.value == "=="
    left, right = cmp_node.children
    assert left.kind == "getelem" and left.sort is Sort.OPTION
    assert right.kind == "getelem"


def test_contract_list_subscript_wrap(tmp_path):
    """The plain side of `xs[i] == v` is `some`-wrapped."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.xs[0] == 5)
def f(xs: list[int]) -> list[int]:
    return xs
"""))
    cmp_node = fns[0].ensures[0]
    right = cmp_node.children[1]
    assert right.kind == "some" and right.children[0].value == 5


def test_contract_list_literal(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == [1, 2])
def f() -> list[int]:
    return [1, 2]
"""))
    cmp_node = fns[0].ensures[0]
    assert cmp_node.children[1].kind == "list"


def test_list_render_smoke(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.xs[0] == 5)
def f(xs: list[int]) -> int:
    s = 0
    for x in xs:
        s += x
    return s
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "List ℤ" in antt
    assert "length" in antt
    assert "get_elem?" in antt
    assert "++" in antt or "∷" in antt
    assert "some" in antt


def test_list_shadow_scaffolding_int(tmp_path):
    """An element-dependent int delta emits the shadow's induction
    scaffolding — a proved `E_fold` (foldr characterization) and a proved
    conditional `E_nonneg` property decl."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    s = 0
    for x in xs:
        s += x * x
    return s
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "f_s : List ℤ → ℤ" in antt
    assert (
        "f_s_fold : (xs : List ℤ) → "
        "(f_s xs ≡ foldr (λ x a. (x * x) + a) 𝟘 xs)"
    ) in antt
    assert "f_s_fold []  = refl" in antt
    assert (
        "f_s_fold (x ∷ rest)  = omega (linear, f_s_fold rest)"
        in antt
    )
    assert (
        "f_s_nonneg : (xs : List ℤ) → "
        "(h : ((x : ℤ) → 𝟘 ≤ (x * x))) → (𝟘 ≤ f_s xs)"
    ) in antt
    assert (
        "f_s_nonneg (x ∷ rest)  h = "
        "omega (linear, h x, f_s_nonneg rest  h)"
    ) in antt
    assert "?f_s_nonneg" not in antt


def test_list_shadow_scaffolding_list_acc(tmp_path):
    """A `++` shadow gets `E_fold` plus the conditional `E_length`
    singleton-delta lemma."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    out = []
    for x in xs:
        out += [x * x]
    return out
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "f_out_fold" in antt
    assert "grind (append_assoc, f_out_fold rest)" in antt
    assert "f_out_length" in antt
    assert "(of_nat (length (f_out xs)) ≡ of_nat (length (xs)))" in antt


def test_list_shadow_scaffolding_holes(tmp_path):
    """`--holes` emit leaves the scaffolding's clause proofs as `?`s for
    the manual channel."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    s = 0
    for x in xs:
        s += x * x
    return s
"""))
    antt = backend.render_project(
        fns, antt_home="/tmp/antt", holes=True
    )["src/example.antt"]
    assert "?f_s_fold_base" in antt
    assert "?f_s_nonneg_base" in antt
    assert "?f_s_nonneg_step" in antt


def test_list_shadow_source_derived_names(tmp_path):
    """Generated decls are named from source identifiers: the helper is
    `<fn>_loop_<elem-var>`, each shadow `<fn>_<acc>`, and the
    complementary `if`/`else` append shadows get `E_lenle` bounds and
    one `<fn>_lensum` complementarity decl; the owner spec's proof
    receives the facts as injected `en` lets."""
    fns = parse_file(write(tmp_path, """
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
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "f_loop_y : List ℤ → List ℤ → List ℤ → (List ℤ × List ℤ)" in antt
    assert "f_lo : List ℤ → List ℤ" in antt
    assert "f_hi : List ℤ → List ℤ" in antt
    assert (
        "f_lo_lenle : (xs : List ℤ) → "
        "(of_nat (length (f_lo xs)) ≤ of_nat (length (xs)))"
    ) in antt
    assert "f_hi_lenle" in antt
    assert (
        "f_lensum : (xs : List ℤ) → "
        "((of_nat (length (f_hi xs)) + of_nat (length (f_lo xs))) "
        "≡ of_nat (length (xs)))"
    ) in antt
    # spec proof gets the facts as lets after the helper's `en` let
    assert "let en2 : ((of_nat (length (f_hi xs)) ≤ of_nat (length (xs)))) = f_hi_lenle xs" in antt
    assert "let en3 : ((of_nat (length (f_lo xs)) ≤ of_nat (length (xs)))) = f_lo_lenle xs" in antt
    assert "= f_lensum xs in" in antt


def test_list_shadow_elems_holes(tmp_path):
    """Under `--holes`, filtered list shadows get `E_elems` — the
    pointwise guard fact `∀ i < len E. guard(E[i])` — as `?`-fill
    clause proofs (the cascade can't do ∀-headed spine induction, so
    no proved form is emitted)."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(xs: list[int]) -> list[int]:
    lo: list[int] = []
    for y in xs:
        if y <= 0:
            lo.append(y)
    return lo
"""))
    antt = backend.render_project(
        fns, antt_home="/tmp/antt", holes=True
    )["src/example.antt"]
    assert "f_lo_elems : (xs : List ℤ)" in antt
    assert "(lget_or (f_lo xs) (up (i)) (𝟘) ≤ 𝟘)" in antt
    assert "?f_lo_elems_base" in antt
    assert "?f_lo_elems_step" in antt
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "f_lo_elems" not in antt


def test_list_lemma_clause_proof(tmp_path):
    """A @pa.lemma over a list param gets a spine-induction proof —
    `[]`/`∷` clauses with the IH in the step's tactic entries."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.lemma
def len_nonneg(xs: list[int], k: int):
    return pa.len(v.xs) >= 0

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    return 0
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "pub len_nonneg_proof : (xs : List ℤ) → (k : ℤ) → len_nonneg xs k" in antt
    assert "len_nonneg_proof [] k = first_of" in antt
    assert (
        "len_nonneg_proof (x ∷ rest) k = first_of ("
        "omega (linear, lengths, len_nonneg_proof rest k), "
        "grind (linear, lengths, len_nonneg_proof rest k))"
    ) in antt


def test_list_lemma_forall_body_no_ih(tmp_path):
    """A `forall`-bodied list lemma still gets the clause skeleton but no
    IH entry — grind would instantiate the ∀-typed IH unboundedly."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.lemma
def sq_nonneg(xs: list[int]):
    return all(v.xs[i] * v.xs[i] >= 0 for i in pa.range(pa.len(v.xs)))

@pa.contract(ensures=True)
def f(xs: list[int]) -> int:
    return 0
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "sq_nonneg_proof [] = first_of" in antt
    assert "sq_nonneg_proof (x ∷ rest) = first_of" in antt
    assert "sq_nonneg_proof rest" not in antt


# -- bounded quantification: all(... for i in pa.range(...)) ------------------


def test_forall_parses_range_domain(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(v.xs[i] >= 0 for i in pa.range(pa.len(v.xs))))
def f(xs: list[int]) -> int:
    return 0
"""))
    q = fns[0].ensures[0]
    assert q.kind == "forall" and q.sort is Sort.PROP and q.value == "i"
    lo, hi, body = q.children
    assert lo.kind == "const" and lo.value == 0
    assert hi.kind == "len"
    assert body.kind == "cmp" and body.value == ">="
    # `xs[i]` under the bound index reads the element payload, not `get_elem?`
    elem = body.children[0]
    assert elem.kind == "getor" and elem.sort is Sort.INT
    assert elem.children[1].kind == "var" and elem.children[1].value == "i"


def test_forall_bounded_index_offset(tmp_path):
    """`xs[i + k]` / `xs[i - k]` / `xs[k + i]` under a bound `i` read the
    `get_or` payload with the offset index — the adjacent-pair sortedness
    shape (`xs[i] <= xs[i + 1]`)."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(v.xs[i] <= v.xs[i + 1] for i in pa.range(pa.len(v.xs) - 1)))
def f(xs: list[int]) -> list[int]:
    return xs
"""))
    q = fns[0].ensures[0]
    body = q.children[2]
    left, right = body.children
    assert left.kind == "getor" and left.children[1].kind == "var"
    idx = right.children[1]
    assert right.kind == "getor" and idx.kind == "binop" and idx.value == "+"
    assert idx.children[0].kind == "var" and idx.children[0].value == "i"
    assert idx.children[1].kind == "const" and idx.children[1].value == 1


def test_forall_bounded_index_minus_and_leading_const(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(
    v.xs[i - 1] <= v.xs[1 + i]
    for i in pa.range(1, pa.len(v.xs) - 1)
))
def f(xs: list[int]) -> list[int]:
    return xs
"""))
    body = fns[0].ensures[0].children[2]
    left, right = body.children
    assert left.kind == "getor" and left.children[1].value == "-"
    assert right.kind == "getor" and right.children[1].value == "+"
    assert right.children[1].children[0].kind == "const"


def test_forall_complex_index_rejected(tmp_path):
    """A bound name under any other index shape is a loud error, not a
    silent `get_elem?`."""
    with pytest.raises(PyanttError, match="a bound index"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(v.xs[i * 2] >= 0 for i in pa.range(3)))
def f(xs: list[int]) -> int:
    return 0
"""))


def test_forall_mixed_index_rejected(tmp_path):
    with pytest.raises(PyanttError, match="a bound index"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(v.xs[i + v.j] >= 0 for i in pa.range(3)))
def f(xs: list[int], j: int) -> int:
    return 0
"""))


def test_forall_offset_index_render(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(v.xs[i] <= v.xs[i + 1] for i in pa.range(pa.len(v.xs) - 1)))
def f(xs: list[int]) -> list[int]:
    return xs
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "lget_or (xs) (up (i))" in antt
    assert "lget_or (xs) (up ((i + 𝟙)))" in antt


def test_unbound_offset_index_stays_option(tmp_path):
    """`xs[j + 1]` with a *parameter* `j` (no bound `i`) keeps the
    `get_elem?` Option shape — only bound indices get the payload."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.xs[pa.var.j + 1] == 5)
def f(xs: list[int], j: int) -> int:
    return 0
"""))
    sub = fns[0].ensures[0].children[0]
    assert sub.kind == "getelem" and sub.sort is Sort.OPTION


def test_forall_two_arg_range(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(v.xs[i] >= 0 for i in pa.range(1, pa.len(v.xs))))
def f(xs: list[int]) -> int:
    return 0
"""))
    q = fns[0].ensures[0]
    lo, hi, _ = q.children
    assert lo.kind == "const" and lo.value == 1
    assert hi.kind == "len"


def test_forall_pa_all_form(tmp_path):
    """`pa.all(<genexp>)` lowers the same way as bare `all(...)`."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=pa.all(v.xs[i] >= 0 for i in pa.range(3)))
def f(xs: list[int]) -> int:
    return 0
"""))
    q = fns[0].ensures[0]
    assert q.kind == "forall"
    assert q.children[1].kind == "const" and q.children[1].value == 3


def test_forall_element_form(tmp_path):
    """`all(P for x in xs)` desugars to `pa.range(0, len xs)` with `x`
    bound to the `get_or` payload."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(v.x >= 0 for v.x in v.xs))
def f(xs: list[int]) -> int:
    return 0
"""))
    q = fns[0].ensures[0]
    assert q.kind == "forall" and q.value == "x"
    lo, hi, body = q.children
    assert lo.kind == "const" and lo.value == 0
    assert hi.kind == "len"
    elem = body.children[0]
    assert elem.kind == "getor"
    assert elem.children[1].kind == "var" and elem.children[1].value == "x"


def test_forall_element_form_bare_target(tmp_path):
    """The element target may also be a bare name."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(x >= 0 for x in v.xs))
def f(xs: list[int]) -> int:
    return 0
"""))
    assert fns[0].ensures[0].kind == "forall"


def test_forall_in_requires(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    requires=all(v.xs[i] >= 0 for i in pa.range(pa.len(v.xs))),
    ensures=v.result == 0,
)
def f(xs: list[int]) -> int:
    return 0
"""))
    assert fns[0].requires[0].kind == "forall"


def test_forall_nested(tmp_path):
    """Enclosing bound variables stay usable inside a nested `all`."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=all(all(v.xs[i] >= j for j in pa.range(3)) for i in pa.range(pa.len(v.xs))),
)
def f(xs: list[int]) -> int:
    return 0
"""))
    outer = fns[0].ensures[0]
    assert outer.kind == "forall" and outer.value == "i"
    inner = outer.children[2]
    assert inner.kind == "forall" and inner.value == "j"


def test_forall_rejects_param_binder(tmp_path):
    with pytest.raises(PyanttError, match="fresh variable"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(v.xs[xs] >= 0 for xs in pa.range(3)))
def f(xs: list[int]) -> int:
    return 0
"""))


def test_forall_rejects_result_binder(tmp_path):
    with pytest.raises(PyanttError, match="result"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(result >= 0 for result in pa.range(3)))
def f(x: int) -> int:
    return 0
"""))


def test_forall_rejects_multiple_fors(tmp_path):
    with pytest.raises(PyanttError, match="exactly one `for` clause"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(i + j >= 0 for i in pa.range(3) for j in pa.range(3)))
def f(x: int) -> int:
    return 0
"""))


def test_forall_rejects_if_clause(tmp_path):
    with pytest.raises(PyanttError, match="`if` clauses"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(v.xs[i] >= 0 for i in pa.range(3) if i > 0))
def f(xs: list[int]) -> int:
    return 0
"""))


def test_forall_rejects_tuple_target(tmp_path):
    with pytest.raises(PyanttError, match="`for` target"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(a >= 0 for (a, b) in v.xs))
def f(xs: list[int]) -> int:
    return 0
"""))


def test_forall_rejects_step_and_extra_args(tmp_path):
    with pytest.raises(PyanttError, match="one or two arguments"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(v.xs[i] >= 0 for i in pa.range(0, 3, 1)))
def f(xs: list[int]) -> int:
    return 0
"""))


def test_forall_rejects_non_int_bound(tmp_path):
    with pytest.raises(PyanttError, match="bounds must be int"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(v.xs[i] >= 0 for i in pa.range(v.xs)))
def f(xs: list[int]) -> int:
    return 0
"""))


def test_forall_rejects_non_list_iter(tmp_path):
    with pytest.raises(PyanttError, match="`pa.range\\(\\.\\.\\.\\)` or a `list\\[T\\]`"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(i >= 0 for i in v.n))
def f(n: int) -> int:
    return 0
"""))


def test_forall_rejects_unknown_list_elem_ty(tmp_path):
    with pytest.raises(PyanttError, match="`list\\[T\\]`"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(x >= 0 for x in []))
def f(n: int) -> int:
    return 0
"""))


def test_forall_pa_range_outside_generator(tmp_path):
    with pytest.raises(PyanttError, match="only valid as the iterable"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=pa.range(3) == 3)
def f(n: int) -> int:
    return 0
"""))


def test_bare_genexp_rejected(tmp_path):
    with pytest.raises(PyanttError, match="only supported as the single argument"):
        parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=(v.xs[i] >= 0 for i in pa.range(3)))
def f(xs: list[int]) -> int:
    return 0
"""))


def test_any_genexp_rejected(tmp_path):
    for fn_ in ("any", "pa.any"):
        with pytest.raises(PyanttError, match="existential"):
            parse_file(write(tmp_path, f"""
import pyantt as pa

v = pa.var

@pa.contract(ensures={fn_}(v.xs[i] >= 0 for i in pa.range(3)))
def f(xs: list[int]) -> int:
    return 0
"""))


def test_forall_render_smoke(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(v.xs[i] >= 0 for i in pa.range(pa.len(v.xs))))
def f(xs: list[int]) -> int:
    return 0
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "(i : ℤ)" in antt
    assert "≤ i" in antt and "i <" in antt
    assert "lget_or" in antt and "up" in antt


def test_forall_result_under_binder(tmp_path):
    """`v.result` renders `f <params>` — the bound `i` must not leak in."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(v.result[i] == i for i in pa.range(pa.len(v.result))))
def f(n: int) -> list[int]:
    return []
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "of_nat (length (f n))" in antt
    assert "f n i" not in antt


def test_forall_binder_avoids_fn_name(tmp_path):
    """A binder named like the function must be renamed, not shadow it."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=all(v.result[f] == f for f in pa.range(pa.len(v.result))))
def f(n: int) -> list[int]:
    return []
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "(f_1 : ℤ)" in antt
    assert "(f : ℤ)" not in antt


# -- pa.antt: external .antt declaration references ---------------------------


def _spec_lib(tmp_path, name: str = "specs", decls: str = "-- specs\n"):
    """A hand-written .antt library next to the checked file."""
    lib = tmp_path / name
    (lib / "src").mkdir(parents=True)
    (lib / "antt-project.json").write_text(
        f'{{"name": "{name}", "src": "src"}}'
    )
    (lib / "src" / "Lib.antt").write_text("pub mod root\n")
    (lib / "src" / "root.antt").write_text(decls)
    return lib


def test_antt_ref_parses_in_requires_and_ensures(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=pa.antt("specs/src/root.antt", "root_pre")(pa.var.x, pa.var.y),
    ensures=pa.antt("specs/src/root.antt", "root_spec")(pa.var.x, pa.var.y, pa.var.result),
)
def f(x: int, y: int) -> int:
    return x
"""))
    fn = fns[0]
    req = fn.requires[0]
    assert req.kind == "anttref" and req.sort is Sort.PROP
    assert req.value.decl == "root_pre"
    assert req.value.path.endswith("specs/src/root.antt")
    assert len(req.children) == 2
    ens = fn.ensures[0]
    assert ens.kind == "anttref" and ens.value.decl == "root_spec"
    assert ens.children[2].kind == "result"


def test_antt_ref_inside_clause_calls(tmp_path):
    """`pa.antt(...)` applications are clause expressions — they work
    inside positional `pa.requires(...)`/`pa.ensures(...)` too."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(
    pa.ensures(pa.antt("s/x.antt", "p")(pa.var.result)),
)
def f(x: int) -> int:
    return x
"""))
    assert fns[0].ensures[0].kind == "anttref"


def test_antt_ref_result_forbidden_in_requires(tmp_path):
    with pytest.raises(PyanttError, match="result"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.antt("s/x.antt", "p")(pa.var.result))
def f(x: int) -> int:
    return x
"""))


def test_antt_ref_nonliteral_path_rejected(tmp_path):
    with pytest.raises(PyanttError, match="string literal"):
        parse_file(write(tmp_path, """
import pyantt as pa

PATH = "s/x.antt"

@pa.contract(ensures=pa.antt(PATH, "p")())
def f(x: int) -> int:
    return x
"""))


def test_antt_ref_nonliteral_decl_rejected(tmp_path):
    with pytest.raises(PyanttError, match="string literal"):
        parse_file(write(tmp_path, """
import pyantt as pa

DECL = "p"

@pa.contract(ensures=pa.antt("s/x.antt", DECL)())
def f(x: int) -> int:
    return x
"""))


def test_antt_ref_unapplied_rejected(tmp_path):
    with pytest.raises(PyanttError, match="apply it"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.antt("s/x.antt", "p"))
def f(x: int) -> int:
    return x
"""))


def test_antt_ref_bare_rejected(tmp_path):
    with pytest.raises(PyanttError, match="pa.antt"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.antt == pa.antt)
def f(x: int) -> int:
    return x
"""))


def test_antt_ref_arity_and_non_antt_path_rejected(tmp_path):
    with pytest.raises(PyanttError, match="two positional arguments"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.antt("s/x.antt")(pa.var.x))
def f(x: int) -> int:
    return x
"""))
    with pytest.raises(PyanttError, match=".antt"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.antt("s/x.lean", "p")(pa.var.x))
def f(x: int) -> int:
    return x
"""))


def test_antt_ref_in_value_position_rejected(tmp_path):
    """`pa.antt` yields a proposition — it can't feed an operator."""
    with pytest.raises(PyanttError, match="not int"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.antt("s/x.antt", "p")() + 1)
def f(x: int) -> int:
    return x
"""))


def test_antt_ref_render(tmp_path):
    lib = _spec_lib(tmp_path)
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=pa.antt("specs/src/root.antt", "root_pre")(pa.var.x),
    ensures=pa.antt("specs/src/root.antt", "root_spec")(pa.var.x, pa.var.result),
)
def f(x: int) -> int:
    return x + 1
"""))
    files = backend.render_project(fns, antt_home="/tmp/antt")
    antt = files["src/example.antt"]
    assert "from specs.root use root_pre, root_spec" in antt
    assert "(root_pre x)" in antt
    assert "(root_spec x (f x))" in antt
    assert "unfolding f root_pre root_spec" in antt
    import json
    mounts = json.loads(files["antt-project.json"])["mounts"]
    assert mounts["specs"] == str(lib.resolve())


def test_antt_ref_nested_module_name(tmp_path):
    lib = tmp_path / "specs"
    (lib / "src" / "a").mkdir(parents=True)
    (lib / "antt-project.json").write_text('{"name": "specs"}')
    (lib / "src" / "a" / "deep.antt").write_text("-- specs\n")
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.antt("specs/src/a/deep.antt", "p")(pa.var.x))
def f(x: int) -> int:
    return x
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "from specs.a.deep use p" in antt


def test_antt_ref_missing_file_rejected(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.antt("specs/src/nope.antt", "p")(pa.var.x))
def f(x: int) -> int:
    return x
"""))
    with pytest.raises(PyanttError, match="does not exist"):
        backend.render_project(fns, antt_home="/tmp/antt")


def test_antt_ref_outside_library_rejected(tmp_path):
    """A file with no governing `antt-project.json` is not a module."""
    specs = tmp_path / "specs"
    specs.mkdir()
    (specs / "root.antt").write_text("-- specs\n")
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.antt("specs/root.antt", "p")(pa.var.x))
def f(x: int) -> int:
    return x
"""))
    with pytest.raises(PyanttError, match="not inside an AnTT library"):
        backend.render_project(fns, antt_home="/tmp/antt")


def test_antt_ref_outside_src_rejected(tmp_path):
    lib = _spec_lib(tmp_path)
    (lib / "root.antt").write_text("-- specs\n")
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.antt("specs/root.antt", "p")(pa.var.x))
def f(x: int) -> int:
    return x
"""))
    with pytest.raises(PyanttError, match="source directory"):
        backend.render_project(fns, antt_home="/tmp/antt")


def test_antt_ref_as_renames_import(tmp_path):
    """`pa.antt(path, decl, as_="name")` imports the decl `as` the alias:
    the term, the `use` line and the `unfolding` entry all see the
    rename — how a colliding lib decl gets a distinct scope name."""
    _spec_lib(tmp_path)
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(
    ensures=pa.antt("specs/src/root.antt", "root_spec", as_="spec_ok")(pa.var.x, pa.var.result),
)
def f(x: int) -> int:
    return x + 1
"""))
    ref = fns[0].ensures[0].value
    assert ref.asname == "spec_ok"
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "from specs.root use root_spec as spec_ok" in antt
    assert "(spec_ok x (f x))" in antt
    assert "unfolding f spec_ok" in antt


def test_antt_ref_as_rejected(tmp_path):
    with pytest.raises(PyanttError, match="two positional arguments"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.antt("s/x.antt", "p", "q")(pa.var.x))
def f(x: int) -> int:
    return x
"""))
    with pytest.raises(PyanttError, match="two positional arguments"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.antt("s/x.antt", "p", rename="q")(pa.var.x))
def f(x: int) -> int:
    return x
"""))
    with pytest.raises(PyanttError, match="string literal"):
        parse_file(write(tmp_path, """
import pyantt as pa

ALIAS = "q"

@pa.contract(ensures=pa.antt("s/x.antt", "p", as_=ALIAS)(pa.var.x))
def f(x: int) -> int:
    return x
"""))
    with pytest.raises(PyanttError, match="plain identifier"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.antt("s/x.antt", "p", as_="a.b")(pa.var.x))
def f(x: int) -> int:
    return x
"""))


def test_antt_ref_as_matching_decl_is_noop(tmp_path):
    """`as_` equal to the decl name is a no-op, not `use p as p`."""
    _spec_lib(tmp_path)
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.antt("specs/src/root.antt", "p", as_="p")(pa.var.x))
def f(x: int) -> int:
    return x
"""))
    assert fns[0].ensures[0].value.asname is None


def test_unfolds_naming_ext_decl_deduped(tmp_path):
    """`unfolds=` naming an already-referenced `pa.antt` decl — bare or
    mount-qualified — is a no-op, not a second `unfolding` entry
    (which `antt` rejects: "named twice")."""
    _spec_lib(tmp_path)
    for u in ("root_spec", "specs.root.root_spec"):
        fns = parse_file(write(tmp_path, f"""
import pyantt as pa

@pa.contract(
    ensures=pa.antt("specs/src/root.antt", "root_spec")(pa.var.x, pa.var.result),
    unfolds=pa.unfolds("{u}"),
)
def f(x: int) -> int:
    return x + 1
"""))
        antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
        line = next(l for l in antt.splitlines() if l.startswith("unfolding"))
        assert line == "unfolding f root_spec"


def test_builtin_abs_ir(tmp_path):
    """`abs(x)` lowers to `0 <= x ? x : -x` (a `cond`)."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    return abs(x)
"""))
    body = fns[0].body
    assert body.kind == "ite"
    test, then, els = body.children
    assert test.kind == "cmp" and test.value == "<="
    assert test.children[0].kind == "const" and test.children[0].value == 0
    assert els.kind == "neg"


def test_builtin_min_max_ir(tmp_path):
    """`min`/`max` follow Python's strict-compare scan:
    `min(a, b)` is `b if b < a else a`; `max(a, b)` is `b if a < b else a`."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int, y: int) -> int:
    return min(x, y) + max(x, y)
"""))
    mn, mx = fns[0].body.children
    assert mn.kind == "ite" and mx.kind == "ite"
    mt, mthen, _ = mn.children
    assert mt.kind == "cmp" and mt.value == "<"
    assert mt.children[0].value == "y" and mthen.value == "y"
    xt, xthen, _ = mx.children
    assert xt.children[0].value == "x" and xthen.value == "y"


def test_builtin_min_nary_folds_left(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int, y: int, z: int) -> int:
    return min(x, y, z)
"""))
    outer = fns[0].body
    assert outer.kind == "ite"
    assert outer.children[1].value == "z"  # `min(min(x,y), z)`
    assert outer.children[2].kind == "ite"


def test_builtin_consts_fold(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    return abs(-4) + min(2, 3) + max(2, 3)
"""))
    inner, outer = fns[0].body.children  # (abs(-4) + min(2,3)) + max(2,3)
    assert outer.kind == "const" and outer.value == 3
    assert [c.value for c in inner.children] == [4, 2]


def test_builtin_floats(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: float) -> float:
    return abs(x) + min(x, 2)
"""))
    mn = fns[0].body.children[1]
    assert mn.sort is Sort.FLOAT
    # `min(x, 2)` — the int literal promotes and `2.0 < x ? 2.0 : x`
    assert mn.children[0].children[0].kind == "const"
    assert mn.children[0].children[0].value == 2.0


def test_builtin_rejections(tmp_path):
    for src, msg in (
        ("return abs()", "exactly one argument"),
        ("return abs(x, 1)", "exactly one argument"),
        ("return min(x)", "at least two"),
        ("return min(x, True)", "requires int, float or Fraction"),
        ("return abs(x > 0)", "requires an int, float or Fraction"),
    ):
        with pytest.raises(PyanttError, match=msg):
            parse_file(write(tmp_path, f"""
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    {src}
"""))


def test_contract_pa_minmax_abs(tmp_path):
    """`pa.abs`/`pa.min`/`pa.max` are value-level contract expressions."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=(v.result == pa.abs(v.x), v.result >= pa.min(v.x, 0)),
)
def f(x: int) -> int:
    return abs(x)
"""))
    eq = fns[0].ensures[0]
    assert eq.kind == "cmp" and eq.children[1].kind == "ite"
    ge = fns[0].ensures[1]
    assert ge.kind == "cmp" and ge.children[1].kind == "ite"


def test_contract_pa_min_arity(tmp_path):
    with pytest.raises(PyanttError, match="at least two"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= pa.min(pa.var.x))
def f(x: int) -> int:
    return x
"""))


def test_contract_pa_sum_int_lowers(tmp_path):
    """`pa.sum` over `list[int]` lowers to an `lfold` — the `foldr`
    direction the generated `E` shadow's characterization proves."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=v.result == pa.sum(v.xs))
def total(xs: list[int]) -> int:
    s = 0
    for x in xs:
        s += x
    return s
"""))
    eq = fns[0].ensures[0]
    assert eq.kind == "cmp"
    rhs = eq.children[1]
    assert rhs.kind == "lfold" and rhs.value == "r"
    assert rhs.sort is Sort.INT and rhs.ty is Ty.INT
    src, init, step = rhs.children
    assert src.kind == "var" and src.value == "xs"
    assert init.kind == "const" and init.value == 0
    assert step.kind == "binop" and step.value == "+"


def test_contract_pa_sum_fraction_lowers(tmp_path):
    """`pa.sum` over `list[Fraction]` lowers to `foldl` — a ℚ acc is a
    general `F` fold, whose characterization is a `foldl`."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa
from fractions import Fraction

v = pa.var

@pa.contract(ensures=v.result == pa.sum(v.xs))
def total(xs: list[Fraction]) -> Fraction:
    s = Fraction(0)
    for x in xs:
        s += x
    return s
"""))
    rhs = fns[0].ensures[0].children[1]
    assert rhs.kind == "lfold" and rhs.value == "l"
    assert rhs.sort is Sort.RAT
    _, init, step = rhs.children
    assert init.kind == "ofint"
    assert step.kind == "binop" and step.value == "+"


def test_contract_pa_sum_non_list_rejected(tmp_path):
    with pytest.raises(PyanttError, match="list"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.sum(pa.var.x))
def f(x: int) -> int:
    return x
"""))


def test_contract_pa_sum_elem_sort_rejected(tmp_path):
    with pytest.raises(PyanttError, match="pa.sum.*support"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.sum(pa.var.xs))
def f(xs: list[float]) -> float:
    s = 0.0
    for x in xs:
        s += x
    return s
"""))


def test_contract_pa_sum_arity_rejected(tmp_path):
    with pytest.raises(PyanttError, match="exactly one"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.sum())
def f(xs: list[int]) -> int:
    return 0
"""))


def test_assert_emits_decl(tmp_path):
    """`assert` produces an `f_assert_i` decl with requires in scope."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(pa.requires(v.x > 0), ensures=True)
def f(x: int) -> int:
    assert x != 0
    return x
"""))
    fn = fns[0]
    assert len(fn.asserts) == 1
    cond, path = fn.asserts[0]
    assert cond.kind == "cmp" and cond.value == "!=" and path == ()
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "f_assert_1 : (x : ℤ) → ((𝟘 < x)) → ¬ (x ≡ 𝟘)" in antt
    assert "f_assert_1 x h = first_of (omega (linear), grind (linear))" in antt


def test_assert_if_path_conditions(tmp_path):
    """Asserts inside `if` branches record the branch's polarity; asserts
    after an early return record the opposite polarity."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=True)
def f(x: int) -> int:
    if x > 0:
        assert x != 0
    if x < 0:
        return -x
    assert x >= 0
    return x
"""))
    fn = fns[0]
    assert len(fn.asserts) == 2
    (_, path1), (_, path2) = fn.asserts
    assert len(path1) == 1 and path1[0][1] is True   # under `x > 0`
    # `if x < 0: return -x` — the continuation runs under `¬(x < 0)`
    assert len(path2) == 1 and path2[0][1] is False
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "f_assert_1" in antt and "f_assert_2" in antt
    assert "((𝟘 < x)) → ¬ (x ≡ 𝟘)" in antt  # assert_1 under x > 0
    # assert_2 under `not (x < 0)` — normalized to `(𝟘 ≤ x)`
    assert "((𝟘 ≤ x)) → (𝟘 ≤ x)" in antt


def test_assert_cond_with_call(tmp_path):
    """An assert whose condition calls a contract function instantiates
    the callee's spec as a tactic entry."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(pa.requires(v.x >= 0), ensures=v.result >= 0)
def pos(x: int) -> int:
    return x + 1

@pa.contract(ensures=True)
def f(x: int) -> int:
    y = pos(x)
    assert y > 0
    return y
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "pos_spec x" in antt


def test_assert_module_level_rejected(tmp_path):
    with pytest.raises(PyanttError, match="`assert` is only supported"):
        parse_file(write(tmp_path, """
import pyantt as pa

assert True

@pa.contract(ensures=True)
def f(x: int) -> int:
    return x
"""))


def test_assert_in_for_rejected(tmp_path):
    with pytest.raises(PyanttError, match="`assert` inside `for`"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int) -> int:
    s = 0
    for i in range(n):
        assert i >= 0
        s += i
    return s
"""))


def test_assert_in_recursive_fn(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(pa.requires(v.n >= 0), ensures=v.result >= 0, decreases=v.n)
def countdown(n: int) -> int:
    if n == 0:
        return 0
    m = countdown(n - 1)
    assert m >= 0
    return m
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    # the assert decl uses the public spec as a tactic entry, and the
    # early-return continuation records `¬(n ≡ 𝟘)` as a path premise
    assert "countdown_assert_1" in antt
    assert "countdown_spec (n - 𝟙)" in antt
    assert "¬ (n ≡ 𝟘)" in antt


def test_eq_decider_option_of_tuple(tmp_path):
    """`Optional[tuple]` equality recurses: `isnone` shape checks, then a
    componentwise decider on the `get_or` payloads."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(a: tuple[int, int] | None, b: tuple[int, int] | None) -> bool:
    return a == b
"""))
    test = fns[0].body
    assert test.kind == "binop" and test.value == "||"
    pay = test.children[1].children[1].children[1]
    assert pay.kind == "binop" and pay.value == "&&"
    assert pay.children[0].kind == "cmp"
    assert pay.children[0].children[0].kind == "proj"


def test_eq_decider_option_of_list_rejected(tmp_path):
    """`Optional[list[int]] ==` recurses into the payload decider, which
    rejects lists (no per-element decider)."""
    with pytest.raises(PyanttError, match="== / != on lists"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(a: list[int] | None, b: list[int] | None) -> bool:
    return a == b
"""))


# --- @pa.spec / @pa.lemma / tactics= ------------------------------

from pyantt.ir import SpecDecl


def test_pa_spec_decl(tmp_path):
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.spec
def nonneg(x: int):
    return pa.var.x >= 0
"""))
    assert len(decls) == 1
    d = decls[0]
    assert isinstance(d, SpecDecl)
    assert d.kind == "spec" and d.name == "nonneg"
    assert len(d.params) == 1 and d.params[0].ty.value == "int"
    assert d.body.sort is Sort.PROP


def test_pa_spec_application(tmp_path):
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.spec
def nonneg(x: int):
    return pa.var.x >= 0

@pa.contract(requires=nonneg(pa.var.x), ensures=nonneg(pa.var.result))
def f(x: int) -> int:
    return x + 1
"""))
    fn = next(d for d in decls if not isinstance(d, SpecDecl))
    assert fn.requires[0].kind == "specref" and fn.requires[0].value == CalleeRef("example", "nonneg")
    assert fn.ensures[0].kind == "specref" and fn.ensures[0].value == CalleeRef("example", "nonneg")


def test_pa_spec_forward_reference(tmp_path):
    """A spec defined after the contract still resolves (AST-interpreted,
    never executed — like contract function calls)."""
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(requires=nonneg(pa.var.x), ensures=True)
def f(x: int) -> int:
    return x

@pa.spec
def nonneg(x: int):
    return pa.var.x >= 0
"""))
    fn = next(d for d in decls if not isinstance(d, SpecDecl))
    assert fn.requires[0].kind == "specref"


def test_pa_spec_call_inside_spec(tmp_path):
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.spec
def pos(x: int):
    return pa.var.x > 0

@pa.spec
def big_pos(x: int):
    return pos(pa.var.x) and pa.var.x > 100
"""))
    specs = [d for d in decls if isinstance(d, SpecDecl)]
    assert len(specs) == 2
    assert specs[1].deps == (CalleeRef("example", "pos"),)
    assert specs[1].body.children[0].kind == "specref"


def test_pa_spec_result_rejected(tmp_path):
    with pytest.raises(PyanttError, match="no meaning inside @pa.spec"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.spec
def s(x: int):
    return pa.var.result > 0
"""))


def test_pa_spec_non_prop_rejected(tmp_path):
    with pytest.raises(PyanttError, match="expected a proposition"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.spec
def s(x: int):
    return pa.var.x + 1
"""))


def test_pa_spec_multi_stmt_rejected(tmp_path):
    with pytest.raises(PyanttError, match="single `return"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.spec
def s(x: int):
    y = pa.var.x + 1
    return y > 0
"""))


def test_pa_spec_recursion_rejected(tmp_path):
    with pytest.raises(PyanttError, match="recursive @pa.spec"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.spec
def s(x: int):
    return s(pa.var.x) or pa.var.x > 0
"""))


def test_pa_spec_cycle_rejected(tmp_path):
    with pytest.raises(PyanttError, match="recursive @pa.spec"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.spec
def a(x: int):
    return b(pa.var.x)

@pa.spec
def b(x: int):
    return a(pa.var.x)
"""))


def test_pa_spec_outside_import_rejected(tmp_path):
    with pytest.raises(PyanttError, match="outside the checked root"):
        parse_file(write(tmp_path, """
import pyantt as pa
from other import helper

@pa.spec
def s(x: int):
    return helper(pa.var.x)
"""))


def test_pa_spec_unknown_call(tmp_path):
    with pytest.raises(PyanttError, match="unknown contract call `helper"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=helper(pa.var.x))
def f(x: int) -> int:
    return x
"""))


def test_pa_spec_name_kwarg(tmp_path):
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.spec(name="big")
def small(a: int, b: int):
    return pa.var.a > pa.var.b

@pa.contract(ensures=big(pa.var.result, pa.var.y))
def f(y: int) -> int:
    return y + 1
"""))
    spec = next(d for d in decls if isinstance(d, SpecDecl))
    assert spec.name == "big"
    fn = next(d for d in decls if not isinstance(d, SpecDecl))
    assert fn.ensures[0].kind == "specref" and fn.ensures[0].value == CalleeRef("example", "big")


def test_pa_spec_arity_rejected(tmp_path):
    with pytest.raises(PyanttError, match="takes 2 argument"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.spec
def two(a: int, b: int):
    return pa.var.a > pa.var.b

@pa.contract(ensures=two(pa.var.x))
def f(x: int) -> int:
    return x
"""))


def test_pa_lemma_decl(tmp_path):
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.lemma
def sq_nonneg(x: int):
    return pa.var.x * pa.var.x >= 0
"""))
    d = decls[0]
    assert isinstance(d, SpecDecl) and d.kind == "lemma"
    assert d.proof is None


def test_pa_lemma_proof_kwarg(tmp_path):
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.lemma(name="sq_nonneg", proof="lib/src/Proofs.antt#sq_nn")
def ignored(x: int):
    return pa.var.x * pa.var.x >= 0
"""))
    d = decls[0]
    assert d.name == "sq_nonneg" and d.proof is not None
    assert d.proof.decl == "sq_nn"
    assert d.proof.path.endswith("Proofs.antt")


def test_pa_lemma_proof_on_spec_rejected(tmp_path):
    with pytest.raises(PyanttError, match="only valid on @pa.lemma"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.spec(proof="x.antt#y")
def s(x: int):
    return pa.var.x > 0
"""))


def test_pa_lemma_proof_bad_shape(tmp_path):
    with pytest.raises(PyanttError, match="file.antt#decl"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.lemma(proof="no_hash_here")
def s(x: int):
    return pa.var.x > 0
"""))


def test_spec_emission_abbrev_and_lemma_entries(tmp_path):
    """abbrevs + proof decl + always-on lemma entries in the spec tactics."""
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.spec
def nonneg(x: int):
    return pa.var.x >= 0

@pa.lemma
def sq_nonneg(x: int):
    return pa.var.x * pa.var.x >= 0

@pa.contract(requires=nonneg(pa.var.x), ensures=pa.var.result >= pa.var.x)
def double(x: int) -> int:
    return x + x
"""))
    antt = backend.render_project(decls, antt_home="/tmp/antt")["src/example.antt"]
    assert "abbrev pub nonneg : ℤ → Type 0" in antt
    assert "abbrev pub sq_nonneg : ℤ → Type 0" in antt
    assert "pub sq_nonneg_proof : (x : ℤ) → sq_nonneg x" in antt
    assert "(nonneg x)" in antt  # requires premise renders the applied abbrev
    assert "first_of (omega (linear, sq_nonneg_proof), grind (linear, sq_nonneg_proof))" in antt


def test_tactics_kwarg_emission(tmp_path):
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= 0,
             tactics=pa.tactics("grind (linear, sq_nonneg_proof)"))
def f(x: int) -> int:
    return x * x
"""))
    fn = decls[0]
    assert fn.tactics == "grind (linear, sq_nonneg_proof)"
    antt = backend.render_project(decls, antt_home="/tmp/antt")["src/example.antt"]
    assert "f_spec x = first_of (grind (linear, sq_nonneg_proof))" in antt


def test_tactics_plain_string(tmp_path):
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, tactics="omega (linear)")
def f(x: int) -> int:
    return x
"""))
    assert decls[0].tactics == "omega (linear)"


def test_tactics_unbalanced_rejected(tmp_path):
    with pytest.raises(PyanttError, match="unbalanced parentheses"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, tactics=pa.tactics("omega (linear"))
def f(x: int) -> int:
    return x
"""))


def test_tactics_banned_char_rejected(tmp_path):
    with pytest.raises(PyanttError, match="forbidden character"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, tactics="omega (linear); evil")
def f(x: int) -> int:
    return x
"""))


def test_tactics_on_recursion_rejected(tmp_path):
    with pytest.raises(PyanttError, match="not supported on recursive"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, decreases=pa.var.n, tactics="omega (linear)")
def f(n: int) -> int:
    if n <= 0:
        return 0
    return f(n - 1)
"""))


def test_tactics_term_emission(tmp_path):
    """`pa.tactics(term=…)` emits the proof verbatim — no `first_of`
    wrapper (which admits tactic calls only, no raw terms)."""
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= 0,
             tactics=pa.tactics(term="subst (λ x. rle x y) e p"))
def f(x: int) -> int:
    return x * x
"""))
    fn = decls[0]
    assert fn.tactics == "subst (λ x. rle x y) e p"
    assert fn.tactics_term
    antt = backend.render_project(decls, antt_home="/tmp/antt")["src/example.antt"]
    assert "f_spec x = subst (λ x. rle x y) e p" in antt
    assert "first_of" not in antt
    # names in the term still get their `use` imports
    assert "from std.Path use subst" in antt


def test_tactics_term_allows_equals(tmp_path):
    """Term mode permits `let … = … in …` — `=` is banned only in the
    `first_of` argument list."""
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= 0,
             tactics=pa.tactics(term="let e : T = p in q"))
def f(x: int) -> int:
    return x * x
"""))
    assert decls[0].tactics == "let e : T = p in q"


def test_tactics_term_with_positional_rejected(tmp_path):
    with pytest.raises(PyanttError, match="or `term=`"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, tactics=pa.tactics("omega (linear)", term="p"))
def f(x: int) -> int:
    return x
"""))


def test_tactics_term_banned_char_rejected(tmp_path):
    with pytest.raises(PyanttError, match="forbidden character"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, tactics=pa.tactics(term="p; q"))
def f(x: int) -> int:
    return x
"""))


def test_tactics_term_empty_rejected(tmp_path):
    with pytest.raises(PyanttError, match="empty proof"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, tactics=pa.tactics(term=" "))
def f(x: int) -> int:
    return x
"""))


def test_unfolds_kwarg_emission(tmp_path):
    """`unfolds=pa.unfolds(...)` names land on the spec's `unfolding`
    line, after the collected `pa.antt` decls."""
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= 0,
             unfolds=pa.unfolds("native.Rat.computes", "my_extra"))
def f(x: int) -> int:
    return x * x
"""))
    fn = decls[0]
    assert fn.unfolds == ("native.Rat.computes", "my_extra")
    antt = backend.render_project(decls, antt_home="/tmp/antt")["src/example.antt"]
    assert "unfolding f native.Rat.computes my_extra" in antt


def test_unfolds_plain_string(tmp_path):
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, unfolds="native.Rat.computes my_extra")
def f(x: int) -> int:
    return x
"""))
    assert decls[0].unfolds == ("native.Rat.computes", "my_extra")


def test_unfolds_from_import(tmp_path):
    decls = parse_file(write(tmp_path, """
from pyantt import contract, unfolds

@contract(ensures=True, unfolds=unfolds("a", "b.c"))
def f(x: int) -> int:
    return x
"""))
    assert decls[0].unfolds == ("a", "b.c")


def test_unfolds_known_name_imports(tmp_path):
    """A bare name the name tables know gets its `use` import."""
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= 0, unfolds="radd_mono")
def f(x: int) -> int:
    return x * x
"""))
    antt = backend.render_project(decls, antt_home="/tmp/antt")["src/example.antt"]
    assert "unfolding f radd_mono" in antt
    assert "from native.Rat use add_mono as radd_mono" in antt


def test_unfolds_banned_char_rejected(tmp_path):
    with pytest.raises(PyanttError, match="forbidden"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, unfolds="a(b)")
def f(x: int) -> int:
    return x
"""))


def test_unfolds_empty_rejected(tmp_path):
    with pytest.raises(PyanttError, match="no declarations"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True, unfolds=" ")
def f(x: int) -> int:
    return x
"""))


def test_antt_lib_mount_auto_linked(tmp_path):
    """A `pa.antt` library whose `"std": "lib"` mount doesn't resolve
    gets a `lib` symlink into the AnTT home — the banking `specs/lib`
    convention, automated."""
    lib = _spec_lib(tmp_path)
    cfg = json.loads((lib / "antt-project.json").read_text())
    cfg["mounts"] = {"std": "lib", "native": "lib/native"}
    (lib / "antt-project.json").write_text(json.dumps(cfg))
    home = tmp_path / "antt"
    (home / "lib" / "native").mkdir(parents=True)
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.antt("specs/src/root.antt", "p")(pa.var.x))
def f(x: int) -> int:
    return x
"""))
    backend.render_project(decls, antt_home=str(home))
    link = lib / "lib"
    assert link.is_symlink() and link.resolve() == (home / "lib").resolve()


def test_antt_lib_mount_unresolvable_rejected(tmp_path):
    lib = _spec_lib(tmp_path)
    cfg = json.loads((lib / "antt-project.json").read_text())
    cfg["mounts"] = {"std": "lib"}
    (lib / "antt-project.json").write_text(json.dumps(cfg))
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.antt("specs/src/root.antt", "p")(pa.var.x))
def f(x: int) -> int:
    return x
"""))
    with pytest.raises(PyanttError, match="mounts"):
        backend.render_project(decls, antt_home=str(tmp_path / "nowhere"))


def test_pa_spec_docstring_ok(tmp_path):
    decls = parse_file(write(tmp_path, '''
import pyantt as pa

@pa.spec
def nonneg(x: int):
    """x is non-negative."""
    return pa.var.x >= 0
'''))
    assert isinstance(decls[0], SpecDecl) and decls[0].body.sort is Sort.PROP


def test_pa_spec_return_annotation_rejected(tmp_path):
    with pytest.raises(PyanttError, match="returns a proposition"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.spec
def s(x: int) -> bool:
    return pa.var.x > 0
"""))


# -- nonlinear-arithmetic solver channel -------------------------------


def test_solver_ring_identity(tmp_path):
    """`result == (a+b)*(a+b)`-style `≡` goals take the `ring` channel."""
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == (pa.var.a + pa.var.b) * (pa.var.a + pa.var.b))
def sq(a: int, b: int) -> int:
    return a * a + 2 * a * b + b * b
"""))
    files = backend.render_project(decls, antt_home="/tmp/antt")
    antt = files["src/example.antt"]
    assert "sq_spec a b = ring (reify atoms) tt" in antt
    assert "first_of" not in antt
    assert "from solver.Ring use" in antt
    assert "src/SolverZ.antt" in files
    assert '"solver"' in files["antt-project.json"]


def test_solver_nlinarith_inequality(tmp_path):
    """A nonlinear `≤` goal takes `nlinarith`; the requires binder is a
    fact after `over ℤ_linear`."""
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(
    pa.requires(pa.var.x >= 0, pa.var.y >= 0),
    pa.ensures(pa.var.result >= 0),
)
def prod_nn(x: int, y: int) -> int:
    return x * y
"""))
    antt = backend.render_project(decls, antt_home="/tmp/antt")["src/example.antt"]
    assert (
        "prod_nn_spec x y h h1 = "
        "nlinarith (over ℤ_linear & h & h1) (reify atoms) found tt"
    ) in antt
    assert "from solver.Linarith use" in antt


def test_solver_mixed_conjuncts_tuple(tmp_path):
    """Triggered conjuncts get solver calls; the rest get the cascade +
    `search positive`, in a right-nested `×`-shaped tuple."""
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=(
    pa.var.result == (pa.var.a + pa.var.b) * (pa.var.a + pa.var.b),
    pa.var.a + 1 >= pa.var.a,
))
def sq(a: int, b: int) -> int:
    return (a + b) * (a + b)
"""))
    antt = backend.render_project(decls, antt_home="/tmp/antt")["src/example.antt"]
    assert "sq_spec a b = (ring (reify atoms) tt, first_of (omega (linear), grind (linear), search positive))" in antt
    assert "from solver.OrderLaws ℤ_ordered use positive" in antt


def test_solver_requires_pand_projections(tmp_path):
    """`requires=A and B` renders one `×` binder — the solver facts are
    its projections `h.0`/`h.1`."""
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=pa.var.a >= 0 and pa.var.a <= pa.var.b,
    ensures=pa.var.result >= 0,
)
def diff_sq(a: int, b: int) -> int:
    return (b - a) * (b + a)
"""))
    antt = backend.render_project(decls, antt_home="/tmp/antt")["src/example.antt"]
    assert "nlinarith (over ℤ_linear & h.0 & h.1) (reify atoms) found tt" in antt


def test_solver_num_times_var_stays_omega(tmp_path):
    """`x * 2` (numeral × non-numeral) is linear to the solvers — the
    goal keeps the omega/grind cascade and no solver lib is emitted."""
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.x * 2)
def dbl(x: int) -> int:
    return x + x
"""))
    files = backend.render_project(decls, antt_home="/tmp/antt")
    antt = files["src/example.antt"]
    assert "dbl_spec x = first_of (omega (linear), grind (linear))" in antt
    assert "src/SolverZ.antt" not in files
    assert "solver." not in antt


def test_solver_pow_base_triggers(tmp_path):
    """`x ** n` with a non-numeral base is nonlinear → nlinarith."""
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= 0)
def sqpow(x: int) -> int:
    return x ** 2
"""))
    antt = backend.render_project(decls, antt_home="/tmp/antt")["src/example.antt"]
    assert "nlinarith (over ℤ_linear) (reify atoms) found tt" in antt


def test_solver_neq_goal(tmp_path):
    """A `!=` goal over a product is still solver-callable (`ord`)."""
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=pa.var.x >= 1,
    ensures=pa.var.result != pa.var.x * pa.var.x - pa.var.x,
)
def f(x: int) -> int:
    return x * x
"""))
    antt = backend.render_project(decls, antt_home="/tmp/antt")["src/example.antt"]
    assert "nlinarith (over ℤ_linear & h) (reify atoms) found tt" in antt


def test_solver_result_lookthrough_cond_blocked(tmp_path):
    """`ensures=result >= 0` sees the body's `*` through `result` only
    for solver-safe bodies — an `ite` keeps the cascade."""
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= 0)
def guarded(x: int, b: bool) -> int:
    if b:
        return x * x
    return 0
"""))
    antt = backend.render_project(decls, antt_home="/tmp/antt")["src/example.antt"]
    assert "first_of (omega (linear), grind (linear))" in antt
    assert "nlinarith" not in antt


def test_solver_ternary_linear_stays_cascade(tmp_path):
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.x >= 0, ensures=pa.var.result >= pa.var.x)
def inc(x: int) -> int:
    return x + 1
"""))
    files = backend.render_project(decls, antt_home="/tmp/antt")
    assert "src/SolverZ.antt" not in files
    antt = files["src/example.antt"]
    assert "first_of (omega (linear), grind (linear))" in antt
    assert "solver" not in antt


def test_solver_z_module_contents(tmp_path):
    """`SolverZ.antt` carries the record-instances shim: `ℤ_linear`
    (Linarith instance), `ℤ_ordered` (Ordered instance for `search`),
    `ℤ_setting` (nlinarith's Settings argument)."""
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.x * pa.var.x)
def sq(x: int) -> int:
    return x * x
"""))
    files = backend.render_project(decls, antt_home="/tmp/antt")
    solverz = files["src/SolverZ.antt"]
    assert "ℤ_linear" in solverz and "ℤ_ordered" in solverz and "ℤ_setting" in solverz


def test_tactics_search_ruleset_import(tmp_path):
    """`tactics=` text mentioning `positive`/`monotone` pulls in the
    `solver.OrderLaws ℤ_ordered` ruleset import."""
    decls = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result >= 0,
             tactics=pa.tactics("search positive"))
def sq(x: int) -> int:
    return x * x
"""))
    antt = backend.render_project(decls, antt_home="/tmp/antt")["src/example.antt"]
    assert "f_spec" not in antt or "first_of (search positive)" in antt
    assert "from solver.OrderLaws ℤ_ordered use positive" in antt


def test_solver_while_nonlinear_invariant(tmp_path):
    """A nonlinear while-invariant step routes `_pres`/`_dec` through
    the solver channel with `h1`/`h2` (invariant, cond) as facts."""
    decls = parse_file(write(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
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
"""))
    antt = backend.render_project(decls, antt_home="/tmp/antt")["src/example.antt"]
    assert "nlinarith (over ℤ_linear" in antt


# ---------------------------------------------------------------------------
# user-defined records — NamedTuple and frozen dataclass
# ---------------------------------------------------------------------------

_NT_SRC = """
from typing import NamedTuple
import pyantt as pa

class Point(NamedTuple):
    x: int
    y: int
"""

_DC_SRC = """
from dataclasses import dataclass
import pyantt as pa

@dataclass(frozen=True)
class Account:
    balance: int
    frozen: bool
"""


def test_namedtuple_param_is_tuple_ty(tmp_path):
    fns = parse_file(write(tmp_path, _NT_SRC + """
@pa.contract(ensures=pa.var.result == pa.var.p.x + pa.var.p.y)
def norm(p: Point) -> int:
    return p.x + p.y
"""))
    fn = fns[0]
    pty = fn.params[0].ty
    assert pty.kind == "tuple" and pty.args == (Ty.INT, Ty.INT)
    assert pty.name == "Point" and pty.fields == ("x", "y")
    # a NamedTuple *is* its tuple type
    assert pty == Ty.tuple(Ty.INT, Ty.INT)


def test_namedtuple_field_access_is_proj(tmp_path):
    fns = parse_file(write(tmp_path, _NT_SRC + """
@pa.contract(ensures=True)
def norm(p: Point) -> int:
    return p.x + p.y
"""))
    add = fns[0].body
    assert add.children[0].kind == "proj" and add.children[0].value == 0
    assert add.children[1].kind == "proj" and add.children[1].value == 1


def test_namedtuple_ctor_lowers_to_tuple_literal(tmp_path):
    fns = parse_file(write(tmp_path, _NT_SRC + """
@pa.contract(ensures=True)
def mk(a: int, b: int) -> Point:
    return Point(a, b)
"""))
    body = fns[0].body
    assert body.kind == "tuple" and len(body.children) == 2
    assert body.ty.name == "Point"


def test_namedtuple_ctor_keywords(tmp_path):
    fns = parse_file(write(tmp_path, _NT_SRC + """
@pa.contract(ensures=True)
def mk(a: int, b: int) -> Point:
    return Point(y=b, x=a)
"""))
    body = fns[0].body
    assert body.kind == "tuple"
    # children come out in declaration order regardless of kwarg order
    assert body.children[0].value == "a" and body.children[1].value == "b"


def test_namedtuple_unpacking(tmp_path):
    fns = parse_file(write(tmp_path, _NT_SRC + """
@pa.contract(ensures=True)
def norm(p: Point) -> int:
    x, y = p
    return x + y
"""))
    add = fns[0].body
    assert all(c.kind == "proj" for c in add.children)


def test_frozen_dataclass_param_is_record_ty(tmp_path):
    fns = parse_file(write(tmp_path, _DC_SRC + """
@pa.contract(ensures=True)
def bal(a: Account) -> int:
    return a.balance
"""))
    ty = fns[0].params[0].ty
    assert ty.kind == "record" and ty.name == "Account"
    assert ty.fields == ("balance", "frozen")
    assert ty.sort is Sort.RECORD


def test_dataclass_field_access_is_attr(tmp_path):
    fns = parse_file(write(tmp_path, _DC_SRC + """
@pa.contract(ensures=True)
def bal(a: Account) -> int:
    return a.balance
"""))
    node = fns[0].body
    assert node.kind == "attr" and node.value == "balance"
    assert node.sort is Sort.INT


def test_dataclass_ctor_is_record_literal(tmp_path):
    fns = parse_file(write(tmp_path, _DC_SRC + """
@pa.contract(ensures=True)
def mk(b: int) -> Account:
    return Account(b, frozen=True)
"""))
    body = fns[0].body
    assert body.kind == "record" and body.value == "Account"
    assert len(body.children) == 2


def test_dataclass_field_access_contract(tmp_path):
    fns = parse_file(write(tmp_path, _DC_SRC + """
@pa.contract(
    requires=pa.var.a.balance >= 0,
    ensures=pa.var.result.balance >= 0,
)
def credit(a: Account) -> Account:
    return Account(a.balance + 1, a.frozen)
"""))
    fn = fns[0]
    assert len(fn.requires) == 1 and len(fn.ensures) == 1


def test_dataclass_ctor_literal_in_contract(tmp_path):
    fns = parse_file(write(tmp_path, _DC_SRC + """
@pa.contract(ensures=pa.var.result == Account(0, True))
def mk() -> Account:
    return Account(0, True)
"""))
    cmp_ = fns[0].ensures[0]
    assert cmp_.children[1].kind == "record"


def test_dataclass_eq_decider(tmp_path):
    fns = parse_file(write(tmp_path, _DC_SRC + """
@pa.contract(ensures=True)
def same(a: Account, b: Account) -> bool:
    return a == b
"""))
    assert fns[0].body.sort is Sort.BOOL


def test_two_records_same_fields_not_equal(tmp_path):
    with pytest.raises(PyanttError, match="Point"):
        parse_file(write(tmp_path, """
from dataclasses import dataclass
import pyantt as pa

@dataclass(frozen=True)
class Point:
    x: int
    y: int

@dataclass(frozen=True)
class Account:
    x: int
    y: int

@pa.contract(ensures=True)
def f(a: Account) -> Account:
    return Point(1, 2)
"""))


def test_non_frozen_dataclass_rejected(tmp_path):
    with pytest.raises(PyanttError, match="frozen"):
        parse_file(write(tmp_path, """
from dataclasses import dataclass
import pyantt as pa

@dataclass
class Account:
    balance: int

@pa.contract(ensures=True)
def f(a: Account) -> int:
    return a.balance
"""))


def test_dataclass_missing_frozen_true_rejected(tmp_path):
    with pytest.raises(PyanttError, match="frozen"):
        parse_file(write(tmp_path, """
from dataclasses import dataclass
import pyantt as pa

@dataclass(eq=True)
class Account:
    balance: int

@pa.contract(ensures=True)
def f(a: Account) -> int:
    return a.balance
"""))


def test_dataclass_field_default_rejected(tmp_path):
    with pytest.raises(PyanttError, match="default"):
        parse_file(write(tmp_path, """
from dataclasses import dataclass
import pyantt as pa

@dataclass(frozen=True)
class Account:
    balance: int = 0

@pa.contract(ensures=True)
def f(a: Account) -> int:
    return a.balance
"""))


def test_isinstance_rejected(tmp_path):
    with pytest.raises(PyanttError, match="isinstance"):
        parse_file(write(tmp_path, _DC_SRC + """
@pa.contract(ensures=True)
def f(a: Account) -> int:
    if isinstance(a, Account):
        return a.balance
    return 0
"""))


def test_dataclasses_replace_rejected(tmp_path):
    with pytest.raises(PyanttError, match="dataclasses"):
        parse_file(write(tmp_path, """
import dataclasses
from dataclasses import dataclass
import pyantt as pa

@dataclass(frozen=True)
class Account:
    balance: int

@pa.contract(ensures=True)
def f(a: Account) -> Account:
    return dataclasses.replace(a, balance=0)
"""))


def test_record_field_missing_rejected(tmp_path):
    with pytest.raises(PyanttError, match="missing|needs a value"):
        parse_file(write(tmp_path, _DC_SRC + """
@pa.contract(ensures=True)
def mk(b: int) -> Account:
    return Account(b)
"""))


def test_record_unknown_field_kwarg_rejected(tmp_path):
    with pytest.raises(PyanttError, match="no field"):
        parse_file(write(tmp_path, _DC_SRC + """
@pa.contract(ensures=True)
def mk(b: int, f: bool) -> Account:
    return Account(b, flag=f)
"""))


def test_record_wrong_field_ty_rejected(tmp_path):
    with pytest.raises(PyanttError, match="int|bool"):
        parse_file(write(tmp_path, _DC_SRC + """
@pa.contract(ensures=True)
def mk(b: bool) -> Account:
    return Account(b, True)
"""))


def test_record_unknown_attr_rejected(tmp_path):
    with pytest.raises(PyanttError, match="no field"):
        parse_file(write(tmp_path, _DC_SRC + """
@pa.contract(ensures=True)
def f(a: Account) -> int:
    return a.count
"""))


def test_record_attr_on_scalar_rejected(tmp_path):
    with pytest.raises(PyanttError, match="attribute"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    return x.y
"""))


def test_record_unpacking_rejected(tmp_path):
    with pytest.raises(PyanttError, match="unpacking|tuple"):
        parse_file(write(tmp_path, _DC_SRC + """
@pa.contract(ensures=True)
def f(a: Account) -> int:
    b, f_ = a
    return b
"""))


def test_record_ordering_rejected(tmp_path):
    with pytest.raises(PyanttError, match="ordering"):
        parse_file(write(tmp_path, _DC_SRC + """
@pa.contract(ensures=True)
def f(a: Account, b: Account) -> bool:
    return a < b
"""))


def test_record_unused_class_ok(tmp_path):
    """An unusable record class that is never named is ignored."""
    fns = parse_file(write(tmp_path, """
from dataclasses import dataclass
import pyantt as pa

@dataclass
class Mutable:
    x: int

@pa.contract(ensures=True)
def f(x: int) -> int:
    return x
"""))
    assert len(fns) == 1


def test_record_decl_emission(tmp_path):
    fns = parse_file(write(tmp_path, _DC_SRC + """
@pa.contract(ensures=pa.var.result.balance >= 0)
def bal(a: Account) -> Account:
    return a
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "pub record Account : Type 0 where" in antt
    assert "pub balance : ℤ" in antt
    assert "pub frozen : Bool" in antt
    assert "(bal a).balance" in antt


def test_namedtuple_no_record_decl(tmp_path):
    fns = parse_file(write(tmp_path, _NT_SRC + """
@pa.contract(ensures=True)
def f(p: Point) -> int:
    return p.x
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "pub record" not in antt
    assert "(ℤ × ℤ)" in antt


def test_record_literal_emission(tmp_path):
    fns = parse_file(write(tmp_path, _DC_SRC + """
@pa.contract(ensures=True)
def mk(b: int) -> Account:
    return Account(b, True)
"""))
    antt = backend.render_project(fns, antt_home="/tmp/antt")["src/example.antt"]
    assert "record { balance = b; frozen = true }" in antt


def test_record_nested_in_tuple(tmp_path):
    fns = parse_file(write(tmp_path, _DC_SRC + """
@pa.contract(ensures=True)
def f(a: Account) -> tuple[Account, int]:
    return (a, 0)
"""))
    assert fns[0].return_ty.kind == "tuple"
    assert fns[0].return_ty.args[0].kind == "record"


def test_record_field_of_record(tmp_path):
    fns = parse_file(write(tmp_path, _DC_SRC + """
@dataclass(frozen=True)
class Pair:
    fst: Account
    snd: Account

@pa.contract(ensures=True)
def f(p: Pair) -> int:
    return p.fst.balance
"""))
    assert fns[0].body.kind == "attr" and fns[0].body.value == "balance"


def test_record_in_spec(tmp_path):
    fns = parse_file(write(tmp_path, _DC_SRC + """
@pa.spec
def positive(a: Account):
    return pa.var.a.balance > 0

@pa.contract(requires=positive(pa.var.a), ensures=True)
def f(a: Account) -> int:
    return a.balance
"""))
    assert len(fns) == 2


def test_namedtuple_via_typing_attr(tmp_path):
    fns = parse_file(write(tmp_path, """
import typing
import pyantt as pa

class Point(typing.NamedTuple):
    x: int
    y: int

@pa.contract(ensures=True)
def f(p: Point) -> int:
    return p.x
"""))
    assert fns[0].params[0].ty.name == "Point"


def test_dataclass_via_module_attr(tmp_path):
    fns = parse_file(write(tmp_path, """
import dataclasses
import pyantt as pa

@dataclasses.dataclass(frozen=True)
class Account:
    balance: int

@pa.contract(ensures=True)
def f(a: Account) -> int:
    return a.balance
"""))
    assert fns[0].params[0].ty.kind == "record"


# -- cross-module imports ----------------------------------------


def write_pkg(tmp_path, files: dict[str, str]) -> None:
    for name, source in files.items():
        p = tmp_path / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(source)


CALLEE = """
import pyantt as pa

@pa.contract(ensures=pa.var.result == 2 * pa.var.x)
def twice(x: int) -> int:
    return x + x
"""


def test_import_module_call(tmp_path):
    """`import helper; helper.twice(x)` — a `call` on CalleeRef(helper,
    twice); the imported module's own decls are parsed along."""
    write_pkg(tmp_path, {
        "helper.py": CALLEE,
        "top.py": """
import pyantt as pa
import helper

@pa.contract(ensures=pa.var.result == 4 * pa.var.x)
def quad(x: int) -> int:
    return helper.twice(helper.twice(x))
""",
    })
    fns = parse_file(tmp_path / "top.py")
    quad = next(f for f in fns if f.name == "quad")
    assert quad.body.kind == "call"
    assert quad.body.value == CalleeRef("helper", "twice")
    assert quad.calls == (CalleeRef("helper", "twice"),)
    assert any(f.module == "helper" and f.name == "twice" for f in fns)


def test_from_import_call(tmp_path):
    """`from helper import twice; twice(x)` binds the callee directly."""
    write_pkg(tmp_path, {
        "helper.py": CALLEE,
        "top.py": """
import pyantt as pa
from helper import twice

@pa.contract(ensures=pa.var.result == 4 * pa.var.x)
def quad(x: int) -> int:
    return twice(twice(x))
""",
    })
    fns = parse_file(tmp_path / "top.py")
    quad = next(f for f in fns if f.name == "quad")
    assert quad.body.value == CalleeRef("helper", "twice")


def test_import_aliases_call(tmp_path):
    """`import helper as h` / `from helper import twice as t` aliases."""
    write_pkg(tmp_path, {
        "helper.py": CALLEE,
        "a.py": """
import pyantt as pa
import helper as h

@pa.contract(ensures=pa.var.result == 2 * pa.var.x)
def fa(x: int) -> int:
    return h.twice(x)
""",
        "b.py": """
import pyantt as pa
from helper import twice as t

@pa.contract(ensures=pa.var.result == 2 * pa.var.x)
def fb(x: int) -> int:
    return t(x)
""",
    })
    for entry, name in (("a.py", "fa"), ("b.py", "fb")):
        fns = parse_file(tmp_path / entry)
        f = next(f for f in fns if f.name == name)
        assert f.body.value == CalleeRef("helper", "twice")


def test_subpackage_attr_chain_call(tmp_path):
    """`import sub.mod; sub.mod.twice(x)` navigates the package chain."""
    write_pkg(tmp_path, {
        "sub/mod.py": CALLEE,
        "top.py": """
import pyantt as pa
import sub.mod

@pa.contract(ensures=pa.var.result == 2 * pa.var.x)
def quad(x: int) -> int:
    return sub.mod.twice(x)
""",
    })
    fns = parse_file(tmp_path / "top.py")
    quad = next(f for f in fns if f.name == "quad")
    assert quad.body.value == CalleeRef("sub.mod", "twice")


def test_from_subpackage_imports(tmp_path):
    """`from sub.mod import twice` and `from sub import mod; mod.twice`."""
    write_pkg(tmp_path, {
        "sub/mod.py": CALLEE,
        "a.py": """
import pyantt as pa
from sub.mod import twice

@pa.contract(ensures=pa.var.result == 2 * pa.var.x)
def fa(x: int) -> int:
    return twice(x)
""",
        "b.py": """
import pyantt as pa
from sub import mod

@pa.contract(ensures=pa.var.result == 2 * pa.var.x)
def fb(x: int) -> int:
    return mod.twice(x)
""",
    })
    for entry, name in (("a.py", "fa"), ("b.py", "fb")):
        fns = parse_file(tmp_path / entry)
        f = next(f for f in fns if f.name == name)
        assert f.body.value == CalleeRef("sub.mod", "twice")


def test_relative_imports(tmp_path):
    """`from .mod import …`, `from . import mod`, `from ..core import …`."""
    write_pkg(tmp_path, {
        "core.py": CALLEE,
        "sub/mod.py": """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.x + 1)
def inc(x: int) -> int:
    return x + 1
""",
        "sub/user.py": """
import pyantt as pa
from . import mod
from ..core import twice

@pa.contract(ensures=pa.var.result == 2 * pa.var.x + 1)
def go(x: int) -> int:
    return mod.inc(twice(x))
""",
    })
    # entry at root so `sub` is in the checked package
    write_pkg(tmp_path, {"top.py": """
import pyantt as pa
import sub.user

@pa.contract(ensures=True)
def top(x: int) -> int:
    return sub.user.go(x)
"""})
    fns = parse_file(tmp_path / "top.py")
    go = next(f for f in fns if f.name == "go")
    assert go.body.kind == "call" and go.body.value == CalleeRef("sub.mod", "inc")
    inner = go.body.children[0]
    assert inner.kind == "call" and inner.value == CalleeRef("core", "twice")


def test_init_py_declarations(tmp_path):
    """`from pkg import zero` where `zero` lives in `pkg/__init__.py`."""
    write_pkg(tmp_path, {
        "pkg/__init__.py": """
import pyantt as pa

@pa.contract(ensures=pa.var.result == 0)
def zero() -> int:
    return 0
""",
        "top.py": """
import pyantt as pa
from pkg import zero

@pa.contract(ensures=pa.var.result == 0)
def f() -> int:
    return zero()
""",
    })
    fns = parse_file(tmp_path / "top.py")
    f = next(f for f in fns if f.name == "f")
    assert f.body.value == CalleeRef("pkg", "zero")


def test_cross_module_record(tmp_path):
    """`from core import Point` — record annotation, ctor, field access."""
    write_pkg(tmp_path, {
        "core.py": """
import pyantt as pa
from typing import NamedTuple

class Point(NamedTuple):
    x: int
    y: int

@pa.contract(ensures=pa.var.result == pa.var.p.x)
def getx(p: Point) -> int:
    return p.x
""",
        "top.py": """
import pyantt as pa
from core import Point, getx

@pa.contract(ensures=pa.var.result == 1)
def f() -> int:
    p = Point(1, 2)
    return getx(p)
""",
    })
    fns = parse_file(tmp_path / "top.py")
    f = next(f for f in fns if f.name == "f")
    assert f.calls == (CalleeRef("core", "getx"),)


def test_cross_module_record_via_module_attr(tmp_path):
    """`import core; core.Point` in an annotation; `deep.Point` chases
    `deep`'s own `from core import Point` re-export."""
    write_pkg(tmp_path, {
        "core.py": """
import pyantt as pa
from typing import NamedTuple

class Point(NamedTuple):
    x: int
    y: int
""",
        "deep.py": """
from core import Point
""",
        "top.py": """
import pyantt as pa
import core
import deep

@pa.contract(ensures=True)
def f(p: core.Point, q: deep.Point) -> int:
    return p.x + q.y
""",
    })
    fns = parse_file(tmp_path / "top.py")
    f = fns[0] if fns[0].name == "f" else fns[-1]
    tys = [p.ty for p in f.params]
    assert all(t.name == "Point" and t.module == "core" for t in tys)


def test_cross_module_spec_in_contract(tmp_path):
    """`from specs import nonneg` and `specs.nonneg(…)` in a clause →
    specref on CalleeRef(specs, nonneg)."""
    write_pkg(tmp_path, {
        "specs.py": """
import pyantt as pa

@pa.spec
def nonneg(x: int):
    return pa.var.x >= 0
""",
        "a.py": """
import pyantt as pa
from specs import nonneg

@pa.contract(requires=nonneg(pa.var.x), ensures=pa.var.result >= 0)
def fa(x: int) -> int:
    return x
""",
        "b.py": """
import pyantt as pa
import specs

@pa.contract(requires=specs.nonneg(pa.var.x), ensures=pa.var.result >= 0)
def fb(x: int) -> int:
    return x
""",
    })
    for entry in ("a.py", "b.py"):
        fns = parse_file(tmp_path / entry)
        f = next(f for f in fns if f.name.startswith("f"))
        assert f.requires[0].kind == "specref"
        assert f.requires[0].value == CalleeRef("specs", "nonneg")


def test_cross_module_emit_uses_and_pub(tmp_path):
    """Emission: `pub` decls, `use pyantt.helper` header, qualified call."""
    write_pkg(tmp_path, {
        "helper.py": CALLEE,
        "sub/deep.py": """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.x + 1)
def inc(x: int) -> int:
    return x + 1
""",
        "top.py": """
import pyantt as pa
import helper
import sub.deep

@pa.contract(ensures=pa.var.result == 2 * pa.var.x + 1)
def f(x: int) -> int:
    return sub.deep.inc(helper.twice(x))
""",
    })
    fns = parse_file(tmp_path / "top.py")
    files = backend.render_project(fns, antt_home="/tmp/antt")
    top = files["src/top.antt"]
    assert "use pyantt.helper" in top
    assert "use pyantt.sub__deep" in top
    assert "sub__deep.inc (helper.twice x)" in top
    assert "pub twice :" in files["src/helper.antt"]
    assert "pub inc :" in files["src/sub__deep.antt"]


def test_module_object_call_rejected(tmp_path):
    """`import h; h(x)` — modules aren't callable."""
    write_pkg(tmp_path, {
        "h.py": CALLEE,
        "top.py": """
import pyantt as pa
import h

@pa.contract(ensures=True)
def f(x: int) -> int:
    return h(x)
""",
    })
    with pytest.raises(PyanttError, match="modules aren't callable"):
        parse_file(tmp_path / "top.py")


def test_outside_import_used_rejected(tmp_path):
    """`import os; os.f(x)` — outside imports reject on use."""
    write_pkg(tmp_path, {"top.py": """
import pyantt as pa
import os

@pa.contract(ensures=True)
def f(x: int) -> int:
    return os.f(x)
"""})
    with pytest.raises(PyanttError, match="outside the checked root"):
        parse_file(tmp_path / "top.py")


def test_outside_attr_chain_rejected(tmp_path):
    """`os.path.join(x)` — the leftmost name's binding explains it."""
    write_pkg(tmp_path, {"top.py": """
import pyantt as pa
import os

@pa.contract(ensures=True)
def f(x: int) -> int:
    return os.path.join(x)
"""})
    with pytest.raises(PyanttError, match="`os` comes from `import os`"):
        parse_file(tmp_path / "top.py")


def test_from_outside_import_used_rejected(tmp_path):
    write_pkg(tmp_path, {"top.py": """
import pyantt as pa
from os import path

@pa.contract(ensures=True)
def f(x: int) -> int:
    return path.join(x)
"""})
    with pytest.raises(PyanttError, match="outside the checked root"):
        parse_file(tmp_path / "top.py")


def test_outside_import_unused_ok(tmp_path):
    """A stdlib import that's never *used* doesn't block checking."""
    write_pkg(tmp_path, {"top.py": """
import pyantt as pa
import os

@pa.contract(ensures=pa.var.result == pa.var.x)
def f(x: int) -> int:
    return x
"""})
    fns = parse_file(tmp_path / "top.py")
    assert len(fns) == 1


def test_star_import_rejected(tmp_path):
    write_pkg(tmp_path, {
        "m.py": CALLEE,
        "top.py": """
import pyantt as pa
from m import *

@pa.contract(ensures=True)
def f(x: int) -> int:
    return twice(x)
""",
    })
    with pytest.raises(PyanttError, match="import \\*"):
        parse_file(tmp_path / "top.py")


def test_circular_import_rejected(tmp_path):
    write_pkg(tmp_path, {
        "a.py": """
import pyantt as pa
import b

@pa.contract(ensures=True)
def fa(x: int) -> int:
    return b.fb(x)
""",
        "b.py": """
import pyantt as pa
import a

@pa.contract(ensures=True)
def fb(x: int) -> int:
    return a.fa(x)
""",
    })
    with pytest.raises(PyanttError, match="circular import"):
        parse_file(tmp_path / "a.py")


def test_cross_module_noncontract_call_rejected(tmp_path):
    write_pkg(tmp_path, {
        "h.py": """
def plain(x: int) -> int:
    return x
""",
        "top.py": """
import pyantt as pa
import h

@pa.contract(ensures=True)
def f(x: int) -> int:
    return h.plain(x)
""",
    })
    with pytest.raises(PyanttError, match="not a @pyantt.contract function"):
        parse_file(tmp_path / "top.py")


def test_cross_module_unknown_attr_rejected(tmp_path):
    write_pkg(tmp_path, {
        "h.py": CALLEE,
        "top.py": """
import pyantt as pa
import h

@pa.contract(ensures=True)
def f(x: int) -> int:
    return h.nope(x)
""",
    })
    with pytest.raises(PyanttError, match="has no `nope`"):
        parse_file(tmp_path / "top.py")


def test_spec_called_in_body_rejected(tmp_path):
    """`h.nonneg(x)` in a body — specs apply inside contracts only."""
    write_pkg(tmp_path, {
        "specs.py": """
import pyantt as pa

@pa.spec
def nonneg(x: int):
    return pa.var.x >= 0
""",
        "top.py": """
import pyantt as pa
import specs

@pa.contract(ensures=True)
def f(x: int) -> int:
    return specs.nonneg(x)
""",
    })
    with pytest.raises(PyanttError, match="applies inside contracts, not bodies"):
        parse_file(tmp_path / "top.py")


def test_escaping_relative_import_rejected(tmp_path):
    """`from ..ghost import f` — `..` lands at the root but `ghost`
    isn't there → outside; using it rejects."""
    write_pkg(tmp_path, {
        "sub/u.py": """
import pyantt as pa
from ..ghost import f

@pa.contract(ensures=True)
def u(x: int) -> int:
    return f(x)
""",
    })
    with pytest.raises(PyanttError, match="outside the checked root"):
        parse_file(tmp_path / "sub" / "u.py")


def test_transitive_deps_loaded(tmp_path):
    """top → mid → core: parsing `top` loads the whole chain."""
    write_pkg(tmp_path, {
        "core.py": CALLEE,
        "mid.py": """
import pyantt as pa
import core

@pa.contract(ensures=pa.var.result == 2 * pa.var.x)
def mid(x: int) -> int:
    return core.twice(x)
""",
        "top.py": """
import pyantt as pa
import mid

@pa.contract(ensures=pa.var.result == 2 * pa.var.x)
def top(x: int) -> int:
    return mid.mid(x)
""",
    })
    fns = parse_file(tmp_path / "top.py")
    names = {(f.module, f.name) for f in fns}
    assert names == {("top", "top"), ("mid", "mid"), ("core", "twice")}


# -- fractions.Fraction / str / bytes ------------------------------------


def test_fraction_annotation(tmp_path):
    """`from fractions import Fraction` + `x: Fraction` -> `Ty.RAT` (`ℚ`)."""
    fns = parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f(x: Fraction) -> Fraction:
    return x
"""))
    fn = fns[0]
    assert fn.params[0].ty is Ty.RAT
    assert fn.params[0].ty.value == "Fraction"
    assert fn.return_ty is Ty.RAT
    assert fn.body.sort is Sort.RAT


def test_fraction_attr_annotation(tmp_path):
    """`import fractions` + `x: fractions.Fraction` resolves the same."""
    fns = parse_file(write(tmp_path, """
import fractions
import pyantt as pa

@pa.contract(ensures=True)
def f(x: fractions.Fraction) -> fractions.Fraction:
    return x
"""))
    assert fns[0].params[0].ty is Ty.RAT


def test_fraction_unimported_rejected(tmp_path):
    """Bare `Fraction` without the import is not a known annotation."""
    with pytest.raises(PyanttError):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: Fraction) -> Fraction:
    return x
"""))


def test_fraction_binops(tmp_path):
    fns = parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f(x: Fraction, y: Fraction) -> Fraction:
    a = x + y
    b = a - y
    c = b * x
    return c / y
"""))
    body = fns[0].body
    assert body.kind == "binop" and body.value == "/" and body.sort is Sort.RAT


def test_fraction_int_operand_promotes(tmp_path):
    """`x * 2` where x is Fraction: the int promotes via `of_int` (exact)."""
    fns = parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f(x: Fraction) -> Fraction:
    return x * 2
"""))
    lit = fns[0].body.children[1]
    assert lit.kind == "ofint" and lit.sort is Sort.RAT


def test_fraction_literal(tmp_path):
    """`Fraction(2, 3)` -> a `frac` node (literal numerator, ℕ denominator)."""
    fns = parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f() -> Fraction:
    return Fraction(2, 3)
"""))
    body = fns[0].body
    assert body.kind == "frac" and body.value == 3
    assert body.children[0].kind == "const" and body.children[0].value == 2


def test_fraction_literal_sign_on_numerator(tmp_path):
    """`Fraction(1, -2)` -> `frac` with a negated numerator."""
    fns = parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f() -> Fraction:
    return Fraction(1, -2)
"""))
    body = fns[0].body
    assert body.kind == "frac" and body.value == 2
    assert body.children[0].kind == "const" and body.children[0].value == -1


def test_fraction_zero_denominator_rejected(tmp_path):
    with pytest.raises(PyanttError, match="ZeroDivisionError|denominator 0"):
        parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f() -> Fraction:
    return Fraction(1, 0)
"""))


def test_fraction_computed_denominator_is_total(tmp_path):
    """`Fraction(n, d)` with non-literal args -> `of_int n / of_int d`."""
    fns = parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int, d: int) -> Fraction:
    return Fraction(n, d)
"""))
    body = fns[0].body
    assert body.kind == "binop" and body.value == "/"
    assert body.children[0].kind == "ofint" and body.children[1].kind == "ofint"


def test_fraction_single_arg_forms(tmp_path):
    """`Fraction()` = 0, `Fraction(n)` promotes an int, `Fraction(q)` passes."""
    fns = parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f(n: int, q: Fraction) -> Fraction:
    a = Fraction()
    b = Fraction(n)
    return Fraction(q)
"""))
    body = fns[0].body
    assert body.kind == "var"  # Fraction(q) is the identity on q


def test_fraction_str_arg_rejected(tmp_path):
    with pytest.raises(PyanttError, match="int"):
        parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f() -> Fraction:
    return Fraction("ab")
"""))


def test_fraction_floordiv_mod_rejected(tmp_path):
    for op in ("//", "%"):
        with pytest.raises(PyanttError, match="not supported on Fraction"):
            parse_file(write(tmp_path, f"""
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f(x: Fraction) -> Fraction:
    return x {op} Fraction(1)
"""))


def test_fraction_float_mix_rejected(tmp_path):
    """`x + 1.5` — no faithful `Float → ℚ` promotion."""
    with pytest.raises(PyanttError, match="float and Fraction"):
        parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f(x: Fraction) -> Fraction:
    return x + 1.5
"""))
    with pytest.raises(PyanttError, match="rat with float|same type"):
        parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=pa.var.x == 0.5)
def f(x: Fraction) -> Fraction:
    return x
"""))


def test_fraction_pow_literal(tmp_path):
    """`x ** 2` -> `rpow`; `x ** -1` -> `of_int 1 / x ** 1` (total)."""
    fns = parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def sq(x: Fraction) -> Fraction:
    return x ** 2
"""))
    body = fns[0].body
    assert body.kind == "binop" and body.value == "**"
    assert body.children[1].kind == "nconst" and body.children[1].value == 2

    fns = parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def inv(x: Fraction) -> Fraction:
    return x ** -1
"""))
    body = fns[0].body
    assert body.kind == "binop" and body.value == "/"
    assert body.children[0].kind == "ofint"  # numerator `1`


def test_fraction_pow_nonliteral_rejected(tmp_path):
    with pytest.raises(PyanttError, match="int literal"):
        parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f(x: Fraction, n: int) -> Fraction:
    return x ** n
"""))


def test_fraction_unary_minus(tmp_path):
    fns = parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f(x: Fraction) -> Fraction:
    return -x
"""))
    assert fns[0].body.kind == "neg" and fns[0].body.sort is Sort.RAT


def test_fraction_numerator_denominator(tmp_path):
    fns = parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f(q: Fraction) -> int:
    return q.numerator + q.denominator
"""))
    body = fns[0].body
    kinds = {body.children[0].kind, body.children[1].kind}
    assert kinds == {"rnum", "rden"}
    assert body.sort is Sort.INT


def test_fraction_other_attr_rejected(tmp_path):
    with pytest.raises(PyanttError):
        parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f(q: Fraction) -> int:
    return q.imag
"""))


def test_fraction_contract_compare(tmp_path):
    """`pa.var.x <= pa.var.y` -> a PROP `cmp` over RAT operands."""
    fns = parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=pa.var.x <= pa.var.y)
def f(x: Fraction, y: Fraction) -> Fraction:
    return x
"""))
    e = fns[0].ensures[0]
    assert e.kind == "cmp" and e.sort is Sort.PROP and e.value == "<="
    assert e.children[0].sort is Sort.RAT


def test_fraction_contract_int_literal_promotes(tmp_path):
    """`v.x == 0` promotes the int literal: `x ≡ of_int 0`."""
    fns = parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=pa.var.x == 0)
def f(x: Fraction) -> Fraction:
    return x
"""))
    e = fns[0].ensures[0]
    assert e.children[1].kind == "ofint"


def test_fraction_condition(tmp_path):
    """`if x:` on a Fraction -> `x != of_int 0`."""
    fns = parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f(x: Fraction) -> Fraction:
    if x:
        return x
    return Fraction(1)
"""))
    test = fns[0].body.children[0]
    assert test.kind == "cmp" and test.value == "!=" and test.sort is Sort.BOOL
    assert test.children[1].kind == "ofint"


def test_fraction_abs_min(tmp_path):
    fns = parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f(x: Fraction, y: Fraction) -> Fraction:
    return min(x, y) + abs(x)
"""))
    body = fns[0].body
    assert all(
        c.kind == "ite" and c.children[0].kind == "cmp"
        for c in body.children
    )


def test_fraction_nests(tmp_path):
    """`Fraction` inside tuple/Optional/list annotations."""
    fns = parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=True)
def f(x: Fraction | None, xs: list[Fraction], p: tuple[Fraction, int]) -> int:
    return 0
"""))
    fn = fns[0]
    assert fn.params[0].ty.value == "Optional[Fraction]"
    assert fn.params[1].ty.value == "list[Fraction]"
    assert fn.params[2].ty.value == "tuple[Fraction, int]"


def test_fraction_render_smoke(tmp_path):
    fns = parse_file(write(tmp_path, """
from fractions import Fraction
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.x * Fraction(2, 3))
def two_thirds(x: Fraction) -> Fraction:
    return x * Fraction(2, 3)
"""))
    files = backend.render_project(fns, antt_home="/tmp/antt")
    antt = files["src/example.antt"]
    assert "two_thirds : ℚ → ℚ" in antt
    assert "rmul (x) (fraction (of_nat 2) 3)" in antt
    assert "from native.Rat use" in antt


def test_str_annotation_and_literal(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(s: str) -> str:
    return "aé"
"""))
    fn = fns[0]
    assert fn.params[0].ty is Ty.STR
    assert fn.params[0].ty.value == "str"
    assert fn.params[0].ty.sort is Sort.LIST
    body = fn.body
    assert body.kind == "list" and body.ty is Ty.STR
    assert [c.value for c in body.children] == [97, 233]


def test_bytes_literal(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f() -> bytes:
    return b"\\x00\\xff"
"""))
    body = fns[0].body
    assert body.kind == "list" and body.ty is Ty.BYTES
    assert [c.value for c in body.children] == [0, 255]


def test_str_concat(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(s: str, t: str) -> str:
    return s + t
"""))
    body = fns[0].body
    assert body.kind == "append" and body.ty is Ty.STR


def test_str_contract_concat(tmp_path):
    """`v.result == v.s + v.s` in contracts lowers to the same append node."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.s + pa.var.s)
def f(s: str) -> str:
    return s + s
"""))
    e = fns[0].ensures[0]
    assert e.children[1].kind == "append"


def test_str_list_mixed_concat_rejected(tmp_path):
    with pytest.raises(PyanttError, match="same type|same element"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(s: str, xs: list[int]) -> str:
    return s + xs
"""))


def test_str_body_subscript_rejected(tmp_path):
    with pytest.raises(PyanttError, match="indexing"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(s: str) -> int:
    return s[0]
"""))


def test_str_contract_subscript_is_option(tmp_path):
    """`v.s[i]` is `get_elem?` — an `Option` of the code point `int`."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.s[0])
def f(s: str) -> int | None:
    return 0
"""))
    e = fns[0].ensures[0]
    assert e.children[1].kind == "getelem"
    assert e.children[1].sort is Sort.OPTION
    assert e.children[1].ty.args[0] is Ty.INT


def test_str_body_equality_rejected(tmp_path):
    """`s == t` in a body is the same rejection as `list` equality."""
    with pytest.raises(PyanttError, match="on lists is not supported"):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(s: str, t: str) -> bool:
    return s == t
"""))


def test_str_method_rejected(tmp_path):
    with pytest.raises(PyanttError):
        parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(s: str) -> str:
    return s.upper()
"""))


def test_str_len(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.len(pa.var.s))
def f(s: str) -> int:
    return len(s)
"""))
    assert fns[0].body.kind == "len"
    assert fns[0].ensures[0].children[1].kind == "len"


def test_for_over_str(tmp_path):
    """`for c in s` iterates code points — `c` is an `int`."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(s: str) -> int:
    t = 0
    for c in s:
        t += c
    return t
"""))
    assert len(fns[0].loops) == 1
    helper = fns[0].loops[0]
    assert helper.elem_ty is Ty.INT


def test_bytes_forall_requires(tmp_path):
    """Byte bounds via `all(0 <= b and b <= 255 for b in v.data)`."""
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(
    requires=pa.all(0 <= b and b <= 255 for b in pa.var.data),
    ensures=True,
)
def f(data: bytes) -> int:
    return 0
"""))
    e = fns[0].requires[0]
    assert e.kind == "forall"


def test_str_render_smoke(tmp_path):
    fns = parse_file(write(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == "hi")
def f() -> str:
    return "hi"
"""))
    files = backend.render_project(fns, antt_home="/tmp/antt")
    antt = files["src/example.antt"]
    assert "f : List ℤ" in antt
    assert "[ (of_nat 104), (of_nat 105) ]" in antt


# ---------------------------------------------------------------------------
# bounded-int wrappers — `class X(int)` with `__pa_bounds__`
# ---------------------------------------------------------------------------

_BINT_SRC = """
import pyantt as pa
v = pa.var

class U8(int):
    __pa_bounds__ = (0, 256)

class I8(int):
    __pa_bounds__ = (-128, 128)
"""


def _bound_cmp(e, value, lo_or_hi, var_name):
    """Shape-check one generated `lo ≤ x`/`x < hi` clause."""
    assert e.kind == "cmp" and e.value == value
    const, term = e.children if value == "<=" else (e.children[1], e.children[0])
    assert const.kind == "const" and const.value == lo_or_hi
    return term


def test_bint_param_is_bint_ty(tmp_path):
    fns = parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract(ensures=True)
def f(x: U8) -> int:
    return x
"""))
    ty = fns[0].params[0].ty
    assert ty.kind == "bint" and ty.name == "U8"
    assert ty.bounds == (0, 256) and ty.sort is Sort.INT
    # nominal — a `bint` is not `int`, and two same-bounds classes differ
    assert ty != Ty.INT
    assert ty == Ty.bounded("U8", 0, 256, module="example")
    assert ty != Ty.bounded("U8", 0, 256, module="other")
    assert ty != Ty.bounded("U16", 0, 256, module="example")
    # but `int` and bounded ints interconvert at boundaries
    assert tys_compatible(ty, Ty.INT) and tys_compatible(Ty.INT, ty)


def test_bint_bound_requires_and_ensures(tmp_path):
    fns = parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract(requires=v.a < v.b, ensures=True)
def f(a: U8, b: U8, p: I8) -> int:
    return a
"""))
    req = fns[0].requires
    # generated bound clauses precede the user-written requires
    assert len(req) == 7
    assert _bound_cmp(req[0], "<=", 0, "a").value == "a"
    assert _bound_cmp(req[1], "<", 256, "a").value == "a"
    assert _bound_cmp(req[2], "<=", 0, "b").value == "b"
    assert _bound_cmp(req[3], "<", 256, "b").value == "b"
    assert _bound_cmp(req[4], "<=", -128, "p").value == "p"
    assert _bound_cmp(req[5], "<", 128, "p").value == "p"
    assert req[6].value == "<"  # the user clause `a < b`


def test_bint_return_ensures(tmp_path):
    fns = parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract()
def f(x: U8) -> U8:
    return x
"""))
    ens = fns[0].ensures
    assert len(ens) == 2
    assert _bound_cmp(ens[0], "<=", 0, "result").kind == "result"
    assert _bound_cmp(ens[1], "<", 256, "result").kind == "result"


def test_bint_ctor_narrows(tmp_path):
    fns = parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract()
def f(x: int) -> U8:
    y = U8(x)
    return y
"""))
    body = fns[0].body
    assert body.kind == "var" and body.ty.kind == "bint" and body.ty.name == "U8"


def test_bint_ctor_literal_range(tmp_path):
    fns = parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract()
def f() -> U8:
    return U8(255)
"""))
    assert fns[0].body.ty.name == "U8"
    with pytest.raises(PyanttError, match="outside the type's range"):
        parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract()
def f() -> U8:
    return U8(300)
""", "b2.py"))
    with pytest.raises(PyanttError, match="outside the type's range"):
        parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract()
def f() -> U8:
    return U8(-1)
""", "b3.py"))
    # negative literals are in range for a signed wrapper
    fns = parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract()
def f() -> I8:
    return I8(-5)
""", "ok.py"))
    assert fns[0].body.ty.name == "I8"


def test_bint_ctor_arity_and_sort(tmp_path):
    with pytest.raises(PyanttError, match="exactly one argument"):
        parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract()
def f() -> U8:
    return U8(3, 4)
"""))
    with pytest.raises(PyanttError, match="expects int, got bool"):
        parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract()
def f() -> U8:
    return U8(True)
""", "b2.py"))


def test_bint_annassign_literal(tmp_path):
    fns = parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract()
def f(x: int) -> U8:
    y: U8 = 7
    return y
"""))
    assert fns[0].body.ty.name == "U8"
    with pytest.raises(PyanttError, match="annotated `U8` — the literal 300 is outside"):
        parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract()
def f(x: int) -> int:
    y: U8 = 300
    return y
""", "b2.py"))


def test_bint_bool_rejected(tmp_path):
    with pytest.raises(PyanttError, match="annotated U8, got bool"):
        parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract()
def f(x: int) -> int:
    y: U8 = True
    return y
"""))


def test_bint_widens_to_int(tmp_path):
    """A `bint` value serves an `int` position — `-> int` returning a U8
    term and `int = U8` assignments both pass."""
    fns = parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract()
def f(x: U8) -> int:
    y: int = x
    return y + 5
"""))
    assert fns[0].return_ty is Ty.INT


def test_bint_missing_bounds_rejected(tmp_path):
    with pytest.raises(PyanttError, match="bounded-int wrappers declare"):
        parse_file(write(tmp_path, """
import pyantt as pa

class NoBounds(int):
    pass

@pa.contract()
def f(x: NoBounds) -> int:
    return x
"""))


def test_bint_bad_bounds_rejected(tmp_path):
    with pytest.raises(PyanttError, match="needs `lo < hi`"):
        parse_file(write(tmp_path, """
import pyantt as pa

class BadBounds(int):
    __pa_bounds__ = (256, 0)

@pa.contract()
def f(x: BadBounds) -> int:
    return x
"""))
    with pytest.raises(PyanttError, match="must be int literals"):
        parse_file(write(tmp_path, """
import pyantt as pa

class NonLit(int):
    __pa_bounds__ = (0, 2 ** 8)

@pa.contract()
def f(x: NonLit) -> int:
    return x
""", "b2.py"))


def test_bint_tuple_component_bounds(tmp_path):
    fns = parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract()
def f(p: tuple[U8, int]) -> int:
    return p[1]
"""))
    req = fns[0].requires
    assert len(req) == 2
    for e, value, k in ((req[0], "<=", 0), (req[1], "<", 256)):
        term = _bound_cmp(e, value, k, "p")
        assert term.kind == "proj" and term.value == 0
        assert term.ty.kind == "bint"


def test_bint_option_bounds(tmp_path):
    fns = parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract()
def f(x: U8 | None) -> int:
    return 0
"""))
    req = fns[0].requires
    assert len(req) == 2 and all(e.kind == "por" for e in req)
    # each clause is `(x ≡ none) ⊎ bound(get_or x dead)`
    assert req[0].children[0].value == "=="
    bound = req[0].children[1]
    assert bound.value == "<=" and bound.children[1].kind == "oget"
    assert bound.children[1].ty.name == "U8"


def test_bint_list_element_bounds(tmp_path):
    fns = parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract()
def f(xs: list[U8]) -> int:
    return 0
"""))
    req = fns[0].requires
    assert len(req) == 2 and all(e.kind == "forall" for e in req)
    bound = req[0].children[2]
    assert bound.value == "<=" and bound.children[1].kind == "getor"
    assert bound.children[1].ty.name == "U8"


def test_bint_in_namedtuple_field(tmp_path):
    fns = parse_file(write(tmp_path, _BINT_SRC + """
from typing import NamedTuple

class P(NamedTuple):
    v: U8
    n: int

@pa.contract()
def f(p: P) -> int:
    return p.n
"""))
    req = fns[0].requires
    assert len(req) == 2
    term = _bound_cmp(req[0], "<=", 0, "p")
    assert term.kind == "proj" and term.value == 0


def test_bint_in_contract_exprs(tmp_path):
    fns = parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract(requires=v.x < 256, ensures=U8(v.result) >= 0)
def f(x: int) -> U8:
    return U8(x)
"""))
    # `U8(…)` in a contract narrows the term to the wrapper type
    assert fns[0].ensures[0].children[0].ty.name == "U8"


def test_bint_recursion_auto_measure(tmp_path):
    """A `ℤ`-sorted `bint` param is the default `decreases` measure."""
    fns = parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract()
def countdown(n: U8) -> U8:
    if n == 0:
        return 0
    return countdown(U8(n - 1))
"""))
    d = fns[0].decreases
    assert d is not None and d.kind == "var" and d.value == "n"


def test_bint_render_smoke(tmp_path):
    fns = parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract(requires=v.a + v.b < 256)
def add(a: U8, b: U8) -> U8:
    return a + b
"""))
    files = backend.render_project(fns, antt_home="/tmp/antt")
    antt = files["src/example.antt"]
    assert "pub add : ℤ → ℤ → ℤ" in antt
    # bound clauses render as `≤` telescopes, params then result
    assert "((𝟘 ≤ a)) → ((a < of_nat 256))" in antt
    assert "((𝟘 ≤ add a b)) × ((add a b < of_nat 256))" in antt
    # no record decl is emitted for the wrapper
    assert "pub record" not in antt


def test_bint_render_option_and_list(tmp_path):
    fns = parse_file(write(tmp_path, _BINT_SRC + """
@pa.contract()
def f(x: U8 | None) -> U8 | None:
    return x
"""))
    files = backend.render_project(fns, antt_home="/tmp/antt")
    antt = files["src/example.antt"]
    assert "Option ℤ → Option ℤ" in antt
    assert "(x ≡ none) ⊎ (𝟘 ≤ get_or (x) (𝟘))" in antt

# semantic-delta warnings (docs/subset.md §3.3)
# ---------------------------------------------------------------------------

def _warned(tmp_path, source: str, name: str = "example.py"):
    """parse_file + collect semantic-delta warnings."""
    from pyantt.warnings import Warnings

    w = Warnings()
    parse_file(write(tmp_path, source, name), warnings=w)
    return w.items


def _deltas(items) -> list[str]:
    return [w.delta for w in items]


def test_warn_int_floordiv_mod(tmp_path):
    items = _warned(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int, y: int) -> int:
    return x // y - x % y
""")
    assert _deltas(items) == ["int-division", "int-division"]
    assert all("Euclidean" in w.message for w in items)
    assert all("§3.3" in w.message for w in items)


def test_warn_int_div_in_contract(tmp_path):
    """`//` inside a contract clause warns the same as in a body."""
    items = _warned(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.result == pa.var.x // pa.var.y)
def f(x: int, y: int) -> int:
    return x
""")
    assert _deltas(items) == ["int-division"]


def test_warn_int_div_suppressed_by_requires(tmp_path):
    items = _warned(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.y > 0, ensures=True)
def f(x: int, y: int) -> int:
    return x // y

@pa.contract(requires=0 < pa.var.y, ensures=True)
def g(x: int, y: int) -> int:
    return x % y

@pa.contract(requires=pa.var.y >= 1, ensures=True)
def h(x: int, y: int) -> int:
    return x // y
""")
    assert items == []


def test_warn_int_div_literal_divisors(tmp_path):
    items = _warned(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int:
    return x // 3 + x % 5 - x // -2
""")
    # only `x // -2` exercises the divergence
    assert _deltas(items) == ["int-division"]


def test_warn_int_div_nonzero_is_not_enough(tmp_path):
    """`y != 0` does not silence `//` — a negative divisor still diverges."""
    items = _warned(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.y != 0, ensures=True)
def f(x: int, y: int) -> int:
    return x // y
""")
    assert _deltas(items) == ["int-division"]


def test_warn_rat_division(tmp_path):
    items = _warned(tmp_path, """
import pyantt as pa
from fractions import Fraction

@pa.contract(ensures=True)
def f(x: Fraction, y: Fraction) -> Fraction:
    return x / y

@pa.contract(requires=pa.var.y != 0, ensures=True)
def g(x: Fraction, y: Fraction) -> Fraction:
    return x / y

@pa.contract(ensures=True)
def h(x: int, d: int) -> Fraction:
    return Fraction(x, d) + Fraction(1, 3) - x ** 0
""")
    # `x / y` in f and the computed `Fraction(x, d)` denominator; the
    # guarded `g` and the literal `Fraction(1, 3)` stay quiet
    assert _deltas(items) == ["rat-division", "rat-division"]


def test_warn_rat_negative_power(tmp_path):
    items = _warned(tmp_path, """
import pyantt as pa
from fractions import Fraction

@pa.contract(ensures=True)
def f(x: Fraction) -> Fraction:
    return x ** -1

@pa.contract(requires=pa.var.x != 0, ensures=True)
def g(x: Fraction) -> Fraction:
    return x ** -2
""")
    assert _deltas(items) == ["rat-division"]


def test_warn_float_division(tmp_path):
    items = _warned(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: float, y: float) -> float:
    return x / y

@pa.contract(requires=pa.var.y != 0.0, ensures=True)
def g(x: float, y: float) -> float:
    return x / y

@pa.contract(ensures=True)
def h(x: float) -> float:
    return x / 2.0
""")
    assert _deltas(items) == ["float-division"]


def test_warn_float_eq_is_faithful(tmp_path):
    """`==` on floats is IEEE `eq` — same as Python; no warning."""
    items = _warned(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: float, y: float) -> bool:
    return x == y

@pa.contract(ensures=pa.var.x == pa.var.y)
def g(x: float, y: float) -> float:
    return x
""")
    assert items == []


def test_warn_raise_lowers_to_none(tmp_path):
    items = _warned(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int) -> int | None:
    if x < 0:
        raise ValueError("negative")
    return x
""")
    assert _deltas(items) == ["raise-none"]
    assert "exception value" in items[0].message


def test_warn_str_bytes_annotations(tmp_path):
    items = _warned(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(data: bytes) -> bytes:
    return data

@pa.contract(ensures=True)
def g(s: str, xs: list[str]) -> int:
    return 0
""")
    assert _deltas(items) == ["bytes", "bytes", "str", "str"]


def test_warn_bint_annotation(tmp_path):
    items = _warned(tmp_path, _BINT_SRC + """
@pa.contract(ensures=True)
def f(x: U8) -> int:
    return x
""")
    assert _deltas(items) == ["bint"]


def test_warn_bint_divisor_suppresses(tmp_path):
    """`x // y` with `y: Pos` — the generated `1 ≤ y` requires silences it."""
    items = _warned(tmp_path, """
import pyantt as pa

class Pos(int):
    __pa_bounds__ = (1, 100)

@pa.contract(ensures=True)
def f(x: int, y: Pos) -> int:
    return x // y
""")
    assert _deltas(items) == ["bint"]  # the annotation warning only


def test_warn_contract_index(tmp_path):
    items = _warned(tmp_path, """
import pyantt as pa

@pa.contract(ensures=pa.var.xs[pa.var.i] == pa.var.xs[0])
def f(xs: list[int], i: int) -> bool:
    return True

@pa.contract(requires=pa.var.i >= 0, ensures=pa.var.xs[pa.var.i] == 0)
def g(xs: list[int], i: int) -> bool:
    return True

@pa.contract(ensures=pa.all(pa.var.xs[i] >= 0 for i in pa.range(0, pa.len(pa.var.xs))))
def h(xs: list[int]) -> bool:
    return True
""")
    # `v.xs[v.i]` warns in f (i may be negative → clamps to xs[0]);
    # `xs[0]` is a safe literal, `i >= 0` guards g, the pa.range binder
    # guards h.
    assert _deltas(items) == ["index"]


def test_warn_slice_clamp(tmp_path):
    """A slice bound not provably ≥ 0 exercises the `up`-clamp delta —
    it warns once per slice, suppressed by sign facts and provably
    nonneg bounds like `len(xs) // 2`."""
    items = _warned(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=True)
def f(xs: list[int], k: int) -> list[int]:
    return xs[k:]

@pa.contract(ensures=True)
def g(xs: list[int]) -> list[int]:
    return xs[:len(xs) // 2]

@pa.contract(requires=pa.var.k >= 0, ensures=True)
def h(xs: list[int], k: int) -> list[int]:
    return xs[:k]
""")
    assert _deltas(items) == ["slice-clamp"]
    assert "clamps" in items[0].message and "§3.3" in items[0].message


def test_warn_slice_clamp_in_contract(tmp_path):
    """Contract slices warn the same; `pa.range` binders suppress."""
    items = _warned(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(ensures=v.result[:v.i] == v.xs[:v.i])
def f(xs: list[int], i: int) -> list[int]:
    return xs

@pa.contract(ensures=pa.all(
    v.xs[i] == v.xs[:i + 1][i] for i in pa.range(0, pa.len(v.xs))))
def g(xs: list[int]) -> bool:
    return True
""")
    # two unguarded `i` bounds in f; g's `i + 1` bound and `[i]` reads
    # are suppressed by the `pa.range(0, …)` binder
    assert _deltas(items) == ["slice-clamp", "slice-clamp"]


def test_no_warnings_clean_file(tmp_path):
    items = _warned(tmp_path, """
import pyantt as pa

@pa.contract(requires=pa.var.x >= 0, ensures=pa.var.result >= pa.var.x)
def increment(x: int) -> int:
    return x + 1
""")
    assert items == []


def test_warn_dedup_same_line(tmp_path):
    """Distinct sites of the same delta each warn — but the signature
    and decl passes resolving the same annotation emit it once."""
    items = _warned(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int, y: int) -> int:
    return x // y - x // y
""")
    assert _deltas(items) == ["int-division", "int-division"]


def test_warning_format(tmp_path):
    items = _warned(tmp_path, """
import pyantt as pa

@pa.contract(ensures=True)
def f(x: int, y: int) -> int:
    return x // y
""")
    w = items[0]
    assert w.format().startswith(f"warning: {w.file}:{w.loc.line}: ")
    assert w.file.endswith("example.py")


def test_warn_deep_disjunction_and_negated(tmp_path):
    """`(req and not P) or … or (req and not P)` — the auth PoC's deep
    `⊎`-of-`⊎` "rejected ⇒ a failure mode holds" shape — warns."""
    items = _warned(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=(v.result == True)
        or (v.x < v.lo)
        or (v.x > v.hi)
        or (v.req and not (v.y > 0))
        or (v.req2 and not (v.z > 0)),
)
def f(x: int, lo: int, hi: int, y: int, z: int, req: bool, req2: bool) -> bool:
    return x > 0
""")
    assert _deltas(items) == ["deep-disjunction"]
    assert "§3.2" in items[0].message


def test_warn_deep_disjunction_positive_restatement_quiet(tmp_path):
    """The same clause with `x <= 0` instead of `not (1 <= x)` is the
    documented workaround — no warning."""
    items = _warned(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=(v.result == True)
        or (v.x < v.lo)
        or (v.x > v.hi)
        or (v.req and v.y <= 0)
        or (v.req2 and v.z <= 0),
)
def f(x: int, lo: int, hi: int, y: int, z: int, req: bool, req2: bool) -> bool:
    return x > 0
""")
    assert _deltas(items) == []


def test_warn_deep_disjunction_shallow_clauses_quiet(tmp_path):
    """One `premise or result` clause per failure mode — the PoC's
    other workaround — stays quiet."""
    items = _warned(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=(
        (v.x >= v.lo) or (v.result == False),
        (v.x <= v.hi) or (v.result == False),
        (not v.req) or (v.y > 0) or (v.result == False),
    ),
)
def f(x: int, lo: int, hi: int, y: int, req: bool) -> bool:
    return x > 0
""")
    assert _deltas(items) == []


def test_warn_deep_disjunction_five_bare_nots(tmp_path):
    """Five `not`-headed disjuncts measured to exhaust `grind`'s
    budget; four do not warn."""
    items = _warned(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=(v.result == True)
        or not (v.a > 0)
        or not (v.b > 0)
        or not (v.c > 0)
        or not (v.d > 0)
        or not (v.e > 0),
)
def f(a: int, b: int, c: int, d: int, e: int) -> bool:
    return a > 0

@pa.contract(
    ensures=(v.result == True)
        or not (v.a > 0)
        or not (v.b > 0)
        or not (v.c > 0)
        or not (v.d > 0),
)
def g(a: int, b: int, c: int, d: int) -> bool:
    return a > 0
""")
    assert _deltas(items) == ["deep-disjunction"]


def test_warn_deep_disjunction_single_and_negated_quiet(tmp_path):
    """One `and`-nested `not` disjunct — or `!=` (a `cmp`, not a
    `pnot`) — is inside `grind`'s budget."""
    items = _warned(tmp_path, """
import pyantt as pa

v = pa.var

@pa.contract(
    ensures=(v.result == True) or (v.x != 1 and v.x != 2)
        or (v.req and not (v.y > 0)),
)
def f(x: int, y: int, req: bool) -> bool:
    return x > 0
""")
    assert _deltas(items) == []
