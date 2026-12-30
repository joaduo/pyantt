"""Numeric lowering helpers shared by contract and body translation:
int/`Fraction`/float arithmetic nodes, the `Fraction(...)` constructor,
`abs`/`min`/`max`, and the int↔RAT promotion rules.

`Fraction` values are ℚ-sorted (`Sort.RAT`/`Ty.RAT`); `promote_pair`
lifts a mixed int/RAT operand pair — see `docs/subset.md`.
"""

from __future__ import annotations

import ast
from collections.abc import Callable

from .errors import Loc, PyanttError
from .ir import Expr, ExprKind, Sort, Ty, promote_int_literal


def power_expr(left: Expr, right: Expr, loc: Loc) -> Expr:
    """`**` -> AnTT `^`, whose exponent is a `ℕ`, not a `ℤ`.

    Only a non-negative integer literal is accepted as the exponent; a
    literal base is folded. Variable exponents would need a `ℕ`-sorted IR
    type, which the subset does not have.
    """
    if not (
        right.kind == ExprKind.CONST
        and right.sort is Sort.INT
        and isinstance(right.value, int)
        and right.value >= 0
    ):
        raise PyanttError(
            "the exponent of `**` must be a non-negative integer literal "
            "(AnTT's `^` takes a natural number)",
            right.loc or loc,
        )
    exponent = int(right.value)
    if left.kind == ExprKind.CONST and isinstance(left.value, int):
        return Expr.const(int(left.value) ** exponent, loc=loc)
    nat = Expr(ExprKind.NCONST, Sort.INT, value=exponent, loc=right.loc)
    return Expr(ExprKind.BINOP, Sort.INT, value="**", children=(left, nat), loc=loc, ty=Ty.INT)


def float_arith(op: str, left: Expr, right: Expr, loc: Loc) -> Expr:
    """Float `+ - * /` -> IR `binop` of sort FLOAT (backend: `Arithmetic.*`).

    Int literals on either side are promoted (`x * 2` where `x` is float);
    an int *expression* mixed with a float is rejected — Python's int↔float
    coercion is exact where `of_int` would round. Literal pairs fold: Python
    float ops are IEEE binary64, so folding is exact — except `/` by a
    literal zero, which Python rejects but IEEE defines (`inf`/`nan`); that
    case stays symbolic so the model reports what IEEE does.
    """
    for side, e in (("left", left), ("right", right)):
        if e.sort is Sort.INT:
            promoted = promote_int_literal(e)
            if promoted is None:
                raise PyanttError(
                    f"cannot mix an int expression with a float in `{op}` "
                    f"({side} side; only int literals promote)",
                    e.loc or loc,
                )
            if side == "left":
                left = promoted
            else:
                right = promoted
    if left.sort is not Sort.FLOAT or right.sort is not Sort.FLOAT:
        raise PyanttError(f"operator `{op}` requires float operands", loc)
    if left.kind == ExprKind.CONST and right.kind == ExprKind.CONST:
        lv, rv = float(left.value), float(right.value)
        if op == "/" and rv == 0.0:
            pass  # IEEE: x/0 -> inf or nan; Python raises — keep symbolic
        else:
            try:
                v = {"+": lv + rv, "-": lv - rv, "*": lv * rv, "/": lv / rv}[op]
            except ZeroDivisionError:
                v = None
            if v is not None:
                return Expr.const(v, loc=loc)
    return Expr(ExprKind.BINOP, Sort.FLOAT, value=op, children=(left, right), loc=loc, ty=Ty.FLOAT)


def rat_of(e: Expr, loc: Loc | None = None) -> Expr:
    """ℤ → ℚ promotion (`of_int`) — an *exact* embedding, so any int
    expression promotes (unlike int→float, where `of_int` would round)."""
    assert e.sort is Sort.INT
    return Expr(ExprKind.OFINT, Sort.RAT, children=(e,), loc=loc or e.loc, ty=Ty.RAT)


def rat_arith(op: str, left: Expr, right: Expr, loc: Loc) -> Expr:
    """Fraction `+ - * /` -> IR `binop` of sort RAT (backend: `radd`/`rsub`/
    `rmul`/`rdiv` on `native.Rat.ℚ`).

    Int operands promote via `of_int`; `/` is `x * inv y` — total at
    `y = 0` (`x / 0 ≡ 0`, the junk-value convention where Python raises
    `ZeroDivisionError`).
    """
    if left.sort is Sort.INT:
        left = rat_of(left)
    if right.sort is Sort.INT:
        right = rat_of(right)
    if left.sort is not Sort.RAT or right.sort is not Sort.RAT:
        raise PyanttError(
            f"operator `{op}` requires Fraction operands "
            f"(got {left.ty.value if left.ty else left.sort.value} and "
            f"{right.ty.value if right.ty else right.sort.value})",
            loc,
        )
    return Expr(ExprKind.BINOP, Sort.RAT, value=op, children=(left, right), loc=loc, ty=Ty.RAT)


def rat_power_expr(left: Expr, right: Expr, loc: Loc) -> Expr:
    """Fraction `**` -> `rpow` (`◌^◌ : ℚ → ℕ → ℚ`); a negative int-literal
    exponent is `1 / x^|k|` (the total `/` — Python computes `x**-k` the
    same way for `x ≠ 0`)."""
    if left.sort is not Sort.RAT:
        raise PyanttError(
            "the base of `**` on a Fraction must be a Fraction "
            "(an int base with a Fraction exponent yields a float)",
            loc,
        )
    if not (
        right.kind == ExprKind.CONST
        and right.sort is Sort.INT
        and isinstance(right.value, int)
        and not isinstance(right.value, bool)
    ):
        raise PyanttError(
            "the exponent of `**` on a Fraction must be an int literal "
            "(AnTT's `◌^◌ : ℚ → ℕ → ℚ` takes a natural number)",
            right.loc or loc,
        )
    k = int(right.value)
    nat = Expr(ExprKind.NCONST, Sort.INT, value=abs(k), loc=right.loc)
    pow_ = Expr(ExprKind.BINOP, Sort.RAT, value="**", children=(left, nat), loc=loc, ty=Ty.RAT)
    if k >= 0:
        return pow_
    return Expr(
        ExprKind.BINOP, Sort.RAT, value="/",
        children=(rat_of(Expr.const(1, loc=loc)), pow_), loc=loc, ty=Ty.RAT,
    )


def _int_literal(node: ast.expr) -> int | None:
    """An AST int literal `k` or `-k` (not a bool), else None."""
    if (
        isinstance(node, ast.Constant)
        and isinstance(node.value, int)
        and not isinstance(node.value, bool)
    ):
        return int(node.value)
    if (
        isinstance(node, ast.UnaryOp)
        and isinstance(node.op, ast.USub)
        and isinstance(node.operand, ast.Constant)
        and isinstance(node.operand.value, int)
        and not isinstance(node.operand.value, bool)
    ):
        return -int(node.operand.value)
    return None


def fraction_literal(
    display: str,
    node: ast.Call,
    translate: "Callable[[ast.expr], Expr]",
    loc: Loc,
) -> Expr:
    """A `Fraction(...)` constructor call -> a RAT-sorted term.

    `Fraction()` is 0; `Fraction(x)` promotes an int (`of_int`) or passes
    a Fraction through; `Fraction(n, d)` emits `fraction n d` for a
    literal denominator (sign-normalized to the numerator, matching
    Python) or `of_int n / of_int d` for a computed one — the latter is
    total at `d = 0` (junk `0`, where Python raises). String/float
    arguments are rejected (`Fraction("1/2")`, `Fraction(1.5)`).
    """
    if node.keywords or any(isinstance(a, ast.Starred) for a in node.args):
        raise PyanttError(f"`{display}` takes positional arguments only", loc)
    if not node.args:
        return rat_of(Expr.const(0, loc=loc))
    if len(node.args) > 2:
        raise PyanttError(
            f"`{display}` takes 0–2 arguments, got {len(node.args)}", loc
        )
    args = [translate(a) for a in node.args]
    for e, a in zip(args, node.args):
        if e.sort is not Sort.INT:
            if len(args) == 1 and e.sort is Sort.RAT:
                return e  # `Fraction(f)` on a Fraction is `f`
            raise PyanttError(
                f"`{display}` needs int arguments (got "
                f"{e.ty.value if e.ty else e.sort.value})",
                Loc.from_node(a),
            )
    if len(args) == 1:
        return rat_of(args[0])
    n, d = args
    d_lit = _int_literal(node.args[1])
    if d_lit is None:
        return Expr(
            ExprKind.BINOP, Sort.RAT, value="/", children=(rat_of(n), rat_of(d)),
            loc=loc, ty=Ty.RAT,
        )
    if d_lit == 0:
        raise PyanttError(
            f"`{display}` with denominator 0 raises `ZeroDivisionError` "
            "in Python — this literal is statically rejected",
            Loc.from_node(node.args[1]),
        )
    if d_lit < 0:
        d_lit = -d_lit
        n = (
            Expr.const(-int(n.value), loc=loc)
            if n.kind == ExprKind.CONST
            else Expr(ExprKind.NEG, Sort.INT, children=(n,), loc=loc, ty=Ty.INT)
        )
    return Expr(ExprKind.FRAC, Sort.RAT, value=d_lit, children=(n,), loc=loc, ty=Ty.RAT)


def num_builtin(name: str, args: list[Expr], loc: Loc) -> Expr:
    """`abs`/`min`/`max` (bare in bodies, `pa.` in contracts) -> `cond`.

    `min(a, b)` lowers to `b if b < a else a` and `max(a, b)` to
    `b if a < b else a` — Python's strict-comparison semantics, which
    also reproduces its NaN asymmetry on floats (`min(nan, 1)` is `nan`
    but `min(1, nan)` is `1`); on ints this is the usual
    `cond (leb a b) a b`. `abs(x)` is `x if 0 <= x else -x`. `min`/`max`
    fold n-ary calls left-to-right (`min(a, b, c)` is `min(min(a,b),c)`,
    matching Python's sequential scan). Literal arguments fold.
    """
    if name == "abs":
        if len(args) != 1:
            raise PyanttError(f"`{name}` takes exactly one argument", loc)
        e = args[0]
        if e.sort not in (Sort.INT, Sort.FLOAT, Sort.RAT):
            raise PyanttError(
                f"`{name}` requires an int, float or Fraction operand "
                f"(got {e.ty.value if e.ty else e.sort.value})",
                loc,
            )
        if e.kind == ExprKind.CONST:
            return Expr.const(abs(e.value), loc=loc)
        zero = (
            rat_of(Expr.const(0, loc=e.loc))
            if e.sort is Sort.RAT
            else Expr.const(0.0 if e.sort is Sort.FLOAT else 0, loc=e.loc)
        )
        test = Expr(ExprKind.CMP, Sort.BOOL, value="<=", children=(zero, e), loc=loc, ty=Ty.BOOL)
        neg = Expr(ExprKind.NEG, e.sort, children=(e,), loc=loc, ty=e.ty)
        return Expr(ExprKind.ITE, e.sort, children=(test, e, neg), loc=loc, ty=e.ty)
    if len(args) < 2:
        raise PyanttError(f"`{name}` takes at least two arguments", loc)
    acc = args[0]
    for arg in args[1:]:
        left, right = promote_pair(acc, arg, loc)
        if left.sort is not right.sort or left.sort not in (Sort.INT, Sort.FLOAT, Sort.RAT):
            raise PyanttError(
                f"`{name}` requires int, float or Fraction operands "
                f"(got {left.ty.value if left.ty else left.sort.value}"
                f"{' vs ' + (right.ty.value if right.ty else right.sort.value) if left.sort is not right.sort else ''})",
                loc,
            )
        if left.kind == ExprKind.CONST and right.kind == ExprKind.CONST:
            pick = min if name == "min" else max
            acc = Expr.const(pick(left.value, right.value), loc=loc)
            continue
        # `b < a ? b : a` for min, `a < b ? b : a` for max
        first, second = (right, left) if name == "min" else (left, right)
        test = Expr(
            ExprKind.CMP, Sort.BOOL, value="<", children=(first, second), loc=loc, ty=Ty.BOOL
        )
        acc = Expr(
            ExprKind.ITE, left.sort, children=(test, right, left), loc=loc,
            ty=left.ty if left.ty == right.ty else None,
        )
    return acc


def promote_pair(left: Expr, right: Expr, loc: Loc) -> tuple[Expr, Expr]:
    """Promote an int literal when the other comparison side is FLOAT;
    promote any int operand when the other side is RAT (`of_int` is
    exact). A FLOAT/RAT mix is rejected — `float` and `Fraction` have no
    common faithful sort."""
    if left.sort is Sort.RAT and right.sort is Sort.INT:
        right = rat_of(right)
    elif right.sort is Sort.RAT and left.sort is Sort.INT:
        left = rat_of(left)
    if left.sort is Sort.FLOAT and right.sort is Sort.INT:
        promoted = promote_int_literal(right)
        if promoted is None:
            raise PyanttError(
                "cannot compare a float with an int expression "
                "(only int literals promote)",
                right.loc or loc,
            )
        right = promoted
    elif right.sort is Sort.FLOAT and left.sort is Sort.INT:
        promoted = promote_int_literal(left)
        if promoted is None:
            raise PyanttError(
                "cannot compare a float with an int expression "
                "(only int literals promote)",
                left.loc or loc,
            )
        left = promoted
    return left, right


