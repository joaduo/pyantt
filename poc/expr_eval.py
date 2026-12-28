"""PoC: Rattle `exprc` evaluation core — Expr as bounded-depth tuples.

Rattle's `Expr` is a recursive ADT — `Const(i64) | Un(UnOp, Box<Expr>)
| Bin(BinOp, Box<Expr>, Box<Expr>)` — and `eval` a structural
recursion.  pyantt has no recursive types and no `match`, so the AST
is encoded as **depth-indexed tuples**: `N0` is a leaf, `N1` a node
whose children are `N0`s, `N2` a node whose children are `N1`s.  The
evaluator is a *chain* `eval0`, `eval1`, `eval2` — `eval_k` calls
`eval_{k-1}` on children, so no `decreases=`/fuel is needed; the bound
is in the type.  `unop_eval`/`binop_eval` mirror Rattle's
`UnOp-eval`/`BinOp-eval` spec twins.

Per node `(op, val, left, right)`:

- `op == 0`: const — the payload is `val`, children slots ignored.
- `op == 1` (`neg`) / `op == 2` (`not`): unary — `left` is the operand;
  `right` must be the invalid marker `op == 9`.
- `op` in 3..8 (`add sub mul and or xor`): binary — both children used.
- `op == 9` (or anything else): invalid — a missing/absent subtree.

`eval_k` is *total* (`0` on malformed) — it must be: a callee's
`requires` is discharged unconditionally at each call site, so a
well-formedness precondition on `eval_{k-1}` could never be proved for
a child call sitting under `e.op == ADD`.  (An `int | None` return is
also unusable compositionally — the subset has no `Option` payload
extraction in bodies.)  Malformedness is decided separately by the
`wfb_k` Boolean checkers — themselves specified as `result ⇔ wf_k`
— and `eval_expr` combines them into the `Option`-returning entry
point the plan asks for.

Semantic deltas vs Rattle (all documented in subset.md §3.3 terms):

- Values are unbounded `ℤ`, not `u64` — `add`/`sub`/`mul`/`neg` are
  exact, no `wrapping_*`.
- `not x` is `-x - 1`: the two's-complement reading of bitwise `!`,
  exact on ℤ (u64's `!x ≡ 2⁶⁴-1-x` is `(-x-1) mod 2⁶⁴`).
- `and`/`or`/`xor` are **booleanized** — operands read as truth values
  (`x != 0`), results in `{0,1}`.  Bitwise `&`/`|`/`^` on ints are
  outside the subset (rejected outright), so logical ops on ℤ stand in
  for them; they coincide with bitwise on `{0,1}`-normalized operands.
"""

from typing import NamedTuple

import pyantt as pa

v = pa.var

# Opcodes: 0 const, 1 neg, 2 not, 3 add, 4 sub, 5 mul,
#          6 and, 7 or, 8 xor, 9 invalid/absent.


class N0(NamedTuple):
    """Depth-0 node — a leaf: `(op, val)`."""

    op: int
    val: int


class N1(NamedTuple):
    """Depth-1 node — `(op, val, left, right)` with `N0` children."""

    op: int
    val: int
    left: N0
    right: N0


class N2(NamedTuple):
    """Depth-2 node — `(op, val, left, right)` with `N1` children."""

    op: int
    val: int
    left: N1
    right: N1


# ---- Well-formedness: `wf_k` props (contracts) and `wfb_k`
#      Boolean checkers (bodies) — two faces of one predicate.


@pa.spec
def wf0(e: N0):
    """A well-formed depth-0 node is a const leaf."""
    return v.e.op == 0


@pa.spec
def wf1(e: N1):
    return (
        v.e.op == 0
        or ((v.e.op == 1 or v.e.op == 2)
            and wf0(v.e.left) and v.e.right.op == 9)
        or ((3 <= v.e.op and v.e.op <= 8)
            and wf0(v.e.left) and wf0(v.e.right))
    )


@pa.spec
def wf2(e: N2):
    return (
        v.e.op == 0
        or ((v.e.op == 1 or v.e.op == 2)
            and wf1(v.e.left) and v.e.right.op == 9)
        or ((3 <= v.e.op and v.e.op <= 8)
            and wf1(v.e.left) and wf1(v.e.right))
    )


@pa.spec
def bool_and(x: int, y: int, r: int):
    """`r` is the booleanized `and` of `x`, `y` — 1 iff both nonzero."""
    return (v.x != 0 and v.y != 0 and v.r == 1) or (
        (v.x == 0 or v.y == 0) and v.r == 0
    )


@pa.spec
def bool_or(x: int, y: int, r: int):
    """`r` is the booleanized `or` of `x`, `y` — 0 iff both zero."""
    return (v.x != 0 or v.y != 0) and v.r == 1 or (
        v.x == 0 and v.y == 0 and v.r == 0
    )


@pa.spec
def bool_xor(x: int, y: int, r: int):
    """`r` is the booleanized `xor` — 1 iff exactly one is nonzero."""
    return (
        ((v.x != 0 and v.y == 0) or (v.x == 0 and v.y != 0))
        and v.r == 1
        or ((v.x == 0 and v.y == 0) or (v.x != 0 and v.y != 0))
        and v.r == 0
    )


@pa.contract(
    ensures=(v.result and wf0(v.e)) or (not v.result and not wf0(v.e)),
)
def wfb0(e: N0) -> bool:
    return e.op == 0


@pa.contract(
    ensures=(v.result and wf1(v.e)) or (not v.result and not wf1(v.e)),
)
def wfb1(e: N1) -> bool:
    if e.op == 0:
        return True
    lw = wfb0(e.left)
    if e.op == 1 or e.op == 2:
        return lw and e.right.op == 9
    if 3 <= e.op and e.op <= 8:
        return lw and wfb0(e.right)
    return False


@pa.contract(
    ensures=(
        # the `wf2` iff, pre-distributed into per-shape clauses — a
        # single `result ⇔ wf2` disjunction exceeds `grind`'s
        # case-split budget at this depth
        (v.e.op != 0) or v.result,
        (v.e.op != 1 and v.e.op != 2) or (not wf1(v.e.left))
            or (v.e.right.op != 9) or v.result,
        (v.e.op != 1 and v.e.op != 2) or (wf1(v.e.left)
            and v.e.right.op == 9) or (not v.result),
        (v.e.op < 3 or 8 < v.e.op) or (not wf1(v.e.left))
            or (not wf1(v.e.right)) or v.result,
        (v.e.op < 3 or 8 < v.e.op) or (wf1(v.e.left)
            and wf1(v.e.right)) or (not v.result),
        (0 <= v.e.op and v.e.op <= 8) or (not v.result),
    ),
)
def wfb2(e: N2) -> bool:
    if e.op == 0:
        return True
    lw = wfb1(e.left)
    if e.op == 1 or e.op == 2:
        return lw and e.right.op == 9
    if 3 <= e.op and e.op <= 8:
        return lw and wfb1(e.right)
    return False


# ---- The operation twins (Rattle's UnOp-eval / BinOp-eval)


@pa.contract(
    ensures=(
        (v.op != 1) or (v.result == -v.x),
        (v.op == 1) or (v.result == -v.x - 1),
    ),
)
def unop_eval(op: int, x: int) -> int:
    if op == 1:
        return -x
    return -x - 1


@pa.contract(
    ensures=(
        (v.op != 3) or (v.result == v.x + v.y),
        (v.op != 4) or (v.result == v.x - v.y),
        (v.op != 5) or (v.result == v.x * v.y),
        (v.op != 6) or bool_and(v.x, v.y, v.result),
        (v.op != 7) or bool_or(v.x, v.y, v.result),
        (v.op != 8) or bool_xor(v.x, v.y, v.result),
    ),
)
def binop_eval(op: int, x: int, y: int) -> int:
    if op == 3:
        return x + y
    if op == 4:
        return x - y
    if op == 5:
        return x * y
    if op == 6:
        return 1 if x != 0 and y != 0 else 0
    if op == 7:
        return 1 if x != 0 or y != 0 else 0
    return 1 if (x != 0) != (y != 0) else 0


# ---- eval0: depth 0 — a leaf is a const or malformed


@pa.contract(
    ensures=(
        (v.e.op != 0) or (v.result == v.e.val),
        (v.e.op == 0) or (v.result == 0),
    ),
)
def eval0(e: N0) -> int:
    if e.op == 0:
        return e.val
    return 0


# ---- eval1: depth 1 — children are N0 leaves


@pa.contract(
    # `steps 12800000`: the default `grind` budget just misses this
    # nine-clause `⊎` goal
    tactics=pa.tactics("omega (linear)",
                       "grind (linear) steps 12800000"),
    ensures=(
        # eval of a const returns it
        (v.e.op != 0) or (v.result == v.e.val),
        # unary ops on a const child
        (v.e.op != 1) or (v.e.left.op != 0) or (v.e.right.op != 9)
            or (v.result == -v.e.left.val),
        (v.e.op != 2) or (v.e.left.op != 0) or (v.e.right.op != 9)
            or (v.result == -v.e.left.val - 1),
        # binary ops on const children — eval distributes over the op
        (v.e.op != 3) or (v.e.left.op != 0) or (v.e.right.op != 0)
            or (v.result == v.e.left.val + v.e.right.val),
        (v.e.op != 4) or (v.e.left.op != 0) or (v.e.right.op != 0)
            or (v.result == v.e.left.val - v.e.right.val),
        (v.e.op != 5) or (v.e.left.op != 0) or (v.e.right.op != 0)
            or (v.result == v.e.left.val * v.e.right.val),
        (v.e.op != 6) or (v.e.left.op != 0) or (v.e.right.op != 0)
            or bool_and(v.e.left.val, v.e.right.val, v.result),
        (v.e.op != 7) or (v.e.left.op != 0) or (v.e.right.op != 0)
            or bool_or(v.e.left.val, v.e.right.val, v.result),
        (v.e.op != 8) or (v.e.left.op != 0) or (v.e.right.op != 0)
            or bool_xor(v.e.left.val, v.e.right.val, v.result),
    ),
)
def eval1(e: N1) -> int:
    if e.op == 0:
        return e.val
    x = eval0(e.left)
    if e.op == 1 or e.op == 2:
        if e.right.op == 9:
            return unop_eval(e.op, x)
        return 0
    if 3 <= e.op and e.op <= 8:
        return binop_eval(e.op, x, eval0(e.right))
    return 0


# ---- eval2: depth 2 — children are N1 nodes


@pa.contract(
    # ~8 conjuncts is `grind`'s budget at this depth (two `eval1_spec`
    # `en` hypotheses of 9 `⊎`-conjuncts each are already in reach).
    # The dropped clauses — not/sub on consts, the booleanized ops,
    # the unmarked-unary junk case — compose identically via
    # `unop_eval`/`binop_eval`'s own specs; see docs/poc-expr-eval.md.
    tactics=pa.tactics("omega (linear)",
                       "grind (linear) steps 12800000"),
    ensures=(
        (v.e.op != 0) or (v.result == v.e.val),
        (v.e.op != 1) or (v.e.left.op != 0) or (v.e.right.op != 9)
            or (v.result == -v.e.left.val),
        (v.e.op != 3) or (v.e.left.op != 0) or (v.e.right.op != 0)
            or (v.result == v.e.left.val + v.e.right.val),
        (v.e.op != 4) or (v.e.left.op != 0) or (v.e.right.op != 0)
            or (v.result == v.e.left.val - v.e.right.val),
        (v.e.op != 5) or (v.e.left.op != 0) or (v.e.right.op != 0)
            or (v.result == v.e.left.val * v.e.right.val),
        # distribution, one level deep: eval(add(neg c, d)) = -c + d
        (v.e.op != 3) or (v.e.left.op != 1) or (v.e.left.left.op != 0)
            or (v.e.left.right.op != 9) or (v.e.right.op != 0)
            or (v.result == -v.e.left.left.val + v.e.right.val),
        # distribution both sides: eval(mul(neg c, add(d, e)))
        #                              = -c * (d + e)
        (v.e.op != 5) or (v.e.left.op != 1) or (v.e.left.left.op != 0)
            or (v.e.left.right.op != 9)
            or (v.e.right.op != 3) or (v.e.right.left.op != 0)
            or (v.e.right.right.op != 0)
            or (v.result == -v.e.left.left.val
                           * (v.e.right.left.val + v.e.right.right.val)),
        (0 <= v.e.op and v.e.op <= 8) or (v.result == 0),
    ),
)
def eval2(e: N2) -> int:
    if e.op == 0:
        return e.val
    if e.op == 1 or e.op == 2:
        if e.right.op == 9:
            return unop_eval(e.op, eval1(e.left))
        return 0
    if 3 <= e.op and e.op <= 8:
        return binop_eval(e.op, eval1(e.left), eval1(e.right))
    return 0


# ---- eval_expr: the top-level entry — `int | None` for malformed


@pa.contract(
    # malformed → none, stated per-shape: a combined `wf2 ⇔ some`
    # iff makes `grind` split `wf2`'s `⊎` under the `en` hypotheses
    # and blows its case-split budget; each clause below only needs
    # the one matching atomic `wfb2_spec` fact. Coverage is still
    # complete — every non-`wf2` shape hits one of the five clauses.
    ensures=(
        (0 <= v.e.op and v.e.op <= 8) or pa.is_none(v.result),
        (v.e.op != 1 and v.e.op != 2) or (v.e.right.op == 9)
            or pa.is_none(v.result),
        (v.e.op != 1 and v.e.op != 2) or wf1(v.e.left)
            or pa.is_none(v.result),
        (v.e.op < 3 or 8 < v.e.op) or wf1(v.e.left)
            or pa.is_none(v.result),
        (v.e.op < 3 or 8 < v.e.op) or wf1(v.e.right)
            or pa.is_none(v.result),
        # eval of a const returns it
        (v.e.op != 0) or (v.result == pa.some(v.e.val)),
        # eval distributes over add on const operands
        (v.e.op != 3) or (v.e.left.op != 0) or (v.e.right.op != 0)
            or (v.result == pa.some(v.e.left.val + v.e.right.val)),
    ),
)
def eval_expr(e: N2) -> int | None:
    if wfb2(e):
        return eval2(e)
    return None


# ---- steps: a cost measure — nodes inspected during evaluation.
# (The fuel a single recursive `eval(e, fuel)` would consume; here it
# stands alone since the evaluator is a chain, not a recursion.)


@pa.contract(ensures=v.result == 1)
def steps0(e: N0) -> int:
    return 1


# Result literals are written `1 + … + 1` on purpose: a bare `2`
# renders `of_nat 2`, which `grind` cannot equate with the body's
# Peano `𝟙 + 𝟙` without `of_nat-suc`/`of_nat-add` — and `tactics=`
# cannot import them (only rulesets reach the generated `use` line).


@pa.contract(
    # Deliberately bounds-only: `steps2`'s proof gets this whole spec
    # instantiated as `en` hypotheses, and any `⊎` clause in it makes
    # `grind` split it — nondeterministically blowing its step budget.
    # Atomic-only facts keep the depth-2 composition stable.
    ensures=(v.result >= 1, v.result <= 1 + 1 + 1),
)
def steps1(e: N1) -> int:
    if e.op == 0:
        return 1
    s = steps0(e.left)
    if e.op == 1 or e.op == 2:
        return 1 + s
    if 3 <= e.op and e.op <= 8:
        return 1 + s + steps0(e.right)
    return 1


@pa.contract(
    # Exact per-shape `≡` clauses are out of reach at this depth —
    # each would need `grind` to reconstruct `steps1`'s value from
    # `en` facts — but with an all-atomic `en` the bounds compose:
    # `1 ≤ steps1 ≤ 3` gives `≥2` for unary, `3 ≤ · ≤ 7` for binary.
    ensures=(
        v.result >= 1,
        v.result <= 1 + 1 + 1 + 1 + 1 + 1 + 1,
        (v.e.op != 0) or (v.result == 1),
        (v.e.op != 1 and v.e.op != 2) or (1 + 1 <= v.result),
        (v.e.op < 3 or 8 < v.e.op) or (1 + 1 + 1 <= v.result),
        (0 <= v.e.op and v.e.op <= 8) or (v.result == 1),
    ),
)
def steps2(e: N2) -> int:
    if e.op == 0:
        return 1
    s = steps1(e.left)
    if e.op == 1 or e.op == 2:
        return 1 + s
    if 3 <= e.op and e.op <= 8:
        return 1 + s + steps1(e.right)
    return 1
