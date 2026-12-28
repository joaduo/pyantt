<!-- project: pyantt -->

# PoC — exprc eval core: expression evaluator

# PoC — exprc eval core: expression evaluator in verified Python

## Context

Proof-of-concept port (debt #13): Rattle's `examples/exprc` is a
compiler+VM using recursive ADTs, heap, mutation and wrapping
arithmetic — none of which pyantt supports. But its *evaluation core*
re-expresses cleanly: an expression AST as tuples/Option, an
evaluator as pure recursion, specs via the Twinsa-style twin
functions Rattle uses (`twin.eval`).

This PoC reimplements a small expression language in the pyantt
subset and verifies evaluator properties.

## Task

Create `poc/expr_eval.py` in the pyantt repo:

- Expression representation WITHOUT recursive ADTs: a bounded-depth
  encoding — e.g. tuples `(op, left, right)` with `None`/depth bound,
  or a flat list-based AST. Pick the encoding that verifies most
  easily; document the trade-off vs Rattle's `enum Expr`.
- `eval_expr(expr) -> int` (or `int | None` on malformed input —
  E11 `raise`→`none` is available) with `@pa.contract`.
- Ops: const, neg, not, add/sub/mul/and/or/xor on ints — note
  wrapping semantics is OUT (Python ints unbounded = AnTT ℤ; use
  plain arithmetic and document the delta, or bound inputs).
- Verify at least: eval of a const returns it; eval distributes over
  a simple rewrite (e.g. `eval(add(x,y)) == eval(x)+eval(y)` if
  expressible); malformed → `none`.
- Stretch: a `steps`/`turns`-style measure or spec function via
  `@pa.spec` composing the eval spec.

## Deliverable

- `poc/expr_eval.py` + `docs/poc-expr-eval.md` findings (what
  verified, what needed escapes, where the subset hurt — especially
  the recursive-AST workaround).

## Verification

`uv run pytest tests/ -q` green; `pyantt check` result documented.

## Status — done

`poc/expr_eval.py` + `docs/poc-expr-eval.md` shipped. `antt check`
on the emitted project: **30/30 declarations admitted** (10/10
repeated runs). Required spec properties verified: const returns
itself, eval distributes over `add`, malformed → `None`. Stretch
`steps` cost chain shipped (`steps0/1/2`). No hand-patched proofs.
`uv run pytest tests/ -q`: 566 passed.

