<!-- project: pyantt -->

# Stage E4 — bounded quantification in contracts

**Status: done** — landed: `all`/`pa.all` genexps (`pa.range` index
domain + `for x in v.xs` element form, shared `get_or` lowering),
`forall` IR node, dependent-product rendering, docs + example +
unit/e2e tests. Cascade closes linear and same-list goals under the
binder; quantified goals over element-dependent (`E`-shadow) builders
documented as the manual-channel boundary.

## Context

"For all `i < len(xs)`, `xs[i] >= 0`" is inexpressible — the biggest
blocker for real library specs (sortedness, bounds, financial-math
invariants). Rattle uses dependent pi-types directly in `ensures`.

Prerequisites: Stage E1 (`pa.antt`) gives the external escape for
heavy quantifier proofs; this stage adds the in-Python surface
(proposal §2B chosen by user + 2C already covered by E1).

Design source: `expressiveness-proposals.md` §2; `expressiveness-gaps.md` §2.

## Chosen syntax — comprehension-style (2B)

```python
ensures=all(pa.var.xs[i] >= 0 for i in pa.range(pa.len(pa.var.xs)))
```

Python's own `all(...)`/`for` surface reused inside contract AST —
the genexp is never executed; the frontend interprets it. This is
"higher magic" than `pa.forall` combinators but more Pythonic; the
user picked it over 2A.

Also support the element form if it falls out naturally:
`all(pa.var.x >= 0 for pa.var.x in pa.var.xs)` — spine-induction
equivalent; include only if the lowering is shared.

## Implementation notes

- `contracts.py`: recognize `all(<prop expr> for <target> in
  <range-expr>)` AST shape (ast.GeneratorExp inside ast.Call to
  `all`, or `pa.all` if name resolution requires it — match how
  `pa.*` names are currently resolved). Emit a new PROP IR node
  (e.g. `forall` with binder + range + body).
- Binder scoping: the loop variable is bound, not a contract var —
  ensure it can't collide with params; reject reuse of param names
  as binders.
- `pa.range(n)` / `pa.range(lo, hi)`: contract-AST helper producing
  the index domain `0 ≤ i < n` (or `lo ≤ i < hi`). Lower to the
  pi-type domain `(i : ℤ) → lo ≤ i → i < hi → P` or AnTT's bounded
  quantifier idiom — check what the bundled `antt` accepts for
  dependent function types over ℤ/ℕ.
- `backend.py`: emit the pi-type / bounded-quantifier PROP text.
- Automation caveat (from gaps doc): `grind` sees the quantifier as
  a function — instantiation may not happen automatically. v1 may
  need generated helper lemmas or rely on `pa.antt`/manual channel
  for proofs that need instantiation. Document this clearly; do not
  oversell automation.
- List-element quantification (`∀ x ∈ xs`) via spine induction is a
  stretch goal — only if the machinery is shared.

## Tests

- Unit: genexp shape parses to `forall` node; reject malformed
  genexps (multiple `for`s, `if` clauses unless supported,
  non-prop bodies).
- E2E: `ensures=all(xs[i] >= 0 ...)` on a function that builds a
  nonneg list — see whether the cascade can close it; if not, the
  test documents the manual/`pa.antt` path.

## Verification

`uv run pytest tests/ -q` green; example under `examples/`.

