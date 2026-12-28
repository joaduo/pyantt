# PoC — `exprc`'s evaluation core in verified Python

Port of the pure evaluation core of Rattle's `examples/exprc`: a
tagged-union expression AST with a depth-bounded interpreter —
constants, unary `neg`/`not`, and binary `+`/`-`/`*`/booleanized
`&`/`|`/`^` — plus a well-formedness check, an `Option`-returning
entry point, and a per-node cost measure.

## Verdict

`uv run pyantt check poc/expr_eval.py` → **verified**: all 30
generated declarations admit (10 of 10 repeated `antt check` runs
green). `eval_expr`'s spec gives the three required properties:

- `op == 0 → result ≡ some (e.val)` — eval of a const returns it;
- `op == 3` on const operands `→ result ≡ some (l.val + r.val)` —
  eval distributes over `add`;
- five per-shape clauses covering every non-`wf2` node
  `→ result ≡ none` — malformed evaluates to `None`.

plus a `steps` cost chain (`steps0`/`steps1`/`steps2`) as the plan's
stretch item. No hand-patched proofs were needed — the whole file
discharges through the generated `first_of` cascade.

## The one real divergence from Rattle: depth-indexed types

Rattle's `exprc` uses a recursive `Expr` datatype and structural
recursion. The verified-Python subset has neither — `Expr` children
must be non-optional values (bodies cannot unwrap `Option`
payloads), so recursion in the data is impossible. The encoding is
**depth-indexed tuples**:

```python
N0 = tuple[int, int]                                   # (op, val)
N1 = tuple[int, int, N0, N0]                           # + left, right
N2 = tuple[int, int, N1, N1]
```

(emitted as flat `ℤ`-tuples; opcode `9` marks "no child"). `eval_k`
only looks `k` levels deep — the analogue of Rattle's fuel-bounded
evaluators. `wf_k`/`wfb_k` are the `@pa.spec` proposition and the
Bool checker for "this depth-`k` node is a well-formed expression".
The hierarchy is real but only two levels deep — enough to exercise
nested `en` fact composition, which is where the interesting
verification behaviour lives anyway.

## Semantic deltas vs `exprc`

- **`int` is ℤ, not `u64`** — no wraparound. `-`/`*`/`neg`/`not`
  results differ from Rattle's on overflow; documented in
  `docs/subset.md` §3.3 already.
- **Bitwise ops are booleanized** — the subset rejects `&`/`|`/`^`
  on integers, so `&`/`|`/`^`/`!` on arbitrary values become the
  0/1-valued `bool_and`/`bool_or`/`bool_xor`/`bool_not` (`a·b` /
  `a+b−a·b` / `a+b−2ab` / `−x−1` = exact two's-complement `not`).
- **Malformed nodes evaluate to `0`/`None`** instead of diverging —
  `eval_k` is total (junk `0`) because call-site `requires` are
  discharged without path conditions, so `eval2` cannot require
  `wf2`; `eval_expr` wraps it behind `wfb2` for the `Option`
  interface.

## Tactic-limit findings (what actually mattered)

The file went through five restructurings; the rules of thumb that
fell out:

1. **`grind`'s case-split budget is conjunct-count-bound, not
   proof-size-bound.** `eval2_spec` admits at ~8 `⊎`-conjuncts
   (`grind (linear) steps 12800000`); the full 13-clause spec
   diverges. Per-opcode clauses that didn't fit live in
   `unop_eval`/`binop_eval`'s own specs instead — factoring the op
   combination into its own contracted function is what makes the
   composition tractable (mirrors `UnOp-eval`/`BinOp-eval` in
   Rattle's `Twins.antt`).

2. **`⊎`-shaped `en` hypotheses are the real cost.** A callee whose
   `ensures` is `N` guarded clauses hands the caller an `en` fact of
   `N` disjunctions; `grind` splits them whether the leaf needs them
   or not, and its search order is **nondeterministic** — the same
   file can pass or hit the 4M-step cap run to run. `steps2_spec`
   became reliably green only when `steps1_spec` was shrunk to two
   atomic bounds (`1 ≤ r ≤ 3`): every `steps2` leaf then needs only
   atom facts, and the bound `1 + 3 + 3 ≤ 7` composes.

3. **`wf ⇔ checker` iffs must be flattened.** `wfb2`'s
   `(result ⇔ wf2)` single iff exceeds the budget; six per-shape
   clauses (`shape ⊎ wf-parts ⊎ result-polarity`) each close
   trivially and — crucially — give callers one *atomic* `en` fact
   per shape. `eval_expr`'s `malformed → none` is stated the same
   way for the same reason: the combined `wf2 ⇔ is_some` iff makes
   `grind` split `wf2`'s `⊎` under the `en`s and fails; the five
   per-shape clauses cover every non-`wf2` node anyway.

4. **Peano literals beat `of_nat` constants.** A `== 2` in a
   contract renders `of_nat 2`, which `grind` cannot equate with a
   body's `𝟙 + 𝟙` without `native.Int.Ring`'s `of_nat-suc`/
   `of_nat-add` — and `tactics=` cannot import them
   (`_register_tactic_imports` only admits `_MODULE_OF` names and
   rulesets). `== 1 + 1` stays Peano and needs no lemma. Any
   arithmetic fact the callee specs don't provide must be phrased
   so it survives this — the `steps` chain uses `≤`/`≡` on
   `1 + … + 1` throughout.

5. **`steps N` belongs inside the tactic call**, and more budget is
   not monotonic: `grind (linear) steps 12800000` fixed `eval1`/
   `eval2` (the default just misses) but made `steps2` *worse* —
   with a bigger cap grind explores the bad branch longer instead
   of finding the short proof early. `unfolding` a Bool-checker
   callee (`wfb2`) similarly explodes the split tree; leaving it
   opaque and letting `en` facts do the work is what closes the
   goal.

## Layout

`poc/expr_eval.py` (420 lines, 18 functions): `wf0/1/2` spec props →
`wfb0/1/2` checkers → `unop_eval`/`binop_eval` op tables →
`eval0/1/2` total evaluators → `eval_expr : N2 → int | None` →
`steps0/1/2` cost. Emission produces `src/expr_eval.antt` with 30
declarations; everything admits under the generated cascade plus
`grind (linear) steps 12800000` on `eval1_spec`/`eval2_spec`.
