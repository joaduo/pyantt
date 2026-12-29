<!-- project: pyantt -->

# stage-c-general-folds-and-list-destructuring

# Stage C — general folds and list destructuring

**Status: COMPLETE.** Fold shape implemented as designed: a `for x in
xs` accumulator whose residual σ reads only its own `acc:` binder (any
expression — `ite`, calls, `*`, prepends) but fails the affine spine
becomes a `"fold"` acc; the backend emits `F_j` (`F (x∷rest) c… a =
F rest c… σ`), a clause-proved `F_j_fold_char` (`≡ foldl (λ a x. σ)`),
and `L_spec` states `(L xs c… a…).j ≡ F_j xs c… a_j`. Destructuring:
`match xs` on `list[T]` with `[]` / `[x, …, *rest]` / `_`/`as` arms
lowering to `ite` + `getor`/`drop` — structural recursion verifies with
`decreases=pa.len(v.xs)` (`length-drop` discharges `f_size`). e2e:
`min`/`product`/prepend folds, `insert` + insertion sort (fold and
match forms) all verify; the structural form even discharges a
`len`-preservation `ensures`. Frontier: per-fold property lemmas
(`len (F xs) ≡ len xs`, `0 ≤ F xs`) are not synthesized — the fold
form's `len`-spec is the open goal (`tactics=`/`--holes` channel).
`for i in range` stays affine-only.

## Context

Parent plan: `expressiveness-stages-from-sorting-poc` (gap items 4 + 5).
PoC source: `pyantt-programs` `examples/advanced/sorting.py` /
`docs/poc-sorting.md` on branch
`personal/poc-verified-sorting-insertion-sort-and`.

`for x in xs` currently accepts only affine accumulator updates —
`a = a ± d` or `a = a ++ d` with `d` free of loop-carried variables
(`loops.py` `analyze_list_for` classification; the rejection is "not
affine"). `for i in range` is similarly restricted. There is no
head/tail/cons destructuring: body `xs[0]` / `xs[1:]` is rejected
because indexing a list is a proposition, so structural recursion on
lists is impossible.

PoC consequences: insertion sort's fold `out = insert(x, out)` is
rejected as coupled/non-affine, and the recursive form
`insert(xs[0], sort(xs[1:]))` dies at indexing. `min`/`max`/counting
accumulators hit the same wall.

## Goal

Unlock the value-level expressiveness needed for insertion sort and
friends: (a) a restricted general-fold accumulator shape, and (b) a
structural list-recursion surface.

## Proposed work

1. **Folds — design spike, then implement the smallest sufficient
   fragment.** Define the accepted shape precisely. Candidates:
   `a = step(a, x)` / `a = step(a, d(x))` where `step` is a
   `@pa.contract` function in the package, or a small built-in
   combinator set (`min`/`max`/similar). Start with what covers
   `out = insert(x, out)` and `m = min(m, x)`.
   - Extend `ListLoopHelper` / `LoopHelper` or add a fold-helper IR:
     the worker applies `step` per element (spine recursion for lists;
     fuel recursion for `range` only if needed); the spec states the
     fold characterization (`foldr`/`foldl` equation) rather than a
     closed affine form. Reuse `E_fold` scaffolding ideas and keep
     `--holes` manual fill targets working.
   - Reject coupled/non-terminating shapes loudly; keep the existing
     affine fast path unchanged.
2. **List destructuring — design spike, then implement.** Choose the
   smallest surface: `match xs` with `[]` / `h :: t` arms,
   `head`/`tail` contract builtins returning `Option`, or cons-pattern
   parameters. Prefer whichever lowers cleanly to the AnTT `[]`/`∷`
   clauses already used by loop helpers and preserves
   `decreases=`/termination checking. Implement in `body.py` /
   `frontend.py` + `backend.py` (functions may need clause-style worker
   emission like `render_list_loop_helper` when the body matches on the
   list spine).
3. **Tests.** Frontend IR tests for accepted/rejected shapes; e2e for a
   small structural-recursive function (`sum`/`reverse`/recursive
   `insert`) and a fold accumulator (`min`/`max` or the insertion fold).

## Constraints

- English-only artifacts; document every new surface and semantic delta
  in `docs/subset.md`.
- Keep purity: no mutation; no partial `head` without `Option`/empty
  handling.
- Termination: structural list recursion must still require
  `decreases=` or a structural measure the backend can emit; no
  unbounded self-calls.
- Do not regress affine loops — they keep current specs and behavior.

## Done when

- At least one fold-accumulator form and one list-destructuring form
  verify end-to-end in `tests/test_e2e.py`.
- Insertion sort can be written in the newly supported form(s) in a
  scratch PoC and reaches the same verdict frontier as `partition_sort`
  (body compiles; spec status documented).
- `uv run pytest tests/ -q` is green.
