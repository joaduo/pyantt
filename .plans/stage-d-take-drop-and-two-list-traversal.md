<!-- project: pyantt -->

# stage-d-take-drop-and-two-list-traversal

Status: **done** — all items executed; `merge`/`merge_sort` verify
(termination + length); sortedness blocked at `merge_rec_spec`'s `suc`
clause (Stage-B pointwise fact: `sorted` of a `drop` tail), captured by
`test_merge_sortedness_goal_is_the_stage_b_blocker`.

# Stage D — take/drop and two-list traversal for merge sort

## Context

Parent plan: `expressiveness-stages-from-sorting-poc` (gap items 6 + 7).
PoC source: `pyantt-programs` `examples/advanced/sorting.py` /
`docs/poc-sorting.md` on branch
`personal/poc-verified-sorting-insertion-sort-and`.

Merge sort needs (a) a halving split — `take`/`drop`/`splitAt` or body
indexing/a counting deal — and (b) simultaneous two-list traversal for
`merge`. Today `take` exists only internally for penultimate reads
(`backend.py` renders `take`; `native.List.take`/`drop` are imported),
body indexing is rejected, `for x in xs` walks exactly one spine, and
`while` cannot index. The PoC marks `merge`/`merge_sort` inexpressible.

## Goal

Provide the smallest verified primitives for split and two-list
traversal so `merge` and `merge_sort` are expressible. Sortedness
proofs may still depend on Stage B facts, but bodies and termination
should compile.

## Proposed work

1. **Split primitive — choose one, document why.** Options:
   `take`/`drop`/`splitAt` as contract builtins or `@pa.spec` library
   functions with specs (`len`, `take k xs ++ drop k xs ≡ xs`, bounds
   `0 ≤ k ≤ len xs`); or body indexing `xs[i]` if Stage C chose that
   route. Prefer a library/builtin over ad-hoc per-program encodings.
   - If implemented as contracts they must verify (likely needing list
     lemmas from Stage B or a stable `pa.antt` lib); if as builtins,
     emit AnTT `take`/`drop` directly with generated specs.
2. **Two-list traversal — choose one.** Options: `for (a, b) in
   zip(xs, ys)` / a `zip` builtin; structural `match` on two lists if
   Stage C landed; or `while` with explicit indices if body indexing
   exists. Prefer the option that reuses the existing spine-recursive
   helper machinery (`ListLoopHelper`) — e.g. a zip helper over
   `List (A × B)` produced by a verified `zip`.
3. **`merge` and `merge_sort`.** Write `merge` with the chosen
   traversal plus `if`-guarded appends; its spec states sortedness /
   length / multiset preservation as far as the cascade can. Write
   `merge_sort` as halving split + two recursive calls + `merge`, with
   `decreases=pa.len(xs)` and length guards like `partition_sort`.
4. **Tests/docs.** Frontend accept/reject coverage, e2e for
   `take`/`drop`/`zip` or `merge` small cases, and `docs/subset.md`
   updates.

## Constraints

- English-only artifacts; semantic deltas documented.
- Prefer verified library/builtin specs over trusting users; no new
  axioms.
- Keep `str`/`bytes`/`list[int]` distinctions: `zip` element types must
  line up.
- Do not make generated decl names public (Stage B invariant).

## Done when

- `merge` and `merge_sort` parse and emit in the PoC style;
  termination obligations verify; sortedness/length specs either verify
  or `--goals` names the exact Stage-B-dependent blocker.
- `uv run pytest tests/ -q` is green.
