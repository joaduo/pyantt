<!-- project: pyantt -->

# stage-g-named-aggregates-sum-in-contracts

# Stage G — name computed aggregates in contracts (`pa.sum`, foldl bridge)

## Context

Follow-up to stage F (`stage-f-rational-cascade-and-congruence`). The
last open expressiveness item from the banking/sorting triage: a
contract can only mention inputs and `pa.var.result` — it cannot name
the aggregate a loop computed internally, so laws like "final balance
= initial + sum of movements" or "result = sum(xs)" are not statable.

The hard part already exists: the backend emits, per loop-fold
accumulator `j` of helper `h`, a characterization decl
`<fn>_<acc>_fold` stating `F_j ys c… a ≡ foldl step_fn a ys`
(`backend.py` ~line 1541, names in `ctx.fold_char_names`), and
`foldl`/`foldr`/`++` are already imported from `std.List`
(`backend.py` ~line 79). Rattle users get this for free because specs
are raw AnTT; PyAnTT needs the surface bridge in the Python contract
grammar.

## Syntax decision (resolved with user)

- **`pa.sum(xs)`** — dedicated, sort-directed contract primitive.
  `list[int]` lowers to `foldl (λ a x. a + x) 0 xs`; `list[Fraction]`
  lowers to the `radd`/`of_int 𝟘` spelling (the known zero-spelling
  trap — reuse whatever normalization `computes`/`reify` already
  applies). Other element sorts are a loud frontend error, not a
  silent wrong lowering.
- **`pa.foldl` generic is designed-for, not required**: structure the
  lowering so a future `pa.foldl(step, init, xs)` (step as a contract
  function name or a small builtin-op set) slots in without rework.
  Do not block this stage on first-class step functions.

## Proposed work

1. **Contract grammar** (`contracts.py`): add `pa.sum` to the `pa.`
   combinator whitelist (~line 1389) and `_translate_call` dispatch —
   one positional arg, list-typed, element sort drives the lowering.
   Reject non-list args and unsupported element sorts loudly.
2. **Lowering** (`backend.py`/`contracts.py` translate path): emit the
   `foldl` application with the right step λ and init literal; register
   `foldl` in `ctx.use` and any needed `radd`/`of_int` imports for the
   Fraction case.
3. **Proof-side plumbing**: when an `ensures` mentions `pa.sum(xs)`
   and the function has a matching generated fold over `xs`, the
   `<fn>_<acc>_fold` characterization plus fold lemmas must reach the
   cascade — check whether `_spec_unfolds`/`unfolds=` or the default
   `unfolding` line already covers it; if not, auto-append the
   characterization for the relevant accumulator (mind the
   "generated decl names aren't a required public contract" invariant
   — auto-append only, never require users to name them).
4. **Tests** (`tests/test_frontend.py`, `tests/test_e2e.py`):
   - `ensures=result == pa.sum(xs)`-shaped specs on a `for`-loop
     accumulator verify with no `tactics=`/`proof=`.
   - Fraction variant verifies (watch the `of_int 𝟘` spelling).
   - Non-list / unsupported-sort args are rejected loudly.
   - A function whose loop is *not* a plain sum still verifies —
     `pa.sum` in ensures is just a term; unprovable goals stay open,
     nothing admitted today regresses.
5. **Docs**: `docs/subset.md` contract-expression section + semantic
   delta note; `AGENTS.md` only if a convention changes.

## Constraints

- English-only artifacts; no weakening of admitted programs.
- `pa.sum` must not require users to know generated decl names.
- Keep the `pa.foldl` extension path open but don't implement it here
  unless it falls out for free.

## Done when

- A banking-shaped spec (`result ≡ pa.sum(amounts)` over a
  `for`-accumulator, int and Fraction variants) verifies on the
  default cascade with no manual tactics.
- `uv run pytest tests/ -q` green; `pyantt check` on the sorting and
  banking PoCs unchanged or improved (record the delta).

## Status: done

Implemented and verified:

- `pa.sum(xs)` contract primitive — a new `lfold` IR node
  (`ir.py`), lowered in `contracts.py::_pa_sum`: int-family elements
  (`int`, `bint`, `str`, `bytes`) → `foldr (λ x a. x + a) 𝟘 xs`;
  `list[Fraction]` → `foldl (λ a x. radd a x) (of_int 𝟘) xs`. Other
  element sorts and non-list operands raise `PyanttError`.
- Backend renders `lfold` (`foldr`/`foldl` with sanitized binders)
  and `_collect_sites(sum_lets=True)` binds each list-loop acc's
  `≡ foldr`/`≡ foldl` characterization as `en` lets in the spec
  proof — auto-appended only, users never name generated decls.
- ℚ-channel fixes discovered along the way (pre-existing, exercised
  by the new feed props): `_rat_prop_proof` now drops `with`-atom
  candidates that never occur in the goal's computed form (a `rw`
  no-occurrence rejection otherwise), and `_rat_leaf` declines
  `lfold`-carrying leaves (a `foldr`/`foldl` call computes to its
  recursor unfolding, so it can never be a `with` atom — such goals
  stay on the cascade, which closes them by congruence) and
  identical-sides `≡`/`≠` leaves (a literal `x ≡ x` left `simp` no
  applicable equation).
- Verified end-to-end: `v.result == pa.sum(v.xs)` over a
  `for`-accumulator, `list[int]` and `list[Fraction]` variants, on
  the default cascade with no `tactics=` (also
  `examples/fraction_money.py`, `merge_sort.py`, `bounded_forall.py`,
  and every other example unchanged; `failing_postcondition.py`
  still rejects).
- Tests: frontend lowering + loud rejections
  (`test_contract_pa_sum_*`), e2e verifies + false-goal rejections
  (`test_pa_sum_*`).
- Docs: `docs/subset.md` contract-expression bullet.

`pa.foldl` stays open as designed — the `lfold` node's `(src, init,
step)` shape is exactly what a generic `pa.foldl(step, init, xs)`
would emit.
