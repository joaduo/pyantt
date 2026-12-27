# Stage 6 — Lists

**Status: COMPLETE (6a).** All of 6a landed and verifies end-to-end;
6b (per-element shadow facts / quantified predicates) is explicitly
deferred — documented in `docs/subset.md` §3.1 and
`docs/rattle-comparison.md` §7.

Plan for agent execution. Read `AGENTS.md`, `.plans/roadmap.md` §Stage 6,
`docs/rattle-comparison.md` §7 first. **Depends on Stages 1–5**: calls
(bodies call helpers), tuples/`Option` (element types, `get_elem?`
returns), bounded-`for` machinery (generalizes to spine recursion),
recursion (list helpers are recursive), and the manual channel (list
inductions are exactly what tactics can't do).

This is the biggest stage on the roadmap — "the real project". Treat it
as possibly splittable: **6a = types + bodies + minimal contracts**,
**6b = quantified contract predicates + automation**. Ship 6a green
before attempting 6b; a documented 6a-only result is a valid stage
outcome if 6b's contract-language design stalls.

## Goal

`list[int]` params/returns, `len()`, `for x in xs` iteration, indexing —
the feature that makes PyAnTT a real tool.

## Verified facts (already confirmed — do not re-research)

- **The list type**: `std.List.List` is the data type (`[]`, `◌∷◌`,
  `◌++◌`); `native.List` (`from native.List use length, get_or,
  get_elem?, take, drop, set, replicate, reverse`) is a *function* layer
  over it using **native `ℕ` indices** and returning native `ℕ`
  lengths — with a substantial lemma library (`length-append`,
  `get_elem?-eq-get_or`, `get_or-set_same`, `take-append-drop`,
  `length-take`, `length-drop`, …). `std.List` adds `Perm`, `map`,
  `reverse`, `zip_with` on `std.Nat`-counting variants.
  **Pick `native.List` functions over `std.List`'s** for indices/length
  (native `ℕ` is what `omega` reads); the *type* stays `std.List.List`.
  Confirm import names in spike (`native.List` functions are `abbrev
  pub` — they unfold everywhere, good for computation).
- `get_elem? : List A → ℕ → Option A` — indexing is a **proposition**,
  not a value (Rattle's encoding): `xs[i]` in specs is
  `get_elem? xs i ≡ some v`. `get_or : List A → ℕ → A → A` is the
  total version with a default.
- `Option`/`some`/`none`/`Option-elim` from Stage 4; `×` tuples;
  `elim`/clauses give structural recursion on `[]`/`∷` with IH.
- Length is `nativeℕ`; our `int` is `ℤ` — `len(xs)` in a contract/body
  needs `of_nat (length xs)`-style coercion (find the exact bridge:
  `native.Int.of_nat : nativeℕ → ℤ` exists; direction check in spike).
- List induction proofs: clauses mirroring `[]`/`∷` + recursive proof
  calls (the `size-mirror`/`sum-append` patterns from the antt skill —
  `sum-append` is literally a list-append lemma proved by clauses).

## Spikes (do FIRST) — RESULTS (all pass, /tmp/spike-list)

1. ✅ `xs : List ℤ` works. Literals `[ 𝟙, of_nat 2, 𝟘 ]` parse and
   compute to `∷`-chains. `x ∷ xs` patterns work in clause LHSes;
   `xs ++ ys` works. Imports: `List`, `[]`, `◌∷◌`, `◌++◌` are all in
   `std.List` (native.List does NOT re-export them — its `from std.List
   use` is not `pub`).
2. ✅ `length`/`get_elem?`/`get_or`/`take`/`drop`/`set` are
   `abbrev pub` in `native.List` (native-ℕ indices — they compute
   everywhere without `unfolding` lines). `of_nat (length xs) : ℤ`
   bridges cleanly. **Name clash**: `get_or` exists in both
   `std.Option` (already in `_MODULE_OF`) and `native.List` — the list
   one comes in aliased (`lget_or`). `lengths`/`elements` are `pub
   ruleset`s for tactic entries (`omega lengths`, `grind (lengths,
   elements)`).
3. ✅ `sum`/`sumloop` clause defs + `sumloop_spec` proved by clauses:
   `[]` → `omega (linear)`; `x ∷ xs` → `omega (linear, sumloop_spec xs
   (a + x))`. `unfolding sumloop sum` names every generated function
   whose clauses appear in the goal. Caller spec:
   `let en : (sumloop xs 𝟘 ≡ 𝟘 + sum xs) = sumloop_spec xs 𝟘 in omega
   (linear)` — the Stage-2 let-pattern works unchanged.
4. ✅ Multi-acc helper returning `×` tuple + `×`-goal spec: needs a
   **per-component proof tuple** `(omega (linear, IH), grind
   (append_assoc, IH))` — a single `grind` for the whole `×` fails on
   int components. Const delta `c += 1` → closed form `c + of_nat
   (length xs) * 𝟙` (no shadow needed — `length`/`of_nat` reduce);
   x-dependent delta → **shadow function `E` is required**
   (`E (x∷xs) = d x + E xs`, spec `L xs a ≡ a + E xs` — verified with
   `d = 2x + k`). List accumulator `a ++ d` works: base `sym
   (append-nil a)`, step `grind (append_assoc, IH)` (imports
   `append-nil`, `append_assoc` from `std.List`).
   Recomputed-var env entry: `cond (eqb (of_nat (length xs)) 𝟘) v_pre
   (e[x ↦ get_or xs (up (of_nat(length xs) - 𝟙)) dead])` — `up`/`of_nat`
   reuse keeps it in ℤ-land (no ℕ-sub needed; `up` saturates at 0
   which is guarded by the `cond`).

## Design

### 6a — types, bodies, minimal contracts (must-have)

**Types** (`ir.py`, `frontend.py`):

- `Ty.LIST(inner)` → `List <inner-ty>` (the `std.List` type — confirm
  whether `native.List` re-exports the same `List` or if we import the
  type from `std.List`; they're the same type per its source).
  `list[int]` annotation (and `List[int]`? — accept `list` only v1,
  note `List` as optional alias).
- `list[int] | None`, `tuple[list[int], int]`, `list[tuple[…]]` —
  composition should fall out of the Stage-4 `Ty` machinery; verify.
- Sort: reuse `Sort.TUPLE`-style approach → `Sort.LIST` or fold into a
  generic `Sort.DATA`; keep error messages clear.

**Bodies** (`body.py`):

- `for x in xs` where `xs : list[T]`: desugar to a generated helper
  `f_loop_N : List T → <captured> → <accs> → <accs>` by clauses
  `[] → accs | (x ∷ rest) → recurse` — **structural on the spine, no
  fuel** (easier than Stage 3!). Loop var `x` binds each element.
  Same restrictions as Stage 3: no `break`/`continue`/`else`/nested/
  `return`-inside; `if`-assigns rejected unless Stage-3's shadow
  encoding landed.
- `len(xs)` → `of_nat (length xs)` (nativeℕ→ℤ) — builtin call
  special-cased before generic call rejection; arg must be LIST sort.
- `xs + ys` (BinOp Add on lists) → `◌++◌` append — cheap, include if
  trivial; `xs * n`, `xs[i]` in body → **reject v1** (indexing is a
  proposition — see contracts).
- `xs[i]` in body → reject with "indexing is a proposition in PyAnTT;
  use `for x in xs` or contracts" — UNLESS spike shows `get_or`-with-
  requires is clean; prefer reject (honest).
- List literals `[1, 2, 3]` → `◌∷◌` chains / `[]` — cheap, include.
- Methods (`.append`, `.append` is mutation anyway) → rejected as
  attribute access already is.

**Contracts** (`contracts.py`) — the first real extension point:

- `pr.len(e)` → `of_nat (length e)` INT expr — usable in arithmetic
  contracts (`result == pr.len(xs)`, `pr.len(result) <= pr.len(xs)`).
- `e[i]` subscript in contracts (on `pr.var.*` lists, int literal or
  int expr index) → `get_elem? e (i↑) : Option T` — an OPTION-sorted
  term; `==` against an int literal/expr auto-`some`-wraps (Stage-4
  rule) yielding `get_elem? xs i ≡ some v` — Rattle's exact encoding.
- `pr.all(…)`/`pr.any(…)` already exist (n-ary props) — keep.
- **Quantification deferred to 6b**: no `pr.forall(x in xs, …)` in 6a.
  List contracts in 6a: length arithmetic + pointwise `get_elem?`
  equalities + whole-list `==`/`≡`.
- `result` of `-> list[int]` renders `f args : List ℤ`; `==` on lists
  → `≡` (intensional — `perm`-style facts are 6b+).

**Helpers/specs**: same machinery as Stage 3 — helpers are generated
`Function`s visible to the call-site proof generator; specs by clauses
with recursive proof calls. For `for x in xs`, the "affine invariant"
analysis mostly doesn't apply (accumulates *elements*, not index
arithmetic) — the shadow-function approach is the likely path: generate
`E : List T → accs → spec-value` mirroring the loop, prove `E`-lemmas
(`E (x ∷ xs) = step x (E xs)` is `refl`-ish; bounds like `E xs ≤
length xs` by clauses+IH).

### 6b — quantified predicates (only if 6a lands cleanly)

- Syntax proposal: `pr.forall(x in xs, pred)` / `pr.exists(x in xs,
  pred)`? AST shape: `pr.forall` call with... binding syntax is the hard
  part — `x` must be a *fresh bound name*, not `pr.var.*`. Options:
  (a) `pr.forall(pr.var.x in pr.var.xs, pr.var.x > 0)` — needs a mini
  binder syntax in contract ASTs (new IR: `forall` node with bound var
  + list expr + body prop; backend renders dependent product/`∀`-style
  AnTT — does AnTT have `∀`? `(x : A) → P x` is the dependent function
  type — a *proof* of it is `λ x. …` — as a PROP in specs it's fine);
  (b) index-based `pr.forall(i, i < pr.len(xs) → xs[i] ≥ 0)` — no binder
  needed but verbose and needs `→` in contracts (have `and`/`or`/`not`,
  implication = `¬A ⊎ B`? contracts lack `→` — could add `implies` or
  encode `a → b` as `pr.any(not a, b)`-ish… messy).
  Recommend (a) with explicit design spike before implementing.
- List `map`/`filter` as contract-level spec helpers (like Rattle's
  `specs.below`) — a `specs/` analogue the roadmap mentions; probably
  out of scope even for 6b v1.

## Implementation steps

1. Spikes → record results here (especially spike 3/4 — they decide how
   much of the contract story is hand-proofs vs automation).
2. `ir.py`: `Ty.LIST`, `Sort` update, `Expr.ty` propagation.
3. `frontend.py`: `list[…]` annotation.
4. `body.py`: list literals, `+` concat, `len()`, `for x in xs`
   desugar (generalize Stage 3's loop machinery — share the code:
   fuel-recursion vs spine-recursion are two instantiations of
   "recursive helper + spec").
5. `contracts.py`: `pr.len`, contract subscript → `get_elem?`,
   `some`-wrap on `==`.
6. `backend.py`: `List <T>` rendering, `native.List`/`std.List`
   imports, `of_nat`/`length`/`get_elem?`/`++`/`∷`/`[]` names in
   `_MODULE_OF`.
7. Tests + docs.

## Tests

Unit (`test_frontend.py`):

- `list[int]` annotation; nested `list[tuple[int,bool]]`; `list` bare →
  reject; `xs[i]` body → reject; `len(xs)` node; `[1,2]` literal; `xs +
  ys`; `for x in xs` → helper IR; `for` over non-list still rejected.
- Contracts: `pr.len(xs)` INT sort; `xs[0] == 5` → `get_elem? ≡ some 5`
  shape; `result == pr.len(xs)`.
- Render smoke: `List ℤ`, `length`, `get_elem?`, `some`, `++`, `∷`
  imports.

E2E (`test_e2e.py`):

- `sum(xs: list[int]) -> int` with `ensures` a length-bound or
  element-sum spec that verifies (likely needs the shadow function +
  possibly Stage-1 hole — pick what the spike proves).
- `count_ge(xs, k)` / `filter`-style: `for x in xs: if x >= k: out =
  out + [x]`? — list-accumulator `++`/`∷` in loop — if `if`-assigns are
  rejected, use unconditional variant or document.
- `len` contract: `def last_len…`/`identity(xs) -> list[int]` with
  `ensures pr.len(result) == pr.len(xs)` — should verify (length
  preserved — needs `length (f xs)` spec — the identity case is
  `refl`-ish).
- A false list contract rejected.

## Docs to update

- `docs/subset.md`: lists section — `list[T]`, `len`, `for x in xs`,
  `+` concat, literals; contract surface (`pr.len`, `xs[i]`); big
  semantic-delta table (indexing-as-proposition, no body subscript,
  `==` on lists is intensional, strings still out).
- `docs/rattle-comparison.md` §7: lists verdict 🅷 → ✅/🔶.
- `AGENTS.md`: conventions — list helpers, shadow spec functions,
  `native.List` vs `std.List` choice.
- `.plans/roadmap.md` Stage 6: mark implemented/partial, link.

## Exit criteria

- `sum`-style and `len`-contract functions verify; at least one list
  induction discharged (automation or Stage-1 manual proof).
- `uv run pytest tests/ -q` green.

## Risks / open questions

- **Scope**: this stage is easily 2–3× the others. The 6a/6b split is
  the mitigation — do not let 6b's contract-language design block 6a.
- List-induction automation is the known-hard part (roadmap says so) —
  the shadow-function + Stage-1 channel is the expected path; a stage
  that ships types+bodies+minimal-contracts with manual proofs for
  inductions still satisfies the spirit.
- `nativeℕ` vs `stdℕ` index/length bridging adds conversion noise in
  every spec — keep a single convention (`of_nat`/`to_ℕ` helpers
  generated once per module if needed).
- `for x in xs` where body also uses `xs` itself (aliasing) — env
  semantics: `xs` is immutable, helper takes it as captured param —
  fine, but document.
- String = list of chars: explicitly deferred — say so in docs.
