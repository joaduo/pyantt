# Stage 5 — Recursion + `decreases`

Plan for agent execution. Read `AGENTS.md`, `.plans/roadmap.md` §Stage 5,
`docs/rattle-comparison.md` §4 first. **Depends on Stage 2** (recursive
calls are calls); Stage 1 is the escape for measure/induction goals
automation can't close. **This is the hardest stage on the roadmap** —
budget the spike phase generously; a documented partial result is an
acceptable outcome.

## Goal

`fact`, `fib`, `gcd`-style recursion: `@pr.decreases=pr.var.n` (or an
auto-chosen measure) generates a size obligation per recursive call
site; the AnTT encoding must be structural or well-founded.

## Verified facts (already confirmed — do not re-research)

- AnTT recursion is **structural only**: `NotStructural` error otherwise;
  "add fuel, or `WellFounded.fix`". Recursion is written by clauses on
  data constructors (`f zero = … | f (suc k) = …`, `L [] = … |
  L (x ∷ xs) = …`).
- **Proofs recurse too**: `size-mirror (node l x r) = omega
  (size-mirror l, size-mirror r)` — a proof decl mirrors the data
  recursion and calls itself on subterms; the recursive call *is* the
  induction hypothesis. This is the pattern every recursive spec uses.
- `std.WellFounded`: `WellFounded.fix : (x : α) → C x` from a step
  `F : (x : α) → ((y : α) → r y x → C y) → C x` and a
  `WellFoundedRelation`; `std.WellFounded.Defs.Nat.lt-wf_rel` gives
  well-founded `<` on `std.Nat.ℕ`; `Acc`, `InvImage` for lifting along a
  measure.
- `native.Int` (`ℤ`): `up`/`down` are the ℕ-parts of the normal form
  (`x = up x − down x`-style); constructors `of_nat`, `neg_of_nat`,
  `neg_succ`; tactics `omega`/`grind` handle `ℤ` directly.
- `native.Bridge` / `std.Nat`: `to_ℕ`/`from_ℕ` (native↔std ℕ), `pred`,
  `suc`, order lemmas — needed if the encoding lands on `std.Nat`.
- Tactics are terms usable inside definitions — but a tactic inside a
  `cond` branch sees **no branch hypothesis**, which matters for
  discharging size obligations (see Design §Encoding).
- `mutual` blocks exist in AnTT — explicitly out of scope v1.

## Spikes (do FIRST — this stage lives or dies here)

Hand-write `.antt` for `fact`/`gcd` in a `/tmp` project. Try the
encodings **in this order**; the first that goes green wins:

1. **Structural-on-ℕ wrapper** (recommended first try):
   `fact_z n = fact_n (z_to_ℕ n)` where `fact_n : stdℕ → ℤ` (or nativeℕ
   if Stage 3's spike showed it recurses) is defined by clauses
   `fact_n zero = … | fact_n (suc k) = …`. The user body is recompiled
   with `n ↦ nat_to_z k` and recursive calls `fact(n−1) ↦ fact_n (pred
   k)` — valid only in the `suc` clause where `pred (suc k) = k` is
   structural. `fact_z_spec` wraps `fact_n_spec` via bridge lemmas
   (`from_ℕ-to_ℕ`, `to_ℕ--`, `to_ℕ-pred`).
   - Sub-questions: does `z_to_ℕ`/`nat_to_z` exist or must we generate
     it? Does `cond (n == 0)` in the user body compute under the
     bridge, or does it stay stuck (opaque `pub` bridge functions)? If
     stuck, the zero/suc clauses must *resolve the guard themselves* —
     i.e., recognize `if <recparam> == 0` shapes and split clauses
     (see Design).
   - The killer detail: in the `zero` clause the recursive call
     `fact_n (pred zero)` = `fact_n zero` is **not structural** — the
     body must be arranged so recursive calls only appear where the
     pattern guarantees decrease, or replaced by a dead term *whose
     deadness the kernel can see*.
2. **`WellFounded.fix` on `InvImage` of a `ℤ→ℕ` measure**: body becomes
   the step function; each recursive call `f(e)` becomes
   `rec e (size-proof)` where `size-proof : r e x` is a generated term.
   Sub-question: inside a `cond` branch the guard fact (`n ≠ 0`) isn't a
   hypothesis — can the size proof be a *total* function of the args
   (e.g. prove `r (x−1) x` only when `x > 0`, and route through a
   `Dec`/`ite` on the guard)? Or must the body be clause-split anyway
   (converging to option 1)?
3. **Fuel-bounded recursion** (last resort): `fact_fuel : ℕ → ℤ → ℤ`
   with an extra fuel param = `to_ℕ n`; recursion on fuel is structural;
   non-termination impossible by construction; spec proofs mirror.
   Changes the function's semantics only under `requires` — acceptable
   since contracts already gate inputs.

Also spike: the **`f_size` obligation shape** — per recursive call site,
`measure(arg') < measure(arg)` under the path conditions reaching that
site. For clause-split bodies the "path condition" is the pattern —
usually trivial (`k' < suc k'`). Confirm `omega`/`grind` close it with
the right ruleset imports.

Record what worked at the bottom of this file.

## Design

### Surface syntax

- `@pr.contract(..., decreases=pr.var.n)` — new decorator kwarg.
  `decreases` value is a **value-level** contract expression (int-sorted,
  over `pr.var.*` params — reuse `contracts._translate`, require
  `Sort.INT`). Multiple decreases? v1: single expr only.
- Auto-default: if omitted, use the **first `int` parameter**; document.
  If the function has no int param → error.
- Self-recursion (direct `f` calling `f`) now **allowed** — but only
  with a well-formed `decreases`; mutual recursion still rejected
  (Stage 2's cycle check stays, minus self-loops).
- The measure must be **embeddable in ℕ**: int-sorted exprs map through
  the chosen encoding (e.g. `to_ℕ`). Non-embeddable measures (float,
  bool, tuple) → reject.

### IR (`ir.py`, `frontend.py`)

- `Function` gains `decreases: Expr | None = None` (INT-sorted, over
  params) and maybe `recursive: bool` — or derive recursive = self in
  call graph (already computed in Stage 2).
- `frontend._contract_args`: accept `decreases=` kwarg → translate via
  `contracts._translate` (not `translate_contract` — it's a value, not a
  prop); require INT sort; forbid `pr.var.result` inside.
- `frontend`: self-calls allowed when `decreases` present (or auto);
  keep mutual-recursion rejection.

### Encoding (pending spike — sketch for the recommended option)

```
f_z : <params as today> → <ret>                 -- the public function
f_z p… = f_n (z_to_ℕ (measure p…)) p…           -- or full bridge wrap

f_n : stdℕ → <params…> → <ret>                  -- structural worker
f_n zero p… = <body with n↦base, rec calls resolved>
f_n (suc k) p… = <body with n↦step, rec calls ↦ f_n k …>
```

- Only the **decreases param** is bridged to `stdℕ`; other params stay
  `ℤ` (passed through). If `decreases` is a compound expr
  (`n - m`, `n + k`), the worker takes it as a derived arg or recomputes
  — simplest: worker signature mirrors user params plus the nat fuel;
  inside clauses, `decreases-arg` for the recursive call must be shown
  `< suc k` — that's the `f_size` obligation, discharged per call site.
- Body recompilation: the frontend's `body` Expr is param-name-based;
  the backend renders the *worker* body with a name map
  (`n ↦ nat_to_z k` for the bridged param, recursive `call` nodes ↦
  `f_n (pred-ish k) …`). Recursive-call argument mapping is the delicate
  part: `f(n - 1)` must become `f_n k` — i.e., recognize that
  `decreases-arg` at the call site evaluates to the predecessor. General
  rule: recursive call `f(args')` is valid iff `measure(args') ≡
  measure(args) − 1`-ish under the pattern — **restrict v1 to calls
  where the decreases expr at the call site is literally `param − 1`**
  (or `param` itself for tail-style)? Roadmap says "syntactically
  decreasing" — keep v1 tight: the recursive call's decreases-arg must
  be `pred`-shaped w.r.t. the pattern variable. `gcd`'s
  `gcd(b, a % b)` does NOT fit → rejected v1 with clear message
  ("decreases arg must be the predecessor of the measure — see Stage 1
  for manual proofs"). Acceptable: `fact`, `fib` (two rec calls
  `fib(n-1)`, `fib(n-2)` — `n-2` is `pred (pred k)` — also structural if
  we allow iterated pred — spike it), linear recursions.
- `f_size`: emit as part of the worker spec or a separate decl —
  `(params) → requires → measure-call-site < measure-param` conjoined
  per site. Proved by `first_of (omega, grind)` (+ `division` if needed)
  under the clause's pattern facts.
- Spec proofs (`f_spec`, `f_n_spec`): clause-style mirroring the worker
  (size-mirror pattern); each clause's proof = tactic cascade +
  recursive spec calls listed as facts (`omega (f_n_spec k …)`,
  `grind (f_n_spec k …)`). The user's `ensures` is stated on `f_z`
  (public signature); `f_n_spec` proves the same ensures transported
  along the bridge — bridge lemmas (`from_ℕ-to_ℕ` etc.) connect them.
- Non-termination: impossible under structural encoding; under
  WellFounded, the measure obligation *is* the termination proof —
  document that `decreases` is the user's obligation (Python has no
  totality checker).

### Contract surface

- `decreases=` is decorator-only, never inside clauses.
- `pr.var.result`, params, `old/all/any` unchanged. No contract syntax
  for "the recursive call's spec" — the backend threads it.

## Implementation steps

1. Spikes → record the winning encoding + exact syntax here.
2. `frontend.py`: `decreases=` kwarg parsing; relax self-call rejection;
   keep mutual rejection; validate measure is INT-sorted.
3. `ir.py`: `Function.decreases` field.
4. `body.py`: mark/allow self-calls (call node already carries callee
   name — self-name resolution in backend).
5. `backend.py`: the encoding — worker def by clauses, `f_z` wrapper,
   `f_size` obligations, `f_n_spec`/`f_z_spec` clause-style proofs,
   bridge imports (`native.Bridge`, `std.Nat`, `native.Int` extras).
   Reuse Stage 2's substitution for instantiated contracts; recursive
   spec calls are just `f_n_spec k …` applications in tactic lists.
6. Tests + docs.

## Tests

Unit (`test_frontend.py`):

- `decreases=pr.var.n` parses; auto-default picks first int param;
  missing/invalid measure rejected; `decreases` with `pr.var.result`
  rejected; mutual recursion still rejected; self-call without int
  param → error.
- `fact`-shaped body produces call node to self; render smoke shows
  worker clauses + wrapper + `f_size`.

E2E (`test_e2e.py`):

- `fact(n) -> int` with `requires n >= 0`, `ensures result >= 1` (or
  `result == 1` at `n == 0` via `or`) — verifies under the chosen
  encoding. (A `result == factorial n` spec is *inexpressible* — that's
  the contract-ceiling issue, not this stage's problem.)
- `fib(n)` with two predecessor calls if the encoding allows `n-2`.
- Non-decreasing recursion (`f(n) = f(n) + 1` or `f(n-(-1))`) → rejected
  with the failed measure goal / clear message.
- `ackermann`-style nested recursion → rejected or manual-channel
  documented.

## Docs to update

- `docs/subset.md`: recursion supported via `decreases`; document the
  v1 restrictions (predecessor-shaped decreases arg, no mutual, measure
  must be int); semantic deltas (termination is the user's obligation).
- `docs/rattle-comparison.md` §4: verdict ❌ → ✅ (partial).
- `AGENTS.md`: conventions — worker/wrapper encoding, `f_size`,
  clause-style spec proofs.
- `.plans/roadmap.md` Stage 5: mark implemented (note scope), link.

## Exit criteria

- `fact`/`gcd`-class functions verify (roadmap criterion — `gcd` may slip
  to "rejected: decreases arg not predecessor-shaped"; `fact` is the
  must-have).
- Non-terminating or non-decreasing recursion rejected with the failed
  measure goal or a clear frontend error.
- `uv run pytest tests/ -q` green.

## Risks / open questions

- **Encoding risk is real**: if no spike encoding goes green in reasonable
  effort, ship the frontend surface (`decreases=` parsing, self-call
  plumbing, `f_size` emission) + manual-channel docs and mark the stage
  partial — do NOT fake it.
- Bridge opacity: `pub` (non-`abbrev`) bridge functions don't unfold —
  `cond` guards over bridged values may stay stuck; clause-splitting on
  the nat pattern sidesteps this (that's why option 1 is preferred).
- `stdℕ` spec proofs need lemma lists, not `omega` — budget for importing
  `std.Nat` lemmas (`suc-le-suc`, `zero-add`, …) in generated specs.
- Spec statement transport across the bridge (`f_z_spec` ↔ `f_n_spec`)
  may need hand lemmas — Stage 1 channel is the fallback.

## Spike results (verified in `/tmp/pyantt-spike5` — all green)

**Option 3 (fuel) won** — options 1–2 were analyzed and dropped without
full spikes: option 1's zero/suc clause split must *resolve guards* to
keep dead recursive calls out of the `zero` clause (unbounded frontend
machinery), and only handles predecessor-shaped decreases anyway;
option 2 (`WellFounded.fix`) buys nothing option 3 doesn't. The fuel
encoding needs no guard resolution, handles *any* decreasing measure
(`n-1`, `n-2`, `a % b`), and is the exact machinery Stage 3 already
proved for loop helpers.

```antt
-- f(n:ℤ…) = <body>; measure m (ℤ expr over params); self calls f(args')
f_f : ℕ → <param tys> → <ret>                    -- worker, fuel first
f_f zero p…   = <body with each self-call ↦ dead-const of ret sort>
f_f (suc k) p… = <body with each self-call ↦ f_f k args'>

f : <params> → <ret>                              -- wrapper
f p… = f_f (up m) p…

f_f_spec : (k : ℕ) → (p : T)… → (up m ≤ₙ k → req₁ → … → ens[f_f k p/result])
unfolding f_f
f_f_spec zero p…   = first_of (omega (linear…), grind (…))          -- no IH
f_f_spec (suc k) p… = first_of (omega (linear…, IH₁, IH₂), grind (…))
                   -- IH_i = `f_f_spec k args'_i` UNAPPLIED — its type is
                   -- `up m' ≤ₙ k → reqs' → ens'`, a hypothesis grind
                   -- case-splits and discharges under the cond's branch
                   -- facts (omega REFUSES `premise→…→concl` entries:
                   -- "last argument or result, not both" — keep the
                   -- entries anyway; omega just skips them)

f_size_<i> : (p : T)… → (req₁) → … → (pathcond…) → (m'_i < m)
f_size_<i> p… h… = first_of (omega (linear[, division, lemmas]), grind (…))

f_spec : (p : T)… → (req₁) → … → ens              -- public, telescope style
unfolding f                                        -- f_rec stays opaque
f_spec p… h… = first_of (omega (linear, f_f_spec (up m) p…, one_part m),
                         grind (same))
```

Verified facts:

- `f_f zero` running the body *with dead calls* is the trick that makes
  fuel `up m` (not `suc (up m)`) sufficient: `f_f k` gives `k` nested
  calls + 1 top-level eval = `up m + 1` evaluations, exactly enough when
  each call decreases the measure ≥ 1. Dead const per return sort:
  ℤ→𝟘, Bool→false, Float→`of_bits binary64 0`, Option→none, tuple→tuple.
- The IH premise `up m' ≤ₙ k` follows from `up m ≤ₙ suc k` **without**
  path conditions (`up` saturates at 0: `m' ≤ 0 ⇒ up m' ≡ 0 ≤ k`) — that
  is what makes the IH entry listable at all. Where it fails, the call
  site is genuinely out-of-fuel (non-decreasing) and the clause fails —
  exactly the rejection we want; `f_size` adds a readable error.
- `one_part <each up-atom>` (i.e. `one_part m`, `one_part m'ᵢ`) is
  **load-bearing for grind** — `fib` without it fails. `pred_parts` is
  not needed.
- `a % b` in a measure': `division` only reads *numeral* divisors — for
  a variable divisor add `mod-lt-abs <a>`, `mod_nonneg <a>`,
  `abs_of_nonneg` to the tactic list (unapplied works — the tactic
  proves the `b ≢ 𝟘` premise from in-scope hyps itself).
- `f_size`: binders = params + requires-hyps + path-cond-hyps, goal
  `m' < m` (plain ℤ `<`). Path conds: `ite`'s Bool test `c` in the
  then/else branch becomes `prop(c)`/`¬prop(c)` — translate `eqb`→`≡`,
  `ltb/leb`→`</≤`, `not`→negate, `&&/||`→`×`/`⊎` (De Morgan on false),
  `isnone`→`≡ none`, else `c ≡ true`/`≡ false`. `bad(n)=bad(n)+1` gives
  `n < n` → rejected loudly.
- Mixed bodies (self-call + other-callee + `for` helper) work: the
  clause proof is the same let-script (`let rq/en … in first_of(…)`),
  IHs as tactic entries. Self-calls inside `for` deltas must be
  rejected (helper would need `f` before it's defined).
- `fact` `ensures result ≥ 1` verifies — grind proves `n·F ≥ 1` from
  `n ≥ 1 ∧ F ≥ 1` on its own. `fib` (two IHs) and `gcd` (`decreases=b`,
  `%` measure) verify. `ackermann`-shaped nested self-calls fail f_size
  (outer measure unbound) — the manual channel's job.
- `◌≤ₙ◌` is `Prim.Native.Nat`'s `◌≤◌` imported `as ◌≤ₙ◌`; `≢`/`⊎` need
  `std.Logic`.
- Every `first_of` where omega was skipped prints a "passed over" *note*
  — harmless; grind closed every goal that mattered.

## Status — done

Implemented as the fuel encoding above (option 3), which turned out to
cover more than the plan expected: the measure is *any* int-sorted
contract expression (not just predecessor-shaped args), so `gcd` with
`decreases=pr.var.b` verifies — the plan's accepted slip case didn't
happen.

- `frontend.py`: `decreases=` kwarg on `@pr.contract` (single expr,
  INT sort, `pr.var.result` rejected, tuples rejected); self-calls
  allowed when a measure exists (explicit `decreases=` or auto-default
  first `int` param); `_check_call_cycles` skips self-loops, mutual
  cycles still rejected; self-calls inside `for` deltas rejected.
- `ir.py`: `Function.decreases` + `Function.recursive` property.
- `body.py`: `allow_recursion` flag; self-call without a measure →
  "recursion needs a decreasing measure".
- `backend.py`: worker/wrapper/`f_rec_spec`/`f_size_i`/`f_spec`
  emission (`render_rec_function`, `_worker_proof`, `_size_decl`,
  `_arith_args`, `_deadify`/`_dead_expr`, `_self_call_paths`,
  `_bool_prop`, `_mod_atoms`). Non-self call sites in clause proofs are
  unapplied `callee_spec args'` tactic entries — NOT rq/en lets: in a
  clause-style spec the requires live inside the goal implication, so
  a `let rq` can't see them (found and fixed by the `sumsq` test).
  `_deadify` collapses `proj` on a fresh dead tuple literal (AnTT
  can't infer `((0,0)).0`), and duplicate call nodes from tuple
  unpacking dedupe to one `f_size`.
- Verification: `fact`, `fib`, `gcd`, mixed self+other-call, compound
  measure (`n - m`), Option/tuple returns, holes mode — all green;
  `f(n) = f(n)+1` and `f(n+1)` rejected at `f_size_1`; 178 tests pass.
- Docs: `subset.md` (Recursion section + rejected list + table),
  `rattle-comparison.md` §4 ❌→✅, `AGENTS.md` conventions,
  `examples/fact_rec.py`.
- `.plans/roadmap.md` is absent (archived) — the "update roadmap" doc
  step has no file to edit; noted here as the stage-2 plan did.
