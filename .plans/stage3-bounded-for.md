# Stage 3 — Bounded `for i in range(n)`

Plan for agent execution. Read `AGENTS.md`, `.plans/roadmap.md` §Stage 3,
`docs/rattle-comparison.md` §3 first. **Depends on Stages 1–2**: the
manual channel is the escape for goals automation can't close, and calls
may appear in loop bodies.

## Goal

`for i in range(n)` / `range(a, b)` — the most common Python loop shape —
verified by **structural recursion on fuel** rather than user invariants.

## Verified facts (already confirmed — do not re-research)

- `std.Nat` (`from std.Nat use …`): inductive unary `ℕ` (`zero`, `suc`),
  full arithmetic API (`◌+◌ ◌-◌ ◌*◌ ◌^◌ min max pred`, `◌≤◌ ◌<◌`) and a
  lemma library (`add_assoc`, `zero-add`, `suc-add`, …). Recursion by
  clauses: `f zero = … | f (suc k) = …`. **Proofs recurse the same way**:
  the antt skill's `size-mirror` example proves a property of a recursive
  def by clauses that call the proof recursively on subterms — the
  induction hypothesis is just the recursive proof call.
- Native `ℕ` (`Prim.Native.Nat`): the kind `omega`/`grind` do arithmetic
  on; computes closed terms. Whether it supports *structural recursion*
  (matching `zero`/`suc`) is **unverified** — the roadmap says "no elim";
  the antt skill ambiguously says "match on zero and suc n in both".
  **This is spike question #1.**
- `native.Bridge`: `to_ℕ`/`from_ℕ` convert between native and `std.Nat`
  (`to_ℕ-+`, `to_ℕ--`, `from_ℕ-to_ℕ`, `to_ℕ-from_ℕ` lemmas exist).
- `native.Int` (our `ℤ`): `up`/`down` give the ℕ-parts of the normal
  form; `of_nat : nativeℕ → ℤ`, `neg_of_nat`, `neg_succ`, `𝟘`, `𝟙`.
  A `ℤ → ℕ` "nonnegative part" map may exist (`up`, `nat`, `to_nat`?) —
  **spike question #2**.
- `std.WellFounded`: `WellFounded.fix`, `WellFoundedRelation`, and
  `std.WellFounded.Defs.Nat.lt-wf_rel` (well-founded `<` on `std.Nat.ℕ`)
  exist — fallback encoding if structural recursion on fuel fails.
- Tactics read **native** arithmetic only: goals over `std.Nat.ℕ` need
  lemma lists (`add_assoc`, `suc-le-suc`, …) or bridge conversions —
  prefer native ℕ fuel if recursion on it is admitted.
- `cond c t e` (Bool) and `ite d t e` (Decidable prop) both exist;
  `×`/`.0` projections for multi-accumulator returns.

## Spikes (do FIRST — hand-write `.antt`, get `antt check` green)

Scratch project under `/tmp` (same mounts as Stage 2). Encode by hand the
two canonical loops and get both `*_loop` helper and its spec admitted:

1. **Recursor choice** — try in order:
   a. Structural recursion on **native `ℕ`** fuel: `L zero … = … |
      L (suc f) … = …`. If `NotStructural`/parse rejects, drop it.
   b. Structural recursion on **`std.Nat.ℕ`** fuel + `native.Bridge`
      conversions for arithmetic facts.
   c. `WellFounded.fix` over `lt-wf_rel` — last resort (spec proofs then
      need well-founded induction, much harder).
2. **`ℤ → ℕ` fuel conversion**: find or define the saturating map
   (`fuel = max(0, b - a)` as `ℕ`). Check `native.Int` for `up`/`to_nat`/
   `nat`-style projections; else generate a tiny helper
   `pyantt_to_ℕ : ℤ → ℕ` in the emitted module.
3. **Invariant encoding** — the crux. For
   `x = n; for i in range(n): x -= 1; return x` with `requires n ≥ 0`,
   `ensures result == 0`, hand-emit:
   - helper `L : ℕ → ℤ → ℤ → ℤ` (fuel, i, acc) by clauses;
   - `L_spec` stated as the *affine invariant*: e.g.
     `L f i x ≡ x - f` under side conditions `i + f ≡ n` — proved by
     clauses mirroring `L`, IH = recursive `L_spec` call, `omega`/
     `grind` + bridge lemmas per step;
   - `f_spec` applying `L_spec` at `fuel0, i0, acc0` and closing with
     `omega`/`grind`.
   Get the whole thing green **before writing any frontend code**.
4. **Conditional accumulator** (stretch spike): `count += 1` under
   `if i > limit`. Try the "shadow function" encoding: a second recursive
   `E : stdℕ → ℤ` computing the spec-value of the conditional increment,
   invariant `count ≡ count0 + E j`, bound lemma `E j ≤ j` by induction.
   If it works in the spike, it's a stretch goal; if not, conditional
   updates are rejected in v1 (see scope).

Record results at the bottom of this file.

## Design

### Scope (v1 — conservative, extend later)

Recognize `ast.For` with `iter = Call(func=Name 'range')`:

- `range(n)` ≡ `range(0, n)`; `range(a, b)`; **`range(a, b, s)` only for
  positive int literal `s`** (fuel = `(b - a + s - 1) // s` — Euclidean
  `//`, document the caveat) — or reject step≠1 in v1 if the spike shows
  pain. `range` with keyword args, `range` of non-int, `for x in xs`,
  `while`, `iter()`, `enumerate`, `zip` → rejected as today.
- Loop target must be a plain `Name` (the induction variable `i`,
  int-sorted). `for a, b in …` tuple targets → reject.
- `break`, `continue`, `else:` on the `for`, `try`/`with` inside →
  reject with precise messages.
- **Nested `for` → reject** v1. **Sequential loops → allow** if each
  desugars independently (helpers `f_loop_1`, `f_loop_2`, …).
- Loop var `i` is **loop-local**: using it after the loop → reject
  ("loop variable is scoped to the loop" — document the Python delta:
  Python leaks it).
- Body: same statement subset as today (assign/annassign/augassign/if/
  return-in-branch? — `return` inside a loop body: the loop may exit
  early → **reject `return` inside `for` v1**; post-loop code continues
  normally).
- **`if` inside the loop body**: v1 allows `if` only when neither branch
  assigns (pure conditionals are useless anyway) — i.e. **any assignment
  inside a loop-body `if` → reject** ("conditional updates inside `for`
  are not supported yet — see Stage 1 / roadmap"). If spike 4 lands, relax
  to the single-accumulator `if c: acc += e` pattern via the shadow
  encoding.

### Loop-carried analysis → affine invariant synthesis

Symbolically execute the loop body **once**, tracking each assigned
variable's value as an *affine form* over `{1, i, params…, consts}` —
i.e. `acc = c₀ + c₁·i + Σ cₖ·pₖ` with rational/integer coefficients kept
exact (use `fractions.Fraction` or numerator/denominator pairs; coefficients
must stay integral for `ℤ` — reject non-integral).

Update rules per statement (env is sequential, matching Python):

- `acc += e` / `acc = acc + e` (and `-=`, `*=` by const?): substitute
  current forms; `e` must be affine in `(i, params)` **without** `i` for
  v1 (an `i`-dependent increment like `s += i` yields a quadratic closed
  form → reject: "loop accumulator depends on the induction variable —
  needs manual proof (Stage 1) or a later stage"). `*=` → reject v1
  (nonlinear).
- `x = e` where `x` is loop-carried: `x`'s new form = `e`'s affine form
  (must not mention other accs being simultaneously updated — sequential
  semantics already handled by processing in order).
- Reads of pre-loop vars (params, earlier locals): they're *captured* —
  passed to the helper as extra parameters (they're constants w.r.t. the
  loop).
- After symbolic execution: each acc has form `F(i)` affine in `i`
  (params folded in as coefficients). The **invariant** is
  `acc ≡ F(i)` — linear, `omega`-closable per induction step *if* fuel is
  native ℕ (else bridge).

If any statement violates the rules → `PyanttError` at the loop's source
location with a specific reason. This is the honest v1 boundary.

### Generated AnTT (per loop, inside the function's module)

```
f_loop_1 : <fuel-ty> → ℤ(i) → <captured…> → <acc-tys…> → <acc-tys…>
f_loop_1 zero i cap… acc… = <accs as tuple-or-single>
f_loop_1 (suc f) i cap… acc… = f_loop_1 f (i + step) cap… <stepped accs>

f_loop_1_spec : (f : <fuel>) → (i : ℤ) → cap… → acc… → <side conditions> → <result relations>
```

- fuel type = winner of spike 1 (native `ℕ` preferred for `omega`).
- Multiple accs → return `A × B` flat tuple; env maps each acc var to
  `.j` projection of the call (single acc → bare call).
- Captured vars and `i`/`fuel` are extra params; acc types are the
  vars' sorts (INT only v1 — reject float/bool accs? bool acc via `ite`
  is fine actually — allow any scalar sort, forms only apply to INT accs;
  non-affine-typed accs (`x = c ? a : b`) → reject).
- `f`'s body term: the loop statement is replaced by env entries
  `acc_j ↦ proj_j (f_loop_1 fuel0 i0 cap0… acc0…)` where
  `fuel0 = to_ℕ(max(0, b - a))`, `i0 = a`, `acc0` = pre-loop env exprs.
- `f_loop_1_spec` proves `∀ f i accs. side-conds → result-accs ≡ forms`
  by clauses mirroring `f_loop_1`; the IH is the recursive spec call —
  the `size-mirror` pattern. Side conditions carry the affine relations
  (`i + f·step ≡ b`-style, initial forms).
- `f_spec` (the function's contract proof): after `unfolding f`, the
  goal mentions `f_loop_1 fuel0 …`; feed `f_loop_1_spec fuel0 i0 acc0
  <side-proofs>` as a hypothesis to the final `first_of` — same
  let-script machinery as Stage 2 (calls and loop helpers unify: treat
  the helper call as a call site whose spec is `f_loop_1_spec`!).
  **Design consequence**: implement Stage 3's proof path *on top of*
  Stage 2's call-site machinery — a loop helper is just a generated
  callee.

### Contract surface

Unchanged — `ensures`/`requires` still see only params and `result`.
The loop is invisible; the ensures must be statable in the existing
linear fragment (e.g. `result == 0`, `result <= n`, `result == n - 1`).

## Implementation steps

1. Spikes → record results here.
2. `body.py` (or new `loops.py` — prefer a new module to keep `body.py`
   focused): `ast.For` recognition, loop-body extraction, loop-carried
   analysis, affine-form engine (`Fraction`-based), rejection errors.
3. `frontend.py`: thread loop helpers into the module's function list —
   helpers are `Function`-like but generated; either (a) emit them as
   extra `Function`s with a flag `generated=True` + custom body/spec, or
   (b) a parallel `LoopHelper` IR rendered by backend. Pick whichever
   integrates cleanly with Stage 2's call machinery — helpers MUST be
   visible to the call-site proof generator.
4. `backend.py`: render helper def + helper spec (clauses on fuel, not
   the usual telescope+`first_of` — spec proofs for recursive helpers
   are clause-style, a new render path); register helper in module
   symbol table so `f`'s body `call`-like node resolves; topo sort
   already places helpers first.
5. Loop→env rewrite in `body.py`: replace the `For` statement's effect
   on env with projections of the helper call.
6. Tests + docs below.

## Tests

Unit (`test_frontend.py`):

- `for i in range(n)` recognized; `range(a,b)`; `range(a,b,s)` literal
  step; `for x in xs`, `while`, `break`, `continue`, `else`, nested,
  `return`-inside, tuple target → each rejected with its message.
- Affine engine: `x -= 1` → form `n - i`; `s += 1` → `s0 + (i - a)`;
  `s += i` → rejected; `x = i * 2` recompute → allowed (affine in i);
  `if`-assign inside → rejected.
- IR: loop produces helper `Function` + env projections; `show` dumps it.

E2E (`test_e2e.py`):

- `countdown`: `x = n; for i in range(n): x -= 1; return x`,
  `requires n >= 0`, `ensures result == 0` → verifies.
- `tally`: `s = 0; for i in range(n): s += 1; return s`,
  `ensures result == n` (requires `n >= 0`) → verifies.
- `repeat`: param-step accumulator `s += k` → `result == n * k` —
  nonlinear RHS! pick a linear ensures instead (`result >= 0` or
  `result == k * n` — `k*n` is nonlinear → omega fails → choose
  `ensures=result >= 0` with `requires k >= 0, n >= 0` or document that
  products need Stage 1). Decide during implementation; the invariant
  itself is affine.
- Negative: `while` still rejected; non-terminating-looking loop
  (`range(n)` with `n < 0` unguarded → fuel clamps to 0, verifies
  trivially — good test of the saturating conversion).

## Docs to update

- `docs/subset.md`: `for i in range(…)` now supported; list the exact
  recognized shapes; semantic deltas (loop var scoped to loop; step≠1
  Euclidean `//`; `if`-assign rejection; sequential loops OK, nested not).
- `docs/rattle-comparison.md` §3: bounded-`for` verdict ❌ → ✅ (partial:
  `while`/invariants still 🅷).
- `AGENTS.md`: conventions — loop helpers are generated `Function`s;
  affine-form engine location.
- `.plans/roadmap.md` Stage 3: mark implemented (note scope cuts), link.

## Exit criteria

- `countdown`-style and `tally`-style functions verify end-to-end;
  `while`/`for x in xs`/nested/`break` still rejected with clear messages.
- `uv run pytest tests/ -q` green.
- Every rejection message names the limitation and points to the relevant
  later stage or Stage 1.

## Risks / open questions

- **The invariant synthesis is the research risk.** If the affine engine
  can't cover the spike examples, fall back to: unconditional `acc ± e`
  /`acc = e` with `e` param-only (no `i`) — still covers countdown/tally.
- stdℕ vs nativeℕ fuel decides how painful spec proofs are — spike 1 is
  make-or-break; if neither recurses, this stage blocks on Stage 5's
  well-founded machinery (re-scope then).
- Helper specs are clause-style recursive proofs — a new render path in
  backend; keep it separate from `render_function`'s telescope style.
- `range(a, b, s)` step: if fuel needs `//`, Euclidean semantics on
  possibly-negative `b - a` — clamp first, document.
- Check-time: each loop adds a helper + spec; watch `antt check` time.

## Spike results (verified in `/tmp/pyantt-spike3` — all green)

- **Spike 1 — native `ℕ` clause recursion works.** `f zero = … | f (suc k)
  = …` on `Prim.Native.Nat.ℕ` elaborates (also proven by `to_ℕ` in
  `native/Bridge.antt`). No `std.Nat`, no `WellFounded.fix` needed.
- **Spike 2 — `up : ℤ → ℕ`** in `native.Int` is the saturating fuel map:
  `fuel = up (b - a)`; negative ranges clamp to `zero`.
- **Helper + spec recipe** (`cd_loop`/`countdown`, `tally`, param-step
  `s += k`, multi-acc tuple, stepped `range(0,n,2)`):
  ```antt
  L : ℕ → ℤ(cap…) → ℤ(acc…) → ℤ       -- or ℤ × ℤ for 2+ accs
  L zero c… a… = a…                    -- bare acc, or (a, b) tuple
  L (suc f) c… a… = L f c… (a + d…)

  L_spec : (f : ℕ) → (c : ℤ)… → (a : ℤ)… → (L f c a ≡ a + of_nat f * d) [× …]
  unfolding L
  L_spec zero c… a… = omega (linear)
  L_spec (suc f) c… a… = omega (linear, L_spec f c… (a + d…))
  ```
  The invariant is unconditional: `L f … accs ≡ accs + of_nat f · d` —
  **no side conditions** (the plan's `i + f·step ≡ b` design is
  unnecessary when `i` is dropped from the helper; the invariant states
  the result directly in fuel + entry accs). Products `of_nat f * d` are
  omega's "multiples" — residual `d` may be a param, a literal
  (`of_nat`/`neg_of_nat` factors are recognized), or an opaque term
  (call, `cond`).
- **f_spec**: `let en : (L fuel0 caps accs)[.j] ≡ Ψ_j [× …] =
  L_spec fuel0 caps accs in first_of (omega (linear[, division],
  one_part <q>), grind (…))` — `one_part` on each `up`-wrapped expr is
  required (omega reads `up`/`down` parts; `one_part q` gives
  `up q ≡ 0 ⊎ down q ≡ 0`). `unfolding f` line required.
- **Class-B recompute (`x = E(i)`, `x = i`)**: no helper — env entry
  `cond (eqb (of_nat (up (b - a))) 𝟘) x0 E_last` where
  `E_last = E[i ↦ a + (q - 𝟙)·s]` uses **plain `q`** (the `b - a` or
  `(b-a+s-1)//s` ℤ expr) — NOT `of_nat (up q)`: `up` on a quotient atom
  starves grind's case-split budget (verified failure). The emptiness
  test is `up (b - a)` — never the quotient. `lte`/`ltb`/`Dec`-based
  tests all lost to `eqb (of_nat (up (b-a))) 𝟘`.
- **Division fuel**: `q = (b - a + s - 1) // s` (Euclidean `//`); list
  `division` + `one_part q`. In en-lets `up q` is fine; in cond payloads
  keep plain `q`.
- **Multi-acc**: helper returns flat `ℤ × ℤ`; specs project `.0`/`.1`;
  `×`-goal proved by a single `omega` per clause; caller's en-type is the
  instantiated `×`.
- **Numerals**: `5` must be `of_nat 5` at `ℤ` (backend already does).
- Spike 4 (conditional accumulator / shadow function) — **rejected in
  v1**: `if`-assign inside `for` stays rejected (the `E` bound lemma
  needs a closed form contracts can't name anyway).

### Status

- [x] Spikes (all four answered; encoding above verified end-to-end)
- [x] `loops.py` — recognition, forms engine, rejections
- [x] `ir.py` — `Sort.NAT`, `tonat`/`ofnat`/`loopcall`/`proj` kinds,
      `LoopHelper`, `Function.loops`
- [x] `body.py` — `For` dispatch, `while` message, loop-locals scoping
- [x] `backend.py` — helper render (clause-style), `loopcall`/`proj`/
      `tonat`/`ofnat`, loop en-lets + `one_part`/`division` tactic args
- [x] `frontend.py` — `Function.loops`, calls inside loop deltas
- [x] tests + docs — 88 frontend + 10 new e2e cases green; subset.md,
      rattle-comparison.md §3, AGENTS.md updated

Done. Note: `b - 0` must fold to `b` in the fuel/test terms (the `- 𝟘`
nesting measurably starves grind's case-split budget on combined
acc+recompute goals — `mixed` verified only after the fold).
