# Rattle features vs. PyAnTT: what a translation would take

Companion to [subset.md](subset.md). That document says *what* is
rejected; this one shows *why*, feature by feature, with real Rattle
code (`.rt`, from the rattle repo's tests) next to the Python equivalent,
and sketches what a translation path would look like for the gaps that
matter most: **floats, loops, and manual proofs**.

Verdicts: ✅ verified today · 🔶 expressible but automation-limited ·
❌ rejected at parse/IR time · 🅷 needs machinery that does not exist yet.

---

## 1. Plain arithmetic — ✅ the baseline

```rattle
// Rattle (u8 is ℕ in specs)
#[total]
pub fn max(x: u8, y: u8) -> u8
    ensures { result ≡ specs.larger x y }
{
    if x < y { y } else { x }
}
```

```python
# PyAnTT — verifies today
@pa.contract(ensures=pa.var.result >= pa.var.x and pa.var.result >= pa.var.y)
def max_of(x: int, y: int) -> int:
    if x > y:
        return x
    else:
        return y
```

Same shape: pure function, `if`, comparison postcondition. Differences
already visible: Rattle's `u8` wraps at 255 (specs must reason about
overflow or use `wrapping_add`); PyAnTT's `int` is unbounded `ℤ`, which
is *closer to Python* and avoids overflow goals entirely. Since Stage
E13 an opt-in fixed-width analogue exists — `class U8(int)` carrying
`__pa_bounds__ = (0, 256)` — but it keeps the no-wraparound model:
out-of-range results are *verification failures*, not wraps.

## 2. Function calls and composition — ✅ landed

```rattle
// Rattle: callers see the callee's contract, not its body
#[total]
pub fn twice(x: u8) -> u8
    ensures { result ≡ 2 * x }
{ x + x }

#[total]
pub fn quad(x: u8) -> u8
    ensures { result ≡ 4 * x }
{ twice(twice(x)) }        // spec composed from twice's ensures
}
```

```python
# PyAnTT — verifies today (see `.plans/stage2-calls.md`)
@pa.contract(ensures=pa.var.result == 2 * pa.var.x)
def twice(x: int) -> int:
    return x + x

@pa.contract(ensures=pa.var.result == 4 * pa.var.x)
def quad(x: int) -> int:
    return twice(twice(x))   # spec composed from twice's ensures
```

**What landed.** A `call` IR node (`g a' b'` — same module only); the
caller's spec proof becomes a `let`-script: for each call site
(post-order, inner first) the callee's `requires` — instantiated at the
arguments — is discharged as a `rq` subgoal, and `twice_spec args rq…`
yields the instantiated `ensures` as an `en` hypothesis. AnTT puts
let-bound facts in scope for the tactics, so the final
`first_of (omega, grind)` needs no explicit hypothesis list, and a
`×`-shaped ensures is usable conjunct-by-conjunct without projections.
Callees are emitted before callers (topological order — AnTT names see
only what stands above them); self-recursion verifies via `decreases=`
(§4) and call cycles of length ≥ 2 become mutual groups sharing one
fuel binder inside AnTT `mutual` blocks (same scalar-measure regime;
cross-module/uncontracted calls and calls in contract expressions stay
rejected).

## 3. Loops — ✅ `for` + `while` landed (`while` needs user invariants)

```rattle
// Rattle: the invariant lives in proofs/Invariants.antt,
// NOT in the .rt file. The default tactic discharges each goal.
#[total]
fn count_above(readings: &[u32], limit: u32) -> usize
    ensures { result ≡ specs.above limit readings.now }
{
    let mut count = 0;
    for &x in readings {
        if x > limit { count += 1; }
    }
    count
}
```

```python
# PyAnTT — `for x in xs` verifies today (list spine recursion);
# `for i in range(…)` uses ℕ fuel recursion; `while` needs
# invariants=/measure= on the contract (same fuel pattern)
def count_above(readings: list[int], limit: int) -> int:
    count = 0
    for x in readings:
        if x > limit:
            count += 1
    return count
```

Rattle's encoding (from `tests/programs/*/proofs/Invariants.antt`):

```antt
count_above = record {
  loop-x = λ now.
    (now.count + above now.limit now.x-iterator
       ≡ above now.limit now.readings.now)
    × (now.count + length now.x-iterator ≤ length now.readings.now);
}
```

The invariant is a *record field* the user (or tactic) fills; `x-iterator`
is "what the `for` has left"; loops over `a..b` get `now.i`/`now.i-end`;
`while`/`loop` also need `loop-i-measure` for termination.

**Translation sketch — split by loop kind:**

- **`for i in range(n)` / `for i in range(a, b[, s])`** — ✅ landed.
  Desugared to *structural recursion on native `ℕ`* (`Prim.Native.Nat`
  clauses, not recursors): fuel is `up (b - a)` (or the Euclidean
  `⌈(b-a)/s⌉` quotient for `s > 1`), each accumulator rides a generated
  `zero`/`suc` helper whose spec states the affine invariant
  `L f … a ≡ a + of_nat f · d`, proved by clauses mirroring `L` (the IH
  is the recursive spec call). Recomputed variables (`x = E` affine in
  `i`, caps, accs) get the closed form `E(i_last)` under a `cond` — no
  user invariant needed. Cut scope: no `break`/`continue`/`else`/
  `return`, no nesting, no `if`-conditional updates, no `i`-dependent or
  coupled/geometric accumulators.
- **`for x in xs` / `for a, b in pairs`** — ✅ landed (Stage 6a).
  Same shape on the *list spine*: `L [] c a = a`,
  `L (x ∷ rest) c a = L rest c step`, spec proved by clauses mirroring
  `L`. Element-free int deltas get the closed form
  `a + of_nat (length xs) · d`; element-dependent deltas `d(x)` get a
  generated shadow `E` (itself a spine recursion) with
  `a_final ≡ a₀ + E xs` / `a₀ ++ E xs`; `[x]`-singleton deltas collapse
  to `a₀ ++ xs` directly. Recomputed vars get the last-iteration value
  under a `length xs ≡ 0` guard. Per-element facts about `E` itself
  (`E xs ≥ 0`, `length (E xs) ≡ length xs`) are not yet generated —
  the §7 "still open" item.
- **`while cond:`** — ✅ landed (Stage E5) with *user-written*
  annotations on `@pa.contract`: `invariants={"<label>": <prop>}`
  matched to `while` statements in source order plus `measure=<int
  expr>` (or a `{label: expr}` dict). Same fuel pattern as `f_rec`: a
  worker `W` recursing on `suc`/`zero` fuel guarded by `cond`, a
  preservation decl (`I ∧ C ⇒ I[σ]`), a decrease decl (`I ∧ C ⇒ 1 ≤ m
  ∧ m' < m`), and a clause-style `W_spec` whose premise `up m ≤ₙ k`
  instantiates the measure at entry values. Post-loop accumulators get
  `I × ¬C` as facts. This is Rattle's `loop-*`/`loop-i-measure` shape,
  written in the Python file rather than a proofs module. v1 cuts: no
  `break`/`continue`/`else`/`return`, no nesting, no calls/asserts
  inside; nonlinear invariants go through `nlinarith` at `_pres`/`_dec`
  (Stage E6), past which the manual channel remains.

Honest assessment: bounded `for` landed much as sketched; `while`
arrived in the same fuel encoding but with the invariant in the surface
contract rather than a separate proofs file — expressively close to
Rattle's record-field invariants, minus `break` and iterator state.

## 4. Recursion — ✅ landed via `decreases=` + native-ℕ fuel

```rattle
// Rattle: total recursion gives a size in proofs/Invariants.antt
#[total]
fn fact(n: u64) -> u64
    ensures { result ≡ specs.factorial n }
{ if n == 0 { 1 } else { n * fact(n - 1) } }
//   + `abbrev pub fact-size` proving termination
```

```python
@pa.contract(requires=pa.var.n >= 0, ensures=pa.var.result >= 1)
def fact(n: int) -> int:
    if n == 0:
        return 1
    return n * fact(n - 1)
```

Rattle's answer is `f-size` — a separately proved decreasing measure —
and PyAnTT mirrors it: `decreases=<int expr>` on `@pa.contract`
(defaulting to the first `int` parameter) gives the measure, and each
self-call site generates a `f_size` obligation "instantiated measure `<`
current measure". The encoding is the same native-`ℕ` fuel recursion
the `for` helpers use (§3), not `WellFounded.fix`: a worker `f_rec`
takes fuel `k` — `f_rec zero` runs the body with self-calls deadified,
`f_rec (suc k)` rewires them to `f_rec k` — and `f p` supplies
`up <measure>` as fuel. The worker's spec carries a `up m ≤ₙ k` premise
so IHs stay valid implications under dead base-clause calls; `fact`,
`fib` (two IHs, `one_part` args) and `gcd` (`decreases=b`,
`a % b` measure via `mod-lt-abs`/`mod_nonneg`) all verify. Mutual
recursion lands through the same encoding: a call-graph SCC of size
≥ 2 emits its members' workers and specs inside AnTT `mutual` blocks
(one shared fuel binder per clause — AnTT termination-checks mutual
calls, so every cross-call consumes one fuel unit and each site
obligates the *callee's* scalar measure below the caller's;
tuple/lexicographic measures can't be encoded). Self-calls and
group calls inside `for` bodies stay rejected, as do `tactics=` on
members and cross-module cycles; `ackermann`-style nested self-calls
fail `f_size` — the manual channel (§5) is the fallback.

## 5. Manual proofs — ✅ landed (in-place hole editing)

This is the feature Rattle is *built around*: it never expects full
automation — `bazel run //NAME.dev` prints open goals with the facts in
scope (`known.loop-x.invariant`, `known.callee.ensures.value`), and the
user fills `proofs/*.antt` until `bazel build` is green.

```python
# True contract the tactic can't close — no longer a hard reject.
@pa.contract(
    requires=pa.var.x <= pa.var.y,              # trichotomy case
    ensures=pa.var.x < pa.var.y or pa.var.x == pa.var.y,
)
def cmp(x: int, y: int) -> int: ...
```

**What landed** (see `.plans/stage1-manual-proofs.md`): in-place editing
of the emitted project — zero new machinery.

1. `pyantt emit prog.py -o build/` writes the project as before; the
   user replaces a failing spec's `first_of (...)` with a named hole or
   a real proof term:
   ```antt
   cmp_spec x y h = ?cmp_spec        -- hole named after the goal
   ```
2. `pyantt check --project build` re-checks the directory *in place* —
   needed because `emit`/`check` wipe `src/*.antt` before regenerating.
   `--allow-holes` admits every `?name` by signature (dependents still
   checked), `--goals` prints each hole's context and `⊢ goal`, and
   `--step-limit`/`-j` forward to `antt check`.
3. `check --holes` / `emit --holes` writes every spec as `?spec` up
   front — the all-manual mode.
4. Exit status stays honest: strict `check` (no `--allow-holes`) still
   rejects holes — unchecked holes → exit 1 with the goal printed,
   exactly like Rattle's open-goal report.

What this does *not* do vs Rattle: no rule-set extension (`pub` lemmas
that `grind` consults), no separate `proofs/` overlay — the manual edit
lives inside the generated file and is lost on re-emit. Both are
deliberate deferrals; automatic hole injection for just the failing
specs was considered and punted (mapping antt diagnostics back to
declarations is fragile).

This mechanism unblocks loops-with-invariants, recursion measures,
float lemmas, and every automation gap in §3.2 of subset.md — it is the
difference between "PyAnTT proves what omega+grind can" and "PyAnTT is a
frontend for AnTT with Python syntax".

## 6. Floats — 🟡 partially landed (exact IEEE model, weak automation)

```rattle
// Rattle: f64 is IEEE binary64; even `a * 2.0` is unprovable by the
// default tactic — floats live in a separation-logic library.
#[total]
pub fn root(a: f64, b: f64, c: f64) -> Option<f64>
    requires { specs.IsModerate a × specs.IsModerate b × specs.IsModerate c }
    ensures value { result ≡ specs.root a b c }
    ensures not_nan { specs.HasNoNan result }
{
    let discriminant = b * b - 4.0 * a * c;
    if discriminant < 0.0 { return None; }
    Some((discriminant.sqrt() - b) / (2.0 * a))
}
// proofs/NoNan.antt: ~hand-written, over RattleIeee.Float (fin/nan/up/down),
// RattleSep separation logic, monotonicity lemmas — hundreds of lines.
```

```python
# PyAnTT today: `float` → RattleIeee.Float (vendored IEEE-754 binary64).
# Literal computations verify; `result == x` is *correctly rejected*
# for NaN (IEEE `==`, same as Python).
@pa.contract(
    pa.requires(pa.var.x >= 0.0),
    pa.ensures(pa.var.result >= 0.0),
)
def half_nonneg(x: float) -> float:
    return x * 0.5   # verifies: grind reasons through the IEEE defs
```

Why this is categorically harder than `int`:

- Python `float` *is* IEEE-754 binary64 — including NaN, ±0, subnormals,
  rounding. The honest model (`RattleIeee.Float`/`binary64`) turned out
  to be **pure AnTT with no separation-logic dependency** — it vendored
  cleanly (~96K with `RattleIntegers`) and needs no Rattle toolchain.
- `==` on floats is not equivalence-respecting (`NaN != NaN`); contracts
  need `NotNan`/`IsFinite` side conditions everywhere. The model is
  faithful enough to *reject* `result == x` for NaN inputs — correctly.
- The default tactic "doesn't prove even `a * 2.0`" — every float fact
  needs library lemmas (`mul_mono`, `sqrt_nonneg`, `finite_mul_finite`).
  `grind` does unfold the IEEE definitions and proves shallow facts
  (closed computations, sign preservation); deeper facts need Stage 1.

**What landed** (see `.plans/floats-ieee.md`): `float` → `RattleIeee.Float`
via `of_bits` literals, `Arithmetic`/`Compare` ops, exact IEEE semantics.
Rejected: `**`, `//`, `%` on floats, `math.*`, mixed int-var arithmetic.

Recommendation: floats are in for the literal/shallow fragment; the
`root` example above still needs Stage 1 (manual proofs) plus a lemma
library — same conclusion as before, but the type model is no longer
the blocker.

## 7. Data: tuples ✅, `Option`/`None` ✅, enums/dataclasses 🅷, lists ✅ (6a)

```rattle
match root(1.0, -5.0, 6.0) {
    Some(x) => x as u8,
    None => 0,
}
```

```python
# PyAnTT — verifies today (see `.plans/stage4-tuples-option.md`)
def divmod2(a: int, b: int) -> tuple[int, int]:   # → ℤ × ℤ
    return (a // b, a % b)

def sign(x: int) -> int | None:                    # → Option ℤ
    if x > 0:
        return 1        # implicit `some` wrap
    return None
```

- **Tuples** `(a, b)` / multi-return: **landed**. `-> tuple[T, U, …]`
  lowers to the flat product `T × U × …`; `t[<literal>]` is a `.j`
  projection, `a, b = f()` unpacks to projections, and contract
  `v.result[j]`/`==` on tuples work via `≡`.
- **`None`/`Optional`**: **landed**. `Optional[T]` / `T | None` →
  `Option T`; `None`/`Some(e)`/implicit `some`-wrap in `-> T | None`
  contexts; `x is None` is a Bool `Option-elim` test; contracts get
  `pa.is_none`/`pa.is_some` (`o ≡ none` / `¬ (o ≡ none)`). Caveat: body
  `==` on tuple/Option values is rejected — no Bool decider; value
  equality is contract-level only.
- **dataclasses / Enum**: AnTT `record`/`data` exist, but bodies need
  construction and `match` → `elim`; feasible via `if`-chains on a tag
  int, ugly for real enums. Low priority.
- **Lists `list[T]`**: **landed (Stage 6a)** — `List T` (any PyAnTT
  element type), literals, `+`/`+=` concatenation, `len()`, and
  `for x in xs` iteration via generated spine-recursion helpers (the §3
  "translation sketch" below). Element-dependent deltas become shadow
  functions `E` — the element-sum/element-map — and the loop spec is a
  proved clause-style induction per accumulator. Contracts get
  `pa.len(xs)`, `xs[i]` (`get_elem?`, an `Option`), and list literals.
  Bounded element quantification has since landed (Stage E4):
  `all(P for i in pa.range(...))` / `all(P for x in v.xs)` in contracts
  lower to a dependent product over the index domain, with bound-index
  reads lowered to `get_or` payloads. **Still open (6b):** per-element
  facts of a shadow (`E xs ≥ 0`, `length (E xs) ≡ length xs`) are real
  list inductions the generated specs don't emit — `E` stays opaque to
  the caller — so quantified goals over `E`-built results exceed the
  cascade (plain `++` clones do verify). `native.List`'s `lengths`/
  `elements` rulesets cover the lemma-library gap for the emitted
  proofs; richer element-wise specs want user-provable generated
  lemmas or the manual channel.

## 8. Mutable state — 🅷 mostly N/A by design

Python's `x = e` rebinding is already handled (environments are merged
through `cond` — SSA-style). What PyAnTT cannot express is mutation of
*shared* structure: `lst.append`, `d[k] = v`, attribute writes. Rattle's
answer is `&mut` + `now`/`old`/`new` in specs — a heap model. For
Python that means lists/dicts first (§7); pure-int "mutation" is already
covered. `nonlocal`/`global` stay rejected.

## 9. Smaller gaps worth noting

| Python | Rattle analogue | Verdict / path |
|---|---|---|
| `assert cond` | `requires`-style internal check | Reject, or lower to a generated spec obligation |
| `raise` / exceptions | `Result`, panics (`#[never_panics]`) | Map `-> T` + `raise` paths to partiality; `ensures` already means "if it returns" |
| `&`, `|`, `^`, `<<`, `>>` on ints | `bit_and`, `x * 2^k`, `native.Bits` | Two's-complement on unbounded `ℤ` is messy for negatives — restrict to `requires` nonneg or reject |
| `str`, f-strings | `&str` → byte `List` | Landed (E12): `str`/`bytes` → `List ℤ` code points; f-strings still out |
| `u8`/`i32` fixed-width ints | Rattle's native width types | Landed (E13): `class X(int)` + `__pa_bounds__` — `ℤ` values, bounds as generated contract clauses (no wraparound; overflow = rejection). `dict`/`set` wrappers deferred |
| `min`/`max`/`abs` builtins | `native.Int` has `max`/`min`/`abs` | **Cheap win**: map builtins to library names |
| `range`, `len` | — | `range` only inside the §3 bounded-`for` translation |
| `print`/IO | `#[unconfined]`, IO contracts | Out of scope — verification-only tool |
| decorators beyond `contract` | attributes `#[total]` etc. | `#[total]` analogue: every PyAnTT fn is already total (no loops ⇒ terminates) |

## 10. Suggested order of attack

1. **Manual proofs overlay** (§5) — unlocks everything below it; small
   surface change (`?name` holes + `--proofs`), huge capability gain.
2. **Calls between contracted functions** (§2) — `let`-scripted proofs;
   enables composition, which real code needs.
3. **Bounded `for i in range(n)`** via `ℕ` recursion (§3) — the most
   common Python loop shape.
4. ~~**Tuples + `Optional`** (§7)~~ — **landed** (Stage 4).
5. ~~**Recursion + `decreases`** (§4)~~ — **landed** (Stage 5: fuel
   recursion + per-site `f_size`).
6. ~~**Lists** (§7)~~ — **landed** (Stage 6a: types, literals, concat,
   `len`, spine-recursion `for x in xs`, minimal contracts). Remaining:
   6b per-element shadow facts / element-wise spec automation.
7. **Floats** (§6) — separate project; only with the manual-proof
   channel and probably the `RattleIeee` libraries vendored in.
