# Rattle features vs. PyRattle: what a translation would take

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
# PyRattle — verifies today
@pr.contract(ensures=pr.var.result >= pr.var.x and pr.var.result >= pr.var.y)
def max_of(x: int, y: int) -> int:
    if x > y:
        return x
    else:
        return y
```

Same shape: pure function, `if`, comparison postcondition. Differences
already visible: Rattle's `u8` wraps at 255 (specs must reason about
overflow or use `wrapping_add`); PyRattle's `int` is unbounded `ℤ`, which
is *closer to Python* and avoids overflow goals entirely.

## 2. Function calls and composition — ❌ today, 🅷 feasible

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
# PyRattle — "function calls are not supported"
@pr.contract(ensures=pr.var.result == 4 * pr.var.x)
def quad(x: int) -> int:
    return twice(twice(x))
```

**Translation sketch.** This is the most tractable gap. Bodies already
compile to AnTT terms; a call `g(a, b)` renders as `g a' b'`. The hard
part is the *proof*: the caller's spec must (a) assume each callee's
`ensures` instantiated at the call arguments, and (b) *discharge* each
callee's `requires` — that is a proof obligation, not a hypothesis.

AnTT proof terms support `let`, so the generated proof can be a small
script:

```antt
quad_spec x =
  let h1 : (requires of twice at x+x) = first_of (omega (linear), grind (linear)) in
  let h2 : (ensures of twice at x+x) = twice_spec (x + x) h1 in
  let h3 : (requires of twice at result-of-h2-call) = first_of (...) in
  first_of (omega (linear), grind (linear), h2, h3)
```

Each `*_spec` is already a proved theorem, so `twice_spec args hreq`
yields the instantiated postcondition as a usable hypothesis. Work
needed: a `call` IR node, per-call-site obligation generation, hypothesis
threading in `_proof`, and recursion-depth limits (mutual recursion needs
`mutual` blocks or a fuel argument). Estimated: the single biggest
*capability-per-effort* win after manual proofs.

## 3. Loops — ❌ today, 🅷 two very different paths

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
# PyRattle — "unsupported statement: For" / "While"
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

- **`for i in range(n)` / `for i in range(a, b)`** (bounded, integer
  step): desugar to *structural recursion on `ℕ`*. AnTT has recursors
  (`by_recurrence`, `elim` on `ℕ`); `up n : ℕ` gives the fuel. The loop
  body becomes a recursive helper `loop i acc`, and the *induction is
  discharged by the recursor* — no user invariant needed if the contract
  is itself inductive. This covers a large fraction of Python loops.
- **`for x in xs`**: needs lists first (§6). Once `xs : List ℤ` exists,
  recursion on the list spine works the same way.
- **`while cond:`**: genuinely needs an invariant + measure. Options:
  (a) `@pr.invariant(...)` decorator taking a contract-style expression
  over loop variables, lowered to a `loop-*` record field like Rattle's —
  but then *someone* must prove it, which loops back to §5 (manual
  proofs); (b) auto-synthesize candidate invariants (count-style
  `acc + f(rest) ≡ spec`) — research-grade, not MVP.

Honest assessment: bounded `for` is achievable; general `while` is not
meaningfully verifiable without the manual-proof channel anyway.

## 4. Recursion — ❌ today, 🅷 needs calls + a size metric

```rattle
// Rattle: total recursion gives a size in proofs/Invariants.antt
#[total]
fn fact(n: u64) -> u64
    ensures { result ≡ specs.factorial n }
{ if n == 0 { 1 } else { n * fact(n - 1) } }
//   + `abbrev pub fact-size` proving termination
```

```python
@pr.contract(ensures=pr.var.result == pr.old(pr.var.x))   # placeholder
def fact(n: int) -> int:
    if n == 0:
        return 1
    return n * fact(n - 1)
```

Two blockers: calls (§2) and termination. Rattle's answer is `f-size` —
a separately proved decreasing measure. PyRattle translation:
`@pr.decreases=pr.var.n` could generate a `f-size` obligation
(`n > 0 → size (n-1) < size n`), discharged by the same tactic for
linear measures (`n`, `n - k`). Structural recursion on ints is
well-founded on `ℕ` via `up`/`down`, so `fact`/`fib`/`gcd` are in reach
*once calls exist*; `ackermann`-style nested recursion needs the manual
channel.

## 5. Manual proofs — ❌ today, 🅷 the highest-leverage gap

This is the feature the user's instinct points at, and it is also the
one Rattle is *built around*. Rattle never expects full automation:
`bazel run //NAME.dev` prints open goals with the facts in scope
(`known.loop-x.invariant`, `known.callee.ensures.value`), and the user
fills `proofs/*.antt` until `bazel build` is green.

```python
# PyRattle today: true contract, tactic can't close it → hard reject.
# There is no way to say "prove this part yourself".
@pr.contract(
    requires=pr.var.x <= pr.var.y,              # trichotomy case
    ensures=pr.var.x < pr.var.y or pr.var.x == pr.var.y,
)
def cmp(x: int, y: int) -> int: ...
```

**Translation sketch — a proof overlay, not holes in generated files:**

1. `pyrattle emit` writes the project as today, but spec declarations
   whose tactic fails get a *named goal* instead of an anonymous
   rejection:
   ```antt
   cmp_spec x y h = ?cmp_spec        -- hole named after the goal
   ```
   (AnTT's `?name` holes are already a feature — `?proof` was our v0
   fallback.)
2. `pyrattle check` accepts `--proofs DIR`; files there are *appended*
   to the generated module namespace (or shadow the hole by name).
   The user writes ordinary AnTT: `cmp_spec x y h = grind (...)` or a
   hand proof.
3. Exit status stays honest: unchecked holes → exit 1 with the goal
   printed, exactly like Rattle's open-goal report.

This single mechanism unblocks loops-with-invariants, recursion
measures, float lemmas, and every automation gap in §3.2 of subset.md —
it is the difference between "PyRattle proves what omega+grind can" and
"PyRattle is a frontend for AnTT with Python syntax". It is also the
most faithful translation of Rattle's own workflow.

## 6. Floats — ❌ today, 🅷 the hardest gap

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
# PyRattle: `float` annotation → "only `int` and `bool` are supported"
def root(a: float, b: float, c: float):
    d = b * b - 4.0 * a * c
    if d < 0.0:
        return None
    return (-b + d ** 0.5) / (2.0 * a)
```

Why this is categorically harder than `int`:

- Python `float` *is* IEEE-754 binary64 — including NaN, ±0, subnormals,
  rounding. An honest model exists (`RattleIeee.Float`/`binary64` in the
  Rattle logic libraries), but it is built on **separation logic**
  (`RattleSep`), not on `native.Int`'s `omega`.
- `==` on floats is not equivalence-respecting (`NaN != NaN`); contracts
  need `NotNan`/`IsFinite` side conditions everywhere.
- The default tactic "doesn't prove even `a * 2.0`" — every float fact
  needs library lemmas (`mul_mono`, `sqrt_nonneg`, `finite_mul_finite`…).

**Translation sketch, in increasing honesty:**

- **(a) `float` → `Rat` (`native.Rat`)**: easy to wire (a third `Ty`),
  and `omega`-adjacent tactics may handle linear rational goals — but
  *unsound for `==`/rounding*: `0.1` isn't `1/10`. Only acceptable if
  documented as "exact-rational fragment", or restricted to contracts
  that don't depend on binary representation (bounds, signs).
- **(b) `float` → `RattleIeee.Float`**: the honest model, but it lives
  in `rattle/logic/`, outside `antt/lib` — would need vendoring that
  logic subtree into the bundle and giving up `omega` entirely. Real
  project, not a weekend.
- **(c) Float-free fragment**: accept `float` annotations but only for
  bodies whose contracts avoid `==` on floats — verify sign/bounds
  properties via `up`/`down` projections. Still needs (b)'s types.

Recommendation: defer floats. `int`+`bool`+calls+loops+manual proofs
already multiply the expressible fragment enormously; floats are a
project of their own.

## 7. Data: tuples, `Option`/`None`, enums, dataclasses — 🅷 mixed

```rattle
match root(1.0, -5.0, 6.0) {
    Some(x) => x as u8,
    None => 0,
}
```

```python
def f(x: int) -> int | None:      # or a dataclass / Enum
    ...
```

- **Tuples** `(a, b)` / multi-return: AnTT `×` and dependent pairs
  already exist; `-> tuple[int, int]` could lower to `ℤ × ℤ` with `.0`/`.1`
  projections — small, clean win.
- **`None`/`Optional`**: `data ⊎`/`Option` exists in `std`; `return None`
  + early returns map naturally. Contracts gain `result ≡ inl v` /
  `inr ⋆` patterns — expressive but doubles case analysis for `grind`.
- **dataclasses / Enum**: AnTT `record`/`data` exist, but bodies need
  construction and `match` → `elim`; feasible via `if`-chains on a tag
  int, ugly for real enums. Low priority.
- **Lists `list[int]`**: the big one. Needs `List ℤ`, `length`,
  `get_elem?`, iteration (fold or the §3 recursion), and specs over
  lists — i.e., most of Rattle's `native.List` lemma library. This is
  what turns PyRattle from a toy into a tool, but it is a multi-stage
  project: types → bodies → contracts → automation.

## 8. Mutable state — 🅷 mostly N/A by design

Python's `x = e` rebinding is already handled (environments are merged
through `cond` — SSA-style). What PyRattle cannot express is mutation of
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
| `str`, f-strings | `&str` → byte `List` | Skip; strings are a list problem plus encoding |
| `min`/`max`/`abs` builtins | `native.Int` has `max`/`min`/`abs` | **Cheap win**: map builtins to library names |
| `range`, `len` | — | `range` only inside the §3 bounded-`for` translation |
| `print`/IO | `#[unconfined]`, IO contracts | Out of scope — verification-only tool |
| decorators beyond `contract` | attributes `#[total]` etc. | `#[total]` analogue: every PyRattle fn is already total (no loops ⇒ terminates) |

## 10. Suggested order of attack

1. **Manual proofs overlay** (§5) — unlocks everything below it; small
   surface change (`?name` holes + `--proofs`), huge capability gain.
2. **Calls between contracted functions** (§2) — `let`-scripted proofs;
   enables composition, which real code needs.
3. **Bounded `for i in range(n)`** via `ℕ` recursion (§3) — the most
   common Python loop shape.
4. **Tuples + `Optional`** (§7) — cheap expressiveness wins.
5. **Recursion + `decreases`** (§4) — after calls exist.
6. **Lists** (§7) — the real project; revisit after 1–5 prove the
   architecture scales.
7. **Floats** (§6) — separate project; only with the manual-proof
   channel and probably the `RattleIeee` libraries vendored in.
