# Nonlinear arithmetic: what the bundled AnTT `solver` lib buys us

Research spike (read-only; no `src/` changes). All experiments ran against
the bundled lib `~/.local/share/pyantt/lib/` with the bundled
`~/.local/share/pyantt/bin/antt`, in a scratch project at
`/tmp/pyantt-solver-spike/` mounting `std`, `native` and `solver`. The
rattle checkout at `/private/tmp/rattle-research/` still exists and was
used for docs (`antt/docs/primer-tactics.md`) and usage examples.

> **Status:** the channel recommended in §5 has since been implemented —
> see [subset.md](subset.md) §3.2 for the current behavior. This document
> is kept as the research record behind it.

**TL;DR** — the `solver` lib is real and works on `native.Int.ℤ` today.
~70 lines of `solver.Algebra` record instances (every field filled from
`native.Int` lemmas, zero new proofs needed) put `ring`, `linarith`,
`nlinarith`, `ideal` (Gröbner), `normal`, `apart`, `by_numbers` and the
`search positive`/`monotone` rulesets within reach of generated specs.
Caveats: `first_of` cannot hold solver calls (they take non-list
arguments — `search`-family calls are the exception), `×`-conjunction
goals/hypotheses are not read (project conjuncts), and non-arith
subterms (`cond`, `up`, `%`, `/`, `abs`, calls) are opaque atoms.

## 1. Inventory of `lib/solver/`

`solver/antt-project.json`: `{"name": "solver", "mounts": {"native":
"../native", "std": ".."}, "native-extensions": ["nat"]}` — mounts the
same `native`/`std` dirs pyantt already mounts, needs `nat` (already in
generated projects), takes no axioms.

Each solver reifies its goal (`reify`), runs an *unproved* search on the
read expressions (whose result is passed as `found`), and discharges a
*proved* test on the search's certificate (`tt`). Searches are
`Simplex`/`Groebner`; everything else is checked by the kernel.

| call | proves | record needed | file |
|---|---|---|---|
| `ring (reify atoms) tt` | identities in comm. semirings/rings/semifields/fields; exponents may hold variables | `⦃Setting R⦄` instance | `Ring.antt`, `Settings.antt` |
| `field (reify atoms) tt h` | identities in char-0 fields; `h` discharges denominators; `any_field` for any char | `Setting` via `of_field` | `Field.antt` |
| `linear V (reify vectors) tt` | identities of modules/groups/monoids | — | `Module.antt` |
| `combination e (reify atoms) tt` | an equation from a hand-written combination `e` of equations | — | `Ideal.antt` |
| `ideal (given R & h…) (reify atoms) found tt` | equation consequences of listed equations, via Gröbner bases | `⦃Ideals R⦄` | `Ideal.antt`, `Groebner.antt` |
| `linarith (over L & h…) (reify atoms) found tt` | `≤`/`<`/`≡`/`≢`/`⊥` goals from listed facts; knows squares of atoms are ≥ 0, reads `h ✕ k` products and `square L e` hints | `Linear R` value (explicit arg, not instance) | `Linarith.antt`, `Linear.antt`, `Simplex.antt` |
| `nlinarith (same)` | as above + pairwise products of all facts and squares occurring in them | same | `Linarith.antt` |
| `normal t (reify atoms) found` | `t ≡ <its normal form>`; `normal_goal`/`normal_at` rewrite both sides of a relation | `⦃Setting R⦄` | `Normal.antt` |
| `field_simp (equal C) (reify atoms) found h k` | equations/orders with denominators cleared | field setting | `FieldSimp.antt` |
| `apart (reify atoms) tt`, `by_numbers (over L) (reify atoms) tt` | `a ≢ b` / order facts decided by numerals | `⦃Apart R⦄` / `Linear` | `NormNum.antt` (+ `NormNum/*`: gcd, primes, roots, binomials on native ℕ) |
| `tauto (over L & h…) (reify atoms) tt` | classical propositional consequences; goal must end in `El`/`¬`/`⊥` | `Logic Ω` — `types {κ}` works for stable props, axiom-free | `Tauto.antt` |
| `order (over C & h…) (reify atoms) tt` | consequences of preorder/partial-order/lattice laws | `Coded L O` (heavier) | `Order.antt`, `OrderSearch.antt` |
| `search positive [depth n] [fits n]`, `search (monotone, positive)` | sign of a term (`𝟘 < a`, `𝟘 ≤ a`, `a ≢ 𝟘`), orders between like terms | rulesets from `solver.OrderLaws O` / `OrderFieldLaws` / `LatticeLaws` | `OrderLaws.antt` etc. |

Supporting modules: `Algebra`/`Records` (the `Semiring`/`Ring`/`Field`/
`Semifield` records solvers quantify over), `Ordered` (linear order on a
ring: `mul_nonneg`, `mul_pos`, `char_zero`, `square_nonneg` …),
`Linarith.Linear` (ordered ring + optional "nothing between x and x+1"
`step` for integers), `Numbers/{N,Z,Q,F}` (coefficient types: native ℕ,
the solvers' own `Z`/`Q`/`F` — **not** `native.Int.ℤ`), `Poly`/`Exponent`/
`Value`/`Linear`/`Simplex`/`Groebner` (normal forms, certificates,
searches), `Facts` (`Found`/`Passes`/`◌&◌`), `Settings` (`of_semiring`/
`of_ring`/`of_semifield`/`of_field`/`of_any_field`/`of_any_semifield` →
`Setting`), `Laws`/`RingLaws`/`FieldLaws`/`SemifieldLaws`/`OrderLaws`/
`OrderFieldLaws`/`LatticeLaws`/`NatOrder` (lemma+ruleset packs),
`NormNum/*`, `Tauto`, `Order`, `Lattice`, `Inverse`, `Exponent`, `Facts`,
`FieldSimp`, `NatOrder`, `Lib`. `solver/examples/` has one call-file per
solver — the canonical usage reference.

Carriers covered out of the box: **none** — every solver is parameterized
by records. `solver/examples/` instantiates them for `solver.Numbers.Z`
(its own data type), ℚ (`reals.Rational`), ℝ, and native ℕ. Nothing in
the lib instantiates them for `Prim.Native.Int.ℤ` — but `native.Int`
exports every law the records need (see §3).

## 2. Invocation mechanism

Solvers are **not** picked up automatically. A project must:

1. Mount the lib: `"solver": "<lib>/solver"` in `antt-project.json`,
   alongside the existing `std`/`native` mounts (dep-chain paths agree:
   solver mounts `../native` and `..`, i.e. the same dirs).
2. Build the records once — per carrier, per project — as `abbrev`s
   (and `instance abbrev` where `⦃⦄`/`given` resolution is used).
3. `use`/`from` the solver modules and call the solvers in proof terms.

The call machinery:

- `reify atoms` reflects the goal/facts into the solver's `Expr`/
  `CastExpr`/`Claims` types (`atoms` is the ruleset `(var, nvar, cvar)`
  naming the atom constructors). The `Setting`'s operations must be
  *shut* at the call — native `ℤ` ops are `unfoldable pub` (sealed), so
  this holds by default. Do not call under `unfolding computes`.
- `found` is `record { value = e }` where `e` is what the unproved
  search computes at check time; `tt` discharges `Passes (check e)`
  when the certificate check computes `true`. Refusal shape:
  `TypeMismatch: expected NotByTheseFacts` plus a `reify` note listing
  the atoms it took.
- Facts are paired in: `over L & h & k`, products `h ✕ k`,
  `square L e` hints. `Facts` is just a tagged tuple — any term works,
  including `let`-bound ones and record projections.
- `ring`/`apart`/`ideal` take their structure record as an *instance*
  implicit (`⦃T : Setting R⦄`, `⦃D : Apart R⦄`, `given R` finds
  `⦃Ideals R⦄`); an `instance abbrev` in scope — imported by name on a
  `use` line — satisfies it. `linarith`/`nlinarith` take `Linear`
  explicitly via `over L`; plain `abbrev` suffices.
- `search positive` etc. are ordinary tactic calls with a ruleset
  argument — the only solver-lib entry points that fit inside `first_of`.

In the rattle tree, `rattle/library/core/specs/` uses an *older* solver
API (`lin`, `reify atom`, `unfold follows in tt`, from `reals.Solver` —
"the solvers of reals are older, and serve ordered algebras over ℚ
alone"). The bundled `lib/solver` is the newer, carrier-generic one.

## 3. Instantiating for `native.Int.ℤ` (verified)

`solver.Numbers.Z` is the solvers' *internal* integer data type, not
`native.Int.ℤ`. No ready-made instance exists for native ℤ, but
`native.Int` exports every needed law, so the shim is pure record
assembly (~70 lines, all `omega linear`-provable fields already proved
in the lib):

```antt
from native.Int use ℤ, 𝟘, 𝟙, neg, of_nat, ◌+◌, ◌-◌, ◌*◌, ◌^◌, ◌<◌, ◌≤◌
use native.Int as Z
from solver.Algebra use Ring, Semiring
from solver.Linarith use Linear, of_integers
from solver.Ordered use Ordered
from solver.Ring use Setting
use solver.Settings
use solver.Ideal
use solver.NormNum

abbrev pub ℤ_semiring : Semiring ℤ
ℤ_semiring = record {
  𝟘 = 𝟘; 𝟙 = 𝟙; ◌+◌ = ◌+◌; ◌*◌ = ◌*◌; ◌^◌ = ◌^◌; nat = of_nat;
  recip = λ a. a;            -- lawless field; identity is fine
  add_assoc = Z.add_assoc; add_comm = Z.add_comm; add-zero = Z.add-zero;
  mul_assoc = Z.mul_assoc; mul_comm = Z.mul_comm; mul-one = Z.mul-one;
  mul-zero = Z.mul-zero; mul-add = Z.mul-add;
  pow-zero = Z.pow-zero; pow-suc = Z.pow-suc;
  nat-zero = refl;           -- 𝟘 reduces to of_nat 0
  nat-suc = Z.of_nat-suc;
}

abbrev pub ℤ_ring : Ring ℤ
ℤ_ring = record {
  semiring = ℤ_semiring; neg = neg; ◌-◌ = ◌-◌;
  add-neg = Z.add-neg; sub-eq = λ a b. refl;   -- x - y ≜ x + neg y
}

abbrev pub ℤ_ordered : Ordered ℤ_ring
ℤ_ordered = record {
  ◌≤◌ = ◌≤◌; ◌<◌ = ◌<◌;
  le_trans = λ a b c. Z.≤_trans; le_antisymm = λ a b. Z.≤_antisymm;
  le_of_lt = λ a b. Z.≤_of_<; not_le_of_lt = λ a b. Z.not-≤_of_<;
  lt_of_not_le = λ a b. Z.<_of_not-≤; le_of_not_lt = λ a b. Z.≤_of_not-<;
  add-le-add_right = λ a b c h. Z.add-le-add_right h c;
  mul_nonneg = λ a b. Z.mul_nonneg; mul_pos = λ a b. Z.mul-pos;
  zero_lt_one = Z.zero-lt-one;
}

-- x < y is literally x + 𝟙 ≤ y in native.Int — step is the identity.
abbrev pub ℤ_linear : Linear ℤ
ℤ_linear = of_integers ℤ_ring ℤ_ordered (λ x y h. h)

instance abbrev pub ℤ_setting : Setting ℤ      -- for `ring`, `normal`
ℤ_setting = Settings.of_ring ℤ_ring

instance abbrev ℤ_ideals : Ideals ℤ            -- for `ideal (given ℤ …)`
ℤ_ideals = Ideal.of_ring ℤ_ring

instance abbrev ℤ_apart : Apart ℤ              -- for `apart`
ℤ_apart = NormNum.of_ring ℤ_ring (solver.Ordered.char_zero ℤ_ordered)
```

All of this elaborated and was admitted first try (fixing only implicit
binders: `λ a b c. Z.≤_trans` etc.). `of_integers` is what makes ℤ's
discreteness available to the solver (`whole = true`).

## 4. Experiment matrix

Goal × tactic → verdict on native ℤ (all in `/tmp/pyantt-solver-spike/`;
"✓" = admitted, "✗" = refused).

### Baselines (no solver mount — today's cascade)

| goal | `omega linear` | `grind linear` | `simp ring_laws`… |
|---|---|---|---|
| `𝟘 ≤ x * x` | ✗ (x*x is an atom) | **✓** (grind does sign reasoning here) | — |
| `(a+b)*(a-b) ≡ a*a - b*b` | ✗ | ✗ | `simp ring_laws` alone ✗ (leaves residual: `a*b + b*a` vs `2*a*b` uncollected) |
| `(a+b)*(a+b) ≡ a² + 2ab + b²` | ✗ | ✗ | `simp ring_laws (omega linear)` **✓** — but the continuation arg bars it from `first_of` |
| `a≤b → 𝟘≤c → a*c ≤ b*c` | ✗ | ✗ (case-split depth limit) | — |
| `𝟘≤b → a*a≤b*b → a≤b` | ✗ | ✗ | — |
| `2ab ≤ a² + b²` | ✗ | ✗ | — |

So the real gap is: polynomial **identities**, product monotonicity,
and anything needing factoring or sums of squares. `𝟘 ≤ x*x` alone was
already within `grind`'s reach.

### Solver calls (with the §3 instances)

| goal | call | verdict |
|---|---|---|
| `(a+b)² ≡ a²+2ab+b²`, `(a+b)(a-b) ≡ a²-b²`, `x² ≡ x*x`, `(a+b)³` expansion | `ring (reify atoms) tt` | ✓ |
| variable exponents `(x*y)^(n+1) * x^(2m) ≡ …` (RingExamples port) | `ring` | ✓ (lib example) |
| applied-function atom `f x - f x + x*𝟙 ≡ x` | `ring` | ✓ |
| `𝟘 ≤ x * x` | `linarith (over ℤ_linear)` | ✓ (squares of atoms known ≥ 0) |
| `x≤y → y<z → x<z`; `x+y≡10 → y≡3 → x≡7` | `linarith` | ✓ |
| `𝟘≤c → a≤b → a*c≤b*c` | `linarith (over L & h ✕ k)` | ✓ |
| `2ab ≤ a²+b²` | `linarith (over L & square L (a-b))` | ✓ |
| `𝟘≤b → a*a≤b*b → a≤b` | `linarith` | **✗** (`NotByTheseFacts` — needs a product of facts) |
| same | `nlinarith` | ✓ |
| Cauchy `(ac+bd)² ≤ (a²+b²)(c²+d²)` | `nlinarith` + `square (ad-bc)` | ✓ |
| `ab+bc+ca ≤ a²+b²+c²` | `nlinarith` + 3 `square` hints | ✓ |
| 4-var `ab+bc+cd+da ≤ a²+b²+c²+d²` | `nlinarith` + 4 `square` hints | ✓ |
| pure-ℕ `a≤b → c<d → a*c ≤ b*d` (native `N.≤`/`N.*`) | `nlinarith` | ✓ (ℕ facts read by cast) |
| `w²+w+1≡0 → w⁶+w⁴+w²≡0`; symmetric 3-eq `a³≡1` | `ideal (given ℤ & …)` | ✓ (Gröbner) |
| `x+y≡3 → x-y≡1 → 2x≡4` | `combination (ap₂ ◌+◌ h k)` | ✓ |
| `𝟘 < of_nat 7`; `of_nat 2 ≢ of_nat 5` | `by_numbers` / `apart` | ✓ |
| `x % y + x % y ≡ 2*(x % y)`; same for `x / y` | `linarith` | ✓ (`%`, `/` are atoms; `of_ring` wraps its `div` in `shut`) |
| `of_nat (up x) ≤ x + 𝟙` from `𝟘 ≤ x` | `linarith` | ✗ alone, ✓ with `of_nat-up h` passed as fact |
| `𝟘 ≤ abs x` | `linarith & abs_nonneg x` | ✓ |
| `cond b x (x+1) ≤ cond b x (x+1) + 1` | `linarith` | ✓ (`cond` whole = atom) |
| `bounded x y ≤ y + 2` (needs Bool case split) | `linarith` | **✗** — atoms carry no structure |
| `(x+y)*(x-y) ≤ x*x` | `normal_goal ◌≤◌ … (nlinarith & square y)` | ✓ |
| `𝟘 ≤ x*x`, `𝟘 < x*x+𝟙`, `x*x+𝟙 ≢ 𝟘`, `𝟘≤x → 𝟘≤y → 𝟘≤x*y+x` | `search positive` | ✓ |
| `a≤b → 2a+1 ≤ 2b+1` | `search (monotone, positive)` | ✓ |
| `𝟘 ≤ x*x` via `first_of (omega (linear), grind (linear), search positive)` | mixed cascade | ✓ |

### Structural limits (verified)

- `first_of` **rejects solver calls**: "each with a list or nothing and
  no other argument". `linarith`/`ring`/`ideal`/`normal`/`apart`/`tauto`
  can only be the whole proof term (or a per-conjunct tuple entry).
  `search <ruleset>` **is** a legal `first_of` entry.
- `×`-conjunction **goals** are not read by `reify` — pyantt's
  `A × (B × C)` ensures need a tuple of proofs `(p1, (p2, p3))`, one
  solver call per conjunct.
- `×`-typed **hypotheses** are not read either — `over L & p` where
  `p : A × B` fails; project to `over L & p.0 & p.1`. (Pyantt emits
  requires as separate binders `h h1`, so codegen lists them directly.)
- `linarith` < `nlinarith`: goals needing factoring/products of facts
  fail under plain `linarith` (`NotByTheseFacts`, reify note lists
  atoms; clean refusal, no hang).
- `field`/`field_simp` need a `Field` carrier: only ℚ/ℝ via the `reals`
  mount (`solver_examples.Rational` shows the assembly). Nothing for
  Euclidean `◌/◌` on ℤ and nothing possible for `RattleIeee.Float`
  (NaN — not a ring). Out of scope for the `int` sort.
- `normal t` yields `t ≡ run … (back-form)`; the RHS does not compute
  to a literal term at the signature, so use it through `normal_goal`/
  `normal_at`/`rw`, not to state an expected normal form.
- `tauto` works but needs the goal to end in `El`/`¬`/`⊥` (`types {κ}`
  covers stable props axiom-free). Pyantt's `⊎`/`↔`/`¬` contract
  connectives would take a `Logic`/`Coded` build-out — possible, but a
  separate stage from arithmetic.
- ℝ solvers (`reals.Solver.*`) are the older ℚ-only set; the reals
  mount is not needed for the ℤ work above.

### Cost

Whole scratch project (7 modules, ~40 solver-backed decls + the 87
dependency modules the imports pull in): `antt check src` ≈ 0.55 s on
this machine, all within the default 50 M-step budget; no `--step-limit`
needed. Mounting `solver` alone costs nothing until a module imports
it. No cache exists on macOS; verdicts unaffected.

## 5. Implications for pyantt

What the solver buys, concretely: polynomial identities (`ring`),
ordered-ring consequences including products and squares
(`linarith`/`nlinarith`), equation consequences via Gröbner (`ideal`),
sign-of-term goals inside `first_of` (`search positive`/`monotone`).
This is the entire "nonlinear facts" gap from rattle-comparison §6 for
the `int` sort — closed by library code, no AnTT changes.

What it does not buy: case-splits (`cond`/`ite` remain atoms — `grind`
still needed), `up`/parts reasoning (`omega linear` still needed),
division/modulo semantics (atoms only), float reasoning, and
higher-level `×`/`⊎` proposition structure.

**Constraints on codegen**:

- `first_of` composition caps out at `search`-family calls. The fixed
  cascade can grow to `first_of (omega (…), grind (…), search positive)`
  — small win, mostly subsumed by `grind`.
- `linarith`/`ring`/`ideal` need a *different proof-term shape*, not a
  cascade entry. Per-conjunct: `f_spec … h h1 = (t1, (t2, t3))` with
  each `ti` either `first_of (…)` or a solver call. Facts listed are
  the requires binders (`over ℤ_linear & h & h1`); `✕`-products and
  `square` hints must be chosen by the emitter — i.e. this is a
  heuristic/opt-in channel, not something `reify` infers.
- The instances shim (~70 lines) can be emitted once per project — a
  generated module like the existing `Lib.antt`, or vendored as a fixed
  file under the emitted project root. It is carrier-static; it never
  depends on the translated functions.

**Recommended smallest change**:

1. `backend.py`: emit the `solver` mount in `antt-project.json` (bundled
   path `<home>/lib/solver`; for `ANTT_HOME` a rattle checkout,
   `<home>/lib/solver` exists too) and emit the §3 instances module
   (e.g. `src/SolverZ.antt`, `pub mod SolverZ`) — behind a flag or
   unconditionally (imports are per-file; unused mount costs nothing).
2. Add a spec-proof alternative: when a tactic override (`tactics=`)
   or a detected `*`/`^`-between-variables marker is present
   in the goal, emit the per-conjunct tuple with `nlinarith`/
   `linarith`/`ring` calls instead of the single `first_of`. List all
   requires binders after `over ℤ_linear`.
3. Optionally add `search positive` to the default `first_of` — cheap,
   first_of-legal, covers sign goals `grind` misses (`𝟘 ≤ x*y` from
   hypotheses).
4. Keep `omega (linear)`/`grind (linear)` first: solvers cannot see
   through `up`, `cond`, `getelem`, calls — hybrid goals still need the
   parts-ruleset channel and case splitting.

Hole/manual channel is unaffected: spec `?` holes under
`--allow-holes`, and `let`-script spec proofs for callers can hand
let-bound facts to `over L & …` the same as hypotheses.

Non-goals recorded: `tauto`/`order` (propositional/lattice reasoning —
needs `Logic`/`Coded` build-out), `field`/`field_simp` (ℚ/ℝ only, needs
`reals` mount + `Field` instance), `module`/`linear` for user types,
`NormNum` numeral normalization inside `simp` lists.
