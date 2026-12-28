# PyAnTT research report: AnTT integration

> Point-in-time report. §6's limitations describe the MVP state; for the
> current accepted surface see [subset.md](subset.md). §7's findings
> still shape the backend.

Date: 2026-12-23. Researched against `github.com/anthropics/rattle` @ main
(cloned to a scratch dir; AnTT built from source with `cargo build --release -p antt`).

## 1. AnTT's actual integration interfaces

AnTT is a Rust workspace (`antt/`). The usable surfaces are:

- **`antt` CLI** (`cargo build --release -p antt`, package `crates/antt`):
  `antt check <file|dir>`, `antt check --allow-holes`, `antt info`, `antt type`,
  `antt nf`, `antt fmt`, `--no-cache`, `--step-limit`. Exit 0 = accepted.
- **`.antt` source files** in a *library*: a folder with `antt-project.json`
  (`{"name": ..., "src": "src", "mounts": {...}, "native-extensions": [...]}`)
  and `src/Lib.antt` as root module; `pub mod Foo` in `Lib.antt` makes
  `src/Foo.antt` a module. A mount `"std": "/path/to/antt/lib"` exposes another
  library's modules as `from std.X use ...`.
- **Rust library crates** (`antt-elab`, `antt-terms`, `antt-tactics`, ...):
  embeddable, but pulling them into Python is impractical. Not used.
- **Rattle's contract pipeline** generates AnTT *terms* (proof terms, not
  tactic calls) through its own elaborator path inside the compiler; there is
  no standalone "emit proof obligations" tool we can call.

Conclusion: the simplest supported end-to-end integration is **generate
`.antt` files + `antt-project.json`, then shell out to `antt check`**.

## 2. Rattle's contract-to-proof-obligation pipeline

Rattle is far larger than PyAnTT's scope: contracts are AnTT expressions
(`requires`/`ensures`/`partial`/`total`/effect rows) over a dependently-typed
program logic (`rattle/logic/`: `assertions`, `triples`, `ownership`, `specs`,
`semantics`, `contracts`, `checker`, ...). Function contracts are lifted into
proof obligations over **MIR** (Rattle's Rust-like IR) inside a full
separation logic with lifetimes, borrows, invariants, effects and a verified
compiler backend.

Reusing Rattle's program logic independently of its frontend is **not
feasible** for PyAnTT: it is inseparable from MIR, the borrow checker, the
semantic trees, and hundreds of thousands of lines of AnTT libraries. There is
no public "check this contract against this body" API.

**Decision:** PyAnTT implements a *small Python-specific* verification
path: pure functions over `int`/`bool` are compiled to AnTT definitions, and
each contract becomes one AnTT theorem
`(params) → requires → ensures[result := f params]`, discharged by AnTT's
`omega` arithmetic tactic (with a `?proof` hole where automation can't
finish). This satisfies the success criterion — a real Python contract
checked by AnTT — without duplicating AnTT's kernel or Rattle's logic.

## 3. AnTT facts that shape the backend

- **Integers**: `native.Int` (library `native`, mounted from `antt/lib/native`)
  provides `ℤ`, `of_nat`, `neg_of_nat`, `neg`, `𝟘`, `𝟙`, `◌+◌ ◌-◌ ◌*◌ ◌/◌
  ◌%◌ ◌^◌`, `◌<◌ ◌≤◌` (propositions), `leb ltb eqb` (Bool tests),
  `dec_le dec_lt ℤ_discrete`, and rulesets `linear`, `division`, `ring_laws`.
  `omega (linear, division)` proves linear (in)equalities and equations over
  ℤ, reads `≡`/`≢` goals and hypotheses, splits `⊎` hypotheses/goals, and
  understands `/` `%` only with the `division` ruleset.
- **Booleans**: `std.Bool` (`Bool`, `true`, `false`, `cond`, `not`, `beq`,
  `◌&&◌ ◌||◌`); coercion to a proposition is `b ≡ true` (`So`).
- **Propositional connectives**: `×` (and, builtin), `◌⊎◌` (or, `std.Logic`),
  `¬` and `⊥`, `Unit`, `tt`, `Dec`, `yes/no` (prelude `Prim`, no import);
  `◌↔◌` (`std.Logic`); `◌≡◌` (`std.Path`).
- **Definitions are opaque by default**; `unfolding f` under a signature opens
  `f` for that declaration's body (and for tactics' view of the goal).
  `abbrev` unfolds everywhere.
- **Holes**: `?name` goals; `{! e !}` probes are interactive-only — under a
  strict `antt check` a hole fails, which is what we want for "unproved".
- Operators need spaces (`a + b`, never `a+b`); `from M use ◌+◌` imports an
  operator under its `◌…◌` name and its fixity.
- `native-extensions: ["nat"]` is required for `Prim.Native.Nat`, integer
  literals behind `of_nat`, and the `omega`/`grind` tactics.

## 4. Recommended PyAnTT architecture

```
foo.py ──ast──▶ frontend ──▶ IR ──▶ backend ──▶ out/
              (parse,          (typed    (.antt files +
               contracts,       terms)    antt-project.json)
               subset check)                │
                                            ▼
                                     antt check out/
```

- **frontend** (`ast` only, never imports the module): finds
  `@pyantt.contract(...)` (any import alias of `pyantt`, or
  `from pyantt import contract`), extracts signatures (params `int`/`bool`,
  return type), contract ASTs, and compiles bodies (assignments, `return`,
  `if`/`elif`/`else` with Python-faithful env merging, `pass`) into IR terms.
  Everything else is rejected with source locations.
- **IR**: typed expression nodes (`const`, `var`, `neg`, `binop`, `cmp`,
  `ite`, `result`, `old`, `all`, `any`, `pand`, `por`, `pnot`, `coerce`,
  `iff`) sorted `int`/`bool`/`prop`, plus `Function` records. Independent of
  both `ast` and AnTT.
- **backend**: renders IR to `.antt` (one module per Python file + `Lib.antt`),
  computes needed `from … use …` lines, emits `omega (linear[, division])`
  proofs where the goal is linear-arithmetic and a `?proof` hole otherwise.
- **runtime shim** (`pyantt/__init__.py`): a real `contract` decorator and
  a `_Symbol` type so `import pyantt as pa` modules remain importable —
  contracts are still never evaluated by the checker.

## 5. Smallest feasible end-to-end implementation

`pyantt check examples/increment.py` → generates the project → runs
`antt check` → exit status + AnTT diagnostics. CLI via Typer; packaging via
`uv` (`uv_build`).

## 6. Known limitations / unresolved questions

- Only `int` (`ℤ`) and `bool`; no `float`, tuples, dataclasses, attributes.
- Body subset: assignments, `return`, `if`/`elif`/`else` (full Python
  assignment semantics via `cond`-merged environments), `pass`. No loops,
  calls, recursion, mutation, `try`, `with`, walrus, f-strings.
- Contracts: arithmetic, comparisons, `and`/`or`/`not`, `==`/`!=`,
  `pa.var.<param>` / `pa.var.result`, `pa.old(e)` (params are immutable
  ⇒ old ≡ new), `pa.all`/`pa.any` (n-ary folds of `×`/`⊎`). `or` is the
  *computational* sum `⊎`, equivalent to mere-or for the decidable
  contracts we support.
- Automation: `omega (linear, division)` covers linear integer arithmetic.
  Anything else (Bool equalities, `↔`, non-linear goals) is rejected —
  see §7 for the tactic cascade that replaced the original `?proof`-hole fallback.
- AnTT upstream warns it is only tested on x86-64 Linux; the aarch64 macOS
  build is unofficial — if `cargo build -p antt` fails there, users need an
  AnTT checkout + toolchain anyway (documented in README).
- `pa.old` cannot express old heap/heap state (no mutation in subset).

## 7. Implementation notes (post-MVP findings)

Findings that changed the design during implementation:

- **Tactic cascade, not holes.** The `?proof`-hole fallback was dropped: every
  `*_spec` is now discharged by
  `first_of (omega (linear[, division]), grind (linear[, division]))`.
  `omega` is the fast path for linear goals; `grind` adds the case splits
  `cond`/if-bodies and `Bool` tests need (verified: `max_of`, bool
  postconditions, `¬`-hypotheses). Failures are loud AnTT rejections —
  strictly better UX than silent holes.
- **Operator surface syntax.** AnTT's `◌+◌`-style names are the same
  *names* as ASCII `+ - * / % ^`; the ASCII spellings carry built-in
  fixities, while the `infixl` declarations inside `native.Int` do **not**
  propagate through `use`. So generated code writes `x + y`, `x ≤ y`,
  `a && b`, `p ≡ q`, `¬ p`, `a × b`, `a ⊎ b` — never `x ◌+◌ y` infix.
- **`^` takes `ℕ`.** `◌^◌ : ℤ → ℕ → ℤ`: Python `**` is restricted to
  non-negative integer literal exponents, rendered as bare `ℕ` numerals
  (new IR kind `nconst`); literal bases constant-fold.
- **`Unit` is universe-polymorphic.** A `Unit` goal leaves `?ℓ`
  undetermined — render `Unit {0}` (and proof `tt`).
- **`grind`/`omega` rulesets must be in scope** as `use` imports *and*
  tactic arguments; the backend emits `from native.Int use linear,
  division` whenever a spec exists.
- **Unused `use` imports are warnings, not errors** — the backend still
  computes imports per rendered construct.
- **Stale `.antt` files break `antt check`**: it reads every `.antt`
  under `src/`, module or not, so `emit_project` cleans `src/*.antt`
  first.
