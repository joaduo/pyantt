# AnTT integration

How PyAnTT talks to AnTT, and which AnTT facts shape the backend. For
the accepted Python surface see [subset.md](subset.md); for the
feature-by-feature comparison with Rattle see
[rattle-comparison.md](rattle-comparison.md).

## Integration surface

AnTT is a Rust workspace (`antt/`). The usable surfaces are:

- **`antt` CLI** (`cargo build --release -p antt`, package `crates/antt`):
  `antt check <file|dir>`, `antt check --allow-holes`, `--goals`,
  `--step-limit`, `-j`, `--no-cache`, `--no-advice`. Exit 0 = accepted.
- **`.antt` source files** in a *library*: a folder with
  `antt-project.json` (`{"name": ..., "src": "src", "mounts": {...},
  "native-extensions": [...]}`) and `src/Lib.antt` as root module;
  `pub mod Foo` in `Lib.antt` makes `src/Foo.antt` a module. A mount
  `"std": "/path/to/lib"` exposes another library's modules as
  `from std.X use ...`.
- **Rust library crates** (`antt-elab`, `antt-terms`, `antt-tactics`,
  ...): embeddable, but pulling them into Python is impractical. Not
  used.
- **Rattle's contract pipeline** generates AnTT *terms* (proof terms,
  not tactic calls) through its own elaborator path inside the compiler;
  it is inseparable from MIR, the borrow checker, the semantic trees and
  the AnTT libraries — there is no standalone "check this contract
  against this body" API. Not reusable.

The integration is therefore: **generate `.antt` files +
`antt-project.json`, then shell out to `antt check`** — the simplest
supported end-to-end path, and the one `verify.py` implements.

## AnTT facts that shape the backend

- **Integers**: `native.Int` provides `ℤ` — an unbounded integer encoded
  as `ℕ × ℕ` pairs (`of_nat`, `down`, `up`) — plus `𝟘`, `𝟙`, `◌+◌ ◌-◌
  ◌*◌ ◌/◌ ◌%◌ ◌^◌`, `◌<◌ ◌≤◌` (propositions), `leb ltb eqb` (Bool
  tests), `dec_le dec_lt ℤ_discrete`, and rulesets `linear`, `division`,
  `ring_laws`. `omega (linear, division)` proves linear (in)equalities
  and equations, reads `≡`/`≢` goals and hypotheses, splits `⊎`, and
  understands `/` `%` only with the `division` ruleset.
- **Booleans**: `std.Bool` (`Bool`, `true`, `false`, `cond`, `not`,
  `beq`, `◌&&◌ ◌||◌`); coercion to a proposition is `b ≡ true`.
- **Propositional connectives**: `×` (and, builtin), `◌⊎◌` (or,
  `std.Logic`), `¬` and `⊥`, `Unit`, `tt`, `Dec`, `yes/no` (prelude
  `Prim`, no import); `◌↔◌` (`std.Logic`); `◌≡◌` (`std.Path`).
- **Definitions are opaque by default**; `unfolding f` under a signature
  opens `f` for that declaration's body (and for tactics' view of the
  goal). `abbrev` unfolds everywhere.
- **Holes**: `?name` goals; `{! e !}` probes are interactive-only. Under
  strict `antt check` a hole fails; `--allow-holes` admits a holed
  definition *by signature* (dependents still checked) and `--goals`
  prints each hole's context and `⊢ goal`.
- **Operator surface syntax**: the ASCII spellings `+ - * / % ^`, `≤`,
  `&&`, `≡`, `¬`, `×`, `⊎` carry built-in fixities; the `infixl`
  declarations inside `native.Int` do **not** propagate through `use`.
  Generated code writes `x + y`, `x ≤ y`, `a && b`, `p ≡ q` — never
  `x ◌+◌ y` infix.
- **`^` takes `ℕ`.** `◌^◌ : ℤ → ℕ → ℤ`: Python `**` is restricted to
  non-negative integer literal exponents, rendered as bare `ℕ` numerals.
- **`Unit` is universe-polymorphic.** A `Unit` goal leaves `?ℓ`
  undetermined — render `Unit {0}` (and proof `tt`).
- **`grind`/`omega` rulesets must be in scope** as `use` imports *and*
  tactic arguments; the backend emits `from native.Int use linear,
  division` whenever a spec exists.
- **Unused `use` imports are warnings, not errors** — the backend still
  computes imports per rendered construct.
- **Stale `.antt` files break `antt check`**: it reads every `.antt`
  under `src/`, module or not, so project emission cleans `src/*.antt`
  first.
- **`native-extensions: ["nat"]`** is required for `Prim.Native.Nat`,
  integer literals behind `of_nat`, and the `omega`/`grind` tactics.
- **macOS caveat**: AnTT has no cache on aarch64 (`/proc/self/exe`
  doesn't exist), so every `check` re-elaborates std+native (~0.5–1 s
  overhead per invocation). Verdicts are unaffected.

## Pipeline

```
pkg/**/*.py ──ast──▶ frontend ──▶ IR ──▶ backend ──▶ out/
              (parse,          (typed    (.antt files +
               contracts,       terms)    antt-project.json)
               subset check)                │
                                            ▼
                                     antt check out/
```

- **frontend** (`ast` only, never imports the analyzed module): finds
  `@pa.contract` functions plus `@pa.spec`/`@pa.lemma` declarations,
  extracts signatures, contract ASTs and bodies, and lowers them to IR.
  Package loading (`imports.py`), record-type scanning and the
  call-graph SCC pass that tags mutual-recursion groups live here too.
- **IR** (`ir.py`): typed expression and proposition nodes sorted by
  AnTT sort, plus `Param`/`Signature`/`Function`/`SpecDecl` and the
  `LoopHelper`/`WhileLoopHelper`/`ListLoopHelper` records for generated
  loop workers. Independent of both `ast` and AnTT.
- **backend** (`backend/`, the only AnTT-aware package): renders IR to
  `.antt` — one module per Python module (`sub.x` → `sub__x`), `pub`
  decls for mutual groups, record decls in their home module, the
  `SolverZ.antt` record-instances shim when the nonlinear channel is
  used — computes `use` imports, emits proofs (the `omega`/`grind`
  cascade, `ring`/`nlinarith` solver calls, `let`-scripts for call
  sites, fuel recursion for loops and `decreases=`, `?spec` holes in
  `--holes` mode), and writes `antt-project.json` with the
  `std`/`native`/`solver`/`RattleIeee` mounts. The renderer is a
  `_Renderer` class composed of per-concern mixins (`expr`, `specs`,
  `loops`, `fns`, `proofs`, `ratproofs`) over shared naming tables and
  `_RenderCtx` (`names`), emitted-fragment constants (`constants`),
  pure IR analyses (`sites`), `pa.antt` ref/mount resolution
  (`mounts`), and the `render_project` orchestration (`project`).
- **verify.py / cli.py**: `verify.py` resolves the `antt` binary and
  library (own checkout via `ANTT_HOME`/`--antt-home`, the
  `pyantt/_native` payload — libs in the pure wheel, `bin/antt` in the
  `pyantt-binary` extra — or the bundled copy at
  `~/.local/share/pyantt/`), emits the project and runs `antt check`;
  `cli.py` is the typer front end (`check` / `emit` / `show` /
  `antt-info`).
- **runtime shim** (`pyantt/__init__.py`): real `contract`/`spec`/
  `lemma`/`tactics` decorators and the `pa`/`var`/`requires`/`ensures`/
  `antt` `_Symbol` namespace so annotated modules stay importable —
  the checker reads contracts from the AST and never evaluates them.
