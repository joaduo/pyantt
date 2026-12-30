# PyAnTT — agent guide

Python-subset → AnTT verification pipeline. `@pa.contract` functions are
parsed from the AST (the module is **never executed or imported**), lowered
to a small IR (`ir.py`), rendered to `.antt` files (`backend.py`), and
discharged by `antt check` (`verify.py`).

Read first, in order:

- [docs/subset.md](docs/subset.md) — what verifies, what can't, semantic deltas
- [docs/rattle-comparison.md](docs/rattle-comparison.md) — capability
  analysis vs Rattle, feature by feature
- [docs/architecture.md](docs/architecture.md) — AnTT integration

## Layout

```
src/pyantt/
  frontend.py   AST -> IR entry point (parse_package/parse_file re-exports,
                signature pass, alias scan, clauses, call-graph SCC pass
                (`_link_groups` tags mutual groups))
  frontend_pkg.py   `_Unit`/`_Package` unit loader + `parse_package`/
                `parse_file` (module-level name scans)
  frontend_types.py record/bint type registry (`_record_types`,
                `_typing_names`)
  frontend_specs.py `@pa.spec`/`@pa.lemma` declaration parsing
  imports.py    ModuleIndex + `scan_imports`: dotted names of `*.py`
                under the root, `import`/`from` → name bindings
                (module | symbol | outside), dep graph feeding `load`
  contracts.py  contract-expression AST -> PROP IR (`pa.var`, `old/all/any`,
                spec-call machinery)
  contracts_types.py  annotation -> `Ty` machinery, `ContractContext`/
                `as_prop`/`translate_contract`, bounded/fraction literals
  contracts_numeric.py  `power_expr`…`promote_pair` arithmetic helpers
  body.py       statement bodies -> value IR (SSA-ish env merge,
                `call` nodes for contract functions in the package,
                `xs.append(e)` statement sugar, list-comprehension
                desugar to `for`+`append`, `match` on `list[T]` ->
                `ite`/`getor`/`drop` destructuring, `xs[a:b]` slicing
                -> `take`/`drop` (`contracts.list_slice`, shared with
                contract clauses), `raise` -> `none` in
                `T | None` returns)
  body_expr.py  `BodyExprMixin`: expression -> value IR (`_term`/`_call`/
                `_compare`/`_bool_test`/`_list_comp`/`_lookup`/`_value*`)
  loops.py      `for` recognition — `analyze_for` dispatch, affine-form
                engine (range), `append_call`; coupled updates rejected
  list_loops.py list `for` spine/fold/append analysis
                (`analyze_list_for`): non-affine `a = step(a, x)` updates
                become "fold" accs (a generated `F_j` + `F_j_fold`
                `≡ foldl` decl)
  ir.py         Expr/Sort/Ty/Param/Signature/Function/LoopHelper/
                ListLoopHelper dataclasses
  warnings.py   semantic-delta warnings (docs/subset.md §3.3):
                `Warnings` sink + `warn_deltas` IR post-pass flagging
                exercised `//`/`%`, total `/`, `raise → none`,
                `str`/`bytes`/`bint` annotations, clamped `xs[i]`,
                `up`-clamped slice bounds (`("slice", lo, hi)`-marked
                `take`/`drop` nodes), plus the §3.2 automation-limit
                `deep-disjunction` warning (`or` clauses with ≥2
                `and`-nested or ≥5 bare `not` disjuncts — measured to
                outrun `grind`'s case-split search) —
                suppressed by literals, `bint` bounds, `requires` sign
                facts (`param_facts`)
  backend/      IR -> .antt text + antt-project.json (the only AnTT-aware
                code; `__init__` re-exports `render_project`):
                `names.py` naming tables + `_RenderCtx`, `constants.py`
                emitted syntax fragments, `sites.py` pure IR analyses,
                `mounts.py` `pa.antt` refs + lib mounts, `expr`/`specs`/
                `loops`/`fns`/`proofs`/`ratproofs` `_Renderer` mixins by
                concern, `renderer.py` the mixin composition,
                `project.py` `render_project`
  verify.py     orchestration: resolve antt, emit project, run `antt check`
  cli.py        typer CLI: check / emit / show
tests/
  test_frontend.py  unit tests, no antt needed (~fast)
  test_e2e.py       real `antt check` subprocess (skips if antt missing)
examples/            runnable .py files — see caveat below
docs/                user-facing/reference docs (English)
```

## Dev cycles

```sh
uv sync                                  # install (uv-managed venv)
uv run pytest tests/test_frontend.py -q  # fast loop: AST/IR only
uv run pytest tests/ -q                  # full suite incl. real antt e2e
uv run pyantt show examples/x.py       # dump IR for one file
uv run pyantt emit f.py -o /tmp/out    # write the .antt project, inspect it
uv run pyantt check f.py               # full pipeline (tempdir, cleaned)
uv run pyantt check pkg/               # whole package (dir = checked root)
```

- `check` exits 0 verified / 1 rejected / 2 usage-or-parse error.
- `examples/failing_postcondition.py` is **intentionally false** — it must
  keep failing. Check the other examples, or pass files individually.
- The generated `.antt` says "do not edit" but spec declarations *are* the
  manual-proof surface: hand-edit them in an emitted `-o` dir and re-check
  with `check --project DIR` (re-emitting wipes `src/*.antt`, which is why
  `--project` exists). `check` forwards `--allow-holes` (admit `?holes` by
  signature), `--goals` (print open goals), `--step-limit N`, `-j N`; the
  `--holes` emit mode writes every spec as `?spec`. Strict `check` is
  still the gate — `--allow-holes` green means "checkable, goals open".

## AnTT: how to get a working `antt`

Library sources, resolved in this order (`verify.py`):

1. `--antt-home` / `ANTT_HOME` / `PYANTT_ANTT_HOME` → dir containing
   `lib/antt-project.json` (accepts repo root, `lib/`, or `lib/native/`).
2. Vendored `pyantt/_native/` — the pure wheel ships `lib/` +
   `REVISION`; the `pyantt-binary` payload adds `bin/antt`. Absent in
   source/sdist installs.
3. Bundled copy at `~/.local/share/pyantt/` (`lib/` + `bin/antt`) —
   **this is the default and already works on this machine.**

Binary resolution: `--antt-bin` → `PYANTT_ANTT_BIN`/`ANTT_BIN` → `antt`
on PATH → `<ANTT_HOME>/target/release/antt` → vendored `_native/bin/antt`
→ bundled `bin/antt`. `pyantt antt-info` prints what resolution picked.
Translate-only mode: `emit` needs the antt **libraries** (`ANTT_HOME` or
vendored `_native/lib`) but not the binary; `check` dies cleanly with a
hint to `pyantt emit <files> -o <dir>` when only the binary is missing.

### Building antt from source (own checkout)

```sh
git clone https://github.com/anthropics/rattle
cd rattle/antt
cargo build --release -p antt        # ~15 min first time; workspace root is antt/
```

- `antt/rust-toolchain.toml` pins **nightly-2026-08-15** — rustup selects
  it automatically inside that directory; don't override.
- Output binary: `antt/target/release/antt` (~48 MB).
- Then either `export ANTT_HOME=/path/to/rattle/antt ANTT_BIN=/path/to/rattle/antt/target/release/antt`
  or just put `antt` on PATH.
- Insurance fork: `github.com/joaduo/rattle` mirrors upstream — kept fresh
  by `scripts/sync_rattle_fork.sh` (fast-forward only; refuses if upstream
  rewrites history). Everything still builds against `anthropics/rattle`.

### macOS caveats (aarch64 build is unofficial)

- AnTT has **no cache** on macOS (`/proc/self/exe` doesn't exist), so every
  `check` re-elaborates std+native (~0.5–1 s overhead per invocation).
  Verdicts are unaffected; don't chase the warning.
- If the build ever breaks on macOS, the bundled copy keeps working — it is
  a self-contained `lib/` (symlinks already dereferenced) + binary.

### Floats: the vendored `RattleIeee` library

`float` maps to `RattleIeee.Float` (IEEE-754 binary64), vendored at
`~/.local/share/pyantt/lib/{ieee,integers}` — copies of
`rattle/logic/semantics/{ieee,integers}` from the rattle clone with
`antt-project.json` mounts rewritten to relative paths inside `lib/`.
The library name is **`RattleIeee`** (with `Ieee`, not `Iepi`): its
modules self-import `from RattleIeee.X`, so the `"name"` field must
match exactly. For an `ANTT_HOME` pointing at a rattle checkout,
`backend._find_ieee` falls back to `<repo>/rattle/logic/semantics/ieee`
(unmodified upstream files). Mount rules: every project in the dep
chain must agree on dep paths, and no self-mount is needed.

### Useful `antt check` flags (for the manual-proof workflow)

`--allow-holes` (holed defs admitted by signature), `--goals` (print hole
goals), `--allow-axioms`, `--step-limit`, `--no-advice`, `--no-cache`.

### Packaging / distribution

Two PyPI projects per release, disjoint file sets:

- `pyantt` — sdist (binary-free, the auditable path) + one
  `py3-none-any` wheel: code + `pyantt/_native/lib` + `REVISION`.
  `show`/`emit` work zero-setup; `check` needs a user antt or the
  `binary` extra.
- `pyantt-binary` — platform wheels (`manylinux_2_28_x86_64`,
  `macosx_11_0_arm64`) containing **only** `pyantt/_native/bin/antt`,
  built by `scripts/build_pybinary.py` (hand-assembled wheel:
  METADATA `Requires-Dist: pyantt` + WHEEL + RECORD). Pulled in by
  `pip install pyantt[binary]` — the extra's PEP 508 markers in
  `pyproject.toml` gate it to the shipped platforms. `binary-dist/`
  is a local stub + `[tool.uv.sources]` path override so `uv lock`
  resolves the extra before the first PyPI publish (sources never
  reach package metadata).
- `pyantt-rolling` is **retired from PyPI** — upstream rattle is
  dormant; rolling returns as GitHub Release assets, never a published
  dist. `PYANTT_DIST_NAME`/`PYANTT_VERSION` in `hatch_build.py` remain
  for that future path.

The hatch `custom` hooks in `hatch_build.py` read
`PYANTT_DIST_NAME`/`PYANTT_VERSION` (metadata hook) and
`PYANTT_NATIVE_DIR`/`PYANTT_WHEEL_TAG` (build hook — force-includes the
staged payload at `pyantt/_native/` and sets the platform tag; a
libs-only payload with no `PYANTT_WHEEL_TAG` stays `py3-none-any`).
The project version is `__init__.py`'s `__version__` via
`[tool.hatch.version]`.

`scripts/stage_native.py` produces the lib payload (`lib/` +
`REVISION`; `--libs-only` skips `bin/`) — `--from DIR` copies an
assembled tree like `~/.local/share/pyantt`, `--from-rattle DIR`
flattens `antt/lib` + `rattle/logic/semantics/{ieee,integers}` from a
rattle checkout and rewrites `antt-project.json` mounts to
`lib/`-relative paths (only top-level lib mounts must resolve; deeper
`tests/`/`examples/` projects are upstream dev artifacts and may keep
dead mounts).

CI: `.github/workflows/package.yml` builds for releases only —
`workflow_call` from `release.yml` plus a manual `workflow_dispatch`
escape hatch (push/PR/schedule removed; `tests.yml` covers those).
Jobs: `sdist` (asserts no `_native`), `wheel-pure` (sparse rattle
**libs-only** checkout → `stage_native.py --libs-only` → `uv build
--wheel` — no cargo at all), `binary-linux` (manylinux container, cargo
build of antt → `build_pybinary.py`), `binary-macos` (`macos_runs_on`
gated). Smoke tests install wheels with `HOME`/antt env isolated so a
self-hosted runner's bundled antt can't mask a broken payload.
`release.yml` is dispatch-only — `scripts/release.sh` pushes the tag
then runs `gh workflow run release.yml --ref vX.Y.Z`; `verify`
requires a semver tag ref matching `v` + `__version__`; `publish` runs
`gh-action-pypi-publish` **once per PyPI project** (`dist-pyantt/` +
`dist-binary/`, `skip-existing` for retries) — trusted publishers must
be registered for both `pyantt` and `pyantt-binary`; `github-release`
attaches all artifacts. The macOS backend is the `macos_runs_on` value
used verbatim as `runs-on` — `release.sh` flags map onto the
`PYANTT_MACOS_RUNS_ON` repo var (set or deleted every release, never
sticky): no flags → var deleted → job skipped; `--macos-binary` →
`macos-latest`; `--macos-runs-on VALUE` → explicit;
`--local-runner`/`--runner` → `pyantt-mac` plus provisioning
`temp/actions-runner`, starting it for the release and stopping after
(`--clean` deregisters + deletes); `--gh-runner` is the explicit remote
alias. `scripts/release-macos-local.sh` is the no-runner path: it
builds the macOS **payload** wheel locally (rattle checkout
`~/src/rattle-stable` at the pin sha, sparse + `cargo build -p antt` +
`build_pybinary.py`), reuses an existing `temp/dist-macos/
pyantt_binary-<ver>-*.whl` when present, and `--upload` publishes just
that file with `uv publish` (`UV_PUBLISH_TOKEN` for the
`pyantt-binary` project — trusted publishing is Actions-only), adding
it to an existing PyPI version; `--clean-wheel` / `--clean-antt-cargo`
reset the wheel/cargo caches. `scripts/release.sh` is the tag cutter
(bump `__version__` → `Release X.Y.Z` commit → annotated tag → push
branch+tag to the GitHub mirror — the canonical remote stays the
local gitserver); `docs/release.md` is the runbook.

## Conventions

- Contract syntax is **AST-interpreted, never evaluated**; `v = pa.var`
  aliases and `pa.requires(...)`/`pa.ensures(...)` clause calls are the
  current surface — see `docs/subset.md` §1 before touching
  `contracts.py`/`frontend.py`.
- `int` → AnTT `ℤ` (unbounded), `bool` → `Bool`, `float` →
  `RattleIeee.Float`, `fractions.Fraction` → `native.Rat`'s `ℚ`,
  `str`/`bytes` → `List ℤ` (code points — `Ty.STR`/`Ty.BYTES` are
  `list`-sorted `Ty`s carrying an element `Ty.INT`; `ty.listish`
  covers all three), `tuple[…]` → flat `×`, `Optional`/`T | None` →
  `Option`, `list[T]` → `List T`, `class X(int)` with `__pa_bounds__`
  → `ℤ` plus generated `lo ≤ ·`/`· < hi` boundary clauses (`Ty.bounded`
  / `bint`). Semantic deltas (`//`/`%` Euclidean vs Python floor,
  `x//0 == 0`, `**` literal-ℕ exponent, implicit `some` wrap in
  `-> T | None`, `bint` bound-as-certificate semantics) are documented
  in `docs/subset.md` §3.3 — keep them
  accurate when adding features.
- `Ty` is a frozen dataclass `Ty(kind, args, name, fields, module,
  bounds)` with custom
  `__eq__`/`__hash__` — scalar singletons
  `Ty.INT`/`Ty.BOOL`/`Ty.FLOAT` survive as `ClassVar`s (so `ty is
  Ty.INT` still works) and `Ty.tuple(*a)`/`Ty.option(a)`/`Ty.list(a)`
  build the parameterized kinds; `Sort` gains
  `TUPLE`/`OPTION`/`LIST`/`RECORD` (`bint` keeps `INT`).
  `Expr.ty` is the
  frontend's refined type (PROP nodes leave it `None`) — compare via
  `tys_compatible`, which lets the frontend reject
  `tuple[int] == tuple[bool]` itself instead of surfacing an AnTT type
  error. `Expr.proj` on a `tuple`-literal child collapses to the
  element at IR level — AnTT refuses `(lit).j` ("a tuple or record
  literal needs a type").
- Modules may declare record types:
  `frontend._record_types` scans module-level classes —
  `class X(NamedTuple)` → `Ty.namedtuple` (a `tuple` `Ty` plus
  `name`/`fields`; `name`/`fields` don't affect equality, so it *is*
  its `tuple[…]` — Python-faithful) and `@dataclass(frozen=True)` →
  `Ty.record` (a `record` `Ty`; equality is nominal — `(kind, name,
  module, args)` — two same-fields records are not equal, and the same
  class name in two modules is two types). The registry is
  `dict[str, Ty | str]`: usable names map to `Ty`s, unusable class
  shapes (non-frozen dataclass, field defaults, `InitVar`) to the
  rejection message raised when they are named in an annotation.
  `NamedTuple` lowers onto tuple machinery (`p.x` → `Expr.proj` at the
  field index, `X(...)` → `tuple` literal, unpacking works); records
  get `Expr.attr` (named projection — collapses `.f` of a `record`
  literal at IR level, same as `proj`) and `Expr.record` literals
  (`record { f = e; … }` — `value` is the python class name, children
  in declaration order), emitted as `pub record Name : Type 0 where
  pub <f> : <ty>` decls ahead of the spec abbrevs;
  `contracts.field_access`/`contracts.record_literal` share the
  field/ctor logic between
  bodies and contracts, `==`/`!=` on records reuse the fieldwise
  `_eq_decider`. `isinstance`, `dataclasses.replace`/`fields`, and
  ordering on records are rejected.
- `class X(int)` with a `__pa_bounds__ = (lo, hi)`
  class-var registers a `bint` `Ty` (`Ty.bounded` — nominal like a
  record: `(kind, name, module, args, bounds)`; missing/malformed
  bounds register the rejection message). Values are `ℤ`-sorted — the
  half-open range becomes generated contract clauses:
  `contracts.bound_clauses` walks the ty (direct `lo ≤ x`/`x < hi`,
  `.j`/`attr` components, `(o ≡ none) ⊎ …` payloads, `∀ i ∈ [0, len)`
  list elements via `getor`) and `_extract_function` prepends them to
  `requires` and appends them to `ensures`. `X(e)` lowers through
  `contracts.bounded_literal` (one int arg, literal range-checked);
  `int`↔`bint` interconvert via `tys_compatible` (int-family +
  elementwise `tuple`/`option`/`list`) with `_expect` retyping the
  term and eagerly rejecting out-of-range literals — the certificate
  is only re-verified at boundaries, never tracked through arithmetic.
  `bint` params count as `decreases=` auto-measures; `dict`/`set`
  wrappers are deferred (no assoc-list encoding).
- The unit of checking is a **package**: `check`/`emit`
  take files or a directory; every `*.py` under the single checked root
  (a dir arg is the root; file args contribute their parent — all roots
  must agree) is a module named by its relative path (`sub/x.py` →
  `sub.x`, `sub/__init__.py` → `sub`, root `__init__.py` → `__init__`).
  `imports.scan_imports` binds each top-level `import`/`from` name to
  `module`/`symbol`/`outside`; `_Package.load` parses modules on demand
  in dependency order (a name already on the stack → "circular
  import"). Bodies resolve `mod.f(…)` via `ModuleIndex.module_expr` +
  `_Package.resolve_symbol` (which also chases re-exports — `deep.Point`
  where `deep` did `from core import Point`); contracts resolve
  `m.spec(…)` and `m.Record` annotations through the same table.
  `from m import *`, calling a module, non-contract callees, and *using*
  an `outside` binding are rejected — an unused stdlib import is fine.
  `CalleeRef` keys every backend name table; `Ty` and helper `id`s
  carry the module; record decls are emitted once, in their home
  module's `.antt`.
- Tuple/Option lowering: `t[<literal>]` → `proj`, `a, b = f()` → `proj`
  binds, `None`/`Some`/implicit `some` wrap only where an expected ty is
  known (return/AnnAssign/call args), `is None`/`== None` → `isnone`
  Bool test (`Option-elim`; the backend adds `Option-elim` to the spec's
  `unfolding` line when a body uses it). Body `==`/`!=` between two
  tuple/Option values builds a Bool decider (`_eq_decider`: tuples →
  `&&` of components, Options → `oget` payload compare via
  `get_or <dead default>`); lists stay rejected. Contract `==` is
  `≡` and works on every ty. Contracts get `v.t[j]`, tuple literals,
  `x is None`, and `pa.is_some`/`pa.is_none`/`pa.some`/`pa.none`.
- Proofs default to the cascade `first_of (omega (linear[, division],
  …), grind (linear[, division], …) [steps N])` — hand-fillable via `?`
  holes. `grind`'s `steps N` call-arg (cap 12.8M, default 4M) is emitted
  when the goal trees' `ite` count exceeds the default budget —
  `_grind_budget(trees)` at every `grind` emission site; nested `match`
  (two-list traversal like `merge`) is the driver.
  The rule-set is extensible: `@pa.spec` emits `abbrev pub` propositions callable
  from contracts (`specref` IR node); `@pa.lemma` additionally proves
  its statement (`<name>_proof` decl, or `proof="file.antt#decl"` for an
  external decl) and registers it as an always-on tactic entry in every
  generated proof of the module; `@pa.contract(tactics=pa.tactics("…"))`
  replaces a spec proof's `first_of` argument list verbatim (not
  supported on recursive functions); `pa.tactics(term="…")` instead
  emits the text as the whole proof expression — `first_of` admits
  tactic calls only, so raw proof terms (`subst`-chains over `≡`)
  need `term=`; `@pa.contract(unfolds=
  pa.unfolds("a", "b.c"))` appends decl names to the spec's `unfolding`
  lines (dotted names resolve through mounts; bare names in the name
  tables get their `use` import). `pa.antt`-mounted libraries whose
  relative mounts don't resolve (`"std": "lib"`) get a `lib` symlink
  into the AnTT home (`_ensure_lib_mounts`) — an unresolvable mount is
  a `PyanttError`, not a cryptic `antt` failure. See `docs/subset.md`
  §1 and `examples/spec_library.py`.
- A nonlinear channel sits next to the cascade: a
  `×`-conjunct whose int terms multiply or power two non-constant
  subterms (`_has_nonlinear_int` — `x*2` stays linear, descent stops
  at `reify`-opaque nodes like `ite`/`oget`/`len`) is proved by the
  bundled `solver` lib instead: `ring (reify atoms) tt` for a bare
  `≡`, else `nlinarith (over ℤ_linear & <facts>) (reify atoms) found
  tt` where `<facts>` are the readable requires/path binders
  (`_solver_facts`, `×` binders projected `h.0`/`h.1`). A `result`
  leaf also triggers through the body when the body is solver-safe
  (no `ite`/`call`/`loopcall`/`shadowcall`). Mixed goals become a
  per-conjunct `×`-shaped proof tuple (`first_of` can't contain solver
  calls, so no cascade-of-calls); untouched conjuncts get the cascade
  extended with `search positive` (`solver.OrderLaws ℤ_ordered`).
  Specs proved as let-scripts (`call`/`loopcall` sites) and
  `tactics=` proofs keep the cascade on their int conjuncts —
  `reify` can't read `let`-bound `en` facts (`of_nat (up …)`
  spellings, `⊎` premises). Emission mounts `lib/solver` and writes
  `SolverZ.antt`
  (record-instances shim: `ℤ_linear`/`ℤ_ordered`/`ℤ_setting`) only
  when a solver name is actually used, plus in `--holes` mode when
  the lib exists. Same channel serves `@pa.lemma` proofs, `assert`
  decls, `f_size` decrease decls, and `while` `_pres`/`_dec` (facts =
  invariant + cond binders); `tactics=` text scanning registers
  `positive`/`monotone` ruleset imports.
- A rational channel sits beside it for spec proofs: a conjunct
  whose leaves are all `Fraction` comparisons (`_rat_leaf` — `eq`,
  `neq`, `le`/`lt` and negations) is proved by
  `with ℚ_algebra [atoms] λ ρ e…. feeds ▸ rw (e…) (simp (…) λ q…. body)`
  (`_rat_prop_proof`/`_rat_with`) — `lin`/`refute`/`decide`/`to_≡`
  close the leaves after `simp (reify, fold-// ρ, of_int-of_nat,
  of_int-neg, fraction-of_nat, neg-fraction)` folds literals and
  bridges `of_int`/`fraction` spellings. The feed pool (`rfacts` —
  `(name, prop)` pairs flattened over `×`) covers requires binders
  plus `rq`/`en`/`let` facts from `_collect_sites` (`_rat_feeds`:
  `le` raw, `lt`/`nle` via `of_<`, `eq` via `of_≡`); `let`-scripts
  feed `en` here even though ℤ `nlinarith` can't read them
  (`z_ok=False` on that branch). Atoms must be `rw`'d
  containers-before-contained (`_rat_order`) — `rw` rewrites
  ▸-fed types too — and a `simp` at `rw`'s arg position needs ≥1
  ▸-fed domain (`of_int-of_nat 0` is the zero-feed stand-in). An
  all-ℚ conjunct that doesn't fit (nonlinear, `⊎`/`→` leaves)
  keeps the cascade. `reals` mounts whenever a `reals.` name is
  used or `--holes`; `Expr` equality includes `loc`, so dedupe
  atoms via `_expr_uniq`/`_expr_eq`, not `dict.fromkeys`.
- Bodies may call other `@contract` functions in the checked package
  (`call` IR node, `value` = `CalleeRef(module, name)` — python dotted
  module + name): `parse_package` loads each module's signatures first
  (forward refs OK), `BodyCompiler` gets `symbols`/`imports`/`pkg` and
  resolves `mod.f(…)`/`f(…)` through the import bindings. Call cycles
  of length ≥ 2 are detected as SCCs by `_link_groups` and become
  mutual groups (`Function.group`); the backend emits every unit's
  decls as `pub` into one `src/<mod>.antt` per module (`sub.x` →
  `sub__x`), a `use pyantt.<foreign>` header per imported module, and
  topologically sorts emission (callees first, per module). The
  caller's spec proof is a `let`-script: `let rq : <instantiated
  requires> = first_of(…)` subgoals, then `let en : <instantiated
  ensures×goal> = <mod>.<callee>_spec args rq…` — let-bound facts are
  in scope for tactics automatically, `×`-ensures need no projections.
  Under an `ite` path (`_call_sites_with_paths` collects `(cond,
  polarity)` pairs the same way `_group_call_paths`/`_loop_sites_with_paths`
  do — a call in the test sits at the enclosing level) both lets take
  the implication shape `while` sites use: `let rq : P → requires` and
  `let en : P → ensures`, the latter proved by a `first_of` whose
  tactic entries compose `callee_spec args` with the `rq`s; path-gated
  lets aren't ▸-fed to the ℚ channel.
- Self-recursion lands via `decreases=<int expr>` on `@contract`
  (`Function.decreases`; auto-defaults to the first `int` param;
  `pa.var.result` is out of scope in the measure). The backend emits
  the native-ℕ fuel encoding — worker `f_rec` (`zero` clause = body
  with self-calls deadified via `_deadify`/`_dead_expr`, `suc k` =
  `f_rec k` at each site) + wrapper `f p = f_rec (up m) p` +
  clause-style `f_rec_spec` (fuel premise `up m ≤ₙ k`; IHs and other
  callees' specs are unapplied tactic *entries*, not lets — requires
  live inside the clause goal) + one `f_size_i` decl per self-call site
  (`_group_call_paths` collects `ite` path conditions, `_bool_prop`
  turns them into prop binders, goal `m' < m`). Self-calls inside
  `for` deltas are rejected in the frontend (helpers precede `f`).
  Mutual groups (SCCs ≥ 2, `Function.group`) reuse the encoding inside
  AnTT `mutual` blocks: one workers block + one specs block (single
  block-wide `unfolding` line) sharing the clause's fuel binder —
  AnTT termination-checks mutual calls (the fuel arg must be the
  `suc`-bound var), so each site obligates the *callee's* scalar
  measure below the caller's; `decreases=` tuples are rejected (no
  lex encoding possible), as are member `tactics=`, group calls in
  `for` deltas, and cross-module cycles. `ctx.workers`/`worker_specs`
  map the group's refs to worker/spec names during worker emission.
- `assert cond` in a body becomes a `Function.asserts` entry `(cond,
  ite-path)` recorded by `BodyCompiler` (the `path` threaded through
  `_seq`/`_if` — continuations after early-returning `if`s append the
  flipped polarity, same as `_group_call_paths`); the backend emits one
  `f_assert_i` decl per site, same telescope shape as `f_size_i`
  (params + requires + `_bool_prop` path premises). `assert` in `for`
  bodies and at module level is rejected. Bare `abs`/`min`/`max` calls
  and `pa.abs`/`pa.min`/`pa.max` in contracts share `num_builtin`
  (`contracts.py`) — `ite`-chain lowering matching Python's
  strict-comparison NaN order; consts fold.
- `for i in range(…)` lowers to `LoopHelper`s on `Function.loops` (not
  `Function`s — no python surface): `loops.py` executes the body over
  affine forms `c_i·i + Σ cₖ·acc + residual` and classifies accumulators
  (helper) vs recomputed vars (`cond`-guarded closed form); the backend
  emits clause-style `zero`/`suc` recursion on `Prim.Native.Nat.ℕ` with
  fuel `up (b - a)` (plus `one_part <q>` tactic args per `tonat` source).
- `for x in xs` lowers to `ListLoopHelper`s (also on `Function.loops`):
  `analyze_list_for` symbolically executes the body per iteration and
  classifies int accs (`+`/`-`) and list accs (`++` — `a += [e]`,
  `a = a + ys`, and `a.append(e)` statement sugar, incl. `if`-guarded
  appends whose deltas are `ite`-concatenated); element-free int
  deltas get the closed form `a + of_nat (length xs) · d`,
  element-dependent deltas get a generated shadow spec-function `E_j`
  (`helper.shadows`, signed delta per acc — `None` for closed-form /
  `[x]`-singleton `++` deltas which use `a ++ xs` directly). The
  backend emits spine recursion `L [] … = a…` / `L (x ∷ rest) … =
  L rest … step…` plus the `E_j`s and a clause-style spec proved
  `omega`/`grind` per acc (`append-nil`/`append_assoc` for `++`); the
  `lengths`/`elements` rulesets join generated spec tactics when
  `append`/`len`/`take`/`getelem`/`getor`/`shadowcall` nodes appear
  (imports deferred until a tactic list is actually emitted — trivial
  `tt` goals stay import-free). Recomputed vars use
  `cond (len xs ≡ 0) v_pre e[elem ↦ get_or …, acc ↦ penult]`.
  Each shadow also gets induction scaffolding
  (`shadow_aux_names`, a 4-tuple `(fold, prop, lenle, elems)` with `""`
  for absent decls): a proved `E_j_fold` foldr characterization and
  a proved conditional `E_j_nonneg` (`(∀x. 𝟘 ≤ d) → 𝟘 ≤ E ys c…`,
  int accs) / `E_j_length` (`(∀x. len d ≡ 𝟙) → len (E ys c…) ≡ len
  ys`, list accs) — clause-style `?`s under `--holes` — plus
  `<E>_lenle` (`len (E ys c…) ≤ len ys`, proved, list accs whose
  delta appends ≤ 1 element) and, `--holes`-only, `<E>_elems`
  (`∀`-pointwise `?`-fill target). Complementary list shadows (guards
  partition every element: a `p`/`not p` pair or exhaustive three-way)
  share one proved `<fn>_lensum` decl `Σ len E_j ys ≡ len ys`, and
  `_collect_sites` injects `enK` lets applying `E_length`/`E_lenle`/
  `lensum` at each `loopcall` site. Names are source-derived and
  stable: `L` → `<fn>_loop_<elem-var>` (`tally_loop_i`), `E` →
  `<fn>_<acc>` (`sumsq_s`, or the element var for comprehension
  accs), collisions `_1`/`_2` (see docs/subset.md §2 "Generated-name
  stability"). For facts the lets don't cover the function
  spec must still *apply* the aux decls (`tactics=` entries like
  `omega (linear, <fn>_<acc>_nonneg xs <premise>)` — typically a
  `@pa.lemma` proof — or `ap length en1, <fn>_<acc>_length xs (λ x.
  refl)` for `len result ≡ len xs`); the cascade never references the
  shadow aux decls on its own.
- `@pa.lemma` with a `list` param emits `name_proof` clause-style
  on the first list param (`[]`/`(x ∷ rest)` — the IH `name_proof
  rest …` joins the step's tactic entries); `forall`-bodied lemmas get
  the clauses but no IH entry (grind instantiates the ∀-typed IH
  unboundedly). `pa.antt` remains the channel for inductions the
  clause skeleton doesn't cover.
- `while cond:` lowers to `WhileLoopHelper`s (also on `Function.loops`)
  — the invariant/measure are **user-written**: `invariants={label:
  prop}` (dict matched to `while` statements in source order; a tuple
  value is a conjunction) and `measure=<int expr>` (or `{label: expr}`
  for several loops), parsed by `frontend._contract_args` and consumed
  in order by `BodyCompiler._while`. Loop state = pre-bound vars
  assigned in the body (`accs`, sorted — `_while_assigned_names` sees
  `if`-nested/unpacking targets) plus read-only `caps`; invariant and
  measure translate in the pre-loop env via
  `ContractContext(in_requires=True)` (`pa.var.result` rejected). The
  backend emits worker `f_<label>` (`cond`-guarded `suc`/`zero` fuel
  recursion), `_pres` (`I ∧ C ⇒ I[σ]`) and `_dec` (`I ∧ C ⇒ 1 ≤ m ∧
  m[σ] < m`) decls, and a clause-style `_spec` (`(k : ℕ) → state… →
  up m ≤ₙ k → I → (I × ¬C)[state ↦ W k state]`). Post-loop env entries
  are `loopcall` nodes `(tonat m₀, *caps, *accs)` so `_collect_sites`
  emits `rq` (entry invariant — under the `ite` path when the loop is
  conditional), `rqm` (`up m₀ ≤ₙ up m₀`), and `en` (`_spec` applied)
  lets. Restricted: no `break`/`continue`/`else`/`return`, nesting,
  `assert`, or contract calls inside; ≥1 pre-bound var must be
  assigned. Nonlinear invariant steps route `_pres`/`_dec` through the
  solver channel (`nlinarith` over the `I`/`C` binders); past that the
  manual channel is the fallback.
- List contracts: `pa.len(xs)` → `len` node (`of_nat ∘ length`),
  `xs[i]` → `getelem` (`get_elem?`, OPTION-sorted; literal negative
  indices rejected, non-literal negatives clamp via `up`), and
  `xs[i] == v` auto-wraps the plain side in `Expr.some`. Body `xs[i]`
  is rejected (a proposition, not a value read — use `for x in xs`);
  `==`/`!=` on lists is rejected — no Bool decider (tuples/Options
  do have one).
- Bounded quantification: `all(<prop> for i in pa.range(lo, hi))` and
  `all(<prop> for x in v.xs)` (bare `all` or `pa.all`, single generator,
  no `if`) → `forall` IR node, rendered `(i : ℤ) → lo ≤ i → i < hi → P`.
  Element form desugars to the index domain `0 ≤ i < len xs` with `x`
  bound to the `get_or` payload; under a bound index `i`, `v.xs[i]` is
  also `get_or` (INT), not `get_elem?` — and so are literal-offset
  reads `v.xs[i ± k]` / `v.xs[k + i]` (`_bounded_index`; any other
  bound-name index shape is a loud error). Bound vars live in
  `ctx.bound`; `result` renders via `ctx.result_args` (separate from
  `param_names`, which forall binders temporarily join). `any` genexps
  and bare genexps are rejected. Cascade closes linear/same-list goals
  under the binder; shadow-`E` builder quantification is the documented
  boundary → manual channel.
- `pa.antt(path, decl)(args…)` in requires/ensures is the escape hatch
  for hand-written AnTT: `contracts.py` validates the call shape (both
  args literal strings, path relative to the checked file, `.antt`
  suffix, optional `as_="name"` rename) into a PROP-sorted `anttref` IR
  node (`AnttRef`), rendered verbatim as `decl args…`. `render_project`
  resolves each referenced
  file to its governing library — nearest ancestor `antt-project.json`,
  file must sit under its `"src"` dir → module `<name>.<dirs>.<stem>`
  (`src/root.antt` → `<name>.root`) — mounts the lib root under its
  declared `"name"` (rejecting name clashes with std/native/RattleIeee
  and duplicate names at different roots), and emits
  `from <module> use <decl>` (or `use <decl> as <name>` under `as_=` —
  the alias is what terms and `unfolding` lines see; it is how a
  colliding decl name gets a distinct scope name). Every referenced
  decl goes on the spec's
  `unfolding` line (`_spec_unfolds`) — including decls inside callee
  contracts, which instantiate into the caller's `let` script — so
  referenced decls must be `unfoldable pub`; an `unfolds=` name
  spelling an already-referenced decl (bare or `lib.mod.decl`) is
  deduped off the line, since a second entry is a `Scope` "named
  twice" error. Interop rule for hand libs: list counting/indexing
  vocabulary (`length`, `get_elem?`, `take`, `drop`, `set`, `lengths`,
  `elements`, `get_or`) comes from `native.List` — `std.List`'s
  same-named functions count in `std.Nat.ℕ`, which `of_nat`/`up`
  reject; `native.Bridge`'s `to_ℕ`/`from_ℕ` convert. Mounted libraries declare
  their own mounts (antt has no mount inheritance from the consumer).
  `examples/specs/` mounts the bundled lib through the gitignored
  `examples/specs/lib` symlink (`ln -s ~/.local/share/pyantt/lib
  examples/specs/lib`) — recreate it after a fresh checkout
  (`_ensure_lib_mounts` also makes it on demand). `examples/io_specs/`
  is the same pattern for the trusted-wrapper demo: `io.specs`'s
  propositions over the holed `file_at` oracle are *admitted* (the
  `read_file` wrapper's spec is `?trusted_read_file`), so
  `examples/io_demo.py` only checks under `--allow-holes` — see
  docs/subset.md "Trusted wrappers" for the hypothesis shapes `grind`
  accepts and the runtime-rebinding trick (`list[int]` content, not
  `str`, so model and runtime agree).
- Tests: prefer a failing unit test in `test_frontend.py` for frontend/IR
  changes; add an e2e case in `test_e2e.py` only when the property needs a
  real `antt` verdict.
- Commits: short imperative subject; the repo has no CI — `uv run pytest`
  is the gate.
