# Stage 1 — Manual proofs overlay

Status: **done** — implemented, tested (66 green incl. e2e), docs updated.

Plan for agent execution. Read `AGENTS.md`, `.plans/roadmap.md` §Stage 1 and
`docs/subset.md` §3.4 first. This stage must land **before** Stages 2–6: every
later stage leans on the manual channel when automation can't close a goal.

## Goal

A true contract that `omega`/`grind` can't close becomes an *editable goal*
instead of a dead end — the Rattle open-goal workflow, Python edition.

## Verified facts (already spiked — do not re-research)

Empirically confirmed against the bundled antt
(`~/.local/share/pyantt/bin/antt`, lib at `~/.local/share/pyantt/lib`):

- `antt check --allow-holes DIR`: a definition containing `?name` holes is
  **admitted by its signature** — exit 0 if nothing else fails, and dependents
  are still checked.
- `--allow-holes` does **not** forgive tactic-refused proofs: a spec whose
  `first_of (omega, grind)` fails is reported "rejected, usable by signature"
  and the run still exits 1. The user must replace the proof with `?name`
  or a real proof term.
- Strict `antt check DIR`: holes fail, exit 1.
- `antt check --goals DIR` prints each hole as
  `src/<mod>.antt:LINE:COL: goal ?name in <decl>` followed by the context
  and a `⊢ <goal>` line.
- Other useful flags: `-j N` (parallel), `--step-limit N`, `--no-cache`.
- Generated spec shape today:

  ```antt
  max_of_spec : (x : ℤ) → (y : ℤ) → ((𝟘 ≤ x)) → ((𝟘 ≤ y)) → ((x ≤ max_of x y)) × ...
  unfolding max_of
  max_of_spec x y h h1 = first_of (omega (linear), grind (linear))
  ```

  `pr.var.result` in ensures renders as the application `max_of x y`;
  requires clauses become one proposition binder each (named `h`, `h1`, …);
  ensures clauses conjoin with `×`.
- `verify.emit_project` deletes stale `src/*.antt` before writing, so
  `pyantt check -o build/` **wipes hand edits**. Checking an edited project
  therefore needs a mode that skips regeneration (see `--project` below).
- AnTT names are visible only *below* their declaration; `pub` is only
  needed for cross-module references (irrelevant here — one module per file).

## Design

Keep it minimal — in-place editing is zero new machinery:

1. **CLI passthrough flags on `check`**: `--allow-holes`, `--goals`,
   `--step-limit N`, `-j/--jobs N`. Forwarded verbatim to `antt check`.
2. **`check --project DIR`**: verify an already-emitted (possibly
   hand-edited) AnTT project without running the frontend. Resolves antt
   home/bin as usual, runs `antt check [flags] DIR`, reports the same way.
   Mutually exclusive with file arguments and `--output`.
3. **`emit --holes` / `check --holes`**: emit every `*_spec` proof as a
   named hole `?<spec_name>` instead of the tactic cascade — the
   "all-manual" mode. Combined with `--allow-holes` it exits 0 with every
   goal admitted by signature; with `--goals` it prints every goal at once.
   This is also the escape hatch for Stage 3+ generated specs that need a
   hand invariant.
4. **No automatic hole injection.** A two-pass "emit holes only for specs
   antt rejected" was considered and deferred: parsing antt diagnostics to
   map failures back to declarations is fragile, and the manual edit
   workflow covers the need. Revisit only if the UX proves painful.

Workflow this enables (document it in README + subset.md):

```sh
uv run pyantt emit prog.py -o build/        # or: check prog.py --holes -o build/
$EDITOR build/src/prog.antt                # replace `first_of (...)` with `?prog_spec` or a proof
uv run pyantt check --project build --allow-holes --goals
```

## Implementation steps

- `src/pyantt/verify.py`
  - `verify(...)`: accept `antt_args: list[str] = ()` (or explicit
    `allow_holes`, `goals`, `step_limit`, `jobs` params — pick one style and
    be consistent); build `[binary, "check", *flags, str(project_dir)]`.
  - Add `verify_project(project_dir, antt_home=None, antt_bin=None,
    antt_args=()) -> VerifyResult`: resolve antt, run check on the dir,
    populate `returncode/stdout/stderr/project_dir/kept=True`. No frontend.
- `src/pyantt/backend.py`
  - `_Renderer._proof(fn)` → `_proof(fn, spec_name, holes=False)`; when
    `holes`, return `f"?{spec_name}"` (the antt spec name, e.g.
    `max_of_spec`). Thread a `holes` flag through `render_project` →
    `render_function` (add a parameter or a field on `_RenderCtx`).
- `src/pyantt/cli.py`
  - `check`: add `--allow-holes`, `--goals`, `--step-limit`, `-j/--jobs`,
    `--holes`, and `--project DIR`. When `--project` is given there must
    be no file args and no `--output`; call `verify_project`.
  - `emit`: add `--holes`.
  - Keep exit-code contract: 0 verified / 1 rejected / 2 usage-or-parse.
    With `--allow-holes` an all-holed project exits 0 — that is intended
    (signatures admitted); document that strict `check` is the gate.
- `src/pyantt/__init__.py`: no changes needed (`contract`/`pr` already
  tolerate arbitrary attribute calls via `_Symbol`).

## Tests

Unit (`tests/test_frontend.py` — no antt needed):

- `render_project(..., holes=True)` emits `?name_spec` instead of
  `first_of` (extend `test_render_smoke`-style test).
- `verify_project` on a missing/invalid dir raises `PyanttError` (exit 2
  path) — monkeypatch `resolve_antt_*` if needed.
- CLI-level: `--project` + file args together → usage error. (Typer
  `CliRunner` is not currently a dependency; a light unit test on arg
  validation inside `cli.check` or just document manual verification —
  prefer the cheapest honest test.)

E2E (`tests/test_e2e.py`, real antt):

- Trichotomy contract that fails today:
  `requires=x <= y, ensures=(x < y) or (x == y)` → strict `verify` exits 1.
- `emit_project` + text-edit the emitted `.antt`: replace the failing
  spec's `first_of (...)` RHS with `?f_spec`; run `verify_project(dir,
  antt_args=["--allow-holes"])` → exit 0; without the flag → exit 1;
  with `"--goals"` → stdout contains `goal ?f_spec` and the `⊢` line.
- `--holes` emit: `collect_functions` + `render_project(holes=True)` →
  every spec line contains `?`; `verify_project --allow-holes` exits 0.
- Manual proof fill-in: edit the hole to a real proof term (e.g. `tt` for
  a `Unit` goal, or `omega`/`grind` for a provable one) → strict check
  exits 0. Pick the simplest provable goal available.

## Docs to update

- `docs/subset.md`: rewrite §3.4 ("No escape hatch" → the manual channel
  exists: emit → edit → `check --project --allow-holes`); update §4
  practical guidance; mention `--holes` mode.
- `README.md`: add the manual-proof workflow under usage.
- `docs/rattle-comparison.md` §5: verdict ❌ → ✅ (manual proofs landed).
- `AGENTS.md`: conventions — mention `--allow-holes`/`--goals`/`--project`
  flags exist for the manual channel; note `emit_project` wipes `src/*.antt`
  (why `--project` exists).
- `.plans/roadmap.md` Stage 1: mark implemented, link this file.

## Exit criteria

- The trichotomy contract (`x ≤ y → (x < y) ⊎ (x == y)`) can be discharged
  by hand-editing the emitted `.antt`; `check --project build
  --allow-holes` exits 0; strict check exits 1 with the goal printed by
  `--goals`.
- `uv run pytest tests/ -q` green (e2e included — antt is bundled on this
  machine).
- `examples/failing_postcondition.py` still fails as before.

## Risks / notes

- `--allow-holes` admits *any* holed decl by signature — unfinished holes
  pass. That is the Rattle `.dev` model; strict `check` remains the gate.
  Say so in docs to avoid false confidence.
- antt on macOS has no cache (~0.5–1 s overhead per invocation) — `--goals`
  on a dir re-elaborates; fine for interactive use.
- Keep `verify()`'s signature backward compatible (new params keyword-only
  with defaults) — `cli.py` and tests call it.
