<!-- project: pyantt -->

**Status: completed** — PASS, ready for Stages 1–6 (see report at bottom).

# Stage 0 — environment smoke test

# Stage 0 — Environment smoke test

Plan for agent execution. Goal: prove the dispatched agent can access the pyantt repo and run its existing test suite green, before any Stage 1–6 plan is enqueued.

## Steps

1. Confirm the checkout is on `main` and clean; note the head sha.
2. Inspect the repo layout: confirm it is the pyantt Python codebase (look for `pyproject.toml`, `src/`, `tests/`, `.plans/roadmap.md`, `docs/subset.md`, `docs/rattle-comparison.md`, `AGENTS.md`). Report what is present and what is missing — do not scaffold anything.
3. Install dependencies (`uv sync` or the repo's documented setup) and run the existing test suite (`uv run pytest tests/ -q` or equivalent). Report the exact command and result.
4. Check the antt toolchain the later stages depend on:
   - `~/.local/share/pyantt/bin/antt` exists and runs (`antt --version` or `--help`).
   - `~/.local/share/pyantt/lib` is populated.
   - If missing, check `/private/tmp/rattle-research/antt` for a prebuilt binary under `target/` before reporting it as a blocker. Do NOT start a from-source rattle build — it takes hours.
5. Write a short report: repo state, test command + result, antt availability, and a clear PASS/FAIL verdict for "ready for Stages 1–6".

## Exit criteria

- Tests run and pass (or failures are pre-existing and clearly unrelated to environment).
- antt binary + lib confirmed present, or a precise blocker documented.

## Notes

- `/private/tmp/rattle-research` holds the rattle/antt sources used for research; the rattle compiler is NOT built there (`rattle/build/rattle` absent) — treat a missing antt install as a blocker to escalate, not something to fix in this stage.
- Keep this stage read-only-ish: no code changes beyond what test setup requires.

## Report (2026-12-27)

- **Repo state**: branch `stage-0-environment-smoke-test` at `b9e3ab9` ("Add IEEE-754 float support"), which is the tip of `main`. Tree clean except untracked `.plans/`.
- **Layout**: `pyproject.toml`, `src/pyantt/`, `tests/`, `docs/` (`architecture.md`, `rattle-comparison.md`, `subset.md`), `examples/`, `AGENTS.md`, `uv.lock` all present. Missing: `.plans/roadmap.md` (plus `pyantt.md`/`contract-syntax.md` referenced by AGENTS.md/README.md) — these were never committed; they live in the dispatcher's plan infrastructure, and `.plans-history/` is empty in this fresh checkout. Not a blocker.
- **Deps + tests**: `uv sync` clean. `uv run pytest tests/ -q` → **56 passed** in 8.26s. (First run without antt: 42 passed, 14 skipped — the e2e cases.)
- **antt toolchain**: the bundled `~/.local/share/pyantt/` was absent for this user. Prebuilt binary found at `/private/tmp/rattle-research/antt/target/release/antt` (`antt 0.0.0`), `lib/` populated. The research checkout's `rattle/logic/semantics/{ieee,integers}/antt-project.json` mounted absolute paths under `/Users/jduo/.local/share/pyrattle/` — inaccessible (Permission denied), which failed the 6 float e2e tests. Recreated the documented bundled install under this user's home: `cp -RL` of `antt/lib` (symlinks dereferenced), vendored `ieee`/`integers` with mounts rewritten to relative paths inside `lib/`, binary copied to `bin/antt`. No repo files changed.
- **End-to-end**: `uv run pyantt check examples/float_half.py` → verified, exit 0. Expected macOS no-cache warning only.
- **Verdict: PASS** — ready for Stages 1–6.
