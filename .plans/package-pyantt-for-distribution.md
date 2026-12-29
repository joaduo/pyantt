<!-- project: pyantt -->

# package-pyantt-for-distribution

# Package PyAnTT for distribution

## Context

PyAnTT has no published package yet. `pyproject.toml` already declares
hatchling as build backend, `pyantt = "pyantt.cli:app"` console script,
version 0.1.0, Apache-2.0, `requires-python >=3.10`, and a `src/pyantt`
layout — so the packaging skeleton is in place. What is missing is
verifying the build actually produces a clean wheel/sdist, deciding how
end users obtain the `antt` binary (the real dependency — pyantt shells
out to it), and setting up a publish path.

The `antt` resolution order today (`verify.py`): `--antt-home` /
`ANTT_HOME` / `PYANTT_ANTT_HOME` → bundled copy at
`~/.local/share/pyantt/` (`lib/` + `bin/antt`) → `antt` on PATH /
`<ANTT_HOME>/target/release/antt`.

Verified on this machine: the agent user's bundled copy at
`~/.local/share/pyantt/` contains a working arm64 Mach-O `bin/antt`
plus `lib/` with `native`, `solver`, `ieee`, `integers`,
`native-text`, `reals`, `reals-classical`, `src`, and
`antt-project.json`. **This directory is the reference layout for the
bundled wheel** — the `_native` payload should mirror it exactly
(dereferenced symlinks, relative mounts). It is macOS arm64 only;
Linux wheels must be built in CI. There is no rattle source checkout
on this machine — the bundled copy is the only prebuilt artifact, and
it is shared by every checkout/worktree of the project (antt lives in
the user home, not the repo, so parallel agent worktrees never
conflict over it).

The companion CI plan (`ci-cache-antt-rust-build`) makes the e2e lane
cheap again and introduces the weekly antt-pin bump PR.

## Decision (from user interview)

Two **distinct distributions**, not two flavors of one:

- **`pyantt` — the stable package.** Tracks the pinned antt ref used
  by `tests.yml`; releases are deliberate and rare.
- **A second, fast-moving package** (working name `pyantt-latest` /
  `pyantt-rolling` — final name TBD) that bundles the **latest** antt
  precompiled binary and is kept updated as `anthropics/rattle` main
  moves. This is the "versión precompilada" the user wants maintained.

Rationale: stable users get reproducible verification; adventurous
users get upstream antt features without building Rust themselves.

Both packages ship the antt binary + `lib/` **inside the wheel**
(user preference: "hacer las cosas más fáciles") — `pip install` just
works, no Rust toolchain needed. A binary-free ssdist/plain install
remains possible for users who build antt from source.

## Goal

`uv build` (or `python -m build`) produces installable artifacts such
that:

- `pip install pyantt` gives a working `pyantt` CLI whose `check`
  runs against the **pinned** antt, zero setup;
- `pip install <rolling-name>` gives the same CLI against the
  **latest** antt as of the last rolling build;
- both are publish-ready for PyPI (trusted publishing, no stored
  tokens) — publishing itself is the user's call.

## Proposed work

1. **Verify the base build.** `uv build` in a clean checkout; inspect
   wheel metadata/entry point; fresh-venv `pyantt --help` + one
   `examples/` check with a known-good `ANTT_HOME`.
2. **Bundled-binary mechanism.** Add a `verify.py` resolution source
   for a binary vendored inside the installed package
   (`importlib.resources` / `pyantt/_native/<platform>/`), placed
   ahead of `~/.local/share/pyantt/` in the resolution order. The
   wheel carries `bin/antt` + the `lib/` tree per platform.
3. **Platform matrix.** Platform-specific wheels are required —
   minimum `macosx_arm64` + `manylinux_x86_64` (the platforms with
   known-good builds; macOS aarch64 is unofficial per AGENTS.md —
   validate). ~50 MB+ per wheel. Prefer same-name platform-tagged
   wheels (`pyantt-0.1.0-macosx_…`, `…-manylinux_…`) so pip selects
   automatically; the sdist stays binary-free.
4. **Two distributions.** Restructure packaging so the same source
   builds both names: `pyantt` (stable) and the rolling name. Options
   to evaluate: a second `pyproject`/hatch env, a CI matrix producing
   both, or a thin `pyantt-latest` package that depends on `pyantt`
   plus ships only the `_native` payload. Simplest viable: one repo,
   one source tree, CI emits both sets of wheels with the antt ref as
   the only difference.
5. **Rolling build cadence.** Reuse the weekly bumper from the CI
   plan: when rattle main moves, rebuild the rolling wheels (this is
   where the ~15 min cold Rust build is acceptable — once per upstream
   change, not per commit). Publish strategy TBD with user: PyPI
   auto-publish on green vs. draft releases for review.
6. **Metadata polish.** classifiers, `project.urls`, keywords,
   `__version__` ↔ pyproject consistency.
7. **CI jobs.** `package` job building both distributions' wheels on
   the platform matrix, smoke-installing each (`pyantt check` with no
   antt setup for bundled wheels), uploading artifacts; optional
   `workflow_dispatch` release workflow with PyPI trusted publishing —
   create the pending publisher only when the user asks to publish.
8. **Docs.** README "Install" covering stable vs rolling; record the
   antt ref baked into each release.

## Constraints

- English-only artifacts; commit messages in English.
- Do not publish to PyPI or create releases without explicit user
  request — the plan ends at "publish-ready".
- Stable wheels always carry the **pinned** antt ref from `tests.yml`;
  rolling wheels carry the latest resolved rattle main SHA — record
  which SHA is inside each artifact.
- Validate CI changes on `blue-director-ci/pyantt`, not canonical.

## Done when

- `pip install` of each distribution in a fresh venv runs `pyantt
  check` with zero antt setup, on macOS arm64 and Linux x86_64.
- The stable artifact's embedded antt SHA equals the `tests.yml`
  pinned ref; the rolling artifact's SHA is recorded and reproducible
  from CI.
- The `package` CI job is green and uploads artifacts for both
  distributions on the supported platforms.
- README documents both packages and their update cadences.

## Status — completed 2026-12-28

Implemented:

- `verify.py`: `_pkg_native_dir()` — `pyantt/_native/` vendored payload
  resolves ahead of `~/.local/share/pyantt` for both the library
  (`resolve_antt_home`) and the binary (`resolve_antt_bin`).
- `hatch_build.py` (`custom` hatch hooks): metadata hook reads
  `PYANTT_DIST_NAME`/`PYANTT_VERSION`; build hook force-includes
  `PYANTT_NATIVE_DIR` at `pyantt/_native/` and sets `PYANTT_WHEEL_TAG`
  (required when a payload is staged).
- `pyproject.toml`: `dynamic` version from `src/pyantt/__init__.py`
  (`__version__` is the single source), classifiers/keywords added.
  `project.urls` deliberately omitted — the canonical repo URL carries
  a personal handle, which the no-personal-data rule bars from tracked
  files; add it at publish time if wanted.
- `scripts/stage_native.py`: assembles `lib/` + `bin/antt` +
  `REVISION` from a rattle checkout (`--from-rattle`: `antt/lib` +
  `logic/semantics/{ieee,integers}` flattened, mounts rewritten to
  `lib/`-relative paths) or an assembled tree (`--from`, e.g. the
  bundled copy). Output verified byte-identical to the bundled
  reference lib.
- `cli.py`: `pyantt antt-info` prints resolved ANTT_HOME/binary and
  vendored/bundled revisions.
- `.github/workflows/package.yml`: sdist job + `{stable,rolling} ×
  {manylinux_2_28_x86_64 (manylinux container), macosx_11_0_arm64}`
  wheel jobs; each wheel job stages the payload from the checked-out
  rattle tree, builds, smoke-installs in a fresh venv (`pyantt check
  examples/increment.py`, `antt-info`, REVISION grep), uploads
  artifacts. Rolling = `pyantt-rolling` at `<base>.post<YYYYMMDD>`
  with rattle main resolved per run; weekly schedule rebuilds it.
- `.github/workflows/release.yml`: manual-dispatch trusted publishing
  (OIDC, `pypa/gh-action-pypi-publish`) over the reusable package
  workflow — publish-ready, never self-fires.

Verified locally: `uv build` clean; macOS wheel installs in a fresh
venv and `pyantt check` passes against the vendored antt; sdist install
is binary-free and falls back to `~/.local/share/pyantt`; 568 tests
green. CI validated on `blue-director-ci/pyantt` branch
`validate-package-2026-12-28` (see run links in the turn report).

Decisions: rolling name = `pyantt-rolling`; Linux wheels are built
inside `quay.io/pypa/manylinux_2_28_x86_64` so the `manylinux_2_28` tag
is honest (binary really linked against glibc 2.28).
