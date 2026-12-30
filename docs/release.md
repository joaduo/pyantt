# Releasing pyantt

`release.yml` is **dispatch-only** — pushing a tag does not release
anything by itself. `scripts/release.sh` pushes the tag and then runs
`gh workflow run release.yml --ref vX.Y.Z`, which builds the artifacts,
publishes **two PyPI projects** via OIDC **trusted publishing** — no
stored API tokens — and creates the GitHub Release with the artifacts
attached.

| PyPI project   | Artifacts                                                        |
|----------------|------------------------------------------------------------------|
| `pyantt`       | sdist (auditable, binary-free) + `py3-none-any` wheel — code +   |
|                | `pyantt/_native/lib` (AnTT sources); `emit` works, `check` needs |
|                | a user antt or the `binary` extra                                |
| `pyantt-binary`| platform wheels — `pyantt/_native/bin/antt` only; pulled in by   |
|                | `pip install pyantt[binary]`                                     |

The file sets are disjoint by design: the pure wheel owns
`pyantt/_native/lib/**` + `REVISION`, the payload owns only
`pyantt/_native/bin/antt`. `pyantt-binary` declares
`Requires-Dist: pyantt`, so the extra always lands on top of the pure
wheel.

## One-time setup

The canonical remote is the local gitserver; GitHub Actions only ever
see the GitHub mirror, so the mirror is a hard prerequisite.

1. Mirror the repo to GitHub — `main` plus tags. `scripts/release.sh`
   pushes to a `github` remote (or `GH_REMOTE`/`GH_REPO`, see below).
2. On PyPI, register a **pending trusted publisher** for **each**
   project — `pyantt` and `pyantt-binary`: repository
   `<owner>/<repo>`, workflow `release.yml`, environment blank (none
   is configured). The first trusted upload activates each one.
3. The projects may not exist on PyPI yet — the first trusted upload
   creates them via the pending publishers.

## Cutting a release

```sh
scripts/release.sh v0.2.0
```

The script validates the semver tag, requires a clean tracked tree, an
authenticated `gh` and a reachable GitHub mirror, bumps `__version__`
in `src/pyantt/__init__.py`, commits `Release X.Y.Z`, creates the
annotated tag, and pushes branch + tag to the mirror. It then sets the
`PYANTT_MACOS_RUNS_ON` repository variable (see below), dispatches
`release.yml` on the tag and waits for the run to finish.

GitHub mirror resolution order: `GH_REMOTE` → a remote named `github` →
any remote with `github.com` in its URL → `GH_REPO=owner/repo` (https).

## Artifact matrix

`package.yml` builds, for the pinned `.github/antt-pin` rattle sha:

| Job             | Runner                        | Artifact                              | antt needed |
|-----------------|-------------------------------|---------------------------------------|-------------|
| `sdist`         | ubuntu-latest                 | `pyantt-<ver>.tar.gz`                 | none        |
| `wheel-pure`    | ubuntu-latest                 | `pyantt-<ver>-py3-none-any.whl`       | libs only — |
|                 |                               | (code + `_native/lib` + `REVISION`)   | sparse      |
|                 |                               |                                       | rattle      |
|                 |                               |                                       | checkout,   |
|                 |                               |                                       | **no cargo**|
| `binary-linux`  | manylinux_2_28 container      | `pyantt_binary-<ver>-py3-none-`       | cargo build |
|                 |                               | `manylinux_2_28_x86_64.whl`            | (cached)    |
| `binary-macos`  | `macos_runs_on` (skippable)   | `pyantt_binary-<ver>-py3-none-`       | cargo build |
|                 |                               | `macosx_11_0_arm64.whl`                | (cached)    |

`binary-*` jobs only package `bin/antt` — `scripts/build_pybinary.py`
assembles the wheel by hand (METADATA + WHEEL + RECORD; the binary
keeps its executable bit). Their smoke test installs the pure wheel +
payload together and runs `pyantt check` with `HOME`/antt env isolated,
so a runner's own bundled antt can't mask a broken payload.

## macOS payload backend

`binary-macos` in `package.yml` is skipped unless a runs-on value
reaches it. The value is used verbatim as `runs-on:` and resolves in
this order:

1. the `macos_runs_on` input of a manual `gh workflow run` dispatch
   (per-run override — no repo state touched);
2. the `PYANTT_MACOS_RUNS_ON` repository variable;
3. empty → the job is skipped.

Without it, macOS still gets the pure wheel — `emit`/`show` work; only
`check` needs a user antt until the payload lands (or is added later
via `release-macos-local.sh --upload`).

Values: a GitHub-hosted image (`macos-latest`, `macos-15`, …) or a
self-hosted runner label (`pyantt-mac`). `release.sh` keeps the
variable in sync on every release — the flag mapping:

| Flags                                          | `PYANTT_MACOS_RUNS_ON` | `binary-macos` runs on |
|------------------------------------------------|------------------------|-------------------------|
| *(none)*                                       | deleted                | skipped                 |
| `--macos-binary`                               | `macos-latest`         | GitHub-hosted           |
| `--macos-binary --macos-runs-on macos-15`      | `macos-15`             | GitHub-hosted           |
| `--gh-runner`                                  | `macos-latest`         | GitHub-hosted (explicit)|
| `--local-runner`                               | `pyantt-mac`           | self-hosted runner      |

Because the variable is set or deleted on every release, a flagless
release can never inherit a stale `pyantt-mac` label and leave the job
queued forever.

## Self-hosted macOS runner (`--local-runner`)

GitHub-hosted macOS runners may have no capacity; `--local-runner`
builds the payload wheel on a runner inside `temp/actions-runner` in
the repo (gitignored). It is **not a service**: provisioned on demand
and only running while a release needs it.

`release.sh --local-runner` manages the whole lifecycle:

1. Provisions `temp/actions-runner` if absent — downloads the latest
   `actions-runner-osx-arm64` release and registers it as `pyantt-mac`
   via `gh api` (needs an authenticated `gh`, `curl`, macOS arm64).
2. Starts `./run.sh` under `caffeinate` and waits for the runner to
   report `online`.
3. Runs the normal release flow (bump → tag → push → var → dispatch).
4. Waits for the `release.yml` run to complete, then stops the runner
   process. The GitHub-side registration stays — the runner shows
   *Offline* until the next `--local-runner` run reuses it.

```sh
scripts/release.sh v0.2.0 --local-runner          # release + runner lifecycle
scripts/release.sh v0.2.0 --local-runner --clean  # …and delete everything after
scripts/release.sh --clean                        # teardown only, no release
```

`--clean` stops any runner process, deregisters `pyantt-mac`
(`config.sh remove` via a remove-token) and `rm -rf`s the runner dir —
next `--local-runner` re-provisions from scratch. `PYANTT_RUNNER_DIR`
overrides the default `<repo>/temp/actions-runner`. `--runner` is
accepted as an alias of `--local-runner`.

If the runner is offline when a workflow is dispatched some other way,
the macOS payload job **queues** on GitHub until a runner connects — it
does not fail.

## macOS payload without any runner (local publish)

`scripts/release-macos-local.sh` builds the macOS arm64
`pyantt-binary` wheel **on this machine** and publishes it directly —
no GitHub runner involved. It is the manual counterpart of
`binary-macos` and also works as a rescue for a release that already
went out without the macOS payload (PyPI accepts new filenames on an
existing version).

```sh
scripts/release-macos-local.sh v0.2.0                    # build pyantt-binary 0.2.0 wheel
scripts/release-macos-local.sh v0.2.0 --upload           # build (or reuse) + publish
scripts/release-macos-local.sh --clean-wheel             # wipe temp/dist-macos
scripts/release-macos-local.sh --clean-antt-cargo        # wipe ~/src/rattle-stable/antt/target
```

Without `--upload` the script only builds (or reuses) the wheel —
publishing is always opt-in.

A wheel already in `temp/dist-macos` matching
`pyantt_binary-<version>-*.whl` is reused as-is — no rattle fetch, no
cargo build — so `--upload` can publish a previously built wheel in
seconds. `--clean-wheel` wipes `temp/dist-macos` to force a rebuild;
`--clean-antt-cargo` wipes `~/src/rattle-stable/antt/target` (the
cargo cache; `PYANTT_RATTLE_DIR` overrides the checkout location).
Both clean flags also work standalone as a reset.

When a build is needed it resolves the antt ref from
`.github/antt-pin`, fetches `anthropics/rattle` into the dedicated
`~/src/rattle-stable` checkout (sparse, same path set as CI), builds
antt with the pinned nightly toolchain (`cargo`'s `target/` cache
makes rebuilds incremental), and packages the binary with
`scripts/build_pybinary.py`; `--upload` then publishes **only that
wheel file** with `uv publish` and attaches it to the GitHub Release
when one exists.

Differences vs. the CI path:

- **Needs `UV_PUBLISH_TOKEN` with `--upload`** — a PyPI API token
  with access to the `pyantt-binary` project (Account → API tokens).
  OIDC trusted publishing only works inside GitHub Actions.
- Builds require `__version__ ==` the requested version and a clean
  tracked tree — the wheel records the release's antt pin (a wheel
  reuse skips both checks).
- The wheel is also attached to the GitHub Release when one exists
  (`gh` authenticated).

Ordering is flexible: run it after `release.yml` finishes (the usual
case), or any time — whichever upload lands first creates the
`pyantt-binary` PyPI version and the rest add files to it. If the
version doesn't exist yet the script warns that the upload will create
it with *only* the macOS wheel.

## What the workflow does

1. **verify** — the dispatched ref must be a semver tag equal to `v` +
   `__version__` at that commit; anything else is rejected.
2. **package** — calls `package.yml` with `macos_runs_on`, resolved as:
   dispatch input → `PYANTT_MACOS_RUNS_ON` var → empty (job skipped).
3. **publish** — downloads the artifacts into `dist-pyantt/` (sdist +
   pure wheel) and `dist-binary/` (payload wheels), then runs
   `pypa/gh-action-pypi-publish` **once per project** (`id-token:
   write`, `skip-existing: true`) — each step's OIDC token is validated
   against that project's trusted publisher.
4. **github-release** — downloads all artifacts and creates the GitHub
   Release with them attached (or uploads new files to it on
   re-dispatch).

## Rolling channel — paused, never PyPI

The `pyantt-rolling` distribution is **retired from PyPI**: upstream
`anthropics/rattle` has been dormant since the preview drop (one
commit, no tags), so rolling == stable and a second PyPI project would
only add surface. When upstream moves again, rolling returns as
**GitHub Release assets** (a `latest`-style rolling release with the
wheels attached, installable via direct URL) — not as a published
distribution. `package.yml`'s antt-ref plumbing (`channels`,
`PYANTT_DIST_NAME`/`PYANTT_VERSION` in `hatch_build.py`) is kept for
that future path.

## Re-running and first-publish notes

- The first publish activates the pending trusted publishers
  automatically; nothing else flips on.
- **Retrying with different parameters needs no new tag** — dispatch
  again on the same ref:

  ```sh
  gh workflow run release.yml --repo <owner>/<repo> --ref v0.2.0 \
    -f macos_runs_on=macos-15
  ```

  `skip-existing` makes the PyPI publish idempotent: files already
  uploaded are skipped and only missing ones (e.g. the macOS payload
  wheel) are added; the GitHub Release step uploads new artifacts to
  the existing release. A re-dispatch rebuilds every wheel — there is
  no macOS-only lane yet.
- `gh run rerun --failed` retries failed jobs inside the same run; its
  inputs are frozen and the vars snapshot may not refresh, so switching
  backend or image means a fresh dispatch, not a rerun.

## Yank / rollback

PyPI filenames are immutable: a bad release can never be overwritten or
re-uploaded. Yank it instead — PyPI → the project (`pyantt` or
`pyantt-binary`) → Releases → the version → Options → Yank (a reason
like "broken wheel" is recorded publicly) — then bump `__version__`
and tag a fixed `vX.Y.(Z+1)`. There is no rollback channel; `pip
install pyantt` keeps resolving the latest non-yanked release.
