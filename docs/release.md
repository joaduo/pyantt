# Releasing pyantt

`release.yml` is **dispatch-only** — pushing a tag does not release
anything by itself. `scripts/release.sh` pushes the tag and then runs
`gh workflow run release.yml --ref vX.Y.Z`, which builds the artifacts,
publishes `pyantt` to PyPI via OIDC **trusted publishing** — no stored
API tokens — and creates the GitHub Release with the artifacts
attached.

## One-time setup

The canonical remote is the local gitserver; GitHub Actions only ever
see the GitHub mirror, so the mirror is a hard prerequisite.

1. Mirror the repo to GitHub — `main` plus tags. `scripts/release.sh`
   pushes to a `github` remote (or `GH_REMOTE`/`GH_REPO`, see below).
2. On PyPI, register a **pending trusted publisher** for `pyantt`:
   repository `<owner>/<repo>`, workflow `release.yml`, environment
   blank (none is configured). Register a second one for
   `pyantt-rolling` if that channel will ever be published manually.
3. The `pyantt` project on PyPI may not exist yet — the first trusted
   upload creates it via the pending publisher.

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

## macOS wheel backend

`wheels-macos` in `package.yml` is skipped unless a runs-on value
reaches it. The value is used verbatim as `runs-on:` and resolves in
this order:

1. the `macos_runs_on` input of a manual `gh workflow run` dispatch
   (per-run override — no repo state touched);
2. the `PYANTT_MACOS_RUNS_ON` repository variable;
3. empty → the job is skipped.

Values: a GitHub-hosted image (`macos-latest`, `macos-15`, …) or a
self-hosted runner label (`pyantt-mac`). `release.sh` keeps the
variable in sync on every release — the flag mapping:

| Flags                                          | `PYANTT_MACOS_RUNS_ON` | `wheels-macos` runs on |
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
builds the wheel on a runner inside `temp/actions-runner` in the repo
(gitignored). It is **not a service**: provisioned on demand and only
running while a release needs it.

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
the macOS wheel job **queues** on GitHub until a runner connects — it
does not fail.

## macOS wheel without any runner (local publish)

`scripts/release-macos-local.sh` builds the macOS arm64 wheel **on this
machine** and publishes it directly — no GitHub runner involved. It is
the manual counterpart of `wheels-macos` and also works as a rescue for
a release that already went out without the macOS file (PyPI accepts
new filenames on an existing version).

```sh
scripts/release-macos-local.sh v0.2.0                    # build pyantt 0.2.0 wheel
scripts/release-macos-local.sh v0.2.0 --upload           # build (or reuse) + publish
scripts/release-macos-local.sh --channel rolling         # pyantt-rolling <base>.post<today>
scripts/release-macos-local.sh --clean-wheel             # wipe temp/dist-macos
scripts/release-macos-local.sh --clean-antt-cargo        # wipe the channel's cargo target/
```

Without `--upload` the script only builds (or reuses) the wheel —
publishing is always opt-in. `--channel` picks the antt source:
`stable` (default) uses the pinned `.github/antt-pin` sha; `rolling`
tracks rattle `main` (`--version` overrides the computed `.post<date>`
— e.g. to match a version CI already published).

A wheel already in `temp/dist-macos` for the requested dist+version is
reused as-is — no rattle fetch, no cargo build — so `--upload` can
publish a previously built wheel in seconds. `--clean-wheel` wipes
`temp/dist-macos` to force a rebuild; `--clean-antt-cargo` wipes the
channel's `~/src/rattle-<channel>/antt/target` cargo cache. Both
clean flags also work standalone as a reset.

When a build is needed it resolves the antt ref, fetches
`anthropics/rattle` into a dedicated checkout, builds antt with the
pinned nightly toolchain (`cargo`'s `target/` cache makes rebuilds
incremental), stages the payload with `stage_native.py`, and builds
the wheel; `--upload` then publishes with `uv publish` and attaches
the file to the GitHub Release when one exists.

Two rattle checkouts live in `~/src` — `rattle-stable` pinned at the
`antt-pin` sha and `rattle-rolling` tracking `main` — each with its own
sparse checkout (same path set as CI) and its own cargo cache, so
stable builds stay cached and rolling rebuilds only when `main`
moves. `PYANTT_RATTLE_DIR` overrides the checkout for a run.

Differences vs. the CI path:

- **Needs `UV_PUBLISH_TOKEN` with `--upload`** — a PyPI API token
  (Account → API tokens). OIDC trusted publishing only works inside
  GitHub Actions.
- Stable *builds* require `__version__ ==` the requested version and a
  clean tracked tree — the wheel embeds the working tree, so it must
  be the release commit (a wheel reuse skips both checks).
- The wheel is also attached to the GitHub Release when one exists
  (`gh` authenticated).

Ordering is flexible: run it after `release.yml` finishes (the usual
case), or any time — whichever upload lands first creates the PyPI
version and the rest add files to it. If the version doesn't exist yet
the script warns that the upload will create it with *only* the macOS
wheel.

## What the workflow does

1. **verify** — for `stable`/`all`, the dispatched ref must be a semver
   tag equal to `v` + `__version__` at that commit (dispatching from
   `main` is rejected for those channels); `rolling` accepts any ref.
   Resolves the publish channel and the wheel artifact pattern.
2. **package** — calls `package.yml` with `channels` plus
   `macos_runs_on`, resolved as: dispatch input → `PYANTT_MACOS_RUNS_ON`
   var → empty (job skipped).
3. **publish** — downloads the channel's artifacts and uploads `dist/`
   to PyPI with `pypa/gh-action-pypi-publish` (`id-token: write`,
   `skip-existing: true`).
4. **github-release** — only on semver tag refs with `channel !=
   rolling`: downloads the artifacts and creates the GitHub Release
   with them attached (or uploads new files to it on re-dispatch).

## Channel matrix

| Channel  | Ref                            | Artifacts uploaded                            |
|----------|--------------------------------|-----------------------------------------------|
| `stable` | `vX.Y.Z` tag == `__version__`  | `pyantt` sdist + stable wheels                |
| `rolling`| any (usually `main`)           | `pyantt-rolling` wheels only (no sdist)       |
| `all`    | `vX.Y.Z` tag == `__version__`  | everything `package.yml` produced             |

`pyantt-rolling` versions are `<base>.post<YYYYMMDD>` (computed at build
time), so dispatching `release.yml` with `channel: rolling` on `main`
publishes a dated post-release from the current tree.

Rolling is **paused by default**: `package.yml` builds stable wheels
only unless `channels` is explicitly `rolling`/`all` — upstream rattle
hasn't moved since the preview drop, so rolling == stable. The
`release.yml` `channel: rolling` dispatch still works as the manual
escape hatch; re-enable weekly rolling builds by restoring `all` as
the default channel list.

## Re-running and first-publish notes

- The first publish activates the pending trusted publisher
  automatically; nothing else flips on.
- **Retrying with different parameters needs no new tag** — dispatch
  again on the same ref:

  ```sh
  gh workflow run release.yml --repo <owner>/<repo> --ref v0.2.0 \
    -f channel=stable -f macos_runs_on=macos-15
  ```

  `skip-existing` makes the PyPI publish idempotent: files already
  uploaded are skipped and only missing ones (e.g. the macOS wheel) are
  added; the GitHub Release step uploads new artifacts to the existing
  release. A re-dispatch rebuilds every wheel — there is no macOS-only
  lane yet.
- `gh run rerun --failed` retries failed jobs inside the same run; its
  inputs are frozen and the vars snapshot may not refresh, so switching
  backend or image means a fresh dispatch, not a rerun.
- Artifact name selection lives in the `verify` job's outputs; the
  `package.yml` `channels` input only narrows the wheel matrix.

## Yank / rollback

PyPI filenames are immutable: a bad release can never be overwritten or
re-uploaded. Yank it instead — PyPI → `pyantt` → Releases → the version
→ Options → Yank (a reason like "broken wheel" is recorded publicly) —
then bump `__version__` and tag a fixed `vX.Y.(Z+1)`. There is no
rollback channel; `pip install pyantt` keeps resolving the latest
non-yanked release.
