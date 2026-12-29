# Releasing pyantt

Pushing an annotated semver tag `vX.Y.Z` to the GitHub mirror triggers
`.github/workflows/release.yml`, which builds the **stable** artifacts
and publishes `pyantt` to PyPI via OIDC **trusted publishing** — no
stored API tokens anywhere.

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

The script validates the semver tag, requires a clean tracked tree and a
reachable GitHub mirror, bumps `__version__` in
`src/pyantt/__init__.py`, commits `Release X.Y.Z`, creates the annotated
tag, and pushes branch + tag to the mirror. It creates a GitHub Release
only when an authenticated `gh` is present — PyPI does not need one.

GitHub mirror resolution order: `GH_REMOTE` → a remote named `github` →
any remote with `github.com` in its URL → `GH_REPO=owner/repo` (https).

## What the workflow does

1. **verify** — on a tag push, fails unless the tag is semver and equals
   `v` + `__version__`; resolves the publish channel (`stable` for
   tags). On `workflow_dispatch` it just records the `channel` input.
2. **package** — calls `package.yml` with the resolved `channels`
   input, so a stable tag builds only the stable wheels (the sdist is
   always built).
3. **publish** — downloads the channel's artifacts and uploads `dist/`
   to PyPI with `pypa/gh-action-pypi-publish` (`id-token: write`).

## Channel matrix

| Channel  | Trigger                        | Artifacts uploaded                                |
|----------|--------------------------------|---------------------------------------------------|
| `stable` | `v*` tag push, or dispatch     | `pyantt` sdist + stable wheels                    |
| `rolling`| dispatch only                  | `pyantt-rolling` wheels only (no sdist exists)    |
| `all`    | dispatch only                  | everything `package.yml` produced                 |

`pyantt-rolling` versions are `<base>.post<YYYYMMDD>` (computed at build
time), so dispatching `release.yml` with `channel: rolling` publishes a
dated post-release from the current tree.

## Re-running and first-publish notes

- The first publish activates the pending trusted publisher
  automatically; nothing else flips on.
- To re-run a failed publish without re-tagging: Actions → `release` →
  Run workflow → pick the ref and channel. Note that a `stable`
  dispatch builds wheels with whatever `__version__` sits in that tree —
  PyPI rejects filenames that already exist, so a rerun of an
  already-published version fails at upload (the fix is a new version,
  not a retry).
- Artifact name selection lives in the `verify` job's outputs; the
  `package.yml` `channels` input only narrows the wheel matrix.

## Yank / rollback

PyPI filenames are immutable: a bad release can never be overwritten or
re-uploaded. Yank it instead — PyPI → `pyantt` → Releases → the version
→ Options → Yank (a reason like "broken wheel" is recorded publicly) —
then bump `__version__` and tag a fixed `vX.Y.(Z+1)`. There is no
rollback channel; `pip install pyantt` keeps resolving the latest
non-yanked release.
