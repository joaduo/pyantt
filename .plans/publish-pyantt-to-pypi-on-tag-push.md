<!-- project: pyantt -->

# publish-pyantt-to-pypi-on-tag-push

<!-- project: pyantt -->

# publish-pyantt-to-pypi-on-tag-push

## Context

`pyantt` already has the packaging pipeline: `.github/workflows/package.yml` builds the binary-free sdist plus `{stable,rolling} × {manylinux_2_28_x86_64, macosx_11_0_arm64}` wheels (vendored `pyantt/_native` payload staged by `scripts/stage_native.py`), and `.github/workflows/release.yml` already publishes via **trusted publishing (OIDC — no stored tokens)** but is `workflow_dispatch`-only.

The user wants tag-push publishing in the `type-space-highlighting` style, but keeping trusted publishing: push an annotated semver tag `vX.Y.Z` → GitHub Actions builds and publishes to PyPI via OIDC. No `PYPI_API_TOKEN` secret.

Important topology note: the canonical `pyantt` remote is the local gitserver (`ssh://git@127.0.0.1:8011/pyantt.git`), not GitHub. GitHub Actions only run on a GitHub mirror, so mirroring `main`/tags to GitHub is a user prerequisite — the dispatched agent must not push to GitHub.

Assumption: `vX.Y.Z` tags publish the **stable** `pyantt` distribution only. `pyantt-rolling` stays on its weekly/manual lane (a later `rolling-YYYYMMDD` tag scheme can be added if wanted).

## Goal

Pushing an annotated semver tag `vX.Y.Z` to the GitHub mirror builds the stable artifacts through `package.yml` and publishes them to PyPI with `pypa/gh-action-pypi-publish` using the existing OIDC trusted-publisher setup. `workflow_dispatch` remains for manual runs.

## User prerequisites (document, do not perform)

1. Mirror the repo to GitHub (the canonical remote is the local gitserver — Actions can't see it).
2. On PyPI, register a **pending trusted publisher** for `pyantt`: repository `<owner>/<repo>`, workflow `release.yml`, environment as configured (leave blank unless used). First publish activates it.
3. Ensure the PyPI project `pyantt` exists or that the first upload may create it.

## Proposed work

1. **`release.yml` — tag trigger + verify job.** Add `on.push.tags: ["v*"]` (a guard job enforces semver) and keep `workflow_dispatch` with an optional `channel` input (`stable` default; `rolling`/`all` for emergencies). Add a `verify` job that, on tag push, fails unless `github.ref_name` equals `v` + `__version__` from `src/pyantt/__init__.py`; on dispatch-from-branch it just records the channel. Make `package` need `verify` and call `./.github/workflows/package.yml`. In `publish`, select artifacts by channel: stable → `pyantt-sdist` + `pyantt-stable-*`; rolling → `pyantt-rolling-*` wheel artifacts only (no sdist exists for rolling); all → current `pyantt-*` merge. Keep `pypa/gh-action-pypi-publish@release-v1` with `packages-dir: dist/` and `id-token: write` (trusted publishing unchanged — no `password:`).
2. **`package.yml` — optional channel input.** To avoid building rolling wheels on every stable tag, add a `workflow_call` input `channels` (default both) and derive the wheel matrix from it; `sdist` stays unconditional (it is the `pyantt` sdist). If this proves invasive, skip it and let `publish` select artifacts — note the extra CI cost in the plan report.
3. **`scripts/release.sh` — tag cutter (new).** Mirror `type-space-highlighting/scripts/release.sh`: validate `vX.Y.Z`, require a clean tracked tree and a `github` remote (or `GH_REPO`), bump `__version__` in `src/pyantt/__init__.py`, commit `Release X.Y.Z`, create the annotated tag, push branch+tag to the GitHub remote, and print that the tag push triggers `release.yml`. Do not create a GitHub Release unless `gh` is authenticated — PyPI does not need it.
4. **Docs.** Update `AGENTS.md` (Packaging/distribution: tag-triggered trusted-publishing release), `README.md` install/release pointer, and add `docs/release.md` runbook: trusted-publisher setup, tag format, channel matrix, first-publish notes, and PyPI yank/rollback. No semantic deltas; English only.

## Constraints

- Never commit or print secrets; trusted publishing uses OIDC only — no token anywhere.
- Do not push to GitHub or run the publish workflow — those are user actions; the agent only changes workflows/scripts/docs.
- Keep the sdist binary-free assertion and the manylinux/macos wheel matrix intact.
- Stable tags must not publish `pyantt_rolling` artifacts.

## Done when

- `release.yml` triggers on `v*` tag push and `workflow_dispatch`; the verify job rejects tag/version mismatch.
- The publish job uses OIDC trusted publishing and emits only the selected channel's artifacts.
- `scripts/release.sh --help` documents the bump→commit→tag→push flow.
- Docs reflect the new release path; `actionlint` or equivalent YAML sanity passes if available.

## Status: completed

- `release.yml`: `v*` tag trigger + `channel` dispatch input (stable/rolling/all); `verify` job enforces semver + tag == `v` + `__version__` on pushes and outputs the channel + wheel artifact pattern; `package` calls `package.yml` with `channels`; `publish` downloads `pyantt-sdist` (stable only) + the channel's wheel pattern, then publishes via `pypa/gh-action-pypi-publish` (OIDC, `id-token: write` — unchanged).
- `package.yml`: new `workflow_call` input `channels` (default `all`) + a `channels` job that emits the wheel matrix JSON; both wheel matrices derive from it. sdist unconditional. Non-call triggers build both channels.
- `scripts/release.sh`: new tag cutter — semver/clean-tree/tag-free guards, bumps `__version__`, `Release X.Y.Z` commit, annotated tag, pushes branch+tag to the GitHub mirror (`GH_REMOTE` → `github` remote → any github.com remote → `GH_REPO=owner/repo`); optional `gh release create` only when `gh` is authenticated.
- Docs: new `docs/release.md` runbook (trusted-publisher setup, tag format, channel matrix, rerun/yank notes); `AGENTS.md` packaging section and `README.md` release pointer updated.
- Verified: PyYAML parses both workflows (job graphs intact); verify-job bash simulated locally (match/mismatch/non-semver paths); channels-matrix case logic tested; `bash -n` + `--help` + guard paths on release.sh. No actionlint on the machine — PyYAML used instead.
