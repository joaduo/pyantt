<!-- project: pyantt -->

# Fix pyantt e2e sparse-checkout symlinks

## Context

`.github/workflows/tests.yml` fails on `main` in every `e2e` job while building `antt`:

```text
error[E0583]: file not found for module `sha_ni`
  --> crates/antt-appendvec/src/lib.rs:32:1
```

Observed run: `https://github.com/joaduo/pyantt/actions/runs/52391037300` — all four `frontend` jobs pass; all eight `e2e` jobs fail in **Build and stage antt** before pytest.

Root cause: the workflow sparse-checkouts `anthropics/rattle` with `antt/crates`, `antt/kernels`, `antt/tools/agda2antt`, `antt/lib`, `rattle/logic/semantics`, and `rattle/antt`, but not the `third_party` trees those files symlink into. `antt/crates/antt-appendvec/src/sha_ni.rs` is a symlink to `antt/third_party/sha2/crates/antt-appendvec/src/sha_ni.rs`, so the module file is missing in CI.

Planning repro on the pinned rattle commit (`3237c1496bb7566637d2bacf51c67d8c984d4e56`) confirmed that adding `/antt/third_party`, `/rattle/third_party`, and `/antt/port` to the sparse-checkout patterns resolves **all** currently dangling symlinks under the included paths and grows the working tree only from ~93 MB to ~110 MB.

## Scope

1. Update the `Checkout rattle` sparse-checkout list in `.github/workflows/tests.yml` to include:
   - `/antt/third_party`
   - `/rattle/third_party`
   - `/antt/port`
   Keep the existing patterns. Fix the nearby comment so it no longer claims the old sparse set is sufficient.

2. Add a fail-fast guard immediately after `Checkout rattle` / `Resolve antt revision` that fails with a clear message if any symlink under the sparse-checked trees is dangling. A compact shell check is enough, e.g. walk `rattle/antt` and `rattle/rattle` for `-type l` entries whose target does not exist and print the offenders before exiting non-zero.

3. Validate on GitHub Actions using `https://github.com/blue-director-ci/pyantt` as the CI test bed:
   - Access is already provisioned: `joaduo` was added as a collaborator on `blue-director-ci/pyantt` and accepted the invitation; SSH `git ls-remote` works. If it ever fails, report the blocker instead of retrying with invented options.
   - Seed the empty CI repo from canonical `main`, push a fix branch, and iterate with `gh run list` / `gh run watch` / `gh run view --log-failed` until the `e2e` lane is green for the pinned rattle ref.
   - Do not force-push and do not treat the CI repo as canonical.

## Constraints

- Change only `.github/workflows/tests.yml` unless the guard needs a tiny helper script; prefer keeping the guard inline in the workflow.
- Do not push to the canonical source repo or GitHub `origin`; `blue-director-ci/pyantt` is only for CI validation.
- Keep the antt-binary cache keyed by resolved rattle SHA; do not cache partial or incorrect binaries.
- All repo artifacts in English.

## Done when

- The sparse-checkout guard passes locally/in CI and would have caught the `sha_ni` dangling symlink.
- `frontend` and at least the pinned `e2e` lane are green on `blue-director-ci/pyantt`.
- The agent reports the Actions run URL(s), what changed, and whether the `latest` rattle leg is also green or still unstable.

## Status: completed

- Sparse-checkout list extended with `/antt/third_party`, `/rattle/third_party`, `/antt/port`; comment updated.
- `Check for dangling symlinks` step added after `Resolve antt revision`.
- Verified locally on the pinned rattle commit: old sparse set left 194 dangling symlinks (incl. `sha_ni.rs`) that the guard catches; new set leaves zero.
- CI run <https://github.com/blue-director-ci/pyantt/actions/runs/52397774717>: all 12 jobs green — 4 frontend, 4 `e2e antt-pinned`, 4 `e2e antt-latest`. The `latest` leg is also green.
