<!-- project: pyantt -->

# ci-cache-antt-rust-build

# Cache the Rust `antt` build in the e2e workflow

## Context

`.github/workflows/tests.yml` already caches the compiled `antt`
binary: `actions/cache` on `.cache/antt`, key
`antt-bin-v1-${{ runner.os }}-rattle-<resolved SHA>`. A cache miss runs
`cargo build --release --locked -p antt` inside the sparse `rattle`
checkout (~15–18 min on `ubuntu-latest`).

Measured on run
<https://github.com/blue-director-ci/pyantt/actions/runs/52397774717>
(all legs cold — first run on that repo):

| leg | Build and stage antt | whole e2e job |
|---|---|---|
| antt-latest py3.12 | ≈ 15.2 min | ≈ 15.9 min |
| antt-pinned py3.13 | ≈ 17.5 min | ≈ 18.5 min |

pytest itself is ~40 s; the Rust build is ~95% of the e2e job.

Current matrix: 4 Python versions × 2 antt legs (`pinned` at fixed
rattle SHA `3237c149…`, `latest` at `main`).

Cache behavior today:

- **pinned leg**: stable SHA → stable key → hits after the first build.
- **latest leg**: `ref: main` resolves to whatever `anthropics/rattle`
  HEAD is at run time. Every upstream merge produces a new SHA →
  guaranteed cache miss → ~15–18 min cold build, on every push/PR.
- The 8 e2e legs share only 2 cache keys, so at most 2 cold builds per
  run; the other legs restore in seconds.

## Decision (from user interview)

The user does **not** want `latest` tracking upstream on every run.
They want the antt pin to follow rattle `main` on a **weekly cadence**:
update to master only when more than a week has passed since the last
update. Per-commit freshness is not worth ~16 min of CI per run.

With a weekly cadence the existing binary cache is sufficient: the pin
stays fixed all week (cache hits on every run), and the weekly bump
pays exactly one cold build. A cargo-level cache
(`Swatinem/rust-cache`) is **not** needed — revisit only if weekly cold
builds become painful.

## Goal

1. `push`/`pull_request`/`workflow_dispatch` e2e runs test only the
   pinned antt ref → binary cache hits, e2e jobs drop to ~1 min.
2. A scheduled (weekly) mechanism advances the pinned rattle SHA to
   current `main` when upstream moved and ≥7 days elapsed since the last
   bump — surfacing upstream breakage once a week, not per commit.

## Proposed implementation

1. **Split the antt matrix by event.** Keep one `e2e` job but gate the
   legs: `pinned` always runs; `latest` runs only on `schedule` and
   `workflow_dispatch` (e.g. `if:` on the matrix leg via job-level
   `strategy` + step conditions, or two jobs sharing the checkout
   steps). Alternatively drop `latest` entirely once the weekly bumper
   exists — the bumper's run *is* the latest check.
2. **Weekly bumper.** Add `schedule: cron` (e.g. Mondays) to the
   workflow — or a small separate workflow — that:
   - resolves `anthropics/rattle` `main` HEAD;
   - compares it to the pinned SHA in `tests.yml`;
   - if different **and** the pin is ≥7 days old (read the pin's commit
     date via `git log -1 --format=%cI` on the rattle checkout, or track
     last-bump date in the workflow), updates the `ref:` in
     `tests.yml` on a branch and opens a **pull request** — user
     decision: the PR is opened **unconditionally** whenever upstream
     moved and the pin is stale, regardless of whether the new antt
     passes CI. The PR's own CI run exercises the new pin; the user
     reads the result and decides whether to merge the bump;
   - the user is **always notified** when the PR opens (GitHub PR
     notification — see below); a red CI on the PR is information for
     the merge decision, not a blocker for opening it.
3. **Keep the binary cache as-is** (`annt-bin-v1-…-rattle-<SHA>`).
   Optionally bump the cache version prefix when the workflow changes
   shape so stale entries age out naturally (not required).
4. **Notification.** When the bumper opens the PR, the user must find
   out without polling. Baseline: GitHub already notifies watchers of
   the repo (email/web) on new PRs — ensure the user watches
   `joaduo/pyantt` (and `blue-director-ci/pyantt` while validating).
   Optional stretch: have the bumper PR body state plainly "weekly antt
   pin bump — CI running" so the notification is self-explanatory. No
   custom desktop/phone notification channel exists in the secretary
   tool surface today; if the user wants one later it is a separate
   piece of work.

## Constraints

- Never restore a stale/wrong `antt` binary: the cache key must keep
  tracking the resolved rattle SHA.
- Keep the dangling-symlink guard.
- The weekly bumper must not bump more often than weekly even if cron
  fires early — enforce the ≥7-day check inside the job.
- Bumper credentials: use the default `GITHUB_TOKEN` (needs
  `contents: write` + `pull-requests: write` on that job only);
  validate on `blue-director-ci/pyantt` first.
- Do not push to canonical or GitHub origin from the agent; CI
  validation happens on `blue-director-ci/pyantt` via `gh run`.
- All artifacts in English.

## Done when

- A `push`/`PR` run shows e2e jobs completing in ~1–2 min (cache hit)
  with only the pinned leg.
- The weekly schedule (or a manual `workflow_dispatch` simulating it)
  opens a pin-bump PR whenever upstream moved and the pin is ≥7 days
  old — green or red CI — and stays silent when the pin is fresh.
- The PR notification reaches the user via GitHub (repo watched).
- Step durations from at least two CI runs are reported.

## Status — completed 2026-12-29

All "done when" items verified on blue-director-ci/pyantt:

- e2e legs on pinned binary: **41–69 s** per leg (runs 52417984230,
  52420587432); whole push run ~1.5 min on a cache hit.
- Bumper silent path verified (run 52414282971: "pin already tracks
  upstream main — nothing to do", 14 s).
- Bumper full path verified on a stale-pin scratch branch: ran e2e
  against upstream main (**success**) and opened PR #1
  ("ci: bump pinned rattle commit to 3237c149") unconditionally.
- >=7-day gate: reads `date=` from `.github/antt-pin`.

Deviations from the proposed implementation, found by CI validation:

- **Pin lives in `.github/antt-pin`, not in tests.yml.** GITHUB_TOKEN
  cannot push commits touching `.github/workflows/` at all — the
  `workflows` scope exists but is not a valid job-permissions key.
- **Single `antt` build job + run artifact** (user feedback mid-turn):
  previously all 4 e2e legs cargo-built in parallel on a cache miss;
  legs now download the artifact and check out only the runtime
  sparse set. Producer job skips rattle checkout on a cache hit (10 s).
- **Repo setting required**: "Allow GitHub Actions to create and
  approve pull requests" must be ON (Settings → Actions → Workflow
  permissions) — `pull-requests: write` alone is not enough. Enabled
  on blue-director-ci/pyantt; must be enabled on joaduo/pyantt too.
- Bumper `build-antt` composite extracted to
  `.github/actions/build-antt` (shared by tests.yml + bumper).
