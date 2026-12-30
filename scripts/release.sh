#!/usr/bin/env bash
#
# Cut a pyantt release:
#   bump __version__ -> commit -> annotated tag -> push to the GitHub mirror
#
# The canonical remote is the local gitserver; this script pushes only to
# the GitHub mirror. The tag push triggers .github/workflows/release.yml,
# which builds the stable artifacts and publishes them to PyPI via OIDC
# trusted publishing (no stored tokens).
#
# Usage: scripts/release.sh vX.Y.Z [--runner] [--clean]
#        scripts/release.sh --clean
#        scripts/release.sh --help
set -euo pipefail
cd "$(dirname "$0")/.."
REPO_ROOT="$PWD"

die() { echo "error: $*" >&2; exit 1; }

usage() {
  cat <<'EOF'
Usage: scripts/release.sh <version> [--runner] [--clean]
       scripts/release.sh --clean

Cut a stable release of pyantt:

  scripts/release.sh v0.2.0
  scripts/release.sh v0.2.0 --runner
  scripts/release.sh v0.2.0 --runner --clean

What it does, in order:
  1. Validates the version (semver, vX.Y.Z) and preconditions (clean
     tracked tree, git available, a GitHub remote or GH_REPO, tag not
     already used, version actually changing).
  2. With --runner: provisions a self-hosted Actions runner under
     temp/actions-runner if needed (downloads actions-runner-osx-arm64,
     registers it via gh), starts ./run.sh under caffeinate, and waits
     for it to report online. The macOS wheel job in package.yml runs
     on that runner — GitHub-hosted macOS runners are not used.
  3. Sets __version__ in src/pyantt/__init__.py.
  4. Commits "Release X.Y.Z", creates the annotated tag vX.Y.Z, and
     pushes both the branch and the tag to the GitHub mirror.
  5. Creates a GitHub Release with auto-generated notes — only when an
     authenticated `gh` is available; PyPI publishing does not need it.
  6. With --runner: waits for the release.yml run on the tag to
     complete, then stops the runner process. The GitHub-side
     registration stays (the runner shows Offline until the next
     --runner run reuses it).
  7. With --clean: stops any runner process, deregisters it
     (config.sh remove) and deletes the runner dir entirely.
     `--clean` alone (no version) performs just this teardown.

The tag push triggers .github/workflows/release.yml on the GitHub
mirror, which builds the stable artifacts (sdist + manylinux/macos
wheels) and publishes them to PyPI via OIDC trusted publishing — no
stored tokens. A tag never publishes pyantt-rolling: the rolling lane
stays on the weekly/manual package.yml builds.

Runner notes:
  - Runner dir: ${PYANTT_RUNNER_DIR:-<repo>/temp/actions-runner} —
    gitignored scratch space; override with PYANTT_RUNNER_DIR.
  - --runner requires an authenticated gh CLI, curl, and a macOS arm64
    host. Without it the release proceeds as before.
  - If the runner is offline when the tag is pushed, the macOS wheel
    job queues on GitHub until a runner connects.

GitHub mirror resolution, in order:
  - GH_REMOTE: name of a configured remote to push to
  - a remote literally named "github"
  - any remote whose URL contains github.com
  - GH_REPO: "owner/repo" (pushed over https)

Requirements:
  - Clean working tree for tracked files (untracked files are fine)
  - git, and credentials that can push to the GitHub mirror
  - for --runner: gh (authenticated), curl, macOS arm64

Examples:
  scripts/release.sh v0.2.0
  scripts/release.sh v0.2.0 --runner
  scripts/release.sh v0.2.0 --runner --clean
  scripts/release.sh --clean
  GH_REPO=owner/pyantt scripts/release.sh v0.2.0
  scripts/release.sh --help
EOF
}

VERSION=""
RUNNER=0
CLEAN=0
for arg in "$@"; do
  case "$arg" in
    --runner) RUNNER=1 ;;
    --clean)  CLEAN=1 ;;
    -h|--help|help) usage; exit 0 ;;
    --*) die "unknown flag: $arg" ;;
    *)
      if [ -n "$VERSION" ]; then die "unexpected argument: $arg"; fi
      VERSION="$arg" ;;
  esac
done

RUNNER_DIR="${PYANTT_RUNNER_DIR:-$REPO_ROOT/temp/actions-runner}"
RUNNER_PID=""
RUNNER_STARTED=0
PUSHED=0

command -v git >/dev/null || die "git not found"

# Resolve the GitHub mirror into REMOTE / PUSH_URL / OWNER_REPO.
# Returns 1 (no die) so --clean can run best-effort without a remote.
resolve_push_target() {
  REMOTE="${GH_REMOTE:-}"
  if [ -z "$REMOTE" ]; then
    if git remote | grep -qx github; then
      REMOTE=github
    else
      for r in $(git remote); do
        case "$(git remote get-url "$r")" in
          *github.com*) REMOTE="$r"; break ;;
        esac
      done
    fi
  fi

  if [ -n "$REMOTE" ]; then
    PUSH_URL="$(git remote get-url "$REMOTE")"
  elif [ -n "${GH_REPO:-}" ]; then
    PUSH_URL="https://github.com/$GH_REPO.git"
  else
    return 1
  fi
  OWNER_REPO="$(printf '%s' "$PUSH_URL" \
    | sed -E 's#^(ssh://git@|git@|https://)github\.com[:/]##; s#\.git$##')"
  case "$OWNER_REPO" in
    */*) ;;
    *) return 1 ;;
  esac
}

runner_status() {
  gh api "repos/$OWNER_REPO/actions/runners" \
    --jq '[.runners[] | select(.name == "pyantt-mac") | .status] | max // "none"' \
    2>/dev/null || echo err
}

provision_runner() {
  if [ -x "$RUNNER_DIR/run.sh" ]; then
    echo ">> runner already provisioned at $RUNNER_DIR"
    return 0
  fi
  [ "$(uname -s)" = Darwin ] && [ "$(uname -m)" = arm64 ] \
    || die "--runner supports a macOS arm64 host (this is $(uname -sm))"
  command -v gh >/dev/null && gh auth status >/dev/null 2>&1 \
    || die "--runner needs an authenticated gh CLI"
  command -v curl >/dev/null || die "--runner needs curl"

  echo ">> provisioning self-hosted runner in $RUNNER_DIR"
  mkdir -p "$RUNNER_DIR"
  local rtag rver token
  rtag="$(gh api repos/actions/runner/releases/latest --jq .tag_name)" \
    || die "could not resolve the latest actions/runner release"
  rver="${rtag#v}"
  curl -fsSL \
    "https://github.com/actions/runner/releases/download/$rtag/actions-runner-osx-arm64-$rver.tar.gz" \
    -o "$RUNNER_DIR/runner.tar.gz" \
    || die "runner download failed"
  tar -xzf "$RUNNER_DIR/runner.tar.gz" -C "$RUNNER_DIR" \
    || die "runner archive did not extract"
  rm -f "$RUNNER_DIR/runner.tar.gz"

  token="$(gh api -X POST "repos/$OWNER_REPO/actions/runners/registration-token" --jq .token)" \
    || die "could not get a runner registration token"
  (cd "$RUNNER_DIR" && ./config.sh \
      --url "https://github.com/$OWNER_REPO" \
      --token "$token" \
      --name pyantt-mac \
      --labels pyantt-mac \
      --work _work \
      --unattended --replace) || die "runner config.sh failed"
  [ -x "$RUNNER_DIR/run.sh" ] || die "runner provisioning incomplete"
}

start_runner() {
  if pgrep -f "$RUNNER_DIR/bin/Runner.Listener" >/dev/null 2>&1; then
    echo ">> runner already running"
    return 0
  fi
  RUNNER_STARTED=1
  (cd "$RUNNER_DIR" && exec caffeinate -dims "$RUNNER_DIR/run.sh" > runner.log 2>&1) &
  RUNNER_PID=$!
  echo ">> runner starting (pid $RUNNER_PID, log: $RUNNER_DIR/runner.log)"
}

wait_runner_online() {
  local deadline=$((SECONDS + 90)) status
  while [ "$SECONDS" -lt "$deadline" ]; do
    status="$(runner_status)"
    if [ "$status" = online ]; then
      echo ">> runner online"
      return 0
    fi
    sleep 5
  done
  echo ">> warning: runner not online after 90s — release jobs will queue until it connects" >&2
}

wait_release_run() {
  if ! command -v gh >/dev/null || ! gh auth status >/dev/null 2>&1; then
    echo ">> note: gh unavailable — cannot watch release.yml"
    return 0
  fi
  local deadline=$((SECONDS + 3600)) sha run_id status
  sha="$(git rev-parse "$TAG^{commit}")" || return 0
  echo ">> waiting for release.yml on $OWNER_REPO (timeout 60 min)"
  while [ "$SECONDS" -lt "$deadline" ]; do
    run_id="$(gh run list --repo "$OWNER_REPO" --workflow release.yml \
      --limit 15 --json databaseId,headSha,headBranch \
      --jq "[.[] | select(.headSha == \"$sha\" or .headBranch == \"$TAG\")] | .[0].databaseId // empty" \
      2>/dev/null)" || run_id=""
    if [ -n "$run_id" ]; then
      status="$(gh run view "$run_id" --repo "$OWNER_REPO" \
        --json status,conclusion \
        --jq '.status + " " + (.conclusion // "")' 2>/dev/null)" || status=""
      case "$status" in
        completed*) echo ">> release.yml finished: $status"; return 0 ;;
      esac
    fi
    sleep 30
  done
  echo ">> warning: timed out waiting for release.yml — see https://github.com/$OWNER_REPO/actions" >&2
}

stop_runner() {
  [ "$RUNNER_STARTED" = 1 ] || return 0
  kill "$RUNNER_PID" 2>/dev/null || true
  sleep 2
  # sweep any listener/worker/wrapper still alive under this runner dir
  pkill -f "$RUNNER_DIR" 2>/dev/null || true
  sleep 1
  if pgrep -f "$RUNNER_DIR" >/dev/null 2>&1; then
    echo ">> warning: runner processes may still be alive — check $RUNNER_DIR/runner.log" >&2
  else
    echo ">> runner stopped"
  fi
}

clean_runner_dir() {
  if [ ! -d "$RUNNER_DIR" ]; then
    echo ">> nothing to clean ($RUNNER_DIR absent)"
    return 0
  fi
  # take down any running instance of this runner first
  pkill -f "$RUNNER_DIR" 2>/dev/null || true
  sleep 1
  if [ -f "$RUNNER_DIR/.runner" ]; then
    if command -v gh >/dev/null && gh auth status >/dev/null 2>&1 \
       && [ -n "${OWNER_REPO:-}" ]; then
      local token
      token="$(gh api -X POST "repos/$OWNER_REPO/actions/runners/remove-token" --jq .token 2>/dev/null)" || token=""
      if [ -n "$token" ]; then
        (cd "$RUNNER_DIR" && ./config.sh remove --token "$token" >/dev/null 2>&1) \
          || echo ">> warning: runner deregistration failed — remove 'pyantt-mac' in repo Settings → Runners" >&2
      else
        echo ">> warning: no remove-token — deregister 'pyantt-mac' in repo Settings → Runners" >&2
      fi
    else
      echo ">> warning: could not deregister — remove 'pyantt-mac' in repo Settings → Runners" >&2
    fi
  fi
  rm -rf "$RUNNER_DIR"
  echo ">> removed $RUNNER_DIR"
}

# On failure before the push, don't leave our runner process behind.
# After the push the tag already triggered release.yml — the runner is
# still needed, so leave it up and say so instead of killing it.
on_exit() {
  rc=$?
  if [ "$rc" -ne 0 ] && [ "$RUNNER_STARTED" = 1 ]; then
    if [ "$PUSHED" = 1 ]; then
      echo ">> release pushed but script failed — leaving the runner up;" >&2
      echo "   stop it with: pkill -f '$RUNNER_DIR' (or rerun --clean)" >&2
    else
      echo ">> release failed — stopping runner" >&2
      stop_runner >/dev/null 2>&1 || true
    fi
  fi
}
trap on_exit EXIT

# --- argument handling -------------------------------------------------
if [ -z "$VERSION" ]; then
  if [ "$CLEAN" != 1 ]; then
    usage >&2
    die "missing version — expected vX.Y.Z"
  fi
  # cleanup-only mode: best-effort deregister, then delete the dir
  resolve_push_target || true
  clean_runner_dir
  exit 0
fi

SEMVER="${VERSION#v}"
[[ "$SEMVER" =~ ^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?$ ]] \
  || die "'$VERSION' is not a valid semver — expected vX.Y.Z"
TAG="v$SEMVER"

BRANCH="$(git branch --show-current)"
[ -n "$BRANCH" ] || die "detached HEAD — check out a branch first"

if [ -n "$(git status --porcelain | grep -v '^??')" ]; then
  die "uncommitted changes to tracked files — commit or stash first"
fi

VERSION_FILE=src/pyantt/__init__.py
[ -f "$VERSION_FILE" ] || die "$VERSION_FILE not found"
CURRENT="$(sed -nE 's/^__version__ = "([^"]+)"/\1/p' "$VERSION_FILE")"
[ -n "$CURRENT" ] || die "no __version__ found in $VERSION_FILE"
[ "$SEMVER" != "$CURRENT" ] || die "__version__ is already $CURRENT — nothing to release"

resolve_push_target \
  || die "no GitHub mirror found — add a 'github' remote or set GH_REPO=owner/repo"

if git rev-parse -q --verify "refs/tags/$TAG" >/dev/null; then
  die "tag $TAG already exists locally"
fi
if git ls-remote --tags "$PUSH_URL" "refs/tags/$TAG" | grep -q .; then
  die "tag $TAG already exists on the GitHub mirror"
fi

if [ "$RUNNER" = 1 ]; then
  provision_runner
  start_runner
  wait_runner_online
fi

echo ">> releasing $TAG on branch $BRANCH (GitHub: $OWNER_REPO via $PUSH_URL)"
echo ">> bumping __version__ $CURRENT -> $SEMVER"

sed -i.bak -E "s/^__version__ = \"[^\"]+\"/__version__ = \"$SEMVER\"/" "$VERSION_FILE"
rm -f "$VERSION_FILE.bak"
grep -q "^__version__ = \"$SEMVER\"" "$VERSION_FILE" \
  || die "version bump failed — $VERSION_FILE unchanged"

git add "$VERSION_FILE"
git commit -m "Release $SEMVER"
git tag -a "$TAG" -m "Release $TAG"

git push "$PUSH_URL" "HEAD:refs/heads/$BRANCH"
git push "$PUSH_URL" "refs/tags/$TAG"
PUSHED=1

if command -v gh >/dev/null 2>&1 && gh auth status >/dev/null 2>&1; then
  gh release create "$TAG" --repo "$OWNER_REPO" --verify-tag --generate-notes --title "$TAG"
else
  echo ">> gh not available or not authenticated — skipping the GitHub"
  echo "   Release (PyPI publishing does not need it)"
fi

if [ "$RUNNER" = 1 ]; then
  wait_release_run
  stop_runner
fi
if [ "$CLEAN" = 1 ]; then
  clean_runner_dir
fi

echo
echo ">> released $TAG — the tag push triggered release.yml:"
echo "   https://github.com/$OWNER_REPO/actions/workflows/release.yml"
