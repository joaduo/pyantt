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
# Usage: scripts/release.sh vX.Y.Z
#        scripts/release.sh --help
set -euo pipefail
cd "$(dirname "$0")/.."

die() { echo "error: $*" >&2; exit 1; }

usage() {
  cat <<'EOF'
Usage: scripts/release.sh <version>

Cut a stable release of pyantt:

  scripts/release.sh v0.2.0

What it does, in order:
  1. Validates the version (semver, vX.Y.Z) and preconditions (clean
     tracked tree, git available, a GitHub remote or GH_REPO, tag not
     already used, version actually changing).
  2. Sets __version__ in src/pyantt/__init__.py.
  3. Commits "Release X.Y.Z", creates the annotated tag vX.Y.Z, and
     pushes both the branch and the tag to the GitHub mirror.
  4. Creates a GitHub Release with auto-generated notes — only when an
     authenticated `gh` is available; PyPI publishing does not need it.

The tag push triggers .github/workflows/release.yml on the GitHub
mirror, which builds the stable artifacts (sdist + manylinux/macos
wheels) and publishes them to PyPI via OIDC trusted publishing — no
stored tokens. A tag never publishes pyantt-rolling: the rolling lane
stays on the weekly/manual package.yml builds.

GitHub mirror resolution, in order:
  - GH_REMOTE: name of a configured remote to push to
  - a remote literally named "github"
  - any remote whose URL contains github.com
  - GH_REPO: "owner/repo" (pushed over https)

Requirements:
  - Clean working tree for tracked files (untracked files are fine)
  - git, and credentials that can push to the GitHub mirror

Examples:
  scripts/release.sh v0.2.0
  GH_REPO=owner/pyantt scripts/release.sh v0.2.0
  scripts/release.sh --help
EOF
}

case "${1:-}" in
  -h|--help|help) usage; exit 0 ;;
esac

VERSION="${1:-}"
if [ -z "$VERSION" ]; then
  usage >&2
  die "missing version — expected vX.Y.Z"
fi
[ "$#" -le 1 ] || die "unexpected argument: $2"

SEMVER="${VERSION#v}"
[[ "$SEMVER" =~ ^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?$ ]] \
  || die "'$VERSION' is not a valid semver — expected vX.Y.Z"
TAG="v$SEMVER"

command -v git >/dev/null || die "git not found"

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
  die "no GitHub mirror found — add a 'github' remote or set GH_REPO=owner/repo"
fi
OWNER_REPO="$(printf '%s' "$PUSH_URL" \
  | sed -E 's#^(ssh://git@|git@|https://)github\.com[:/]##; s#\.git$##')"
case "$OWNER_REPO" in
  */*) ;;
  *) die "could not derive owner/repo from $PUSH_URL" ;;
esac

if git rev-parse -q --verify "refs/tags/$TAG" >/dev/null; then
  die "tag $TAG already exists locally"
fi
if git ls-remote --tags "$PUSH_URL" "refs/tags/$TAG" | grep -q .; then
  die "tag $TAG already exists on the GitHub mirror"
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

if command -v gh >/dev/null 2>&1 && gh auth status >/dev/null 2>&1; then
  gh release create "$TAG" --repo "$OWNER_REPO" --verify-tag --generate-notes --title "$TAG"
else
  echo ">> gh not available or not authenticated — skipping the GitHub"
  echo "   Release (PyPI publishing does not need it)"
fi

echo
echo ">> released $TAG — the tag push triggered release.yml:"
echo "   https://github.com/$OWNER_REPO/actions/workflows/release.yml"
