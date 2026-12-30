#!/usr/bin/env bash
#
# Build the macOS arm64 wheel locally and publish it to PyPI — the
# manual counterpart of package.yml's wheels-macos job. Use it when
# GitHub-hosted macOS runners have no capacity and the self-hosted
# runner (--local-runner) isn't wanted either: the wheel is *added* to
# an already-published version (PyPI accepts new filenames on existing
# versions), so it can also rescue a release that went out without the
# macOS file.
#
# What it does, in order:
#   1. Resolves the antt ref — stable: .github/antt-pin; rolling:
#      rattle main HEAD.
#   2. Fetches anthropics/rattle into temp/rattle (sparse checkout,
#      same path set as CI) and builds antt with the pinned nightly
#      toolchain. cargo's target/ cache makes rebuilds incremental.
#   3. Stages the _native payload via scripts/stage_native.py.
#   4. Builds the wheel (PYANTT_NATIVE_DIR + macosx_11_0_arm64 tag).
#   5. Publishes to PyPI with `uv publish` — needs UV_PUBLISH_TOKEN
#      (OIDC trusted publishing only works inside GitHub Actions).
#   6. Attaches the wheel to the GitHub Release when one exists.
#
# Usage: scripts/release-macos-local.sh vX.Y.Z [--no-upload]
#        scripts/release-macos-local.sh --rolling [--version VER] [--no-upload]
#        scripts/release-macos-local.sh --help
#
# Env:
#   PYANTT_RATTLE_DIR   rattle checkout location
#                       (default: <repo>/temp/rattle, gitignored)
#   UV_PUBLISH_TOKEN    PyPI API token — required unless --no-upload
set -euo pipefail
cd "$(dirname "$0")/.."
REPO_ROOT="$PWD"
source "$REPO_ROOT/scripts/release-common.sh"

# Two dedicated rattle checkouts live under ~/src — one per channel —
# so each keeps its own cargo target/ cache: rattle-stable stays at the
# pinned sha forever, rattle-rolling tracks main. PYANTT_RATTLE_DIR
# overrides whichever one this run needs.
NATIVE_DIR="$REPO_ROOT/temp/_native_macos"
DIST_DIR="$REPO_ROOT/temp/dist-macos"
WHEEL_TAG="py3-none-macosx_11_0_arm64"

CHANNEL="stable"
VERSION_ARG=""
DIST_VERSION=""
NO_UPLOAD=0

usage() {
  cat <<'EOF'
Usage: scripts/release-macos-local.sh vX.Y.Z [--channel stable] [--no-upload]
       scripts/release-macos-local.sh --channel rolling [--version VER] [--no-upload]
       scripts/release-macos-local.sh --help

Build the macOS arm64 wheel on this machine and publish it to PyPI.
--channel picks the antt source: stable (default) uses the pinned
.github/antt-pin sha in ~/src/rattle-stable; rolling tracks rattle
main in ~/src/rattle-rolling.

  scripts/release-macos-local.sh v0.2.0                     # pyantt 0.2.0, stable antt
  scripts/release-macos-local.sh --channel rolling          # pyantt-rolling <base>.post<today>
  scripts/release-macos-local.sh v0.2.0 --no-upload         # build only, no publish

The version must already exist on PyPI for stable releases — this
script *adds* the macOS wheel file to it (sdist + Linux wheels come
from release.yml). If the version is absent, the upload creates it
with only the macOS file — a warning is printed first.

Requirements: git, cargo (rustup shim — the pinned nightly comes from
rattle/antt/rust-toolchain.toml), uv, python3, curl; for publishing,
UV_PUBLISH_TOKEN and an authenticated gh (GitHub Release attach is
best-effort). macOS arm64 host.

Env: PYANTT_RATTLE_DIR overrides the rattle checkout for this run
(defaults: ~/src/rattle-stable, ~/src/rattle-rolling).
EOF
}

while [ $# -gt 0 ]; do
  case "$1" in
    --channel)
      [ $# -ge 2 ] || die "--channel needs a value (stable|rolling)"
      CHANNEL="$2"; shift ;;
    --channel=*) CHANNEL="${1#--channel=}" ;;
    --rolling) CHANNEL="rolling" ;;  # shorthand for --channel rolling
    --version)
      [ $# -ge 2 ] || die "--version needs a value"
      DIST_VERSION="$2"; shift ;;
    --version=*) DIST_VERSION="${1#--version=}" ;;
    --no-upload) NO_UPLOAD=1 ;;
    -h|--help|help) usage; exit 0 ;;
    --*) die "unknown flag: $1" ;;
    *)
      [ -z "$VERSION_ARG" ] || die "unexpected argument: $1"
      VERSION_ARG="$1" ;;
  esac
  shift
done

case "$CHANNEL" in
  stable|rolling) ;;
  *) die "--channel must be stable or rolling (got '$CHANNEL')" ;;
esac

if [ -n "${PYANTT_RATTLE_DIR:-}" ]; then
  RATTLE_DIR="$PYANTT_RATTLE_DIR"
else
  RATTLE_DIR="$HOME/src/rattle-$CHANNEL"
fi

command -v git >/dev/null || die "git not found"
command -v cargo >/dev/null || die "cargo not found — install rustup"
command -v uv >/dev/null || die "uv not found"
command -v python3 >/dev/null || die "python3 not found"
command -v curl >/dev/null || die "curl not found"
[ "$(uname -s)" = Darwin ] && [ "$(uname -m)" = arm64 ] \
  || die "this script builds the macOS arm64 wheel — run it on Apple Silicon (this is $(uname -sm))"
if [ "$NO_UPLOAD" = 0 ]; then
  [ -n "${UV_PUBLISH_TOKEN:-}" ] \
    || die "UV_PUBLISH_TOKEN is not set — create a PyPI API token (pypi.org → Account → API tokens) and export it, or pass --no-upload"
fi

VERSION_FILE=src/pyantt/__init__.py
[ -f "$VERSION_FILE" ] || die "$VERSION_FILE not found"
BASE_VERSION="$(sed -nE 's/^__version__ = "([^"]+)"/\1/p' "$VERSION_FILE")"
[ -n "$BASE_VERSION" ] || die "no __version__ found in $VERSION_FILE"

if [ "$CHANNEL" = stable ]; then
  [ -n "$VERSION_ARG" ] || die "stable needs a version — vX.Y.Z"
  SEMVER="${VERSION_ARG#v}"
  [[ "$SEMVER" =~ ^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?$ ]] \
    || die "'$VERSION_ARG' is not a valid semver — expected vX.Y.Z"
  TAG="v$SEMVER"
  [ -n "$DIST_VERSION" ] || DIST_VERSION="$SEMVER"
  # The wheel embeds the working tree — it must be the released code.
  [ "$BASE_VERSION" = "$SEMVER" ] \
    || die "__version__ is $BASE_VERSION but the wheel is for $SEMVER — check out the release commit first"
  if [ -n "$(git status --porcelain | grep -v '^??')" ]; then
    die "uncommitted changes to tracked files — the wheel must be built from a clean tree"
  fi
  git rev-parse -q --verify "refs/tags/$TAG" >/dev/null \
    || echo ">> warning: tag $TAG not found locally — is $SEMVER actually released?" >&2
  ANTT_SHA="$(sed -nE 's/^sha=([0-9a-f]{40})/\1/p' .github/antt-pin)"
  [ -n "$ANTT_SHA" ] || die "no sha= in .github/antt-pin"
  DIST_NAME="pyantt"
else
  [ -z "$VERSION_ARG" ] \
    || die "positional version is only for stable — use --version with --channel rolling"
  TODAY="$(date -u +%Y%m%d)"
  [ -n "$DIST_VERSION" ] || DIST_VERSION="${BASE_VERSION}.post${TODAY}"
  ANTT_SHA="$(git ls-remote https://github.com/anthropics/rattle.git refs/heads/main | cut -f1)"
  [ -n "$ANTT_SHA" ] || die "could not resolve rattle main HEAD"
  DIST_NAME="pyantt-rolling"
fi

[[ "$DIST_VERSION" =~ ^[0-9]+\.[0-9]+\.[0-9]+([.-][0-9A-Za-z.-]+)?$ ]] \
  || die "dist version '$DIST_VERSION' doesn't look like a release version"

echo ">> channel=$CHANNEL dist=$DIST_NAME version=$DIST_VERSION antt=$ANTT_SHA"

# --- rattle checkout + antt build -------------------------------------
RATTLE_SPARSE="/antt/Cargo.toml /antt/Cargo.lock /antt/rust-toolchain.toml /antt/crates /antt/kernels /antt/tools/agda2antt /antt/lib /antt/third_party /antt/port /rattle/logic/semantics /rattle/antt /rattle/third_party"

if [ ! -d "$RATTLE_DIR/.git" ]; then
  echo ">> cloning anthropics/rattle (sparse) into $RATTLE_DIR"
  mkdir -p "$RATTLE_DIR"
  git init -q "$RATTLE_DIR"
  git -C "$RATTLE_DIR" remote add origin https://github.com/anthropics/rattle.git
  git -C "$RATTLE_DIR" sparse-checkout init --no-cone
  git -C "$RATTLE_DIR" sparse-checkout set $RATTLE_SPARSE
else
  echo ">> reusing rattle checkout at $RATTLE_DIR"
fi

if [ "$(git -C "$RATTLE_DIR" rev-parse HEAD 2>/dev/null || true)" != "$ANTT_SHA" ] \
   || [ ! -x "$RATTLE_DIR/antt/target/release/antt" ]; then
  git -C "$RATTLE_DIR" fetch -q --depth 1 origin "$ANTT_SHA"
  git -C "$RATTLE_DIR" checkout -q FETCH_HEAD
  # Same guard as CI: a sparse checkout that misses a symlink target
  # fails much later with a cryptic cargo error.
  dangling="$(find -L "$RATTLE_DIR/antt" "$RATTLE_DIR/rattle" -type l -print 2>/dev/null || true)"
  if [ -n "$dangling" ]; then
    echo "$dangling" | while read -r l; do echo "  $l -> $(readlink "$l")"; done >&2
    die "sparse checkout left dangling symlinks"
  fi
  echo ">> building antt (cargo build --release --locked -p antt)"
  export PATH="$HOME/.cargo/bin:$PATH"
  (cd "$RATTLE_DIR/antt" && cargo build --release --locked -p antt)
else
  echo ">> antt@$ANTT_SHA already built — reusing"
fi

# --- stage payload + build wheel --------------------------------------
uv run --no-project --python 3.12 python scripts/stage_native.py \
  --from-rattle "$RATTLE_DIR" \
  --antt-bin "$RATTLE_DIR/antt/target/release/antt" \
  --sha "$ANTT_SHA" \
  --out "$NATIVE_DIR"

rm -rf "$DIST_DIR"
mkdir -p "$DIST_DIR"
export PYANTT_NATIVE_DIR="$NATIVE_DIR"
export PYANTT_WHEEL_TAG="$WHEEL_TAG"
export PYANTT_DIST_NAME="$DIST_NAME"
export PYANTT_VERSION="$DIST_VERSION"
uv build --wheel -o "$DIST_DIR"
ls -la "$DIST_DIR"

WHEEL="$(ls "$DIST_DIR"/*.whl)"
WHEEL_NAME="$(basename "$WHEEL")"

# --- publish -----------------------------------------------------------
if [ "$NO_UPLOAD" = 1 ]; then
  echo ">> --no-upload: skipping PyPI and GitHub Release"
elif curl -fsS "https://pypi.org/pypi/$DIST_NAME/$DIST_VERSION/json" 2>/dev/null \
     | python3 -c "import json,sys; print(''.join(f['filename']+'\n' for f in json.load(sys.stdin).get('urls',[])))" 2>/dev/null \
     | grep -qxF "$WHEEL_NAME"; then
  echo ">> $WHEEL_NAME is already on PyPI — nothing to upload"
else
  if ! curl -fsS "https://pypi.org/pypi/$DIST_NAME/$DIST_VERSION/json" >/dev/null 2>&1; then
    echo ">> warning: $DIST_NAME $DIST_VERSION does not exist on PyPI yet —" >&2
    echo "   this upload will create it with ONLY the macOS wheel." >&2
  fi
  uv publish "$DIST_DIR"
fi

# Attach to the GitHub Release when one exists (stable tags only).
if [ "$CHANNEL" = stable ] && [ "$NO_UPLOAD" = 0 ] \
   && command -v gh >/dev/null && gh auth status >/dev/null 2>&1; then
  resolve_push_target || true
  if [ -n "${OWNER_REPO:-}" ] \
     && gh release view "$TAG" --repo "$OWNER_REPO" >/dev/null 2>&1; then
    gh release upload "$TAG" "$WHEEL" --clobber --repo "$OWNER_REPO" \
      && echo ">> attached $WHEEL_NAME to https://github.com/$OWNER_REPO/releases/tag/$TAG" \
      || echo ">> warning: gh release upload failed" >&2
  fi
fi

echo
echo ">> done — $WHEEL_NAME"
echo "   dist dir: $DIST_DIR (gitignored)"
