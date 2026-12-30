#!/usr/bin/env bash
#
# Build the macOS arm64 pyantt-binary payload wheel locally and publish
# it to PyPI — the manual counterpart of package.yml's binary-macos
# job. Use it when GitHub-hosted macOS runners have no capacity and the
# self-hosted runner (--local-runner) isn't wanted either: the wheel is
# *added* to an already-published version (PyPI accepts new filenames
# on existing versions), so it can also rescue a release that went out
# without the macOS payload.
#
# The payload wheel contains only pyantt/_native/bin/antt — it pairs
# with the py3-none-any pyantt wheel (code + AnTT libs) that release.yml
# already published, giving `pip install pyantt[binary]` a working
# `pyantt check` on macOS arm64.
#
# What it does, in order:
#   1. Resolves the antt ref from .github/antt-pin and reuses an
#      existing temp/dist-macos/pyantt_binary-<version>-*.whl when
#      present; otherwise fetches anthropics/rattle (sparse checkout,
#      same path set as CI), builds antt with the pinned nightly
#      toolchain (cargo's target/ cache makes rebuilds incremental),
#      and packages the binary via scripts/build_pybinary.py
#      (py3-none-macosx_11_0_arm64).
#   2. With --upload, publishes to PyPI via `uv publish` — needs a PyPI
#      API token with access to the pyantt-binary project (OIDC
#      trusted publishing only works inside GitHub Actions); taken
#      from UV_PUBLISH_TOKEN or prompted for interactively — and
#      attaches the wheel to the GitHub Release when one exists.
#
# Usage: scripts/release-macos-local.sh vX.Y.Z [--upload]
#        scripts/release-macos-local.sh --clean-wheel [--clean-antt-cargo] [vX.Y.Z]
#        scripts/release-macos-local.sh --help
#
# Without --upload the script only builds (or reuses) the wheel.
# --clean-wheel wipes temp/dist-macos; --clean-antt-cargo wipes the
# rattle cargo target/. Both also work standalone as a reset.
#
# Env:
#   PYANTT_RATTLE_DIR   rattle checkout location
#                       (default: ~/src/rattle-stable)
#   PYANTT_RATTLE_SYNC_DIR  bare repo for scripts/sync_rattle_fork.sh
#                       (default: <repo>/temp/rattle-fork-sync.git)
#   UV_PUBLISH_TOKEN    PyPI API token for pyantt-binary — with --upload;
#                       prompted interactively when unset on a TTY
set -euo pipefail
cd "$(dirname "$0")/.."
REPO_ROOT="$PWD"
source "$REPO_ROOT/scripts/release-common.sh"

RATTLE_DIR="${PYANTT_RATTLE_DIR:-$HOME/src/rattle-stable}"
DIST_DIR="$REPO_ROOT/temp/dist-macos"
WHEEL_TAG="py3-none-macosx_11_0_arm64"

VERSION_ARG=""
DIST_VERSION=""
UPLOAD=0
CLEAN_WHEEL=0
CLEAN_ANTT=0

usage() {
  cat <<'EOF'
Usage: scripts/release-macos-local.sh vX.Y.Z [--upload]
       scripts/release-macos-local.sh --clean-wheel [--clean-antt-cargo] [vX.Y.Z]
       scripts/release-macos-local.sh --help

Build the macOS arm64 pyantt-binary payload wheel on this machine;
--upload also publishes it to PyPI. Without --upload the wheel is only
built (or reused). The antt source is the pinned .github/antt-pin sha
in ~/src/rattle-stable (override with PYANTT_RATTLE_DIR).

  scripts/release-macos-local.sh v0.2.0                  # build pyantt-binary 0.2.0 wheel
  scripts/release-macos-local.sh v0.2.0 --upload         # build (or reuse) + publish
  scripts/release-macos-local.sh --clean-wheel           # wipe temp/dist-macos
  scripts/release-macos-local.sh --clean-antt-cargo      # wipe ~/src/rattle-stable/antt/target

A wheel already in temp/dist-macos for the requested version is
reused as-is — no rattle fetch, no cargo build. __version__ must match
the requested version and the tree must be clean (the wheel records
the release's antt pin). The pyantt version must already exist on
PyPI — this script *adds* the macOS payload file to the pyantt-binary
project (sdist + pure wheel + Linux payload come from release.yml).
If the version is absent, the upload creates it with only the macOS
file — a warning is printed first.

Requirements: git, uv, python3, curl; cargo (rustup shim — the pinned
nightly comes from rattle/antt/rust-toolchain.toml) only when a build
is needed; for publishing, a PyPI API token for pyantt-binary
(UV_PUBLISH_TOKEN, or prompted for when unset on a TTY) and an
authenticated gh (GitHub Release attach is best-effort). macOS arm64
host.
EOF
}

while [ $# -gt 0 ]; do
  case "$1" in
    --upload) UPLOAD=1 ;;
    --clean-wheel) CLEAN_WHEEL=1 ;;
    --clean-antt-cargo) CLEAN_ANTT=1 ;;
    -h|--help|help) usage; exit 0 ;;
    --*) die "unknown flag: $1" ;;
    *)
      [ -z "$VERSION_ARG" ] || die "unexpected argument: $1"
      VERSION_ARG="$1" ;;
  esac
  shift
done

# --- clean flags (also standalone resets) ------------------------------
if [ "$CLEAN_WHEEL" = 1 ]; then
  if [ -d "$DIST_DIR" ]; then
    rm -rf "$DIST_DIR"
    echo ">> removed $DIST_DIR"
  else
    echo ">> $DIST_DIR does not exist — nothing to clean"
  fi
fi
if [ "$CLEAN_ANTT" = 1 ]; then
  if [ -d "$RATTLE_DIR/antt/target" ]; then
    rm -rf "$RATTLE_DIR/antt/target"
    echo ">> removed $RATTLE_DIR/antt/target (cargo cache)"
  else
    echo ">> no cargo target under $RATTLE_DIR — nothing to clean"
  fi
fi
# Cleans with no build/upload intent are a standalone reset.
if [ $((CLEAN_WHEEL + CLEAN_ANTT)) -gt 0 ] && [ -z "$VERSION_ARG" ] && [ "$UPLOAD" = 0 ]; then
  echo ">> done — clean only"
  exit 0
fi

if [ "$UPLOAD" = 1 ] && [ -z "${UV_PUBLISH_TOKEN:-}" ]; then
  if [ -t 0 ]; then
    echo ">> UV_PUBLISH_TOKEN is not set." >&2
    echo "   Create a PyPI API token with access to pyantt-binary" >&2
    echo "   (pypi.org → Account → API tokens) and paste it below —" >&2
    echo "   input is hidden." >&2
    printf "   Token: " >&2
    if ! read -rs UV_PUBLISH_TOKEN; then
      echo >&2
      die "no token read — aborted"
    fi
    echo >&2
    UV_PUBLISH_TOKEN="${UV_PUBLISH_TOKEN//[[:space:]]/}"
    [ -n "$UV_PUBLISH_TOKEN" ] || die "empty token — aborted"
    export UV_PUBLISH_TOKEN
  else
    die "UV_PUBLISH_TOKEN is not set and stdin is not a TTY — export it, or run interactively to be prompted"
  fi
fi

command -v git >/dev/null || die "git not found"
command -v uv >/dev/null || die "uv not found"
command -v python3 >/dev/null || die "python3 not found"
command -v curl >/dev/null || die "curl not found"
[ "$(uname -s)" = Darwin ] && [ "$(uname -m)" = arm64 ] \
  || die "this script builds the macOS arm64 payload — run it on Apple Silicon (this is $(uname -sm))"

VERSION_FILE=src/pyantt/__init__.py
[ -f "$VERSION_FILE" ] || die "$VERSION_FILE not found"
BASE_VERSION="$(sed -nE 's/^__version__ = "([^"]+)"/\1/p' "$VERSION_FILE")"
[ -n "$BASE_VERSION" ] || die "no __version__ found in $VERSION_FILE"

[ -n "$VERSION_ARG" ] || die "a version is required — vX.Y.Z"
SEMVER="${VERSION_ARG#v}"
[[ "$SEMVER" =~ ^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?$ ]] \
  || die "'$VERSION_ARG' is not a valid semver — expected vX.Y.Z"
TAG="v$SEMVER"
DIST_VERSION="$SEMVER"
DIST_NAME="pyantt-binary"

echo ">> dist=$DIST_NAME version=$DIST_VERSION"

# --- reuse an already-built wheel --------------------------------------
shopt -s nullglob
WHEEL_MATCHES=("$DIST_DIR"/pyantt_binary-${DIST_VERSION}-*.whl)
shopt -u nullglob

if [ ${#WHEEL_MATCHES[@]} -gt 0 ]; then
  WHEEL="${WHEEL_MATCHES[0]}"
  [ ${#WHEEL_MATCHES[@]} -eq 1 ] \
    || echo ">> warning: ${#WHEEL_MATCHES[@]} wheels match — using $(basename "$WHEEL")" >&2
  echo ">> reusing $(basename "$WHEEL") — skipping rattle/cargo/wheel build"
else
  # --- build path -------------------------------------------------------
  command -v cargo >/dev/null \
    || die "cargo not found — install rustup (only needed to build antt)"

  # The payload records the release's antt pin — it must be built from
  # the released tree.
  [ "$BASE_VERSION" = "$SEMVER" ] \
    || die "__version__ is $BASE_VERSION but the wheel is for $SEMVER — check out the release commit first"
  if [ -n "$(git status --porcelain | grep -v '^??')" ]; then
    die "uncommitted changes to tracked files — the wheel must be built from a clean tree"
  fi
  git rev-parse -q --verify "refs/tags/$TAG" >/dev/null \
    || echo ">> warning: tag $TAG not found locally — is $SEMVER actually released?" >&2
  ANTT_SHA="$(sed -nE 's/^sha=([0-9a-f]{40})/\1/p' .github/antt-pin)"
  [ -n "$ANTT_SHA" ] || die "no sha= in .github/antt-pin"
  echo ">> building antt@$ANTT_SHA"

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

  # --- package the payload wheel ----------------------------------------
  rm -rf "$DIST_DIR"
  mkdir -p "$DIST_DIR"
  uv run --no-project --python 3.12 python scripts/build_pybinary.py \
    --antt-bin "$RATTLE_DIR/antt/target/release/antt" \
    --version "$DIST_VERSION" \
    --tag "$WHEEL_TAG" \
    --out "$DIST_DIR"
  ls -la "$DIST_DIR"

  WHEEL="$(ls "$DIST_DIR"/*.whl)"
fi
WHEEL_NAME="$(basename "$WHEEL")"

# --- publish -------------------------------------------------------------
if [ "$UPLOAD" = 0 ]; then
  echo ">> build only — rerun with --upload to publish $WHEEL_NAME"
elif curl -fsS "https://pypi.org/pypi/$DIST_NAME/$DIST_VERSION/json" 2>/dev/null \
     | python3 -c "import json,sys; print(''.join(f['filename']+'\n' for f in json.load(sys.stdin).get('urls',[])))" 2>/dev/null \
     | grep -qxF "$WHEEL_NAME"; then
  echo ">> $WHEEL_NAME is already on PyPI — nothing to upload"
else
  echo ">> warning: $DIST_NAME $DIST_VERSION does not exist on PyPI yet —" >&2
  echo "   this upload will create it with ONLY the macOS wheel." >&2
  # Publish only this wheel — temp/dist-macos may hold stale artifacts
  # from earlier runs that must not be re-uploaded.
  uv publish "$WHEEL"
fi

# Attach to the GitHub Release when one exists.
if [ "$UPLOAD" = 1 ] \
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
