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
#   1. Resolves the channel — stable: .github/antt-pin in
#      ~/src/rattle-stable; rolling: rattle main HEAD in
#      ~/src/rattle-rolling.
#   2. Reuses temp/dist-macos/<dist>-<version>-*.whl when present;
#      otherwise fetches anthropics/rattle (sparse checkout, same path
#      set as CI), builds antt with the pinned nightly toolchain
#      (cargo's target/ cache makes rebuilds incremental), stages the
#      _native payload via scripts/stage_native.py, and builds the
#      wheel (PYANTT_NATIVE_DIR + macosx_11_0_arm64 tag).
#   3. With --upload, publishes to PyPI via `uv publish` — needs
#      UV_PUBLISH_TOKEN (OIDC trusted publishing only works inside
#      GitHub Actions) — and attaches the wheel to the GitHub Release
#      when one exists.
#
# Usage: scripts/release-macos-local.sh vX.Y.Z [--channel stable] [--upload]
#        scripts/release-macos-local.sh --channel rolling [--version VER] [--upload]
#        scripts/release-macos-local.sh --clean-wheel [--clean-antt-cargo] [vX.Y.Z|--channel rolling]
#        scripts/release-macos-local.sh --help
#
# Without --upload the script only builds (or reuses) the wheel.
# --clean-wheel wipes temp/dist-macos; --clean-antt-cargo wipes the
# channel's rattle cargo target/. Both also work standalone as a reset.
#
# Env:
#   PYANTT_RATTLE_DIR   rattle checkout location
#                       (default: ~/src/rattle-<channel>)
#   PYANTT_RATTLE_SYNC_DIR  bare repo for scripts/sync_rattle_fork.sh
#                       (default: <repo>/temp/rattle-fork-sync.git)
#   UV_PUBLISH_TOKEN    PyPI API token — required with --upload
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
UPLOAD=0
CLEAN_WHEEL=0
CLEAN_ANTT=0

usage() {
  cat <<'EOF'
Usage: scripts/release-macos-local.sh vX.Y.Z [--channel stable] [--upload]
       scripts/release-macos-local.sh --channel rolling [--version VER] [--upload]
       scripts/release-macos-local.sh --clean-wheel [--clean-antt-cargo] [version args]
       scripts/release-macos-local.sh --help

Build the macOS arm64 wheel on this machine; --upload also publishes
it to PyPI. Without --upload the wheel is only built (or reused).
--channel picks the antt source: stable (default) uses the pinned
.github/antt-pin sha in ~/src/rattle-stable; rolling tracks rattle
main in ~/src/rattle-rolling.

  scripts/release-macos-local.sh v0.2.0                  # build pyantt 0.2.0 wheel
  scripts/release-macos-local.sh v0.2.0 --upload         # build (or reuse) + publish
  scripts/release-macos-local.sh --channel rolling       # pyantt-rolling <base>.post<today>
  scripts/release-macos-local.sh --clean-wheel           # wipe temp/dist-macos
  scripts/release-macos-local.sh --clean-antt-cargo      # wipe ~/src/rattle-<channel>/antt/target

A wheel already in temp/dist-macos for the requested dist+version is
reused as-is — no rattle fetch, no cargo build. The version must
already exist on PyPI for stable releases — this script *adds* the
macOS wheel file to it (sdist + Linux wheels come from release.yml).
If the version is absent, the upload creates it with only the macOS
file — a warning is printed first.

Requirements: git, uv, python3, curl; cargo (rustup shim — the pinned
nightly comes from rattle/antt/rust-toolchain.toml) only when a build
is needed; for publishing, UV_PUBLISH_TOKEN and an authenticated gh
(GitHub Release attach is best-effort). macOS arm64 host.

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

case "$CHANNEL" in
  stable|rolling) ;;
  *) die "--channel must be stable or rolling (got '$CHANNEL')" ;;
esac

if [ -n "${PYANTT_RATTLE_DIR:-}" ]; then
  RATTLE_DIR="$PYANTT_RATTLE_DIR"
else
  RATTLE_DIR="$HOME/src/rattle-$CHANNEL"
fi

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
if [ $((CLEAN_WHEEL + CLEAN_ANTT)) -gt 0 ] && [ -z "$VERSION_ARG$DIST_VERSION" ] && [ "$UPLOAD" = 0 ]; then
  echo ">> done — clean only"
  exit 0
fi

if [ "$UPLOAD" = 1 ]; then
  [ -n "${UV_PUBLISH_TOKEN:-}" ] \
    || die "UV_PUBLISH_TOKEN is not set — create a PyPI API token (pypi.org → Account → API tokens) and export it"
fi

command -v git >/dev/null || die "git not found"
command -v uv >/dev/null || die "uv not found"
command -v python3 >/dev/null || die "python3 not found"
command -v curl >/dev/null || die "curl not found"
[ "$(uname -s)" = Darwin ] && [ "$(uname -m)" = arm64 ] \
  || die "this script builds the macOS arm64 wheel — run it on Apple Silicon (this is $(uname -sm))"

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
  DIST_NAME="pyantt"
else
  [ -z "$VERSION_ARG" ] \
    || die "positional version is only for stable — use --version with --channel rolling"
  TODAY="$(date -u +%Y%m%d)"
  [ -n "$DIST_VERSION" ] || DIST_VERSION="${BASE_VERSION}.post${TODAY}"
  DIST_NAME="pyantt-rolling"
fi

[[ "$DIST_VERSION" =~ ^[0-9]+\.[0-9]+\.[0-9]+([.-][0-9A-Za-z.-]+)?$ ]] \
  || die "dist version '$DIST_VERSION' doesn't look like a release version"

echo ">> channel=$CHANNEL dist=$DIST_NAME version=$DIST_VERSION"

# --- reuse an already-built wheel --------------------------------------
WHEEL_DIST_NAME="${DIST_NAME//-/_}"
shopt -s nullglob
WHEEL_MATCHES=("$DIST_DIR"/${WHEEL_DIST_NAME}-${DIST_VERSION}-*.whl)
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

  if [ "$CHANNEL" = stable ]; then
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
  else
    ANTT_SHA="$(git ls-remote https://github.com/anthropics/rattle.git refs/heads/main | cut -f1)"
    [ -n "$ANTT_SHA" ] || die "could not resolve rattle main HEAD"
  fi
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
  if ! curl -fsS "https://pypi.org/pypi/$DIST_NAME/$DIST_VERSION/json" >/dev/null 2>&1; then
    echo ">> warning: $DIST_NAME $DIST_VERSION does not exist on PyPI yet —" >&2
    echo "   this upload will create it with ONLY the macOS wheel." >&2
  fi
  uv publish "$DIST_DIR"
fi

# Attach to the GitHub Release when one exists (stable tags only).
if [ "$CHANNEL" = stable ] && [ "$UPLOAD" = 1 ] \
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
