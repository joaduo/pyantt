#!/usr/bin/env bash
# Sync the insurance fork github.com/joaduo/rattle with upstream
# anthropics/rattle — fast-forward only.
#
# pyantt keeps building against upstream directly; the fork exists so a
# force-push or repo takedown upstream can't strand us. This script
# fast-forwards the fork's main to upstream main, but REFUSES to push
# when upstream's history no longer descends from the fork's — a
# rewritten upstream must be reviewed by hand, never mirrored blindly.
# The pinned sha in .github/antt-pin stays fetchable in the fork
# regardless.
#
# Usage: scripts/sync_rattle_fork.sh
set -euo pipefail

source "$(dirname "$0")/release-common.sh"

RATTLE_UPSTREAM="https://github.com/anthropics/rattle.git"
RATTLE_FORK="git@github.com:joaduo/rattle.git"
SYNC_DIR="${PYANTT_RATTLE_SYNC_DIR:-temp/rattle-fork-sync.git}"

echo ">> resolving upstream and fork main"
upstream_sha=$(git ls-remote "$RATTLE_UPSTREAM" refs/heads/main | cut -f1)
fork_sha=$(git ls-remote "$RATTLE_FORK" refs/heads/main | cut -f1)
test -n "$upstream_sha" || die "could not resolve upstream main ($RATTLE_UPSTREAM)"
test -n "$fork_sha" || die "could not resolve fork main ($RATTLE_FORK)"

if [ "$upstream_sha" = "$fork_sha" ]; then
  echo ">> already in sync at ${upstream_sha:0:8} — nothing to do"
  exit 0
fi
echo "   upstream: ${upstream_sha:0:8}"
echo "   fork:     ${fork_sha:0:8}"

echo ">> fetching into $SYNC_DIR"
if [ ! -d "$SYNC_DIR" ]; then
  git init --bare --quiet "$SYNC_DIR"
fi
git -C "$SYNC_DIR" remote add upstream "$RATTLE_UPSTREAM" 2>/dev/null \
  || git -C "$SYNC_DIR" remote set-url upstream "$RATTLE_UPSTREAM"
git -C "$SYNC_DIR" remote add fork "$RATTLE_FORK" 2>/dev/null \
  || git -C "$SYNC_DIR" remote set-url fork "$RATTLE_FORK"
git -C "$SYNC_DIR" fetch --quiet upstream '+refs/heads/main:refs/remotes/upstream/main'
git -C "$SYNC_DIR" fetch --quiet fork '+refs/heads/main:refs/remotes/fork/main'

if ! git -C "$SYNC_DIR" merge-base --is-ancestor \
    refs/remotes/fork/main refs/remotes/upstream/main; then
  die "upstream main is not a fast-forward of the fork — history was rewritten.
       The fork keeps its last-good main (${fork_sha:0:8}); review upstream
       manually before syncing (never force-push over it)."
fi

echo ">> fast-forwarding fork main to ${upstream_sha:0:8}"
git -C "$SYNC_DIR" push --quiet fork \
  "${upstream_sha}:refs/heads/main"
echo ">> done — joaduo/rattle@main is now ${upstream_sha:0:8}"
