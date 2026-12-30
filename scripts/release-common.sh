# Shared helpers for the release scripts (release.sh,
# release-macos-local.sh). Sourced — not executed directly.

die() { echo "error: $*" >&2; exit 1; }

# Resolve the GitHub mirror into REMOTE / PUSH_URL / OWNER_REPO.
# Returns 1 (no die) so callers can run best-effort without a remote.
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
