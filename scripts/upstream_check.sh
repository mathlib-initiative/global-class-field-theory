#!/usr/bin/env bash
# upstream_check.sh — verify an upstream patch proposal against the dependency's OWN gate.
#
# Usage: scripts/upstream_check.sh <cft|local-cft> <patchdir>
#   <patchdir>   upstream/<cft|local-cft>/NNNN-<slug>/  containing
#                  series.patch   `git format-patch` series (mailbox) against the pinned dependency rev
#                                 (plain `git diff` output is accepted via a `git apply --3way` fallback)
#                  README.md      first line = PR title; body = PR description (required: the host
#                                 opens the real PR from it)
#                given relative to the current directory or to the repo root.
#   env  KEEP_SCRATCH=1          keep the scratch (default: deleted on PASS and FAIL; <scratch>.logs/ is
#                                always kept). A kept cft scratch is ~25k inodes on the shared tmpfs —
#                                nine of them tripped the swarm's inode governor on 2026-11-22.
#        UPSTREAM_GIT_MIRROR=…   a full clone of the dependency to borrow history objects from
#                                (see "history" below); defaults are probed when unset
#
# Exit codes:  0 PASS   1 gate FAIL   2 usage error / patch does not apply   3 environment precondition
#              (shared closure missing or not at the pinned rev, no prebuilt build, no history, no disk)
#
# What it does (runs in any worktree of this repo; never touches the shared closure or any real repo):
#   1. Resolves the shared closure `$(readlink -f .lake/packages)` and checks `<closure>/<pkg>` is a
#      git checkout at exactly the rev pinned for the package in lake-manifest.json.
#   2. Scratch at /tmp/global-cft/scratch/upstream-<pkg>-<pid>-<slug>: `git clone --shared --no-checkout`
#      of the closure checkout (+ `--reference-if-able <mirror>`), detached at the pinned rev; every
#      OTHER closure package symlinked into scratch/.lake/packages/<name> (verified against the
#      dependency's manifest, so lake never fetches); the dependency's prebuilt .lake/build copied
#      (plain cp -a, ~3-4 GB for cft; size and time are printed); `lake env printenv LEAN_PATH` checked.
#   3. cft only: the UNPATCHED dashboard strict total is computed first (`python3 dashboard/generate.py`,
#      a pure source scan; its output is discarded with `git checkout -- dashboard`).
#   4. `git am --3way series.patch` (fallback `git apply --3way` + one commit). Conflict -> exit 2.
#   5. The dependency gate, implemented once in scripts/upstream_gate_lib.sh (`ugl_run_gate`):
#        local-cft : `bash scripts/local-cft-gate.sh` must print LOCAL-CFT GATE PASS
#        cft       : `lake build` must end with "Build completed successfully"; every `warning: CFT/…`
#                    must be at one of the 7 documented residual file:line locations; 0 added *.lean
#                    lines with sorry/admit/native_decide; dashboard strict total (patched) <= (unpatched)
#        both      : statement-change detector -> "STATEMENT-HEADERS CHANGED: N" (0 is required for the
#                    operator's auto-merge policy; non-zero is reported, not failed)
#   6. Final block:  UPSTREAM CHECK <pkg> <patchdir>: PASS|FAIL  + gate result, warnings, header count,
#      scratch path. Scratch deleted (PASS or FAIL) unless KEEP_SCRATCH=1; the logs directory
#      <scratch>.logs/ (build/gate log, statement headers, summary) is always kept — it is the evidence.
#
# history: lake clones dependencies TREELESS (`--filter=tree:0`), so a `--shared` scratch has no trees
#   below HEAD. CFT_clean's dashboard/generate.py needs history (`git diff <BASELINE> HEAD`); for cft a
#   full mirror is therefore REQUIRED and probed in this order: $UPSTREAM_GIT_MIRROR,
#   /tmp/global-cft/mirrors/cft.git, /tmp/global-cft/mirrors/cft, /home/edison/workspace/CFT_clean.
#   (Operator alternative: make the closure checkout itself complete once —
#    `git -C <closure>/cft config --unset remote.origin.partialclonefilter && git -C <closure>/cft fetch --refetch origin`.)
#   local-cft's gate needs no history; a mirror is optional there.
#
# The same gate runs again on the host (cut-upstream-pr-globalcft.sh) before the real PR is opened.
set -uo pipefail
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"

usage() {
  cat >&2 <<'EOF'
usage: scripts/upstream_check.sh <cft|local-cft> <patchdir>
  <patchdir> = upstream/<cft|local-cft>/NNNN-<slug>/ holding series.patch and README.md
  env: KEEP_SCRATCH=1 (keep the scratch; default deletes it, logs are always kept), UPSTREAM_GIT_MIRROR=<full clone of the dependency>
  exit: 0 PASS | 1 gate FAIL | 2 usage / patch conflict | 3 environment precondition
EOF
  exit 2
}

[[ $# -eq 2 ]] || usage
DEP="$1"; PATCHDIR_ARG="$2"

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source-path=SCRIPTDIR
# shellcheck source=upstream_gate_lib.sh
source "$SCRIPT_DIR/upstream_gate_lib.sh" || { echo "cannot source $SCRIPT_DIR/upstream_gate_lib.sh" >&2; exit 3; }

PKG="$(ugl_dep_pkg "$DEP")" || { echo "unknown dependency '$DEP' (want cft or local-cft)" >&2; usage; }

envfail() { ugl_err "$*"; exit 3; }

# ---- 0. locate the proposal ---------------------------------------------------------------------------
REPO_ROOT="$(git rev-parse --show-toplevel 2>/dev/null)" || envfail "not inside a git worktree of the global repo"
if [[ -d "$PATCHDIR_ARG" ]]; then
  PATCHDIR="$(readlink -f -- "$PATCHDIR_ARG")"
elif [[ -d "$REPO_ROOT/$PATCHDIR_ARG" ]]; then
  PATCHDIR="$(readlink -f -- "$REPO_ROOT/$PATCHDIR_ARG")"
else
  echo "patchdir not found: $PATCHDIR_ARG (neither as given nor under $REPO_ROOT)" >&2; usage
fi
PATCH="$PATCHDIR/series.patch"
README="$PATCHDIR/README.md"
[[ -s "$PATCH" ]]  || { echo "no series.patch in $PATCHDIR" >&2; usage; }
[[ -s "$README" ]] || { echo "no README.md in $PATCHDIR (first line is the PR title; required)" >&2; usage; }
TITLE="$(head -n 1 -- "$README" | sed -E 's/^#+[[:space:]]*//; s/[[:space:]]+$//')"
[[ -n "$TITLE" ]] || { echo "README.md first line is empty (it is the PR title)" >&2; usage; }
SLUG="$(basename -- "$PATCHDIR" | tr -c 'A-Za-z0-9._-' '_' | sed 's/_*$//')"
[[ "$SLUG" =~ ^[0-9]{4}- ]] || ugl_log "note: proposal dir '$SLUG' does not follow NNNN-<slug>"
PATCHDIR_REL="${PATCHDIR#"$REPO_ROOT"/}"

ugl_step "upstream check: $DEP ($PKG) <- $PATCHDIR_REL"
ugl_log "title: $TITLE"

# ---- 1. shared closure + pin --------------------------------------------------------------------------
[[ -e "$REPO_ROOT/.lake/packages" ]] || envfail "$REPO_ROOT/.lake/packages is missing (shared closure not set up)"
SHARED="$(readlink -f -- "$REPO_ROOT/.lake/packages")"
DEPDIR="$SHARED/$PKG"
MANIFEST="$REPO_ROOT/lake-manifest.json"
[[ -f "$MANIFEST" ]] || envfail "$MANIFEST is missing (lake update has not run yet)"
[[ -d "$DEPDIR" ]] || envfail "$DEPDIR does not exist in the shared closure"
git -C "$DEPDIR" rev-parse --git-dir >/dev/null 2>&1 || envfail "$DEPDIR is not a git repository"
PINNED="$(ugl_manifest_rev "$MANIFEST" "$PKG")" || envfail "no rev for package '$PKG' in $MANIFEST"
DEPHEAD="$(git -C "$DEPDIR" rev-parse HEAD)"
[[ "$DEPHEAD" == "$PINNED" ]] || envfail "closure $PKG is at ${DEPHEAD:0:12} but lake-manifest.json pins ${PINNED:0:12} — refusing"
ugl_log "closure: $SHARED"
ugl_log "$PKG @ ${PINNED:0:12} (pin matches checkout)"

# ---- 2. scratch -------------------------------------------------------------------------------------------
SCRATCH_BASE=/tmp/global-cft/scratch
mkdir -p -- "$SCRATCH_BASE" || envfail "cannot create $SCRATCH_BASE"
SCRATCH="$SCRATCH_BASE/upstream-$PKG-$$-$SLUG"
LOGDIR="$SCRATCH.logs"
rm -rf -- "$SCRATCH" "$LOGDIR"; mkdir -p -- "$LOGDIR"

MIRROR_ARGS=()
case "$PKG" in
  cft) MIRROR="$(ugl_first_mirror cft /home/edison/workspace/CFT_clean || true)" ;;
  *)   MIRROR="$(ugl_first_mirror "$PKG" || true)" ;;
esac
if [[ -n "$MIRROR" ]]; then
  MIRROR_ARGS=(--reference-if-able "$MIRROR")
  ugl_log "history mirror: $MIRROR"
fi

ugl_step "scratch: $SCRATCH"
git clone -q --shared --no-checkout "${MIRROR_ARGS[@]}" -- "$DEPDIR" "$SCRATCH" 2> >(grep -v '^hint:' >&2) \
  || envfail "git clone --shared of $DEPDIR failed"
git -C "$SCRATCH" checkout -q --detach "$PINNED" || envfail "checkout of ${PINNED:0:12} failed in the scratch"
ugl_set_identity "$SCRATCH" || envfail "could not set the scratch git identity"
if ugl_history_complete "$SCRATCH"; then
  ugl_log "history: complete (root tree present)"
else
  if [[ "$PKG" == cft ]]; then
    rm -rf -- "$SCRATCH"
    envfail "cft scratch has no history objects (treeless lake clone, no usable mirror): dashboard/generate.py cannot run." \
            "Set UPSTREAM_GIT_MIRROR=<full CFT_clean clone> or provide /tmp/global-cft/mirrors/cft.git"
  fi
  ugl_log "history: HEAD only (treeless lake clone; fine for local-cft, whose gate needs no history)"
fi

ugl_link_siblings "$SCRATCH" "$SHARED" "$PKG" || { rm -rf -- "$SCRATCH"; envfail "sibling packages do not match the dependency manifest"; }
ugl_copy_build "$DEPDIR" "$SCRATCH"           || { rm -rf -- "$SCRATCH"; envfail "could not stage the prebuilt build"; }
ugl_verify_leanpath "$SCRATCH"                || { rm -rf -- "$SCRATCH"; envfail "lake env does not resolve in the scratch"; }

# ---- 3. unpatched baseline (cft) ----------------------------------------------------------------------
BASELINE=""
if [[ "$PKG" == cft ]]; then
  ugl_step "unpatched dashboard strict total"
  BASELINE="$(ugl_cft_baseline_strict "$SCRATCH")" || { rm -rf -- "$SCRATCH"; envfail "dashboard/generate.py failed on the unpatched tree"; }
  ugl_log "unpatched strict total: $BASELINE"
fi

# ---- 4. apply ----------------------------------------------------------------------------------------------
ugl_step "apply $PATCHDIR_REL/series.patch"
if ! ugl_apply_patch "$SCRATCH" "$PATCH" "$TITLE"; then
  echo
  echo "UPSTREAM CHECK $PKG $PATCHDIR_REL: FAIL (patch does not apply on ${PINNED:0:12})"
  if [[ "${KEEP_SCRATCH:-0}" == 1 ]]; then echo "  scratch         : $SCRATCH (kept, KEEP_SCRATCH=1)"; else rm -rf -- "$SCRATCH"; echo "  scratch         : deleted (KEEP_SCRATCH=1 keeps it)"; fi
  echo "  logs            : $LOGDIR"
  exit 2
fi
NCOMMITS="$(git -C "$SCRATCH" rev-list --count "$PINNED..HEAD")"
NFILES="$(git -C "$SCRATCH" diff --name-only "$PINNED" HEAD | grep -c . || true)"
ugl_log "applied: $NCOMMITS commit(s), $NFILES file(s) changed"
git -C "$SCRATCH" log --oneline "$PINNED..HEAD" | sed 's/^/  /'

# ---- 5. gate ------------------------------------------------------------------------------------------------
ugl_run_gate "$DEP" "$SCRATCH" "$PINNED" "$PATCH" "$BASELINE" "$LOGDIR"
GATE_RC=$?

# ---- 6. verdict -------------------------------------------------------------------------------------------
echo
echo "UPSTREAM CHECK $PKG $PATCHDIR_REL: $UGL_RESULT"
printf '%s\n' "$UGL_SUMMARY" | sed 's/^/  /'
echo "  patch           : $NCOMMITS commit(s), $NFILES file(s), base ${PINNED:0:12}"
if [[ "${KEEP_SCRATCH:-0}" == 1 ]]; then
  echo "  scratch         : $SCRATCH (kept, KEEP_SCRATCH=1)"
else
  rm -rf -- "$SCRATCH"
  echo "  scratch         : deleted (KEEP_SCRATCH=1 keeps it; the evidence is in the logs dir below)"
fi
echo "  logs            : $LOGDIR"
exit $GATE_RC
