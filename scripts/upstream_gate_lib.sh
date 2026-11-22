#!/usr/bin/env bash
# upstream_gate_lib.sh — the ONE implementation of the dependency gate for upstream proposals.
#
# global-class-field-theory depends on two private repos (`cft` = CFT_clean, `localClassFieldTheory`
# = local-class-field-theory). tend can merge into THIS repo only, and its agents have no GitHub
# credential, so a change a worker needs in a dependency travels as a patch series committed here
# under `upstream/<cft|local-cft>/NNNN-<slug>/{series.patch,README.md}`. Two tools verify it, and
# both source this file so the gate is implemented exactly once:
#
#   scripts/upstream_check.sh                       worker/reviewer side, in any worktree of this repo
#   ~/workspace/cut-upstream-pr-globalcft.sh        host side (operator cron); sources THIS file from
#                                                   the entrypoint checkout, then pushes + opens the PR
#
# The gate is the DEPENDENCY'S OWN gate, run on a scratch checkout of the dependency with the patch
# applied, against the already-built shared closure (`.lake/packages` siblings symlinked, the
# dependency's own `.lake/build` copied so the rebuild is incremental). Nothing here writes to the
# shared closure or to any real repository: every write lands in the scratch.
#
# Contract (what `ugl_run_gate` enforces; PASS requires every HARD item):
#   local-cft   HARD  `bash scripts/local-cft-gate.sh` exits 0 and prints `LOCAL-CFT GATE PASS`
#               info  own-module `warning: LocalClassFieldTheory…` lines in the gate log (tracked debt)
#   cft         HARD  `lake build` exits 0 and ends with `Build completed successfully`
#               HARD  every `warning: CFT/…` line is at one of the 7 documented residual file:line
#                     locations (UGL_CFT_RESIDUAL_WARNINGS); any other own-module warning fails
#               HARD  0 added *.lean lines in the patch matching \b(sorry|admit|native_decide)\b (only
#                     the hunks of `*.lean` files are scanned: the bookkeeping a series must carry —
#                     TechDebt.md, the regenerated dashboard/index.html, whose one-line JSON payload
#                     quotes CFT_clean's annotation texts and `sorry::…` keys — is not Lean)
#               HARD  `python3 dashboard/generate.py` succeeds and the `total (strict)` row it writes
#                     to dashboard/SUMMARY.md is <= the same number on the UNPATCHED tree
#                     (generate.py prints only a `wrote …` line; the strict total is read from the
#                     SUMMARY.md it writes — that is the number CFT_clean's own ledger reports)
#               info  whether the patch itself regenerated dashboard/{SUMMARY.md,index.html}: it must
#                     touch both, and they must equal the generator's output on the patched tree up
#                     to the generator's stamp (run date + `git rev-parse --short HEAD`), which no
#                     series can reproduce — `git am` re-creates its commits with new hashes
#   both        info  STATEMENT-HEADERS CHANGED: N — every `-`/`+` diff line (base..HEAD, *.lean) that
#                     is a declaration header (theorem/lemma/def/abbrev/instance/structure/class/
#                     inductive, with optional attribute + modifiers). 0 is required for the
#                     operator's auto-merge policy; non-zero is REPORTED, not failed. A header that
#                     was edited contributes 2 lines (its `-` and its `+`).
#
# Environment notes (discovered while building this; they shape the helpers below):
#   * lake clones dependencies as TREELESS partial clones (`--filter=tree:0`, promisor remote). A
#     `git clone --shared` of such a checkout sees HEAD's tree only. CFT_clean's dashboard/generate.py
#     needs history (`git diff <BASELINE> HEAD`, milestone `git archive`), so a cft scratch must
#     borrow history from a full mirror (`--reference-if-able`); `ugl_history_complete` probes this.
#   * lake will FETCH/CHECKOUT a dependency dir whose HEAD disagrees with the manifest rev. With the
#     siblings symlinked into the shared closure that would mutate tend's substrate, so
#     `ugl_link_siblings` verifies every manifest rev against the linked checkout BEFORE any lake run.
#
# Source this file; do not execute it. Needs bash >= 4, git >= 2.42, python3, lake (elan) on PATH.
# All functions are prefixed `ugl_`; results of `ugl_run_gate` are returned in `UGL_*` globals.

# shellcheck disable=SC2317  # `exit` is the fallback when the file is executed instead of sourced
[[ -n "${BASH_VERSION:-}" ]] || { echo "upstream_gate_lib.sh: bash only" >&2; return 1 2>/dev/null || exit 1; }

# ---- constants -----------------------------------------------------------------------------------

# Committer identity for commits created in a scratch (the patch's own Author is preserved by
# `git am`; this is only the committer, and the author of a fallback `git apply` commit).
UGL_GIT_NAME="Edison Xie"
UGL_GIT_EMAIL="yx3021@ic.ac.uk"

# The 7 documented residual own-module warnings in CFT_clean (file:line, matched as path suffix).
UGL_CFT_RESIDUAL_WARNINGS=(
  "GroupHomologyIsoComparison.lean:64"
  "HomologyIndIsoCoinf.lean:683"
  "HomologyRestrictionDelta.lean:60"
  "DiagonalCornerBridge.lean:162"
  "Cup/Compat.lean:2990"
  "DeflationCupProjectionGenuineDecoupledBase.lean:163"
  "CompatLayerDeltaBothSeamPosCts.lean:118"
)

# Declaration-header detector (applied to `git diff` output lines, so it starts with -/+).
UGL_HEADER_RE='^[-+]\s*(@\[[^]]*\]\s*)?(private |protected |noncomputable |public |scoped |local )*(theorem|lemma|def|abbrev|instance|structure|class|inductive)\b'

# Banned tokens on ADDED `*.lean` lines of the patch (cft only; local-cft's sorry scaffolding is
# governed by its own census ratchet inside local-cft-gate.sh).
UGL_BANNED_RE='\b(sorry|admit|native_decide)\b'

# ---- small helpers -------------------------------------------------------------------------------

ugl_log()  { printf '[upstream-gate] %s\n' "$*"; }
ugl_step() { printf '\n=== %s ===\n' "$*"; }
ugl_err()  { printf '[upstream-gate] ERROR: %s\n' "$*" >&2; }

# ugl_dep_pkg <cft|local-cft>  -> lake package name
ugl_dep_pkg() {
  case "$1" in
    cft)       echo cft ;;
    local-cft) echo localClassFieldTheory ;;
    *) return 1 ;;
  esac
}

# ugl_dep_repo <cft|local-cft>  -> GitHub repository name under mathlib-initiative/
ugl_dep_repo() {
  case "$1" in
    cft)       echo CFT_clean ;;
    local-cft) echo local-class-field-theory ;;
    *) return 1 ;;
  esac
}

# ugl_manifest_rev <lake-manifest.json> <pkg>  -> pinned rev (exit 1 if absent)
ugl_manifest_rev() {
  python3 - "$1" "$2" <<'PY'
import json, sys
m = json.load(open(sys.argv[1], encoding="utf-8"))
for p in m.get("packages", []):
    if p.get("name") == sys.argv[2] and p.get("rev"):
        print(p["rev"]); sys.exit(0)
sys.exit(1)
PY
}

# ugl_manifest_pkgs <lake-manifest.json>  -> lines "name<TAB>rev"
ugl_manifest_pkgs() {
  python3 - "$1" <<'PY'
import json, sys
m = json.load(open(sys.argv[1], encoding="utf-8"))
for p in m.get("packages", []):
    print(f"{p.get('name')}\t{p.get('rev','')}")
PY
}

# ugl_set_identity <repo>  — repo-local committer identity (no global git identity is configured
# on the worker boxes, and `git am` refuses to commit without one).
ugl_set_identity() {
  git -C "$1" config user.name  "$UGL_GIT_NAME"  || return 1
  git -C "$1" config user.email "$UGL_GIT_EMAIL" || return 1
}

# ugl_history_complete <repo>  — 0 iff the ROOT commit's tree is present offline. A treeless lake
# clone has commits but no trees below HEAD, so the root tree is the cheapest "do we have history"
# probe (0.02s). GIT_NO_LAZY_FETCH stops git from reaching for the promisor remote.
ugl_history_complete() {
  local repo="$1" root
  root="$(GIT_NO_LAZY_FETCH=1 git -C "$repo" rev-list --max-parents=0 HEAD 2>/dev/null | head -n 1)" || return 1
  [[ -n "$root" ]] || return 1
  GIT_NO_LAZY_FETCH=1 git -C "$repo" cat-file -e "${root}^{tree}" 2>/dev/null
}

# ugl_first_mirror <pkg> [candidate...]  — print the first existing git repo among
# $UPSTREAM_GIT_MIRROR, /tmp/global-cft/mirrors/<pkg>.git, /tmp/global-cft/mirrors/<pkg>, then the
# given candidates. Prints nothing (exit 1) if none exists.
ugl_first_mirror() {
  local pkg="$1"; shift
  local c
  for c in "${UPSTREAM_GIT_MIRROR:-}" "/tmp/global-cft/mirrors/$pkg.git" "/tmp/global-cft/mirrors/$pkg" "$@"; do
    [[ -n "$c" ]] || continue
    if git -C "$c" rev-parse --git-dir >/dev/null 2>&1; then printf '%s\n' "$c"; return 0; fi
  done
  return 1
}

# ---- scratch preparation -------------------------------------------------------------------------

# ugl_link_siblings <scratch> <shared-packages-dir> <pkg>
#   Symlink every `<shared>/<name>` except <pkg> itself into `<scratch>/.lake/packages/<name>`, then
#   verify the scratch's lake-manifest.json against the links: every package must be present and at
#   exactly the manifest rev. Fails (exit 1) BEFORE lake could try to fetch/checkout into the shared
#   closure. (`lake` is never run here.)
ugl_link_siblings() {
  local scratch="$1" shared="$2" pkg="$3"
  local d name rev link head missing=0
  mkdir -p "$scratch/.lake/packages" || return 1
  for d in "$shared"/*; do
    [[ -d "$d" ]] || continue
    name="$(basename -- "$d")"
    [[ "$name" == "$pkg" ]] && continue
    ln -sfn -- "$d" "$scratch/.lake/packages/$name" || return 1
  done
  [[ -f "$scratch/lake-manifest.json" ]] || { ugl_err "no lake-manifest.json in $scratch"; return 1; }
  while IFS=$'\t' read -r name rev; do
    [[ -n "$name" ]] || continue
    link="$scratch/.lake/packages/$name"
    if [[ ! -e "$link" ]]; then
      ugl_err "package '$name' (manifest rev ${rev:0:12}) is not in the shared closure $shared"; missing=1; continue
    fi
    head="$(git -C "$link" rev-parse HEAD 2>/dev/null)"
    if [[ -z "$rev" ]]; then
      ugl_log "sibling $name: no rev in manifest (path dependency?) — linked as-is"
    elif [[ "$head" != "$rev" ]]; then
      ugl_err "closure mismatch: $name is at ${head:0:12} but the scratch manifest pins ${rev:0:12}"; missing=1
    else
      ugl_log "sibling $name @ ${rev:0:12} ok"
    fi
  done < <(ugl_manifest_pkgs "$scratch/lake-manifest.json")
  [[ $missing -eq 0 ]]
}

# ugl_copy_build <built-pkg-dir> <scratch>
#   Plain copy of the dependency's prebuilt `.lake/build` so the gate rebuild is incremental.
#   Prints size and wall time (cft is ~3-4 GB on tmpfs). Refuses if the build is absent (the shared
#   closure is not built yet) or /tmp lacks room for the copy.
ugl_copy_build() {
  local src="$1/.lake/build" scratch="$2"
  local need avail t0
  [[ -d "$src" ]] || { ugl_err "no prebuilt build at $src (shared closure not built yet?)"; return 1; }
  need="$(du -sk -- "$src" | cut -f1)"
  avail="$(df -Pk -- "$scratch" | awk 'NR==2 {print $4}')"
  if [[ -n "$avail" && "$avail" -lt $((need * 11 / 10)) ]]; then
    ugl_err "not enough space for the build copy: need ~$((need / 1024)) MB, $((avail / 1024)) MB free at $scratch"
    return 1
  fi
  mkdir -p "$scratch/.lake" || return 1
  t0=$SECONDS
  cp -a -- "$src" "$scratch/.lake/build" || { ugl_err "cp -a of $src failed"; return 1; }
  ugl_log "copied prebuilt build: $(du -sh -- "$scratch/.lake/build" | cut -f1) in $((SECONDS - t0))s"
}

# ugl_verify_leanpath <scratch>  — `lake env printenv LEAN_PATH` must resolve (no build happens).
ugl_verify_leanpath() {
  local scratch="$1" lp
  lp="$(cd -- "$scratch" && lake env printenv LEAN_PATH 2>&1)" || { ugl_err "lake env failed in $scratch: $lp"; return 1; }
  [[ -n "$lp" ]] || { ugl_err "lake env printenv LEAN_PATH is empty in $scratch"; return 1; }
  ugl_log "LEAN_PATH resolves ($(tr ':' '\n' <<<"$lp" | grep -c .) entries; toolchain $(cat -- "$scratch/lean-toolchain" 2>/dev/null || echo '?'))"
}

# ---- cft dashboard ---------------------------------------------------------------------------------

# ugl_cft_strict_total <scratch>  — run dashboard/generate.py and print the `total (strict)` number
# from the SUMMARY.md it writes. The generator's own stdout goes to stderr (so callers can capture
# just the number). Exit 1 if the generator or the parse fails.
ugl_cft_strict_total() {
  local scratch="$1" out n
  out="$(cd -- "$scratch" && python3 dashboard/generate.py 2>&1)" || {
    printf '%s\n' "$out" >&2
    ugl_err "dashboard/generate.py failed in $scratch"
    if grep -qiE 'bad object|missing|not a valid object|does not exist in|unable to read' <<<"$out"; then
      ugl_err "git objects are missing: the scratch has no history (lake's treeless clone). Give it a full mirror:" \
              "UPSTREAM_GIT_MIRROR=<path to a full CFT_clean clone> or /tmp/global-cft/mirrors/cft.git"
    fi
    return 1
  }
  printf '%s\n' "$out" >&2
  n="$(sed -nE 's/^\| \*\*total \(strict\)\*\* \| \*\*([0-9]+)\*\* \|.*/\1/p' "$scratch/dashboard/SUMMARY.md" | head -n 1)"
  [[ -n "$n" ]] || { ugl_err "could not find the 'total (strict)' row in dashboard/SUMMARY.md"; return 1; }
  printf '%s\n' "$n"
}

# ugl_cft_baseline_strict <scratch>  — strict total of the UNPATCHED tree; discards the generator's
# output (`git checkout -- dashboard`) so the tree is pristine for `git am`. Prints the number.
ugl_cft_baseline_strict() {
  local scratch="$1" n
  n="$(ugl_cft_strict_total "$scratch")" || return 1
  git -C "$scratch" checkout -q -- dashboard || return 1
  if [[ -n "$(git -C "$scratch" status --porcelain --untracked-files=no)" ]]; then
    ugl_err "scratch is not clean after the baseline dashboard run"; git -C "$scratch" status --short; return 1
  fi
  printf '%s\n' "$n"
}

# ugl_cft_unstamp  — stdin -> stdout with the generator's stamp (its run date and
# `git rev-parse --short HEAD`) replaced by placeholders. generate.py writes the stamp in exactly three
# places: the `Generated **<date>** at `<sha>`` line of SUMMARY.md, the `Generated <b><date></b> at
# <code><sha></code>` line of index.html, and the `meta` object that opens index.html's JSON payload.
ugl_cft_unstamp() {
  # shellcheck disable=SC2016  # the backticks are literal: SUMMARY.md's Markdown code span
  sed -E \
    -e 's/^(Generated \*\*)[0-9]{4}-[0-9]{2}-[0-9]{2}(\*\* at `)[0-9a-f]+(`)/\1DATE\2HEAD\3/' \
    -e 's#^( *Generated <b>)[0-9]{4}-[0-9]{2}-[0-9]{2}(</b> at <code>)[0-9a-f]+(</code>)#\1DATE\2HEAD\3#' \
    -e 's#^(<script id="data" type="application/json">\{"meta": \{"generated": ")[0-9]{4}-[0-9]{2}-[0-9]{2}(", "head": ")[0-9a-f]*(")#\1DATE\2HEAD\3#'
}

# ugl_cft_dashboard_note <scratch> <base-rev>  — call right after generate.py ran on the patched tree
# (before its output is discarded); prints the informational `dashboard files` note. "Regenerated by
# the patch" means: the patch touches both dashboard/SUMMARY.md and dashboard/index.html, both equal
# the generator's output up to the stamp (ugl_cft_unstamp), and no other dashboard file moved. An
# exact comparison can never hold for a series: the stamp names HEAD, a commit cannot contain its own
# hash, and `git am` re-creates every commit of the series with a new one anyway.
ugl_cft_dashboard_note() {
  local scratch="$1" base="$2" f touched current=1
  touched="$(git -C "$scratch" diff --name-only "$base" HEAD -- dashboard/SUMMARY.md dashboard/index.html | grep -c . || true)"
  for f in dashboard/SUMMARY.md dashboard/index.html; do
    cmp -s <(git -C "$scratch" show "HEAD:$f" 2>/dev/null | ugl_cft_unstamp) <(ugl_cft_unstamp < "$scratch/$f") || current=0
  done
  [[ -z "$(git -C "$scratch" status --porcelain --untracked-files=no -- dashboard \
           ':(exclude)dashboard/SUMMARY.md' ':(exclude)dashboard/index.html')" ]] || current=0
  if [[ "$touched" -eq 2 && "$current" -eq 1 ]]; then
    echo "dashboard regenerated by the patch (SUMMARY.md/index.html match the generator up to its date/HEAD stamp)"
  elif [[ "$touched" -eq 0 ]]; then
    echo "dashboard NOT regenerated by the patch (CFT_clean convention: dashboard moves with every PR) — informational"
  else
    echo "dashboard touched by the patch but not regenerated in full (SUMMARY.md and index.html must both be the generator's output up to its date/HEAD stamp) — informational"
  fi
}

# ---- patch application -----------------------------------------------------------------------------

# ugl_apply_patch <scratch> <series.patch> <fallback-commit-title>
#   `git am --3way`; if the file is not a mailbox (plain `git diff` output) or am fails, abort it
#   and fall back to `git apply --3way --index` + one commit. On conflict prints the conflict and
#   returns 2. Returns 0 on success.
ugl_apply_patch() {
  local scratch="$1" patch="$2" title="$3" rc
  [[ -s "$patch" ]] || { ugl_err "patch is missing or empty: $patch"; return 2; }
  if [[ -n "$(git -C "$scratch" status --porcelain --untracked-files=no)" ]]; then
    ugl_err "scratch is dirty before applying the patch"; git -C "$scratch" status --short; return 2
  fi
  ugl_log "git am --3way $(basename -- "$patch") ($(grep -c '^From [0-9a-f]\{40\} ' "$patch" || true) mailbox commit(s))"
  if git -C "$scratch" am --3way -- "$patch"; then
    return 0
  fi
  rc=$?
  ugl_log "git am failed (rc=$rc); showing state, then trying git apply --3way"
  git -C "$scratch" status --short | head -n 40
  git -C "$scratch" diff --diff-filter=U | head -n 120
  git -C "$scratch" am --abort >/dev/null 2>&1 || true
  git -C "$scratch" reset -q --hard HEAD >/dev/null 2>&1 || true
  if git -C "$scratch" apply --3way --index -- "$patch"; then
    git -C "$scratch" commit -q -m "$title" \
      --author="$UGL_GIT_NAME <$UGL_GIT_EMAIL>" || { ugl_err "commit after git apply failed"; return 2; }
    ugl_log "applied via git apply --3way and committed as one commit: $title"
    return 0
  fi
  ugl_err "patch does not apply (conflicts):"
  git -C "$scratch" diff --name-only --diff-filter=U | sed 's/^/  conflict: /'
  git -C "$scratch" diff --diff-filter=U | head -n 200
  git -C "$scratch" reset -q --hard HEAD >/dev/null 2>&1 || true
  return 2
}

# ---- analysis helpers ------------------------------------------------------------------------------

# ugl_patch_added_lean_lines <series.patch>  — prints the ADDED hunk lines (with their `+`) of the
# `*.lean` files in the patch. A file's section starts at its `diff --git` line; its path is read
# from the `+++ ` header before the first `@@` (so an added line that itself starts with `++ ` is not
# mistaken for a header, and `+++ /dev/null` — a deletion — selects nothing); a mailbox commit
# boundary (`From <sha> Mon Sep 17 00:00:00 2001`) ends the section, so the next commit's message is
# never read as Lean.
ugl_patch_added_lean_lines() {
  awk '
    /^From [0-9a-f]+ Mon Sep 17 00:00:00 2001$/ { hdr = 0; lean = 0; next }
    /^diff --git /                              { hdr = 1; lean = 0; next }
    hdr && /^\+\+\+ / {
      p = substr($0, 5); sub(/\t.*$/, "", p); gsub(/^"|"$/, "", p)
      lean = (p ~ /\.lean$/); next
    }
    hdr && /^@@/                                { hdr = 0; next }
    !hdr && lean && /^\+/                       { print }
  ' < "$1"
}

# ugl_patch_banned_count <series.patch>  — number of ADDED `*.lean` lines matching UGL_BANNED_RE.
ugl_patch_banned_count() {
  ugl_patch_added_lean_lines "$1" | grep -cE "$UGL_BANNED_RE" || true
}

# ugl_statement_headers <scratch> <base-rev>  — prints every matching diff line (base..HEAD, *.lean)
# and sets UGL_HEADERS_CHANGED to their count.
ugl_statement_headers() {
  local scratch="$1" base="$2" lines
  lines="$(git -C "$scratch" diff "$base" HEAD -- '*.lean' | grep -E "$UGL_HEADER_RE" || true)"
  if [[ -n "$lines" ]]; then
    printf '%s\n' "$lines"
    UGL_HEADERS_CHANGED="$(printf '%s\n' "$lines" | grep -c .)"
  else
    UGL_HEADERS_CHANGED=0
  fi
  printf 'STATEMENT-HEADERS CHANGED: %s\n' "$UGL_HEADERS_CHANGED"
}

# ugl_cft_classify_warnings <build.log>
#   Sets UGL_WARNINGS (all `warning: CFT/…` lines) and UGL_UNEXPECTED_WARNINGS (those whose
#   file:line is not one of the documented residuals); prints the unexpected ones.
ugl_cft_classify_warnings() {
  local log="$1" line loc ok allowed
  UGL_WARNINGS=0; UGL_UNEXPECTED_WARNINGS=0
  while IFS= read -r line; do
    [[ -n "$line" ]] || continue
    UGL_WARNINGS=$((UGL_WARNINGS + 1))
    # "warning: ./CFT/A/B.lean:64:10: msg" -> "CFT/A/B.lean:64"
    loc="$(sed -E 's#^warning: (\./)*##; s/^([^:]+:[0-9]+):.*$/\1/' <<<"$line")"
    ok=0
    for allowed in "${UGL_CFT_RESIDUAL_WARNINGS[@]}"; do
      [[ "/$loc" == */"$allowed" ]] && { ok=1; break; }
    done
    if [[ $ok -eq 0 ]]; then
      UGL_UNEXPECTED_WARNINGS=$((UGL_UNEXPECTED_WARNINGS + 1))
      printf '  UNEXPECTED: %s\n' "$line"
    fi
  done < <(grep -E '^warning: (\./)*CFT/' -- "$log" || true)
}

# ---- the gate ------------------------------------------------------------------------------------------

# ugl_run_gate <cft|local-cft> <scratch> <base-rev> <series.patch> <baseline-strict-or-empty> <logdir>
#   Runs the dependency's gate on the PATCHED scratch. Returns 0 on PASS, 1 on FAIL. Sets:
#     UGL_RESULT              PASS | FAIL
#     UGL_GATE_LINE           one-line gate verdict (e.g. "lake build: Build completed successfully")
#     UGL_WARNINGS            own-module warning lines; UGL_UNEXPECTED_WARNINGS (cft; 0 for local-cft)
#     UGL_BANNED              banned tokens on added *.lean lines (cft; "n/a" for local-cft)
#     UGL_STRICT_BEFORE / UGL_STRICT_AFTER   dashboard strict totals (cft; "n/a" otherwise)
#     UGL_HEADERS_CHANGED     statement-header diff lines
#     UGL_FAIL_REASONS        newline-separated reasons (empty on PASS)
#     UGL_SUMMARY             multi-line human/PR-body summary block
ugl_run_gate() {
  local dep="$1" scratch="$2" base="$3" patch="$4" baseline="$5" logdir="$6"
  local rc dash_note=""
  UGL_RESULT=FAIL; UGL_GATE_LINE=""; UGL_WARNINGS=0; UGL_UNEXPECTED_WARNINGS=0
  UGL_BANNED="n/a"; UGL_STRICT_BEFORE="${baseline:-n/a}"; UGL_STRICT_AFTER="n/a"
  UGL_HEADERS_CHANGED=0; UGL_FAIL_REASONS=""; UGL_SUMMARY=""
  mkdir -p -- "$logdir" || return 1
  local -a reasons=()

  case "$dep" in
    local-cft)
      ugl_step "(gate) local-cft: bash scripts/local-cft-gate.sh"
      [[ -f "$scratch/scripts/local-cft-gate.sh" ]] || { reasons+=("scripts/local-cft-gate.sh missing in the dependency checkout"); }
      if [[ ${#reasons[@]} -eq 0 ]]; then
        (cd -- "$scratch" && bash scripts/local-cft-gate.sh) 2>&1 | tee -- "$logdir/gate.log"
        rc=${PIPESTATUS[0]}
        if [[ $rc -eq 0 ]] && grep -q '^LOCAL-CFT GATE PASS$' "$logdir/gate.log"; then
          UGL_GATE_LINE="local-cft-gate.sh: LOCAL-CFT GATE PASS"
        else
          UGL_GATE_LINE="local-cft-gate.sh: FAIL (rc=$rc)"
          reasons+=("local-cft gate did not pass (rc=$rc; see $logdir/gate.log)")
        fi
        UGL_WARNINGS="$(grep -cE '^warning: (\./)*LocalClassFieldTheory(\.lean|/)' "$logdir/gate.log" || true)"
      fi
      ;;
    cft)
      ugl_step "(gate) cft: lake build"
      (cd -- "$scratch" && lake build) 2>&1 | tee -- "$logdir/build.log"
      rc=${PIPESTATUS[0]}
      if [[ $rc -eq 0 ]] && tail -n 5 -- "$logdir/build.log" | grep -q 'Build completed successfully'; then
        UGL_GATE_LINE="lake build: Build completed successfully"
      else
        UGL_GATE_LINE="lake build: FAIL (rc=$rc)"
        reasons+=("lake build did not complete successfully (rc=$rc; see $logdir/build.log)")
      fi

      ugl_step "(gate) cft: own-module warnings vs the 7 documented residuals"
      ugl_cft_classify_warnings "$logdir/build.log"
      ugl_log "warning: CFT/… lines: $UGL_WARNINGS (unexpected: $UGL_UNEXPECTED_WARNINGS; documented residuals: ${#UGL_CFT_RESIDUAL_WARNINGS[@]})"
      [[ "$UGL_UNEXPECTED_WARNINGS" -eq 0 ]] || reasons+=("$UGL_UNEXPECTED_WARNINGS own-module warning(s) outside the documented residual locations")

      ugl_step "(gate) cft: banned tokens on added *.lean lines"
      UGL_BANNED="$(ugl_patch_banned_count "$patch")"
      ugl_log "added *.lean lines matching $UGL_BANNED_RE: $UGL_BANNED (of $(ugl_patch_added_lean_lines "$patch" | grep -c . || true) added *.lean lines)"
      [[ "$UGL_BANNED" -eq 0 ]] || reasons+=("$UGL_BANNED added *.lean line(s) contain sorry/admit/native_decide")

      ugl_step "(gate) cft: dashboard strict total (patched <= unpatched)"
      if [[ -z "$baseline" ]]; then
        reasons+=("no unpatched dashboard baseline was provided")
      elif UGL_STRICT_AFTER="$(ugl_cft_strict_total "$scratch" 2> >(tee -- "$logdir/dashboard.log" >&2))"; then
        ugl_log "strict total: $baseline (unpatched) -> $UGL_STRICT_AFTER (patched)"
        [[ "$UGL_STRICT_AFTER" -le "$baseline" ]] || reasons+=("dashboard strict total rose: $baseline -> $UGL_STRICT_AFTER")
        dash_note="$(ugl_cft_dashboard_note "$scratch" "$base")"
        ugl_log "$dash_note"
        git -C "$scratch" checkout -q -- dashboard || true
      else
        UGL_STRICT_AFTER="error"
        reasons+=("dashboard/generate.py failed on the patched tree (see $logdir/dashboard.log)")
      fi
      ;;
    *)
      reasons+=("unknown dependency '$dep'")
      ;;
  esac

  ugl_step "(gate) statement-change detector ($(git -C "$scratch" rev-parse --short "$base" 2>/dev/null)..HEAD, *.lean)"
  # Called in THIS shell (not in a `$(...)` substitution or a pipeline): `ugl_statement_headers`
  # sets UGL_HEADERS_CHANGED, which a subshell would discard, so the summary always said 0.
  ugl_statement_headers "$scratch" "$base" > "$logdir/statement-headers.txt"
  cat -- "$logdir/statement-headers.txt"

  if [[ ${#reasons[@]} -eq 0 ]]; then UGL_RESULT=PASS; else UGL_RESULT=FAIL; fi
  UGL_FAIL_REASONS="$(printf '%s\n' "${reasons[@]:-}" | grep . || true)"

  UGL_SUMMARY="$(
    printf 'gate              : %s (%s)\n' "$UGL_RESULT" "$UGL_GATE_LINE"
    if [[ "$dep" == cft ]]; then
      printf 'warnings (CFT/)   : %s (unexpected: %s; documented residuals: %s)\n' "$UGL_WARNINGS" "$UGL_UNEXPECTED_WARNINGS" "${#UGL_CFT_RESIDUAL_WARNINGS[@]}"
      printf 'banned tokens     : %s (sorry/admit/native_decide on added *.lean lines)\n' "$UGL_BANNED"
      printf 'dashboard strict  : %s -> %s (unpatched -> patched)\n' "$UGL_STRICT_BEFORE" "$UGL_STRICT_AFTER"
      [[ -n "$dash_note" ]] && printf 'dashboard files   : %s\n' "$dash_note"
    else
      printf 'warnings (own)    : %s (LocalClassFieldTheory/ linter notices; tracked debt, not a failure)\n' "$UGL_WARNINGS"
    fi
    printf 'STATEMENT-HEADERS CHANGED: %s\n' "$UGL_HEADERS_CHANGED"
    if [[ -n "$UGL_FAIL_REASONS" ]]; then
      printf 'fail reasons      :\n'
      printf '%s\n' "$UGL_FAIL_REASONS" | sed 's/^/  - /'
    fi
  )"
  printf '%s\n' "$UGL_SUMMARY" > "$logdir/summary.txt"
  [[ "$UGL_RESULT" == PASS ]]
}
