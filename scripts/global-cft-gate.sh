#!/usr/bin/env bash
# Global Class Field Theory — the blueprint-first sorry-scaffolding gate.
#
# Runs as both the per-contribution gate (validation_commands) and the pre-merge
# gate (pre_merge_validation_commands). Progress is the MONOTONE FALL of the sorry
# frontier, NOT a hard zero — but every hole must be honest. The checks:
#
#   (1) lake build green                    — the scaffold typechecks; sorries are well-typed holes
#   (2) sorry census <= baseline            — the frontier may only shrink (scripts/.sorry-baseline)
#   (2b) dashboard fresh + census agrees    — dashboard/SUMMARY.md regenerated & committed; its sorry
#                                             total equals the census (mechanical anti-drift guard)
#   (2c) aggregator completeness            — every content module is imported (transitively) by the
#                                             root module, so nothing escapes the honesty sweep
#   (3) axiom honesty                       — kernel #print-axioms sweep: every project decl uses only
#                                             {propext, Classical.choice, Quot.sound, sorryAx}; this
#                                             catches a sneaked `axiom` AND `native_decide`
#   (4) blueprint-anchored                  — every sorried decl maps to a \lean{} blueprint node
#   (5) naming lint + own-module warnings   — no project-umbrella namespace (Mathlib-style naming);
#                                             ANY `warning:` on an own module in the build log FAILS
#                                             (Lean's `declaration uses 'sorry'` notice excepted:
#                                             it is the anchored frontier governed by (2)-(4))
#   (6) debt tracking                       — every strict marker site (respectTransparency,
#                                             maxHeartbeats, maxRecDepth, set_option, erw,
#                                             native_decide, seam) has a cause + note in
#                                             dashboard/annotations.json (keyed module::marker::decl)
#   (7) dependency pins locked              — lake-manifest.json revs of cft / localClassFieldTheory /
#                                             mathlib equal scripts/.dependency-pins
#
# Policies (upstream-ready from day one):
#   * any own-module warning fails the gate — fix at source, never `set_option linter.* false`,
#     `@[nolint]` or `@[allow_numeric_proj]` (dependency warnings — `.lake/packages/...`, `CFT/...`,
#     `LocalClassFieldTheory/...` — are their owners' debt, tracked in their own ledgers, not counted);
#   * debt is never hidden, never untracked — a strict marker without an annotations.json entry fails
#     (6); an entry is a justification or a dated promise to remove, never a hiding place;
#   * pins are operator-owned — workers never run `lake update`; a pin bump is the operator's
#     procedure (move scripts/.dependency-pins and the manifest together), and (7) catches drift.
#
# A green build is necessary, NOT sufficient: (2b)+(3)+(4)+(6) are the honesty guard that
# "green scaffold" is not the same as "honest progress" (statement rot, hidden holes, silent debt).
set -uo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(dirname -- "$SCRIPT_DIR")"
cd "$ROOT"

PY="${PYTHON:-python3}"
fail() { echo "GLOBAL-CFT GATE FAIL — $1" >&2; exit 1; }
step() { echo; echo "=== $1 ==="; }

# --- (1) lake build green --------------------------------------------------------------------------
step "(1) lake build"
BUILD_LOG="$(mktemp)"
if ! lake build 2>&1 | tee "$BUILD_LOG"; then
  fail "lake build returned non-zero (see errors above)"
fi
if grep -qE '^error:' "$BUILD_LOG"; then
  fail "lake build emitted errors"
fi
echo "build: green"

# --- (2) sorry census ratchet ----------------------------------------------------------------------
step "(2) sorry census (<= baseline)"
"$PY" scripts/sorry_census.py --check || fail "sorry frontier rose above the baseline"

# --- (2b) dashboard freshness + census cross-check -------------------------------------------------
step "(2b) dashboard fresh + census agreement"
GEN_OUT="$("$PY" dashboard/generate.py)" || fail "dashboard/generate.py errored"
echo "$GEN_OUT"
DASH_SORRIES="$(printf '%s\n' "$GEN_OUT" | sed -n 's/^[[:space:]]*sorries[[:space:]]*:[[:space:]]*\([0-9][0-9]*\).*/\1/p' | head -1)"
CENSUS_SORRIES="$("$PY" scripts/sorry_census.py --total)"
if [[ -z "$DASH_SORRIES" ]]; then fail "could not parse dashboard sorry total"; fi
if [[ "$DASH_SORRIES" != "$CENSUS_SORRIES" ]]; then
  fail "census drift: dashboard says $DASH_SORRIES sorries, sorry_census says $CENSUS_SORRIES"
fi
# The dashboard must be regenerated and committed with the contribution (debt rides every PR).
if ! git diff --quiet -- dashboard/SUMMARY.md 2>/dev/null; then
  fail "dashboard/SUMMARY.md is stale — run 'python3 dashboard/generate.py' and commit it"
fi
echo "dashboard: fresh; census agrees ($CENSUS_SORRIES sorries)"

# --- (2c) aggregator completeness ------------------------------------------------------------------
step "(2c) aggregator completeness (every module reachable from the root)"
"$PY" scripts/aggregator_check.py || fail "a content module is not imported by the root (would escape the sweep)"

# --- (3) axiom honesty sweep -----------------------------------------------------------------------
step "(3) axiom honesty (kernel #print-axioms sweep)"
# Defense-in-depth grep bans on comment-stripped source (the sweep is the real check;
# these catch the obvious before a slow Lean run and document intent).
BANNED="$("$PY" - <<'PY'
import os, re, sys
sys.path.insert(0, "dashboard")
import generate
bad = []
root_mod = os.path.join(generate.ROOT, "GlobalClassFieldTheory.lean")
for p in generate.lean_files():
    if os.path.abspath(p) == root_mod:
        continue
    with open(p, encoding="utf-8") as fh:
        for i, line in enumerate(generate.strip_comments(fh.read()), 1):
            s = line.strip()
            m = re.match(r"(axiom|unsafe)\s", s)
            if m:
                bad.append(f"{generate.module_name(p)}:{i}: raw {m.group(1)}")
            elif s.startswith("@[implemented_by"):
                bad.append(f"{generate.module_name(p)}:{i}: @[implemented_by]")
            elif re.search(r"\bnative_decide\b", s):
                # Fast-fail; the kernel sweep below also catches it (Lean.ofReduceBool), but a
                # textual hit gives a clearer, earlier error than a slow Lean run.
                bad.append(f"{generate.module_name(p)}:{i}: native_decide (banned — taints #print axioms)")
for b in bad:
    print(b)
PY
)"
if [[ -n "$BANNED" ]]; then
  echo "$BANNED" >&2
  fail "banned honesty-hole construct (raw axiom / unsafe / implemented_by / native_decide)"
fi
# The real check: kernel-level axiom sweep (scripts/axiom_sweep.lean). INVOCATION is
# confirmed by the axiom-sweep driver's own contract; see scripts/axiom_sweep.lean header.
if [[ -f scripts/axiom_sweep.lean ]]; then
  # The driver prints "AXIOM SWEEP PASS …" or "AXIOM SWEEP FAIL …"; anything else with a non-zero
  # exit is the sweep NOT running (lake/lean/git error — e.g. the 2026-11-22 shared-packages
  # `.git/config` lock race), which must not be reported as an axiom finding.
  SWEEP_OUT="$(lake env lean --run scripts/axiom_sweep.lean 2>&1)"; SWEEP_RC=$?
  printf '%s\n' "$SWEEP_OUT"
  if (( SWEEP_RC != 0 )); then
    if grep -q 'AXIOM SWEEP FAIL' <<<"$SWEEP_OUT"; then fail "axiom sweep found a non-whitelist axiom"
    else fail "axiom sweep did not complete (lake/lean error above, not an axiom finding) — rerun"; fi
  fi
else
  fail "scripts/axiom_sweep.lean missing (the honesty sweep is mandatory)"
fi

# --- (4) blueprint-anchored ------------------------------------------------------------------------
step "(4) blueprint anchoring"
"$PY" scripts/blueprint_anchor.py || fail "orphan scaffolding (sorried decl with no blueprint node)"

# --- (5) naming lint + own-module warnings ---------------------------------------------------------
step "(5) naming lint (no umbrella namespace)"
"$PY" scripts/naming_lint.py || fail "umbrella-namespace naming violation"
# Own-module warnings are a HARD FAIL. Count ONLY notices on THIS repo's own modules: the build log
# also replays the dependencies' warnings (`.lake/packages/...`, `CFT/...`, `LocalClassFieldTheory/...`),
# which are their owners' debt (tracked in their own ledgers), not ours. A warning line is
# `warning: <path>:<line>:<col>: …`; ours reference the root `GlobalClassFieldTheory.lean` or the
# `GlobalClassFieldTheory/` tree. The fix is always at source — a suppression is itself banned by (6).
# The ONE exception is Lean's `declaration uses 'sorry'` notice: it is not a linter finding but the
# footprint of an anchored scaffold hole, which this gate already governs — counted and ratcheted
# by (2), cross-checked by (2b), whitelisted as `sorryAx` (and nothing else) by (3), anchored to a
# `\lean{}` node by (4) — and it cannot be "fixed at source" except by the proof itself. Excluding
# exactly that message (and only it) keeps the hard fail on every genuine own-module warning.
WARN_RE='^warning: GlobalClassFieldTheory(\.lean|/)'
SORRY_NOTICE_RE=': declaration uses `sorry`$'
SORRY_NOTICES="$(grep -E "$WARN_RE" "$BUILD_LOG" 2>/dev/null | grep -cE "$SORRY_NOTICE_RE" || true)"
WARNS="$(grep -E "$WARN_RE" "$BUILD_LOG" 2>/dev/null | grep -cvE "$SORRY_NOTICE_RE" || true)"
WARNS="${WARNS:-0}"
if [[ "$WARNS" -gt 0 ]]; then
  grep -E "$WARN_RE" "$BUILD_LOG" | grep -vE "$SORRY_NOTICE_RE" | head -40 >&2
  fail "$WARNS own-module linter warning(s) — fix at source (never set_option linter.* false / @[nolint] / @[allow_numeric_proj])"
fi
echo "own-module warnings: 0 (any own-module warning fails the gate); ${SORRY_NOTICES:-0} 'declaration uses sorry' notice(s) = the anchored frontier of (2)/(4)"

# --- (6) debt tracking: every strict marker site annotated -----------------------------------------
step "(6) debt tracking (every strict marker site has a cause + note in dashboard/annotations.json)"
# Uses the dashboard's own scanner (generate.strict_sites) so the gate and the tracker can never
# disagree on what a site is or how it is keyed (`module::marker::decl`, the same key a
# `removable:false` justification uses). A `set_option linter.* false`, `@[nolint]` or
# `@[allow_numeric_proj]` is not debt to annotate but a suppression: a violation outright.
DEBT_OUT="$("$PY" - <<'PY'
import re, sys
sys.path.insert(0, "dashboard")
import generate

RE_LINTER_OFF = re.compile(r"set_option\s+linter\.[\w.]+\s+false\b")
RE_SUPPRESS = re.compile(r"@\[[^\]]*\b(?:nolint|allow_numeric_proj)\b")

ann = generate.load_annotations()
sites = generate.strict_sites()
missing, banned = [], []
for key, mod, marker, decl, line in sites:
    item = ann.get(key)
    ok = (
        isinstance(item, dict)
        and str(item.get("cause") or "").strip()
        and str(item.get("note") or "").strip()
    )
    if not ok:
        missing.append(f"  {key}  ({mod}:{line})")
# Suppressions: scanned on the comment-stripped source of every own module.
for p in generate.lean_files():
    mod = generate.module_name(p)
    with open(p, encoding="utf-8") as fh:
        for i, line in enumerate(generate.strip_comments(fh.read()), 1):
            if RE_LINTER_OFF.search(line) or RE_SUPPRESS.search(line):
                banned.append(f"  {mod}:{i}: {line.strip()}")
if banned:
    print("banned linter suppression(s) — fix the warning at source:")
    print("\n".join(banned))
if missing:
    print("strict debt site(s) without a cause + note in dashboard/annotations.json:")
    print("\n".join(missing))
if banned:
    print(f"banned linter suppression ({len(banned)} site(s): set_option linter.* false / @[nolint] / "
          f"@[allow_numeric_proj]) — fix at source, never suppress")
    sys.exit(1)
if missing:
    print(f"untracked strict debt ({len(missing)} site(s) without an annotations.json cause/note) — "
          f"debt is never hidden and never silent")
    sys.exit(1)
print(f"debt tracking OK: {len(sites)} strict site(s), all annotated")
PY
)"
DEBT_RC=$?
if [[ $DEBT_RC -ne 0 ]]; then
  printf '%s\n' "$DEBT_OUT" | head -n -1 >&2
  fail "$(printf '%s\n' "$DEBT_OUT" | tail -n 1)"
fi
echo "$DEBT_OUT"

# --- (7) dependency pins locked --------------------------------------------------------------------
step "(7) dependency pins locked (lake-manifest.json == scripts/.dependency-pins)"
# Pins are operator-owned: `scripts/.dependency-pins` (lines `name<TAB>sha`) is the contract, and the
# manifest's `rev` for every pinned package must equal it. Workers never run `lake update`.
[[ -f scripts/.dependency-pins ]] || fail "scripts/.dependency-pins missing (pins are operator-owned; the file is mandatory)"
if [[ ! -f lake-manifest.json ]]; then
  echo "pins: manifest absent (fresh shell) — skipping"
else
  PINS_OUT="$("$PY" - <<'PY'
import json, sys
pins = []
with open("scripts/.dependency-pins", encoding="utf-8") as fh:
    for raw in fh:
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) < 2:
            print(f"malformed pin line in scripts/.dependency-pins: {line!r} (want `name<TAB>sha`)")
            sys.exit(1)
        pins.append((parts[0], parts[1]))
with open("lake-manifest.json", encoding="utf-8") as fh:
    manifest = {p.get("name"): p.get("rev") for p in json.load(fh).get("packages", [])}
drift = []
for name, sha in pins:
    rev = manifest.get(name)
    if rev != sha:
        drift.append(
            f"dependency pin drift: {name} manifest={rev or 'missing'} pinned={sha} — "
            f"pins are operator-owned (pin bump procedure), workers never run lake update"
        )
if drift:
    print("\n".join(drift))
    sys.exit(1)
print("pins OK: " + " ".join(f"{name}={sha[:7]}" for name, sha in pins))
PY
)"
  PINS_RC=$?
  if [[ $PINS_RC -ne 0 ]]; then fail "$PINS_OUT"; fi
  echo "$PINS_OUT"
fi

rm -f "$BUILD_LOG"
echo
echo "GLOBAL-CFT GATE PASS"
