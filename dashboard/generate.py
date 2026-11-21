#!/usr/bin/env python3
"""Technical-debt dashboard generator for global-class-field-theory.

Compact, stdlib-only. Run from the repo root (or anywhere):

    python3 dashboard/generate.py

Walks every `.lean` under the repo (the root `GlobalClassFieldTheory.lean` and the
`GlobalClassFieldTheory/` tree), strips comments, counts the debt markers below per
module and in total, and regenerates `dashboard/SUMMARY.md` (+ a self-contained
`dashboard/index.html`). This is the *single live tracker*: never hand-copy a number
it produces into `TechDebt.md`.

Debt taxonomy (marker -> detection -> severity):

  sorry        : word `sorry` / `admit` / `sorryAx`                    CRITICAL (frontier)
  respectT     : `set_option backward.isDefEq.respectTransparency[.*] false`  MEDIUM (headline)
  maxHeartbeats: `set_option [synthInstance.]maxHeartbeats`            LOW-MED
  maxRecDepth  : `set_option [synthInstance.]maxRecDepth`              LOW-MED
  set_option   : any other `set_option ... in`                        LOW
  erw          : each rewrite inside `erw [ ... ]` (counted per rewrite)  LOW
  native_decide: word `native_decide`                                 LOW
  seam         : `@[implicit_reducible]`, `attribute [local implicit_reducible]`,
                 `attribute [local instance]`, `local irreducible`    LOW (often the cure)
  change       : word `change` / `convert`                            SOFT (not strict debt)

Strict total = respectT + maxHeartbeats + maxRecDepth + set_option + erw
             + native_decide + seam.  `change`/`convert` are soft (excluded).
Sorries are the proof frontier and are reported as their own first-class metric.

`respectTransparency` flags are split removable vs justified via
`dashboard/annotations.json` (keyed `module::marker::decl` -> {removable, cause, note}):
an item annotated `removable:false` with a `cause` is justified debt (e.g. Mathlib
itself guards the identical carrier), kept visible in source but moved out of the
removable count.

Every strict marker site is enumerated by `strict_sites()` as
`(key, module, marker, decl, line)` with `key = module::marker::decl` and marker in
{respectTransparency, maxHeartbeats, maxRecDepth, set_option, erw, native_decide, seam}
(e.g. `GlobalClassFieldTheory.Foundations.Place::respectTransparency::completion_isLocalField`).
The gate's check (6) requires every such key to carry a `cause` and a `note` in
`annotations.json`; it is the same key a `removable:false` justification uses, so one
entry serves both purposes. Debt is never hidden and never untracked.

`## Dependencies` reports the pinned revisions of `cft`, `localClassFieldTheory` and
`mathlib` (from `lake-manifest.json`; `n/a` before the first `lake update`) beside the
strict / respectTransparency / sorry figures each dependency's own committed
`dashboard/SUMMARY.md` records (read from `.lake/packages/<pkg>/dashboard/SUMMARY.md`;
`unavailable` until the packages are materialised), and counts the open dependency-change
proposals under `upstream/<pkg>/<proposal>/`. All of it is a deterministic function of the
tree + pins, so SUMMARY.md stays byte-reproducible for the gate's freshness check.
"""

from __future__ import annotations

import datetime
import html
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
ANNOTATIONS = os.path.join(HERE, "annotations.json")
SUMMARY = os.path.join(HERE, "SUMMARY.md")
INDEX = os.path.join(HERE, "index.html")
MANIFEST = os.path.join(ROOT, "lake-manifest.json")
PACKAGES_DIR = os.path.join(ROOT, ".lake", "packages")
UPSTREAM_DIR = os.path.join(ROOT, "upstream")
# The two repos this one instantiates (rows with their own debt figures) + Mathlib (rev only).
DEPENDENCIES = ["cft", "localClassFieldTheory"]
DEPENDENCIES_REV_ONLY = ["mathlib"]

# --- marker regexes (applied to comment-stripped source) ---------------------
RE_SORRY = re.compile(r"\b(sorry|admit|sorryAx)\b")
RE_RESPECTT = re.compile(
    r"set_option\s+backward\.isDefEq\.respectTransparency(?:\.\w+)?\s+false"
)
RE_MAXHB = re.compile(r"set_option\s+(?:\w+\.)*maxHeartbeats\b")
RE_MAXREC = re.compile(r"set_option\s+(?:\w+\.)*maxRecDepth\b")
RE_SETOPT = re.compile(r"set_option\s+([\w.]+)")
RE_ERW = re.compile(r"\berw\s*\[")
RE_NATIVE = re.compile(r"\bnative_decide\b")
RE_SEAM = re.compile(
    r"@\[\s*implicit_reducible"
    r"|attribute\s*\[\s*local\s+implicit_reducible"
    r"|attribute\s*\[\s*local\s+instance"
    r"|local\s+irreducible"
)
RE_CHANGE = re.compile(r"\b(change|convert)\b")

# declaration keywords, to attribute a marker to the nearest preceding decl name
RE_DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:public\s+|private\s+|protected\s+|noncomputable\s+|scoped\s+|local\s+)*"
    r"(theorem|lemma|def|instance|abbrev|structure|class|inductive|example)\b"
    r"\s+([A-Za-z_][A-Za-z0-9_'.]*)?"
)

# strict-debt classes, in the order they appear in the totals table
STRICT_CLASSES = [
    ("respectTransparency", "medium"),
    ("maxHeartbeats", "low"),
    ("maxRecDepth", "low"),
    ("set_option (other)", "low"),
    ("erw", "low"),
    ("native_decide", "low"),
    ("seam", "low"),
]

# marker names used in annotation keys (`module::marker::decl`) — one per strict class, in
# the same order; `set_option` is the key form of the "set_option (other)" class
STRICT_MARKERS = [
    "respectTransparency",
    "maxHeartbeats",
    "maxRecDepth",
    "set_option",
    "erw",
    "native_decide",
    "seam",
]


def strip_comments(src: str) -> list[str]:
    """Return source as a list of lines with comments blanked (line numbers preserved).

    Handles `--` line comments and `/- ... -/` block comments (nested). Blanks the
    commented spans with spaces so column/line positions are unchanged.
    """
    out = []
    depth = 0  # block-comment nesting depth
    for line in src.splitlines():
        buf = []
        i, n = 0, len(line)
        while i < n:
            two = line[i : i + 2]
            if depth > 0:
                if two == "-/":
                    depth -= 1
                    buf.append("  ")
                    i += 2
                elif two == "/-":
                    depth += 1
                    buf.append("  ")
                    i += 2
                else:
                    buf.append(" ")
                    i += 1
            else:
                if two == "/-":
                    depth += 1
                    buf.append("  ")
                    i += 2
                elif two == "--":
                    buf.append(" " * (n - i))  # rest of line is a comment
                    break
                else:
                    buf.append(line[i])
                    i += 1
        out.append("".join(buf))
    return out


# A column-0 modifier that scopes the NEXT command: `set_option … in`, `attribute […] in`,
# `open … in`, or a bare attribute line `@[…]`. Markers on such a line belong to the declaration
# that FOLLOWS (the one the modifier scopes), not to the previous one.
RE_FORWARD_MODIFIER = re.compile(
    r"^(?:set_option\b.*\s+in|attribute\s*\[.*\]\s+in|open\b.*\s+in|@\[[^\]]*\])\s*$"
)


def nearest_decl(lines: list[str], idx: int) -> str:
    """Name of the declaration the line `idx` belongs to (best-effort).

    A column-0 modifier line that scopes the next command (`set_option … in`, `attribute […] in`,
    `open … in`, a bare `@[…]` line) is attributed to the declaration it precedes — so the flag on
    `set_option … in` / `theorem foo` is keyed `::foo`, which is what `annotations.json` keys name.
    Any other line (inside a proof body, an indented in-proof `set_option … in`) is attributed to
    the nearest preceding declaration keyword; `<file>` if there is none.
    """
    if RE_FORWARD_MODIFIER.match(lines[idx]):
        for j in range(idx + 1, len(lines)):
            m = RE_DECL.match(lines[j])
            if m:
                return m.group(2) or "<anonymous>"
            if lines[j].strip() and not RE_FORWARD_MODIFIER.match(lines[j]):
                break  # the scoped command is not a declaration (`section`, `#check`, …)
    for j in range(idx, -1, -1):
        m = RE_DECL.match(lines[j])
        if m:
            return m.group(2) or "<anonymous>"
    return "<file>"


def count_erw_rewrites(line: str) -> int:
    """Number of rewrites in each `erw [ ... ]` on a line (top-level commas + 1)."""
    total = 0
    for m in RE_ERW.finditer(line):
        i = m.end()  # just past the '['
        depth = 1
        rewrites = 1
        while i < len(line) and depth > 0:
            c = line[i]
            if c in "[(":
                depth += 1
            elif c in "])":
                depth -= 1
            elif c == "," and depth == 1:
                rewrites += 1
            i += 1
        total += rewrites
    return total


def module_name(path: str) -> str:
    rel = os.path.relpath(path, ROOT)
    return rel[:-5].replace(os.sep, ".") if rel.endswith(".lean") else rel


def lean_files() -> list[str]:
    files = []
    root_mod = os.path.join(ROOT, "GlobalClassFieldTheory.lean")
    if os.path.isfile(root_mod):
        files.append(root_mod)
    tree = os.path.join(ROOT, "GlobalClassFieldTheory")
    for dirpath, dirnames, filenames in os.walk(tree):
        dirnames[:] = [d for d in dirnames if d != ".lake"]
        for fn in sorted(filenames):
            if fn.endswith(".lean"):
                files.append(os.path.join(dirpath, fn))
    return sorted(files)


def load_annotations() -> dict:
    if not os.path.isfile(ANNOTATIONS):
        return {}
    with open(ANNOTATIONS, encoding="utf-8") as fh:
        data = json.load(fh)
    return data.get("items", data) if isinstance(data, dict) else {}


def scan_file(path: str, ann: dict) -> dict:
    mod = module_name(path)
    with open(path, encoding="utf-8") as fh:
        lines = strip_comments(fh.read())

    counts = {name: 0 for name, _ in STRICT_CLASSES}
    counts["sorry"] = 0
    counts["change (soft)"] = 0
    files_flagged = set()
    # respectTransparency items, each classified removable vs justified
    rt_removable = 0
    rt_justified = 0

    for idx, line in enumerate(lines):
        if not line.strip():
            continue
        counts["sorry"] += len(RE_SORRY.findall(line))

        for m in RE_RESPECTT.finditer(line):
            counts["respectTransparency"] += 1
            decl = nearest_decl(lines, idx)
            key = f"{mod}::respectTransparency::{decl}"
            item = ann.get(key)
            if item and item.get("removable") is False and item.get("cause"):
                rt_justified += 1
            else:
                rt_removable += 1

        counts["maxHeartbeats"] += len(RE_MAXHB.findall(line))
        counts["maxRecDepth"] += len(RE_MAXREC.findall(line))
        # "other" set_option: a set_option not already counted above
        for m in RE_SETOPT.finditer(line):
            opt = m.group(1)
            if "respectTransparency" in opt or "maxHeartbeats" in opt or "maxRecDepth" in opt:
                continue
            counts["set_option (other)"] += 1

        counts["erw"] += count_erw_rewrites(line)
        counts["native_decide"] += len(RE_NATIVE.findall(line))
        counts["seam"] += len(RE_SEAM.findall(line))
        counts["change (soft)"] += len(RE_CHANGE.findall(line))

    return {
        "module": mod,
        "counts": counts,
        "rt_removable": rt_removable,
        "rt_justified": rt_justified,
    }


def line_markers(line: str) -> list[str]:
    """Strict markers present on one comment-stripped line, one entry per occurrence.

    Same regexes and the same `set_option` exclusions as `scan_file`, so the gate's site
    list and the dashboard's counts cannot disagree on what a marker is. (`erw` is one entry
    per `erw [` call here; the totals table counts it per rewrite.)
    """
    found: list[str] = []
    found += ["respectTransparency"] * len(RE_RESPECTT.findall(line))
    found += ["maxHeartbeats"] * len(RE_MAXHB.findall(line))
    found += ["maxRecDepth"] * len(RE_MAXREC.findall(line))
    for m in RE_SETOPT.finditer(line):
        opt = m.group(1)
        if "respectTransparency" in opt or "maxHeartbeats" in opt or "maxRecDepth" in opt:
            continue
        found.append("set_option")
    found += ["erw"] * len(RE_ERW.findall(line))
    found += ["native_decide"] * len(RE_NATIVE.findall(line))
    found += ["seam"] * len(RE_SEAM.findall(line))
    return found


def strict_sites(paths: list[str] | None = None) -> list[tuple[str, str, str, str, int]]:
    """Every strict-marker site in the project: `(key, module, marker, decl, line)`.

    `key = f"{module}::{marker}::{decl}"` with marker in STRICT_MARKERS and `decl` the
    nearest enclosing declaration (`nearest_decl`); `line` is 1-based. This is the list the
    gate's check (6) holds against `annotations.json` (every key needs a cause + note), and
    the key is the one a `removable:false` justification uses.
    """
    sites: list[tuple[str, str, str, str, int]] = []
    for path in (paths if paths is not None else lean_files()):
        mod = module_name(path)
        with open(path, encoding="utf-8") as fh:
            lines = strip_comments(fh.read())
        for idx, line in enumerate(lines):
            if not line.strip():
                continue
            markers = line_markers(line)
            if not markers:
                continue
            decl = nearest_decl(lines, idx)
            for marker in markers:
                sites.append((f"{mod}::{marker}::{decl}", mod, marker, decl, idx + 1))
    return sites


# --- dependencies: pins + the dependencies' own debt ledgers -------------------

RE_DEP_SORRIES = re.compile(r"\*\*(\d+)\*\* sorries")


def manifest_revs() -> dict[str, str] | None:
    """`name -> rev` from lake-manifest.json; None when the manifest does not exist yet."""
    if not os.path.isfile(MANIFEST):
        return None
    with open(MANIFEST, encoding="utf-8") as fh:
        data = json.load(fh)
    return {
        p["name"]: str(p.get("rev") or "")
        for p in data.get("packages", [])
        if isinstance(p, dict) and p.get("name")
    }


def short_rev(rev: str) -> str:
    return rev[:12] if re.fullmatch(r"[0-9a-f]{40}", rev or "") else (rev or "n/a")


def dep_summary_figures(pkg: str) -> dict | None:
    """Figures from `.lake/packages/<pkg>/dashboard/SUMMARY.md`, or None if it is absent.

    Reads the `## Totals` table rows `**total (strict)**` -> strict and `respectTransparency`
    -> that count, and the `**N** sorries` frontier line (local-cft has it; CFT_clean's ledger
    does not -> None). Deterministic given the pin: the file is committed in the dependency.
    """
    path = os.path.join(PACKAGES_DIR, pkg, "dashboard", "SUMMARY.md")
    if not os.path.isfile(path):
        return None
    fig: dict = {"strict": None, "respectTransparency": None, "sorries": None}
    in_totals = False
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            if line.startswith("#"):
                in_totals = line.strip() == "## Totals"
            m = RE_DEP_SORRIES.search(line)
            if m and fig["sorries"] is None:
                fig["sorries"] = int(m.group(1))
            if in_totals and line.startswith("|"):
                cells = [c.strip() for c in line.strip().strip("|").split("|")]
                if len(cells) < 2:
                    continue
                label = cells[0].strip("*").strip()
                val = cells[1].strip("*").strip()
                if not val.isdigit():
                    continue
                if label == "total (strict)":
                    fig["strict"] = int(val)
                elif label == "respectTransparency":
                    fig["respectTransparency"] = int(val)
    return fig


def dependency_rows() -> list[dict]:
    """One row per dependency: package, rev (or n/a), strict, respectTransparency, sorries."""
    revs = manifest_revs()
    rows = []
    for pkg in DEPENDENCIES + DEPENDENCIES_REV_ONLY:
        rev = (revs or {}).get(pkg) or "n/a"
        row = {"package": pkg, "rev": rev, "strict": "—", "respectTransparency": "—", "sorries": "—"}
        if pkg in DEPENDENCIES:
            fig = dep_summary_figures(pkg)
            if fig is None:
                row.update(strict="unavailable", respectTransparency="unavailable", sorries="unavailable")
            else:
                for k in ("strict", "respectTransparency", "sorries"):
                    row[k] = fig[k] if fig[k] is not None else "n/a"
        rows.append(row)
    return rows


def open_proposals() -> list[str]:
    """`<pkg>/<proposal>` for every directory `upstream/<pkg>/<proposal>/` (`.gitkeep` ignored)."""
    out: list[str] = []
    if not os.path.isdir(UPSTREAM_DIR):
        return out
    for pkg in sorted(os.listdir(UPSTREAM_DIR)):
        pdir = os.path.join(UPSTREAM_DIR, pkg)
        if not os.path.isdir(pdir):
            continue
        for prop in sorted(os.listdir(pdir)):
            if os.path.isdir(os.path.join(pdir, prop)):
                out.append(f"{pkg}/{prop}")
    return out


def git_hash() -> str:
    try:
        out = subprocess.run(
            ["git", "-C", ROOT, "rev-parse", "--short", "HEAD"],
            capture_output=True, text=True, timeout=10,
        )
        if out.returncode == 0:
            return out.stdout.strip()
    except Exception:
        pass
    return "unknown"


def md_table(header: list[str], rows: list[list], aligns: list[str]) -> str:
    sep = []
    for a in aligns:
        if a == "r":
            sep.append("---:")
        elif a == "c":
            sep.append(":---:")
        else:
            sep.append("---")
    lines = ["| " + " | ".join(header) + " |", "|" + "|".join(sep) + "|"]
    for row in rows:
        lines.append("| " + " | ".join(str(c) for c in row) + " |")
    return "\n".join(lines)


def build(scans: list[dict]) -> dict:
    totals = {name: 0 for name, _ in STRICT_CLASSES}
    totals["sorry"] = 0
    totals["change (soft)"] = 0
    files_with = {k: 0 for k in totals}
    rt_removable = rt_justified = 0

    for s in scans:
        c = s["counts"]
        for k in totals:
            totals[k] += c[k]
            if c[k] > 0:
                files_with[k] += 1
        rt_removable += s["rt_removable"]
        rt_justified += s["rt_justified"]

    strict_total = sum(totals[name] for name, _ in STRICT_CLASSES)
    return {
        "totals": totals,
        "files_with": files_with,
        "strict_total": strict_total,
        "rt_removable": rt_removable,
        "rt_justified": rt_justified,
    }


def render_summary(scans: list[dict], agg: dict) -> str:
    # SUMMARY.md must be a DETERMINISTIC function of the source tree: the gate's freshness
    # check (git diff --quiet) compares a fresh regeneration against the committed copy, so any
    # volatile value (date, HEAD hash) would make it perpetually "stale" — the very commit that
    # records SUMMARY.md changes the hash SUMMARY.md would embed. Volatile provenance (date) lives
    # only in the gitignored dashboard/index.html twin.
    t = agg["totals"]
    fw = agg["files_with"]

    parts = []
    parts.append("# Technical debt — live summary")
    parts.append("")
    parts.append(
        "Generated by `python3 dashboard/generate.py` · interactive view (with timestamp): "
        "`dashboard/index.html` (self-contained — open in a browser) · playbook, log & "
        "Mathlib TODOs: [`TechDebt.md`](../TechDebt.md)"
    )
    parts.append("")
    parts.append(
        "> This file is **generated** by `python3 dashboard/generate.py`; it is the single "
        "live tracker. Do not hand-edit it, and never hand-copy a number from it into "
        "`TechDebt.md`."
    )
    parts.append("")

    # --- proof frontier (sorry census) ---
    parts.append("## Proof frontier (sorry census)")
    parts.append("")
    sorry_files = sorted(
        ((s["module"], s["counts"]["sorry"]) for s in scans if s["counts"]["sorry"] > 0),
        key=lambda r: (-r[1], r[0]),
    )
    parts.append(
        f"**{t['sorry']}** sorries across **{len(sorry_files)}** files. The census is "
        f"monotone non-increasing: the gate rejects any change that raises it."
    )
    parts.append("")
    if sorry_files:
        parts.append(md_table(["module", "sorries"], sorry_files, ["l", "r"]))
    else:
        parts.append("_No sorries — frontier closed._")
    parts.append("")

    # --- totals ---
    parts.append("## Totals")
    parts.append("")
    rows = []
    for name, sev in STRICT_CLASSES:
        rows.append([name, t[name], fw[name]])
    rows.append(["**total (strict)**", f"**{agg['strict_total']}**",
                 f"**{sum(1 for s in scans if any(s['counts'][n] for n, _ in STRICT_CLASSES))}**"])
    rows.append(["change *(soft)*", t["change (soft)"], fw["change (soft)"]])
    parts.append(md_table(["class", "open", "files"], rows, ["l", "r", "r"]))
    parts.append("")
    med = sum(t[n] for n, sev in STRICT_CLASSES if sev == "medium")
    low = sum(t[n] for n, sev in STRICT_CLASSES if sev == "low")
    parts.append(f"Severity: {med} medium · {low} low · {t['change (soft)']} soft")
    parts.append("")
    parts.append(
        "*soft = recommended cleanup, not strict debt (`change`/`convert` restate a goal up "
        "to defeq); excluded from the strict total.*"
    )
    parts.append("")

    # --- respectTransparency split ---
    parts.append("### respectTransparency — removable vs. justified")
    parts.append("")
    parts.append(
        "A `respectTransparency` flag is **removable** debt by default. It becomes **justified** "
        "only when `dashboard/annotations.json` records `removable:false` with a `cause` — e.g. "
        "Mathlib itself guards the identical carrier with the same flag (upstream-mirrored), or "
        "the seam is intrinsic (a `DEFAULT-FAIL` no reducibility lever can clear). Justified "
        "flags stay visible in source but are moved out of the removable count."
    )
    parts.append("")
    parts.append(md_table(
        ["respectTransparency", "flags"],
        [
            ["strict total (in source)", t["respectTransparency"]],
            ["— justified (not removable)", agg["rt_justified"]],
            ["— **removable** (open to honest removal)", f"**{agg['rt_removable']}**"],
        ],
        ["l", "r"],
    ))
    parts.append("")

    # --- per-module table ---
    parts.append("## Per module")
    parts.append("")
    active = [s for s in scans
              if s["counts"]["sorry"] or any(s["counts"][n] for n, _ in STRICT_CLASSES)
              or s["counts"]["change (soft)"]]
    if active:
        rows = []
        for s in sorted(active, key=lambda s: s["module"]):
            c = s["counts"]
            other = c["maxHeartbeats"] + c["maxRecDepth"] + c["set_option (other)"]
            misc = c["native_decide"] + c["seam"]
            rows.append([
                s["module"], c["sorry"], c["respectTransparency"],
                other, c["erw"], misc, c["change (soft)"],
            ])
        parts.append(md_table(
            ["module", "sorry", "respectT", "set_opt", "erw", "misc", "change"],
            rows, ["l", "r", "r", "r", "r", "r", "r"],
        ))
    else:
        parts.append(
            "_No debt markers in any module — all-zero baseline. Every count stays zero until "
            "the swarm lands content; the gate enforces monotone-non-increasing sorries and a "
            "non-rising strict total._"
        )
    parts.append("")

    # --- dependencies (pins + their own ledgers) ---
    parts.append("## Dependencies")
    parts.append("")
    parts.append(
        "Pinned revisions from `lake-manifest.json` (pins are operator-owned; the gate's check (7) "
        "holds them to `scripts/.dependency-pins`) beside the figures each dependency's own "
        "committed `dashboard/SUMMARY.md` records (read from `.lake/packages/<pkg>/dashboard/"
        "SUMMARY.md`; `unavailable` until the packages are materialised, `n/a` where a ledger has "
        "no such row). Their debt is tracked in their own ledgers and never re-counted here."
    )
    parts.append("")
    dep_rows = []
    for r in dependency_rows():
        rev = f"`{short_rev(r['rev'])}`" if r["rev"] != "n/a" else "n/a"
        dep_rows.append([r["package"], rev, r["strict"], r["respectTransparency"], r["sorries"]])
    parts.append(md_table(
        ["package", "pinned rev", "strict debt", "respectTransparency", "sorries"],
        dep_rows, ["l", "l", "r", "r", "r"],
    ))
    parts.append("")
    props = open_proposals()
    parts.append(f"Open dependency-change proposals: {len(props)}")
    for p in props:
        parts.append(f"- `upstream/{p}/`")
    parts.append("")
    parts.append(f"_Scanned {len(scans)} module(s)._")
    parts.append("")
    return "\n".join(parts)


def render_index(scans: list[dict], agg: dict) -> str:
    today = datetime.date.today().isoformat()
    t = agg["totals"]
    rows = "".join(
        f"<tr><td>{html.escape(name)}</td><td class=n>{t[name]}</td></tr>"
        for name, _ in STRICT_CLASSES
    )
    mod_rows = ""
    for s in sorted(scans, key=lambda s: s["module"]):
        c = s["counts"]
        if not (c["sorry"] or any(c[n] for n, _ in STRICT_CLASSES) or c["change (soft)"]):
            continue
        other = c["maxHeartbeats"] + c["maxRecDepth"] + c["set_option (other)"]
        misc = c["native_decide"] + c["seam"]
        mod_rows += (
            f"<tr><td>{html.escape(s['module'])}</td>"
            f"<td class=n>{c['sorry']}</td><td class=n>{c['respectTransparency']}</td>"
            f"<td class=n>{other}</td><td class=n>{c['erw']}</td>"
            f"<td class=n>{misc}</td><td class=n>{c['change (soft)']}</td></tr>"
        )
    if not mod_rows:
        mod_rows = '<tr><td colspan=7 class=z>all-zero baseline — no debt markers</td></tr>'
    dep_rows = ""
    for r in dependency_rows():
        rev = short_rev(r["rev"]) if r["rev"] != "n/a" else "n/a"
        dep_rows += (
            f"<tr><td>{html.escape(r['package'])}</td><td><code>{html.escape(rev)}</code></td>"
            f"<td class=n>{html.escape(str(r['strict']))}</td>"
            f"<td class=n>{html.escape(str(r['respectTransparency']))}</td>"
            f"<td class=n>{html.escape(str(r['sorries']))}</td></tr>"
        )
    props = open_proposals()
    props_html = (
        "".join(f"<li><code>upstream/{html.escape(p)}/</code></li>" for p in props)
        if props else ""
    )
    return f"""<!doctype html>
<meta charset=utf-8>
<title>global-CFT technical debt</title>
<style>
 :root {{ color-scheme: light dark; }}
 body {{ font: 15px/1.5 system-ui, sans-serif; max-width: 60rem; margin: 2rem auto; padding: 0 1rem; }}
 h1 {{ font-size: 1.4rem; }} .sub {{ opacity: .7; font-size: .9rem; }}
 table {{ border-collapse: collapse; margin: 1rem 0; width: 100%; }}
 th, td {{ border: 1px solid #8884; padding: .3rem .6rem; text-align: left; }}
 td.n {{ text-align: right; font-variant-numeric: tabular-nums; }}
 td.z {{ text-align: center; opacity: .6; }}
 .big {{ font-size: 2rem; font-weight: 700; }}
</style>
<h1>global-class-field-theory — technical debt</h1>
<p class=sub>Generated {today} · <code>python3 dashboard/generate.py</code> · the live tracker is
<code>dashboard/SUMMARY.md</code>; this page is its twin.</p>
<p>Proof frontier: <span class=big>{t['sorry']}</span> sorries &nbsp;·&nbsp;
   strict debt: <span class=big>{agg['strict_total']}</span> &nbsp;·&nbsp;
   removable respectTransparency: <span class=big>{agg['rt_removable']}</span></p>
<h2>Totals</h2>
<table><tr><th>class</th><th>open</th></tr>{rows}</table>
<h2>Per module</h2>
<table><tr><th>module</th><th>sorry</th><th>respectT</th><th>set_opt</th><th>erw</th>
<th>misc</th><th>change</th></tr>{mod_rows}</table>
<h2>Dependencies</h2>
<p class=sub>Pinned revisions from <code>lake-manifest.json</code> (operator-owned; gate check 7 holds
them to <code>scripts/.dependency-pins</code>) beside each dependency's own committed
<code>dashboard/SUMMARY.md</code> figures.</p>
<table><tr><th>package</th><th>pinned rev</th><th>strict debt</th><th>respectTransparency</th>
<th>sorries</th></tr>{dep_rows}</table>
<p>Open dependency-change proposals: <b>{len(props)}</b></p>{"<ul>" + props_html + "</ul>" if props else ""}
"""


def main() -> int:
    ann = load_annotations()
    files = lean_files()
    scans = [scan_file(p, ann) for p in files]
    agg = build(scans)

    with open(SUMMARY, "w", encoding="utf-8") as fh:
        fh.write(render_summary(scans, agg))
    with open(INDEX, "w", encoding="utf-8") as fh:
        fh.write(render_index(scans, agg))

    print(f"scanned {len(files)} file(s)")
    print(f"  sorries        : {agg['totals']['sorry']}")
    print(f"  strict debt    : {agg['strict_total']}")
    print(f"  respectT (rm/just): {agg['rt_removable']}/{agg['rt_justified']}")
    deps = " · ".join(
        f"{r['package']}@{short_rev(r['rev'])}"
        + (f" strict={r['strict']} respectT={r['respectTransparency']} sorry={r['sorries']}"
           if r["package"] in DEPENDENCIES else "")
        for r in dependency_rows()
    )
    print(f"  dependencies   : {deps}")
    print(f"  proposals      : {len(open_proposals())} open dependency-change proposal(s)")
    print(f"wrote {os.path.relpath(SUMMARY, ROOT)} and {os.path.relpath(INDEX, ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
