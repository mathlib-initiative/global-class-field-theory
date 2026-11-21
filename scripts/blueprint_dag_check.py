#!/usr/bin/env python3
r"""Static DAG check of `blueprint/src/content.tex` (a review tool, NOT a gate check).

`scripts/blueprint_uses_walk.py` audits the blueprint against the *built* Lean tree and therefore
needs every `\lean{}` name to exist. Before the scaffold (task gcft-01) lands, most `\lean{}` names
are deliberately NEW, so this script checks what can be checked from the blueprint alone, plus the
`\leanok` names against the pinned build:

  1. every node (definition/theorem/lemma/proposition/corollary/remark) has a unique `\label{}`;
  2. every `\uses{}` label (statement and proof) is defined;
  3. the `\uses{}` graph is acyclic;
  4. no `\lean{}` name is listed by two nodes;
  5. no `\lean{}` name lives in the forbidden umbrella namespace `GlobalClassFieldTheory`;
  6. (`--lean`) every name of a `\leanok` node resolves in the pinned environment, and every name of
     a non-`\leanok` node does NOT resolve yet (a NEW name that already exists upstream must be
     reused, i.e. become a `\leanok` node, never redefined);
  7. the analytic chapter is isolated: no node of the chapters labelled in `--isolated-from`
     (default: `chap:formation-module, chap:reciprocity, chap:ideal-theoretic`) reaches a node of the
     chapter `--isolated` (default `chap:analytic`) through `\uses` edges;
  8. statistics: node count, `\leanok` count, NEW Lean names, and the longest `\uses` chain of
     to-prove (non-`\leanok`) nodes (the critical-path depth).

Usage (from the repository root):
  python3 scripts/blueprint_dag_check.py            # static checks 1-5, 7, 8
  python3 scripts/blueprint_dag_check.py --lean     # also check 6 with `lake env lean` (needs a build)

Exit status 0 iff every check that ran passed. Stdlib only.
"""
from __future__ import annotations

import argparse
import collections
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CONTENT = os.path.join(ROOT, "blueprint", "src", "content.tex")
UMBRELLA = "GlobalClassFieldTheory"

NODE_ENVS = ("definition", "theorem", "lemma", "proposition", "corollary", "remark")
RE_TOKEN = re.compile(
    r"\\chapter\*?\{|\\begin\{(" + "|".join(NODE_ENVS + ("proof",)) + r")\}|"
    r"\\end\{(" + "|".join(NODE_ENVS + ("proof",)) + r")\}")


def strip_comments(text: str) -> str:
    out = []
    for line in text.split("\n"):
        buf, i = [], 0
        while i < len(line):
            if line[i] == "\\" and i + 1 < len(line):
                buf.append(line[i:i + 2])
                i += 2
                continue
            if line[i] == "%":
                break
            buf.append(line[i])
            i += 1
        out.append("".join(buf))
    return "\n".join(out)


def braced(body: str, cmd: str) -> list[str]:
    """All arguments of `\\cmd{...}` in body (brace-balanced)."""
    res = []
    for m in re.finditer(r"\\" + cmd + r"\{", body):
        depth, j = 1, m.end()
        while j < len(body) and depth:
            if body[j] == "{":
                depth += 1
            elif body[j] == "}":
                depth -= 1
            j += 1
        res.append(body[m.end():j - 1])
    return res


def split_list(arg: str) -> list[str]:
    return [x.strip() for x in arg.replace("\n", " ").split(",") if x.strip()]


class Node:
    def __init__(self, env, label, chapter, body):
        self.env, self.label, self.chapter = env, label, chapter
        self.lean = [n for a in braced(body, "lean") for n in split_list(a)]
        self.leanok = "\\leanok" in body
        self.uses = [n for a in braced(body, "uses") for n in split_list(a)]
        self.proof_uses: list[str] = []


def parse(path: str):
    text = strip_comments(open(path, encoding="utf-8").read())
    nodes: list[Node] = []
    chapter = None
    pos = 0
    last_node = None
    errors = []
    while True:
        m = RE_TOKEN.search(text, pos)
        if not m:
            break
        tok = m.group(0)
        if tok.startswith("\\chapter"):
            # chapter label = first \label after the chapter command
            lm = re.compile(r"\\label\{([^}]*)\}").search(text, m.end())
            chapter = lm.group(1) if lm else None
            pos = m.end()
            continue
        env = m.group(1)
        if env is None:  # stray \end
            pos = m.end()
            continue
        end = text.find("\\end{" + env + "}", m.end())
        if end < 0:
            errors.append(f"unterminated environment {env} at offset {m.start()}")
            break
        body = text[m.end():end]
        if env == "proof":
            proves = [n for a in braced(body, "proves") for n in split_list(a)]
            target = None
            if proves:
                target = next((n for n in nodes if n.label == proves[0]), None)
            elif last_node is not None:
                target = last_node
            if target is not None:
                target.proof_uses += [n for a in braced(body, "uses") for n in split_list(a)]
        else:
            labels = re.findall(r"\\label\{([^}]*)\}", body)
            if not labels:
                errors.append(f"{env} node without \\label near offset {m.start()}")
            else:
                n = Node(env, labels[0], chapter, body)
                nodes.append(n)
                last_node = n
        pos = end + len("\\end{" + env + "}")
    chapters = []
    for m in re.finditer(r"\\chapter\*?\{", text):
        lm = re.compile(r"\\label\{([^}]*)\}").search(text, m.end())
        if lm:
            chapters.append(lm.group(1))
    return nodes, chapters, errors


def lean_check(names_ok: list[str], names_new: list[str]) -> tuple[list[str], list[str]]:
    """Return (missing \\leanok names, NEW names that already exist)."""
    imports = ["Mathlib", "CFT.NumberTheory.ClassFieldTheory.ClassFormations",
               "CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandG",
               "CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.Periodicity",
               "CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.Reciprocity",
               "CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NakayamaMap",
               "CFT.RepresentationTheory.Homological.TateCohomology.Shapiro",
               "CFT.RepresentationTheory.Homological.TateCohomology.Induced",
               "LocalClassFieldTheory"]
    allnames = sorted(set(names_ok) | set(names_new))
    src = "\n".join(f"import {i}" for i in imports) + "\n"
    src += "open Lean in\n#eval show CoreM Unit from do\n  let env ← getEnv\n"
    src += "  let names : List String := [" + ", ".join(f'"{n}"' for n in allnames) + "]\n"
    src += "  for s in names do\n    IO.println s!\"{if env.contains s.toName then \"OK\" else \"NO\"} {s}\"\n"
    with tempfile.TemporaryDirectory() as td:
        f = os.path.join(td, "BlueprintDagCheck.lean")
        open(f, "w", encoding="utf-8").write(src)
        r = subprocess.run(["lake", "env", "lean", f], cwd=ROOT, capture_output=True, text=True)
    status = {}
    for line in r.stdout.splitlines():
        parts = line.split(" ", 1)
        if len(parts) == 2 and parts[0] in ("OK", "NO"):
            status[parts[1].strip()] = parts[0] == "OK"
    if not status:
        sys.stderr.write(r.stdout + r.stderr)
        raise SystemExit("blueprint_dag_check: Lean probe produced no output")
    missing = [n for n in names_ok if not status.get(n, False)]
    existing = [n for n in names_new if status.get(n, False)]
    return missing, existing


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean", action="store_true", help="check \\lean names against the build")
    ap.add_argument("--isolated", default="chap:analytic")
    ap.add_argument("--isolated-from",
                    default="chap:formation-module,chap:reciprocity,chap:ideal-theoretic")
    args = ap.parse_args()

    nodes, chapters, errors = parse(CONTENT)
    ok = not errors
    for e in errors:
        print("PARSE ERROR:", e)

    by_label: dict[str, Node] = {}
    for n in nodes:
        if n.label in by_label:
            print(f"DUPLICATE LABEL: {n.label}")
            ok = False
        by_label[n.label] = n

    for n in nodes:
        for u in n.uses + n.proof_uses:
            if u not in by_label:
                print(f"DANGLING \\uses: {n.label} -> {u}")
                ok = False

    # acyclicity (statement + proof edges)
    edges = {n.label: [u for u in n.uses + n.proof_uses if u in by_label] for n in nodes}
    color = {k: 0 for k in edges}
    cycle = []

    def dfs(v, stack):
        color[v] = 1
        stack.append(v)
        for w in edges[v]:
            if color[w] == 1:
                cycle.append(stack[stack.index(w):] + [w])
                return True
            if color[w] == 0 and dfs(w, stack):
                return True
        stack.pop()
        color[v] = 2
        return False

    sys.setrecursionlimit(10000)
    for v in edges:
        if color[v] == 0 and dfs(v, []):
            break
    if cycle:
        print("CYCLE:", " -> ".join(cycle[0]))
        ok = False

    owner = collections.defaultdict(list)
    for n in nodes:
        for name in n.lean:
            owner[name].append(n.label)
            if name.split(".")[0] == UMBRELLA:
                print(f"UMBRELLA NAMESPACE: {n.label}: {name}")
                ok = False
    for name, labs in owner.items():
        if len(labs) > 1:
            print(f"\\lean NAME LISTED TWICE: {name} in {', '.join(labs)}")
            ok = False

    # isolation of the analytic chapter
    if not cycle:
        iso = args.isolated
        frm = set(split_list(args.isolated_from))
        memo: dict[str, bool] = {}

        def reaches(v):
            if v in memo:
                return memo[v]
            memo[v] = False
            r = by_label[v].chapter == iso or any(reaches(w) for w in edges[v])
            memo[v] = r
            return r

        for n in nodes:
            if n.chapter in frm and reaches(n.label):
                print(f"ISOLATION VIOLATION: {n.label} ({n.chapter}) reaches {iso}")
                ok = False

    # statistics
    to_prove = [n for n in nodes if not n.leanok and n.env != "remark"]
    new_names = sorted({nm for n in nodes if not n.leanok for nm in n.lean})
    ok_names = sorted({nm for n in nodes if n.leanok for nm in n.lean})
    depth: dict[str, int] = {}
    pred: dict[str, str | None] = {}

    def longest(v):
        if v in depth:
            return depth[v]
        best, arg = 0, None
        for w in edges[v]:
            if not by_label[w].leanok and by_label[w].env != "remark":
                d = longest(w)
                if d > best:
                    best, arg = d, w
        node = by_label[v]
        depth[v] = best + (0 if node.leanok or node.env == "remark" else 1)
        pred[v] = arg
        return depth[v]

    if not cycle:
        for n in nodes:
            longest(n.label)
        top = max(nodes, key=lambda n: depth[n.label])
        chain, v = [], top.label
        while v is not None:
            chain.append(v)
            v = pred.get(v)
    per_chapter = collections.Counter(n.chapter for n in nodes)
    print(f"nodes: {len(nodes)} (remarks {sum(n.env == 'remark' for n in nodes)}); "
          f"\\leanok nodes: {sum(n.leanok for n in nodes)}; to-prove nodes: {len(to_prove)}")
    print(f"\\lean names: {len(owner)} (reused upstream: {len(ok_names)}, NEW for gcft-01: "
          f"{len(new_names)})")
    print("nodes per chapter: " + ", ".join(f"{c}={per_chapter[c]}" for c in chapters))
    if not cycle:
        print(f"critical-path depth (longest \\uses chain of to-prove nodes): {depth[top.label]}")
        print("  " + " <- ".join(chain))

    if args.lean:
        missing, existing = lean_check(ok_names, new_names)
        for nm in missing:
            print(f"\\leanok NAME DOES NOT RESOLVE: {nm}  ({', '.join(owner[nm])})")
        for nm in existing:
            print(f"NEW NAME ALREADY EXISTS UPSTREAM (reuse it): {nm}  ({', '.join(owner[nm])})")
        if missing or existing:
            ok = False
        else:
            print(f"lean: all {len(ok_names)} \\leanok names resolve; none of the "
                  f"{len(new_names)} NEW names exists yet")

    print("blueprint DAG check: " + ("OK" if ok else "FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
