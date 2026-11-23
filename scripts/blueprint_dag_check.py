#!/usr/bin/env python3
r"""Static DAG check of `blueprint/src/content.tex` (a review tool, NOT a gate check).

`scripts/blueprint_uses_walk.py` audits the `\uses{}` edges against the built Lean tree. This script
checks what can be checked without a build (the blueprint, plus the `-- blueprint: <label>` anchors
of the Lean sources), and with `--lean` every `\lean{}` name against the build.

`\leanok` has two meanings, and a node's `\lean{}` list is homogeneous under either:

  * reused upstream (scaffold-time): every name of the node is a declaration of Mathlib, CFT_clean
    (`CFT.*`) or local-cft (`LocalClassFieldTheory.*`), reused here and never redefined;
  * proved in-repo (proof phase; the binding Protocol of every node task and `blueprint/README.md`):
    every name of the node is a NEW declaration of a `GlobalClassFieldTheory.*` module, and all of
    them are sorry-free and axiom-clean at the kernel level (axioms within `propext`,
    `Classical.choice`, `Quot.sound`); `\leanok` then marks the statement and its `proof`.

Every other node is a to-prove node: its names are all NEW (realised by the scaffold with `sorry`
bodies until proved), and none may exist upstream. The checks:

  1. every node (definition/theorem/lemma/proposition/corollary/remark) has a unique `\label{}`;
  2. every `\uses{}` label (statement and proof) is defined;
  3. the `\uses{}` graph is acyclic;
  4. no `\lean{}` name is listed by two nodes;
  5. no `\lean{}` name lives in the forbidden umbrella namespace `GlobalClassFieldTheory`;
  6. (`--lean`) two-tier `\leanok` check against the build, in ONE Lean run
     (`lake env lean --run scripts/axiom_sweep.lean --names ...`, the axiom sweep's reachability
     walk; a name is upstream or in-repo by the prefix of its defining module, exactly as the
     sweep's `projectDecls` decides):
       a. every name of a `\leanok` node resolves, either upstream or in a `GlobalClassFieldTheory`
          module, and the node does not mix the two;
       b. every in-repo name of a `\leanok` node is axiom-clean: no `sorryAx` (nor any other axiom
          outside `propext`, `Classical.choice`, `Quot.sound`) is reachable from it;
       c. no name of a to-prove node exists upstream (a NEW name that already exists upstream must
          be reused, i.e. become a reused-upstream `\leanok` node, never redefined);
       d. the static split of the `\leanok` nodes (statistics below) agrees with the build;
  7. the analytic chapter is isolated: no node of the chapters labelled in `--isolated-from`
     (default: `chap:formation-module, chap:reciprocity, chap:ideal-theoretic`) reaches a node of
     the chapter `--isolated` (default `chap:analytic`) through `\uses` edges;
  8. statistics: node count, `\leanok` nodes and names split into reused upstream / proved in-repo,
     the NEW names of to-prove nodes, and the longest `\uses` chain of to-prove nodes (the
     critical-path depth; every `\leanok` node counts as done).

The static split of 8 needs no build: a `\leanok` node counts as proved in-repo iff a declaration
under `GlobalClassFieldTheory/` carries its `-- blueprint: <label>` anchor (the scaffold convention:
the anchor sits directly above every declaration a node names), and as reused upstream otherwise.
Check 6d confirms it against the defining modules. With `--lean`, an informational line also lists
the to-prove nodes whose declarations are all already axiom-clean (by the Protocol such a node gets
`\leanok`, usually from the task that certifies it); it does not affect the exit status.

Usage (from the repository root):
  python3 scripts/blueprint_dag_check.py            # static checks 1-5, 7, 8
  python3 scripts/blueprint_dag_check.py --lean     # also check 6 (needs a current `lake build`)
  python3 scripts/blueprint_dag_check.py --lean --list   # ... and every name with its class
  python3 scripts/blueprint_dag_check.py --content /tmp/draft.tex [--lean]   # check another copy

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
SWEEP = os.path.join("scripts", "axiom_sweep.lean")
UMBRELLA = "GlobalClassFieldTheory"
# The axioms a proved in-repo (`\leanok`) declaration may reach (the gate also allows `sorryAx`).
CLEAN_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
# Imported beside the root `GlobalClassFieldTheory` by the check-6 probe, so that an upstream name
# the project does not import (yet) still resolves.
UPSTREAM_IMPORTS = [
    "Mathlib", "CFT.NumberTheory.ClassFieldTheory.ClassFormations",
    "CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandG",
    "CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.Periodicity",
    "CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.Reciprocity",
    "CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NakayamaMap",
    "CFT.RepresentationTheory.Homological.TateCohomology.Shapiro",
    "CFT.RepresentationTheory.Homological.TateCohomology.Induced",
    "CFT.RepresentationTheory.Homological.TateCohomology.FilteredColimit",
    "CFT.RepresentationTheory.Homological.TateCohomology.Products",
    "CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandLattice",
    "LocalClassFieldTheory"]

sys.path.insert(0, os.path.join(ROOT, "dashboard"))
import generate  # noqa: E402  (reuse lean_files: the project's own Lean sources)

RE_ANCHOR = re.compile(r"^\s*--\s*blueprint:\s*(\S+)\s*$")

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


def anchored_labels() -> set[str]:
    """The labels named by a `-- blueprint: <label>` anchor in the project's Lean sources."""
    labels: set[str] = set()
    for path in generate.lean_files():
        with open(path, encoding="utf-8") as fh:
            for line in fh:
                m = RE_ANCHOR.match(line)
                if m:
                    labels.add(m.group(1))
    return labels


class Resolved:
    """What the build says about one `\\lean{}` name."""

    def __init__(self, status: str, module: str = "", axioms: tuple[str, ...] = ()):
        self.status, self.module, self.axioms = status, module, axioms  # MISSING|UPSTREAM|PROJECT

    @property
    def unclean(self) -> list[str]:
        return [a for a in self.axioms if a not in CLEAN_AXIOMS]


def lean_probe(names: list[str]) -> dict[str, Resolved]:
    """Resolve every name against the build in one run of the axiom sweep's per-name mode."""
    with tempfile.TemporaryDirectory() as td:
        listing = os.path.join(td, "blueprint-names.txt")
        with open(listing, "w", encoding="utf-8") as fh:
            fh.write("".join(n + "\n" for n in names))
        cmd = ["lake", "env", "lean", "--run", SWEEP, "--names", listing, *UPSTREAM_IMPORTS]
        r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    res: dict[str, Resolved] = {}
    end = None
    for line in r.stdout.splitlines():
        f = line.split("\t")
        if f[0] == "NAME" and len(f) == 3 and f[2] == "MISSING":
            res[f[1]] = Resolved("MISSING")
        elif f[0] == "NAME" and len(f) == 4 and f[2] == "UPSTREAM":
            res[f[1]] = Resolved("UPSTREAM", f[3])
        elif f[0] == "NAME" and len(f) == 5 and f[2] == "PROJECT":
            res[f[1]] = Resolved("PROJECT", f[3], tuple(a for a in f[4].split(",") if a))
        elif f[0] == "END" and len(f) == 2:
            end = f[1]
    if r.returncode != 0 or end != str(len(names)) or set(res) != set(names):
        sys.stderr.write(r.stdout[-4000:] + r.stderr[-4000:])
        raise SystemExit("blueprint_dag_check: the Lean probe failed or is incomplete "
                         f"(exit {r.returncode}); is the project built (`lake build`)?")
    return res


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean", action="store_true", help="check \\lean names against the build")
    ap.add_argument("--list", action="store_true",
                    help="with --lean: also print every \\lean name with its class and module")
    ap.add_argument("--content", default=CONTENT, help="the blueprint file (default: %(default)s)")
    ap.add_argument("--isolated", default="chap:analytic")
    ap.add_argument("--isolated-from",
                    default="chap:formation-module,chap:reciprocity,chap:ideal-theoretic")
    args = ap.parse_args()
    if args.list and not args.lean:
        ap.error("--list needs --lean")

    nodes, chapters, errors = parse(args.content)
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

    # statistics; the static split: a `\leanok` node is proved in-repo iff it is anchored in Lean
    anchored = anchored_labels()
    to_prove = [n for n in nodes if not n.leanok and n.env != "remark"]
    ok_nodes = [n for n in nodes if n.leanok]
    inrepo_nodes = [n for n in ok_nodes if n.label in anchored]
    reused_nodes = [n for n in ok_nodes if n.label not in anchored]
    new_names = sorted({nm for n in nodes if not n.leanok for nm in n.lean})
    ok_names = sorted({nm for n in ok_nodes for nm in n.lean})
    inrepo_names = sorted({nm for n in inrepo_nodes for nm in n.lean})
    reused_names = sorted({nm for n in reused_nodes for nm in n.lean})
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
          f"\\leanok nodes: {len(ok_nodes)} (reused upstream: {len(reused_nodes)}, proved in-repo: "
          f"{len(inrepo_nodes)}); to-prove nodes: {len(to_prove)}")
    print(f"\\lean names: {len(owner)} (reused upstream: {len(reused_names)}; NEW: "
          f"{len(inrepo_names) + len(new_names)} = proved in-repo {len(inrepo_names)} + "
          f"to prove {len(new_names)})")
    print("nodes per chapter: " + ", ".join(f"{c}={per_chapter[c]}" for c in chapters))
    if not cycle:
        print(f"critical-path depth (longest \\uses chain of to-prove nodes): {depth[top.label]}")
        print("  " + " <- ".join(chain))

    if args.lean:
        probe = lean_probe(sorted(owner))
        bad = 0
        for n in ok_nodes:
            res = {nm: probe[nm] for nm in n.lean}
            up = [nm for nm in n.lean if res[nm].status == "UPSTREAM"]
            here = [nm for nm in n.lean if res[nm].status == "PROJECT"]
            for nm in n.lean:
                if res[nm].status == "MISSING":
                    print(f"\\leanok NAME DOES NOT RESOLVE: {nm}  ({n.label})")
                    bad += 1
            if up and here:
                print(f"MIXED \\leanok NODE: {n.label}: reused upstream {', '.join(up)}; "
                      f"in-repo {', '.join(here)}")
                bad += 1
            for nm in here:
                if res[nm].unclean:
                    print(f"\\leanok NAME NOT AXIOM-CLEAN: {nm}  ({n.label}; {res[nm].module}) "
                          f"reaches {', '.join(res[nm].unclean)}")
                    bad += 1
            if n.lean and len(up) == len(n.lean) and n.label in anchored:
                print(f"\\leanok SPLIT DISAGREES WITH THE BUILD: {n.label}: its names are reused "
                      f"upstream, but `-- blueprint: {n.label}` anchors a project declaration")
                bad += 1
            if n.lean and len(here) == len(n.lean) and n.label not in anchored:
                print(f"\\leanok SPLIT DISAGREES WITH THE BUILD: {n.label}: its names are defined "
                      f"in-repo, but no declaration carries `-- blueprint: {n.label}`")
                bad += 1
        for nm in new_names:
            if probe[nm].status == "UPSTREAM":
                print(f"NEW NAME ALREADY EXISTS UPSTREAM (reuse it): {nm}  "
                      f"({', '.join(owner[nm])}; {probe[nm].module})")
                bad += 1
        if bad:
            ok = False
        else:
            realised = sum(probe[nm].status == "PROJECT" for nm in new_names)
            print(f"lean: all {len(ok_names)} \\leanok names resolve: {len(reused_names)} reused "
                  f"upstream, {len(inrepo_names)} proved in-repo (axioms within "
                  f"{', '.join(CLEAN_AXIOMS)}); none of the {len(new_names)} NEW names of "
                  f"to-prove nodes exists upstream ({realised} realised in-repo, "
                  f"{len(new_names) - realised} not yet)")
        ready = [n.label for n in to_prove if n.lean
                 and all(probe[nm].status == "PROJECT" and not probe[nm].unclean for nm in n.lean)]
        print(f"info (not a check): {len(ready)} to-prove node(s) whose declarations are all "
              f"axiom-clean, i.e. ready for \\leanok" + (": " + ", ".join(ready) if ready else ""))
        if args.list:
            for n in nodes:
                for nm in n.lean:
                    r = probe[nm]
                    if r.status == "MISSING":
                        cls = "not realised"
                    elif r.status == "UPSTREAM":
                        cls = "reused upstream" if n.leanok else "NEW, EXISTS UPSTREAM"
                    elif r.unclean:
                        cls = ("\\leanok, " if n.leanok else "to prove, ") + "reaches " + \
                            ", ".join(r.unclean)
                    else:
                        cls = "proved in-repo" if n.leanok else "to prove, axiom-clean"
                    print(f"  {cls:<24} {nm}  ({n.label}; {r.module or '-'})")

    print("blueprint DAG check: " + ("OK" if ok else "FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
