feat(TateCohomology): Tate cohomology of a finite group commutes with filtered colimits

Dependency-change proposal `upstream/cft/0002-tate-cohomology-colimit` from
global-class-field-theory (task `gcft-175-tate-cohomology-colimit-upstream`), against CFT_clean
`main@e73f1a875292af6fb881aaaf89bbb1dad9bec878` (the rev pinned in `scripts/.dependency-pins`).
Three commits, `series.patch` (`git format-patch e73f1a875..HEAD --stdout`): the Lean (the new
module and its `new_modules` entry), CFT_clean's own ledger entry (`TechDebt.md` §G45), and the
dashboard regenerated at that entry.

## What

A new module `CFT/RepresentationTheory/Homological/TateCohomology/FilteredColimit.lean` (153
lines; sorry-free, axiom-clean — `propext`, `Classical.choice`, `Quot.sound` — no `set_option`, no
`erw`, no strict-debt marker, no warning) and its `new_modules` entry in
`tasks/sources/reshaped_modules.json` (PORT_STANDARD rule 5: a genuinely new module with no
port-source counterpart is recorded there). No existing Lean file is modified, and nothing in
CFT_clean imports the new module, so no existing build artifact changes. The series also carries
CFT_clean's own bookkeeping ("dashboard + TechDebt.md move with every PR"): see the files touched,
below.

| declaration | content |
|---|---|
| `groupHomology.chainsEvalIsoCochainsEval [Finite G] (n : ℕ)` | `chainsFunctor k G ⋙ eval n ≅ cochainsFunctor k G ⋙ eval n`: `((Fin n → G) →₀ A) ≅ ((Fin n → G) → A)` (`Finsupp.linearEquivFunOnFinite`), natural in `A` |
| `groupHomology.preservesColimitsOfShape_chainsFunctor` | finite `G`, filtered `J`: `PreservesColimitsOfShape J (chainsFunctor k G)` |
| `TateCohomology.preservesColimitsOfShape_tateComplexFunctor` | finite `G`, filtered `J`: `PreservesColimitsOfShape J (tateComplexFunctor k G)` |
| `TateCohomology.preservesColimitsOfShape_tateCohomologyFunctor` | finite `G`, filtered `J`, `n : ℤ`: `PreservesColimitsOfShape J (tateCohomologyFunctor n)` |
| `TateCohomology.isColimitTateCohomologyOfIsFiltered` | the deliverable, below |

The deliverable, with **exactly** the statement of the global repository's scaffold
(`GlobalClassFieldTheory/IdeleCohomology/TateCohomology.lean`, blueprint node
`thm:tate-cohomology-colimit`):

```lean
noncomputable def TateCohomology.isColimitTateCohomologyOfIsFiltered {k G : Type u} [CommRing k]
    [Group G] [Fintype G] {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ Rep.{u} k G)
    (c : Cocone F) (hc : IsColimit c) (n : ℤ) : IsColimit ((tateCohomologyFunctor n).mapCocone c)
```

(`tateCohomologyFunctor`/`tateComplexFunctor` are Mathlib's,
`Mathlib/RepresentationTheory/Homological/TateCohomology/Basic.lean`.) The elaborated type was
compared with the global scaffold's: identical (`#check` of both constants, and the scaffold
statement closed by the upstream term in a scratch file importing the new module together with
`CFT.NumberTheory.ClassFieldTheory.ClassFormations`).

## Proof

The Tate counterpart of `ContinuousCohomology.preservesColimitsOfShape_groupCohomologyFunctor`
(`ContCohomology/FiniteGroupCohomologyColimit.lean`), from the same ingredients — no new
infrastructure:

* colimits of complexes are computed degreewise (`HomologicalComplex.preservesColimitsOfShape_of_eval`);
  in degree `n ≥ 0` the Tate complex is the cochain functor in degree `n`
  (`TateCohomology.tateComplex.evalNonneg`), which preserves filtered colimits for finite `G`
  (CFT_clean's `ContinuousCohomology.preservesColimitsOfShape_cochainsFunctor`); in degree `-(n+1)`
  it is the chain functor in degree `n` (`TateCohomology.tateComplex.evalNeg`), naturally isomorphic
  for finite `G` to the cochain functor in degree `n` (`chainsEvalIsoCochainsEval`; naturality by
  Mathlib's `chainsMap_id_f_hom_eq_mapRange` and `cochainsMap_id_f_hom_eq_compLeft`);
* `tateCohomologyFunctor n = tateComplexFunctor k G ⋙ homologyFunctor _ _ n` (`unfold`), and the
  homology functor preserves filtered colimits (CFT_clean's
  `ContinuousCohomology.CofilteredSystem.preservesColimitsOfShape_homologyFunctor`, the AB5 input);
* `isColimitOfPreserves`.

## Why — the global node that needs it

NSW, *Cohomology of Number Fields* 2nd ed., proof of (8.1.2): `Ĥⁿ(G, J_L) = ⊕_v Ĥⁿ(G_w, L_wˣ)` is
obtained from the `S`-idèle level `Ĥⁿ(G, J_{L,S}) = ⊕_{v∈S} Ĥⁿ(G_w, L_wˣ)` by passing to the
directed union `J_L = ⋃_S J_{L,S}`, which needs exactly this lemma (hard node 2 (c) of the global
spine brief; brief §4 lists it as a CFT_clean dependency change). Global nodes:

* `thm:tate-cohomology-colimit` — `TateCohomology.isColimitTateCohomologyOfIsFiltered` (this
  proposal; the global declaration stays `sorry` + anchored until the pin bump);
* its users: `thm:idele-cohomology` (`IsGlobalField.IdeleGroup.tateCohomologyIso`) and through it
  `thm:idele-h1` (`H¹(G, J_L) = 0`), `thm:idele-h2-local-brauer` (`H²(G, J_L) = ⊕_v Br`),
  `thm:idele-norm-image` (idèlic norms are local norms), and their descendants (the Brauer group
  sequence, Hasse's norm theorem).

## CFT_clean files touched

* `CFT/RepresentationTheory/Homological/TateCohomology/FilteredColimit.lean` — new (imports
  `CFT.RepresentationTheory.Homological.ContCohomology.FiniteGroupCohomologyColimit` and
  `Mathlib.RepresentationTheory.Homological.TateCohomology.Basic`);
* `tasks/sources/reshaped_modules.json` — one `new_modules` entry (merged by the `jsonunion`
  driver, `.gitattributes`);
* `TechDebt.md` — a new Part III entry **§G45** (second commit): what is added and why, strict
  792 → 792 and `respectTransparency` 431 → 431, the 7 documented residual warnings (0 unexpected),
  "additive — no existing statement changed; 5 new declaration headers", and the measured
  upstream-only term seam at `preservesColimitsOfShape_tateCohomologyFunctor`
  (`unfold tateCohomologyFunctor`; not budgeted by CFT_clean, PORT_STANDARD rule 4);
* `dashboard/SUMMARY.md` and `dashboard/index.html` — regenerated by `python3 dashboard/generate.py`
  at the §G45 commit (third commit). Besides the stamp, two things change in `index.html`:
  `totalModules` 1267 → 1268, and the downstream-module count (`blast`, +1 each) of the three
  debt-carrying modules that the new module imports transitively (`ContCohomology.ContinuousCochain`,
  `ContCohomology.FunctorLimit`, `ContCohomology.ModuleColimit`). No item is added or removed.
  `SUMMARY.md` changes only in its stamp line.

Three things to know when cutting the PR from this series:

* **The §G number is provisional, and it now collides.** The worker brief numbers the entry after
  the highest §G on CFT_clean's *current* `main`. When the series was written that was §G44
  (proposal 0003 = PR #62, `822d37df`, merged after this series' base), hence §G45 and not the §G44
  that the pinned rev would suggest. Since then proposal `0004-herbrand-lattice` has landed as PR #63
  (`66d91e10`) with its own entry as §G45. As the brief provides, the cutter renumbers this one:
  §G46, or §G47 if `0001-tate-cohomology-pi` (which also takes §G46) is cut first. The strings to
  rename are the `### G45.` heading and the `§G45`/`G45:` in the subjects and messages of commits 2
  and 3. The entry's body cites only §G43 and §G44.
* **The bookkeeping hunks need a 3-way resolution against current `main`.** They apply cleanly on
  the base `e73f1a875`. Rehearsed on `main` @ `66d91e10`, with `git am --3way` in a throwaway clone
  and CFT_clean's `jsonunion` merge driver configured
  (`merge.jsonunion.driver = python3 scripts/json_union_merge.py %O %A %B`, as `.gitattributes`
  names it):
  1. Commit 1 applies. The driver merges its `new_modules` entry next to #63's. Without the driver,
     git reports a textual conflict in `tasks/sources/reshaped_modules.json`; resolve it by keeping
     both entries.
  2. Commit 2 stops on `TechDebt.md`, where #62's §G44 and #63's §G45 sit at the same place (all
     three insert after §G43). Keep every entry, this one last and renumbered.
  3. Commit 3 stops on the two dashboard files. Re-run `python3 dashboard/generate.py`. In the
     rehearsal this gave strict 792, `respectTransparency` 431 and `totalModules` 1269: the pin's
     1267, plus #63's module, plus this one.
* **`series.patch` is 11.9 MB.** `index.html` keeps its data in one JSON line of about 5.9 MB, and
  a text diff carries that line twice (`-` and `+`). The stamp names the §G45 commit as it was
  created in the authoring clone (`aee3ea2c`). `git am` re-creates the commits with new hashes, so
  the regeneration after the 3-way resolution also refreshes the stamp.

## Adoption diff (global repo, lands WITH the operator's pin bump)

Same-named declarations in both repositories break the build as soon as the global module imports
the new CFT_clean module, so the bump and the adoption land together:

1. operator: `lake update cft` (moves `lake-manifest.json`) and the `cft` line of
   `scripts/.dependency-pins` to the merge commit;
2. apply `adoption.diff` (in this directory; reproduced below): in
   `GlobalClassFieldTheory/IdeleCohomology/TateCohomology.lean` add
   `public import CFT.RepresentationTheory.Homological.TateCohomology.FilteredColimit`, **delete**
   the local sorried `isColimitTateCohomologyOfIsFiltered` (with its `-- blueprint:` anchor) and
   update the module docstring; in `blueprint/src/content.tex` keep
   `\lean{TateCohomology.isColimitTateCohomologyOfIsFiltered}` (same name, now upstream), add
   `\leanok` to the node's statement and to its `proof`; add the new module to `UPSTREAM_IMPORTS` in
   `scripts/blueprint_dag_check.py`, the list of dependency modules that define the blueprint's
   reused upstream names. Its `--lean` probe imports that list beside the root module. Since
   gcft-03 (`d7a7591`) the root is imported too, and after this step it reaches the new module, so
   the line is redundant for resolution; it keeps the list complete. The hunk was rebased onto that
   list when the branch merged `main` @ `2c9ce6d`. The `TateCohomology.lean` docstring hunk was
   rebased when the branch merged `main` @ `f628403`. There, proposal 0001 (gcft-173) had rewritten
   the module docstring's "Implementation notes" to describe `thm:tate-cohomology-pi` as proved
   upstream. The hunk now keeps those sentences verbatim and changes only the parts about the
   colimit node. The `content.tex` hunk is unchanged apart from its line numbers;
3. `python3 scripts/sorry_census.py --set-baseline` (the census falls by exactly 1: the deleted
   declaration's single anchored `sorry`; 369 → 368 in the dry run below, on `main@7ecaccb`),
   `python3 dashboard/generate.py`, and delete this directory
   `upstream/cft/0002-tate-cohomology-colimit/` (the dashboard counts every directory under
   `upstream/<pkg>/` as an open proposal);
4. `\leanok` sweep: no downstream node becomes sorry-free by this alone (`thm:idele-cohomology` still
   waits for `thm:s-idele-cohomology`), so only `thm:tate-cohomology-colimit` gets `\leanok`.

**Dry run (done, 2026-11-21):** a scratch clone of the global repo at `main@7ecaccb` whose
`.lake/packages/cft` was the patched CFT_clean scratch (commit `daa3befb`) of a first PASS run of
`upstream_check.sh` on an earlier version of this patch — identical Lean; only the wording of the
`new_modules` reason in `reshaped_modules.json` changed since — with `lake-manifest.json` and
`scripts/.dependency-pins` of the scratch set to that commit (simulating the bump) and
`localClassFieldTheory` a private copy (so that no shared build could be touched), and with steps
1–3 applied: `lake build` green (only global modules
rebuilt), `#print axioms TateCohomology.isColimitTateCohomologyOfIsFiltered` =
`[propext, Classical.choice, Quot.sound]`, `bash scripts/global-cft-gate.sh` → `GLOBAL-CFT GATE
PASS` (census 368 ≤ 368, axiom sweep 1017 decls, anchoring, naming, debt, pins), and
`python3 scripts/blueprint_dag_check.py --lean` → `lean: all 239 \leanok names resolve; none of the
357 NEW names exists yet` / `blueprint DAG check: OK`. `adoption.diff` applies cleanly
(`git apply --check`) to the global tree at this proposal's last merge of `main` (`e95bb0f`; the
`content.tex` hunk at offset +35, since the diff was rebased at `f628403`).
Proposal 0001's adoption (prose steps in its README; it deletes `tateCohomologyPiIso`) edits the
same "Implementation notes" paragraph. If both adoptions land in one bump, apply this diff first
and then 0001's steps by hand. In the other order, merge that one paragraph by hand. Either way,
the end state says that both nodes are CFT_clean's.

```diff
diff --git a/GlobalClassFieldTheory/IdeleCohomology/TateCohomology.lean b/GlobalClassFieldTheory/IdeleCohomology/TateCohomology.lean
index 2c269ed..8e7f80c 100644
--- a/GlobalClassFieldTheory/IdeleCohomology/TateCohomology.lean
+++ b/GlobalClassFieldTheory/IdeleCohomology/TateCohomology.lean
@@ -6,6 +6,7 @@ Authors: Global Class Field Theory contributors
 module
 
 public import CFT.NumberTheory.ClassFieldTheory.ClassFormations
+public import CFT.RepresentationTheory.Homological.TateCohomology.FilteredColimit
 
 /-!
 # Tate cohomology of finite groups, products and filtered colimits
@@ -18,23 +19,25 @@ pieces of homological algebra behind NSW (8.1.2), `Ĥ^q(G, J_L) = ⊕_v Ĥ^q(G_w
 ## Main definitions
 
 * `TateCohomology.tateCohomologyPiIso`: `Ĥ^q(G, ∏_i A_i) ≅ ∏_i Ĥ^q(G, A_i)`.
-* `TateCohomology.isColimitTateCohomologyOfIsFiltered`: Tate cohomology preserves filtered
-  colimits.
 
 ## Main statements
 
-The two definitions above are the statements: an isomorphism and a colimit structure.
+The definition above is the statement: an isomorphism. The filtered-colimit statement
+`TateCohomology.isColimitTateCohomologyOfIsFiltered` (Tate cohomology preserves filtered colimits)
+is CFT_clean's, imported from `CFT.RepresentationTheory.Homological.TateCohomology.FilteredColimit`.
 
 ## Implementation notes
 
-This file formalises the nodes `thm:tate-cohomology-pi` and `thm:tate-cohomology-colimit` of
-blueprint chapter `chap:idele-cohomology` (hard node 2 (b), (c)). Both are dependency changes for
-CFT_clean (spec brief §4). The product statement is proved upstream, with exactly this statement,
-by the proposal `upstream/cft/0001-tate-cohomology-pi` (CFT_clean
+This file formalises the node `thm:tate-cohomology-pi` of blueprint chapter
+`chap:idele-cohomology` (hard node 2 (b)), a dependency change for CFT_clean (spec brief §4). The
+product statement is proved upstream, with exactly this statement, by the proposal
+`upstream/cft/0001-tate-cohomology-pi` (CFT_clean
 `CFT/RepresentationTheory/Homological/TateCohomology/Products.lean`); the declaration here stays a
 sorried placeholder until the operator's pin bump, which deletes it (adoption diff in that
-proposal's README). The colimit statement is phrased for an arbitrary filtered diagram of
-`G`-modules (a directed union of submodules being a special case).
+proposal's README). The node `thm:tate-cohomology-colimit` (hard node 2 (c)) landed in CFT_clean
+(upstream proposal `upstream/cft/0002-tate-cohomology-colimit`) and is imported; its statement is
+phrased for an arbitrary filtered diagram of `G`-modules (a directed union of submodules being a
+special case).
 
 ## References
 
@@ -65,14 +68,4 @@ def tateCohomologyPiIso {ι : Type u} (A : ι → Rep.{u} k G) (n : ℤ) :
     tateCohomology (∏ᶜ A) n ≅ ∏ᶜ fun i => tateCohomology (A i) n :=
   sorry
 
-/-- **Tate cohomology commutes with filtered colimits**: for a finite group `G`, a filtered diagram
-`F` of `G`-modules (e.g. a directed family of submodules of `A` with union `A`) and a colimit cocone
-`c`, the image of `c` under `Ĥ^q(G, -)` is a colimit cocone in `ModuleCat`, i.e.
-`Ĥ^q(G, A) = lim→ Ĥ^q(G, A_i)`. (NSW (8.1.2) proof. Dependency-change candidate for CFT_clean.) -/
--- blueprint: thm:tate-cohomology-colimit
-def isColimitTateCohomologyOfIsFiltered {J : Type u} [SmallCategory J] [IsFiltered J]
-    (F : J ⥤ Rep.{u} k G) (c : Cocone F) (hc : IsColimit c) (n : ℤ) :
-    IsColimit ((tateCohomologyFunctor n).mapCocone c) :=
-  sorry
-
 end TateCohomology
diff --git a/blueprint/src/content.tex b/blueprint/src/content.tex
index d7a4567..aaf06bf 100644
--- a/blueprint/src/content.tex
+++ b/blueprint/src/content.tex
@@ -1536,13 +1536,16 @@ many $v\in S$.
 \begin{theorem}[Tate cohomology commutes with directed unions]
 \label{thm:tate-cohomology-colimit}
 \lean{TateCohomology.isColimitTateCohomologyOfIsFiltered}
+\leanok
 \uses{def:galois-units-rep}
 For a finite group $G$, a $G$-module $A$ and a directed family of $G$-submodules $A_i$ with
 $\bigcup_iA_i=A$, $\Hhat^q(G,A)=\varinjlim_i\Hhat^q(G,A_i)$ (an \texttt{IsColimit} in
-\texttt{ModuleCat}). (NSW (8.1.2) proof. Dependency-change candidate for CFT\_clean; hard node
-2 (c).)
+\texttt{ModuleCat}). (NSW (8.1.2) proof. CFT\_clean,
+\texttt{CFT.RepresentationTheory.Homological.TateCohomology.FilteredColimit}, from the upstream
+proposal \texttt{upstream/cft/0002-tate-cohomology-colimit}; hard node 2 (c).)
 \end{theorem}
 \begin{proof}
+\leanok
 Cochains of a finite group with values in a directed union are the directed union of cochains;
 filtered colimits are exact.
 \end{proof}
diff --git a/scripts/blueprint_dag_check.py b/scripts/blueprint_dag_check.py
index 8ad59ef..7c8ad2c 100644
--- a/scripts/blueprint_dag_check.py
+++ b/scripts/blueprint_dag_check.py
@@ -82,6 +82,7 @@ UPSTREAM_IMPORTS = [
     "CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NakayamaMap",
     "CFT.RepresentationTheory.Homological.TateCohomology.Shapiro",
     "CFT.RepresentationTheory.Homological.TateCohomology.Induced",
+    "CFT.RepresentationTheory.Homological.TateCohomology.FilteredColimit",
     "LocalClassFieldTheory"]
 
 sys.path.insert(0, os.path.join(ROOT, "dashboard"))
```

## Verification

`KEEP_SCRATCH=1 bash scripts/upstream_check.sh cft upstream/cft/0002-tate-cohomology-colimit`
(CFT_clean's own gate on the patched dependency) — final block:

```
UPSTREAM CHECK cft upstream/cft/0002-tate-cohomology-colimit: PASS
  gate              : PASS (lake build: Build completed successfully)
  warnings (CFT/)   : 7 (unexpected: 0; documented residuals: 7)
  banned tokens     : 0 (sorry/admit/native_decide on added *.lean lines)
  dashboard strict  : 792 -> 792 (unpatched -> patched)
  dashboard files   : dashboard regenerated by the patch (SUMMARY.md/index.html match the generator up to its date/HEAD stamp)
  STATEMENT-HEADERS CHANGED: 5
  patch           : 3 commit(s), 5 file(s), base e73f1a875292
  scratch         : /tmp/global-cft/scratch/upstream-cft-2818736-0002-tate-cohomology-colimit (kept, KEEP_SCRATCH=1)
  logs            : /tmp/global-cft/scratch/upstream-cft-2818736-0002-tate-cohomology-colimit.logs
```

Notes on the block. This run (2818736, 2026-11-22) is on the final three-commit series. Its first
commit is the reviewed Lean commit with its reviewed hash: the first mailbox line reads
`From d31602de…`, as in the one-commit series, and the two mailboxes differ there only in the
`[PATCH 1/3]` subject. `git am` applied all three commits, and the resulting tree equals the authoring
clone's (`5a8d1b81`). `lake build` compiled the whole of CFT_clean (`Build completed successfully
(10680 jobs)`; the new module built in 4.7 s). The scratch was kept only for the probes below and then
deleted; the logs directory is the evidence. An earlier run, 2682367, passed with the same lines on
the first cut of these three commits. That cut differed only in its hashes: commit 1 had been
re-created with a new committer date, so the stamp named `bec3d510`.

* **Banned tokens: 0 of the 153 added `*.lean` lines.** The scan now reads only the hunks of `*.lean`
  files (`scripts/upstream_gate_lib.sh`, changed together with this series). The regenerated
  `index.html` carries CFT_clean's dashboard data as one JSON line, and that line contains the word
  `sorry` 48 times (annotation texts, `sorry::…` item keys). The scan as it was counted every added
  line of the patch, so it reported 1 on this series and failed. Its purpose is placeholders in added
  Lean, which is also what CFT_clean's own sorry gate scans, so the regex is unchanged and only the
  file filter is new.
* **Dashboard files: regenerated by the patch.** Both dashboard files are in the series, and the
  generator's output on the patched tree equals them up to its stamp. The stamp is the run date and
  `git rev-parse --short HEAD`, and no series can reproduce it: `git am` re-creates the commits with
  new hashes, and a commit cannot contain its own hash anyway. Before this series the check compared
  byte for byte, so it could never print this line. It now compares the two files up to the stamp,
  checks that the patch touches both and that no other dashboard file moved, and still only informs.
* **STATEMENT-HEADERS CHANGED: 5.** The detector printed five header lines, all `+`: the five new
  declarations of the table above. There is no `-` line, so no existing statement is touched.
  Under the operator's auto-merge policy ("0 required") the proposal therefore needs a human
  review: it adds 5 declarations and changes none.
* **Port-gate probes in the kept scratch** (CFT_clean's own tools, `PORT_GATE_BASE=e73f1a875`):
  `scripts/port_gate_check.py` rule 1 OK (no file-level options), rule 5 OK (0 warnings in the new
  file; `sigdiff port-source`: "new module recorded in `tasks/sources/reshaped_modules.json`
  `new_modules`"). `dashboard/tools/seamcheck.py --cache none --upstream superset-ours` followed by
  `port_gate_check.py seams` gives 3 theorems, hidden `ours` 0, declared `ours` 0, rules 2–4 OK.
  The one seam row is upstream-only: `preservesColimitsOfShape_tateCohomologyFunctor` reaches Mathlib's
  `tateCohomologyFunctor` only through `unfold` (`needs_ours` empty). CFT_clean does not budget such
  seams, and §G45 records it. `#print axioms` of all five declarations:
  `[propext, Classical.choice, Quot.sound]`.

Earlier runs on the same Lean: 803181, 843608 and 880120 (session 1; the first two on an earlier
wording of the `new_modules` reason), 1969811 (session 3), the reviews' 910693, 1372209 and 2098909,
and 2682367. Their detector output (`statement-headers.txt`) is byte-identical to this run's. All but
2682367 ran on the one-commit series, which did not carry CFT_clean's bookkeeping.
