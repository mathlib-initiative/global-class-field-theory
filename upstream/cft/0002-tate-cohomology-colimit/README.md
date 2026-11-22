feat(TateCohomology): Tate cohomology of a finite group commutes with filtered colimits

Dependency-change proposal `upstream/cft/0002-tate-cohomology-colimit` from
global-class-field-theory (task `gcft-175-tate-cohomology-colimit-upstream`), against CFT_clean
`main@e73f1a875292af6fb881aaaf89bbb1dad9bec878` (the rev pinned in `scripts/.dependency-pins`).
One commit, `series.patch` (`git format-patch e73f1a875..HEAD`).

## What

A new module `CFT/RepresentationTheory/Homological/TateCohomology/FilteredColimit.lean` (153
lines; sorry-free, axiom-clean — `propext`, `Classical.choice`, `Quot.sound` — no `set_option`, no
`erw`, no strict-debt marker, no warning) and its `new_modules` entry in
`tasks/sources/reshaped_modules.json` (PORT_STANDARD rule 5: a genuinely new module with no
port-source counterpart is recorded there). Nothing existing is modified; nothing in CFT_clean
imports the new module, so no existing build artifact changes.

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
  driver, `.gitattributes`).

`dashboard/` is deliberately **not** regenerated in the patch: a regeneration rewrites the single
JSON-payload line of `dashboard/index.html`, which contains the word `sorry` (annotation texts), and
the upstream gate's banned-token scan counts it as an added `sorry` line (verified: the regenerated
patch is 11.9 MB and fails that scan). The regeneration changes nothing but the stamp
(date/`head`) and `totalModules` 1267 → 1268: strict total 792 → 792, respectTransparency 431 →
431. Please regenerate at merge (`python3 dashboard/generate.py`).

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
   `\leanok` to the node's statement and to its `proof`; add the new module to the import list of
   `scripts/blueprint_dag_check.py` (its `--lean` probe imports a fixed list of dependency modules,
   so a `\leanok` name from a module outside that list would not resolve);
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
357 NEW names exists yet` / `blueprint DAG check: OK`. The docstring hunk of
`TateCohomology.lean` may need a trivial merge with the adoption of proposal 0001
(`tateCohomologyPiIso`, task gcft-173), which edits the same docstring.

```diff
diff --git a/GlobalClassFieldTheory/IdeleCohomology/TateCohomology.lean b/GlobalClassFieldTheory/IdeleCohomology/TateCohomology.lean
index 8c69de1..24ad3a1 100644
--- a/GlobalClassFieldTheory/IdeleCohomology/TateCohomology.lean
+++ b/GlobalClassFieldTheory/IdeleCohomology/TateCohomology.lean
@@ -6,6 +6,7 @@ Authors: Global Class Field Theory contributors
 module
 
 public import CFT.NumberTheory.ClassFieldTheory.ClassFormations
+public import CFT.RepresentationTheory.Homological.TateCohomology.FilteredColimit
 
 /-!
 # Tate cohomology of finite groups, products and filtered colimits
@@ -18,19 +19,21 @@ pieces of homological algebra behind NSW (8.1.2), `Ĥ^q(G, J_L) = ⊕_v Ĥ^q(G_w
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
-blueprint chapter `chap:idele-cohomology` (hard node 2 (b), (c)). Both are dependency-change
-candidates for CFT_clean (spec brief §4), built here first. The colimit statement is phrased for an
-arbitrary filtered diagram of `G`-modules (a directed union of submodules being a special case).
+This file formalises the node `thm:tate-cohomology-pi` of blueprint chapter
+`chap:idele-cohomology` (hard node 2 (b)), a dependency-change candidate for CFT_clean (spec brief
+§4), built here first. The node `thm:tate-cohomology-colimit` (hard node 2 (c)) landed in CFT_clean
+(upstream proposal `upstream/cft/0002-tate-cohomology-colimit`) and is imported; its statement is
+phrased for an arbitrary filtered diagram of `G`-modules (a directed union of submodules being a
+special case).
 
 ## References
 
@@ -59,14 +62,4 @@ def tateCohomologyPiIso {ι : Type u} (A : ι → Rep.{u} k G) (n : ℤ) :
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
index 5acdc32..ccfa1db 100644
--- a/blueprint/src/content.tex
+++ b/blueprint/src/content.tex
@@ -1305,13 +1305,16 @@ many $v\in S$.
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
index 6d32ca7..4046133 100644
--- a/scripts/blueprint_dag_check.py
+++ b/scripts/blueprint_dag_check.py
@@ -154,6 +154,7 @@ def lean_check(names_ok: list[str], names_new: list[str]) -> tuple[list[str], li
                "CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NakayamaMap",
                "CFT.RepresentationTheory.Homological.TateCohomology.Shapiro",
                "CFT.RepresentationTheory.Homological.TateCohomology.Induced",
+               "CFT.RepresentationTheory.Homological.TateCohomology.FilteredColimit",
                "LocalClassFieldTheory"]
     allnames = sorted(set(names_ok) | set(names_new))
     src = "\n".join(f"import {i}" for i in imports) + "\n"
```

## Verification

`bash scripts/upstream_check.sh cft upstream/cft/0002-tate-cohomology-colimit` (CFT_clean's own
gate on the patched dependency) — final block:

```
UPSTREAM CHECK cft upstream/cft/0002-tate-cohomology-colimit: PASS
  gate              : PASS (lake build: Build completed successfully)
  warnings (CFT/)   : 7 (unexpected: 0; documented residuals: 7)
  banned tokens     : 0 (sorry/admit/native_decide on added lines)
  dashboard strict  : 792 -> 792 (unpatched -> patched)
  dashboard files   : dashboard NOT regenerated by the patch (CFT_clean convention: dashboard moves with every PR) — informational
  STATEMENT-HEADERS CHANGED: 5
  patch           : 1 commit(s), 2 file(s), base e73f1a875292
  scratch         : deleted (KEEP_SCRATCH=1 keeps it; the evidence is in the logs dir below)
  logs            : /tmp/global-cft/scratch/upstream-cft-1969811-0002-tate-cohomology-colimit.logs
```

Notes on the block. This run (1969811, 2026-11-22) is on the global repository after `main` @ `8b394a1`
was merged in. That `main` has the fix of the summary count in `scripts/upstream_gate_lib.sh`
(task gcft-201), so the summary now reports the detector's count. `lake build` compiled the whole of
CFT_clean (`Build completed successfully (10680 jobs)`; the new module built in 6.2 s). The
statement-change detector printed **5** header lines, all `+`: the five new declarations above. There
is no `-` line, so no existing statement is touched. Under the operator's auto-merge policy
("0 required") this proposal therefore needs a human review: it adds 5 declarations and changes none.
The earlier runs on the same `series.patch` and pin (880120, the worker's, whose block this one
replaces; 910693 and 1372209, the reviews') printed byte-identical detector output. Their summary line
said `STATEMENT-HEADERS CHANGED: 0`: the count was set inside a command substitution and lost before
the summary. That was a reporting bug, now fixed, not a property of this patch.
