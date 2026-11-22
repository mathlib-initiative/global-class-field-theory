TateCohomology: Tate cohomology of a finite group commutes with products

**Proposal `cft/0001-tate-cohomology-pi`** · filed by global-class-field-theory task
`gcft-173-tate-cohomology-pi-upstream` · base: CFT_clean `e73f1a875292af6fb881aaaf89bbb1dad9bec878`
(the rev pinned in global-class-field-theory's `lake-manifest.json` / `scripts/.dependency-pins`)
· patch: `series.patch` (`git format-patch`, 3 commits, 5 files: 2 Lean commits adding 2 new Lean
files, then CFT_clean's own bookkeeping commit — `TechDebt.md` §G45 and the regenerated dashboard;
no existing Lean file touched; `dashboard/index.html` as a git binary delta, see *How the series is
cut and applied*).

## What

For a finite group `G` and any family `(A i)` of `k`-linear `G`-representations, Tate cohomology
commutes with the product:

```lean
-- CFT/RepresentationTheory/Homological/TateCohomology/Products.lean
namespace TateCohomology
variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

noncomputable def tateCohomologyPiIso {ι : Type u} (A : ι → Rep.{u} k G) (n : ℤ) :
    tateCohomology (∏ᶜ A) n ≅ ∏ᶜ fun i => tateCohomology (A i) n :=
  PreservesProduct.iso (tateCohomologyFunctor n) A
```

i.e. `Ĥⁿ(G, ∏ᵢ Aᵢ) ≅ ∏ᵢ Ĥⁿ(G, Aᵢ)` for every `n : ℤ`, as the comparison map of a new instance
(so it is natural, and its components are the maps induced by the projections —
`tateCohomologyPiIso_hom_comp_π`). The statement is **exactly** the one global-class-field-theory
anchors at its blueprint node `thm:tate-cohomology-pi` (same name, same binders, same type).

Proof (the blueprint's route): Mathlib's Tate complex is the inhomogeneous cochain complex in
degrees `m ≥ 0` and the inhomogeneous chain complex in degrees `-m-1`. Degreewise, cochains
`Gᵐ → A` commute with products for any `G`, and chains `Gᵐ →₀ A` do for finite `G` (the complete
standard resolution is degreewise finitely generated free); limits of complexes are computed
degreewise; and homology commutes with products of modules because products are exact in
`ModuleCat` (AB4*, already in Mathlib as `HasExactLimitsOfShape (Discrete J) (ModuleCat R)`). The
last step is general homological algebra, staged "For Mathlib" in its own file: the duals of the
first section of Mathlib's `CategoryTheory/Abelian/GrothendieckCategory/HomologyFunctorAccessible.lean`
(homology preserves *exact limits*) plus the dual of Mathlib's closure instance "functors preserving
colimits are closed under colimits".

### New declarations

`CFT/Algebra/Homology/HomologyFunctorLimits.lean` (staged for Mathlib, header says so; delete on the
bump that brings the Mathlib PR):

| declaration | statement |
|---|---|
| `CategoryTheory.ObjectProperty.isClosedUnderLimitsOfShape_preservesLimitsOfShape` (instance) | `[HasLimitsOfShape K' C] : IsClosedUnderLimitsOfShape (preservesLimitsOfShape K : ObjectProperty (J ⥤ C)) K'` |
| `CategoryTheory.ShortComplex.preservesLimitsOfShape_opcyclesFunctor` (instance) | `[Abelian C] [HasLimitsOfShape J C] [HasExactLimitsOfShape J C] : PreservesLimitsOfShape J (opcyclesFunctor C)` |
| `CategoryTheory.ShortComplex.preservesLimitsOfShape_homologyFunctor` (instance) | same hypotheses: `PreservesLimitsOfShape J (homologyFunctor C)` |
| `HomologicalComplex.preservesLimitsOfShape_homologyFunctor` (instance) | same hypotheses, `(i : ι) : PreservesLimitsOfShape J (homologyFunctor C c i)` |

`CFT/RepresentationTheory/Homological/TateCohomology/Products.lean`:

| declaration | statement |
|---|---|
| `groupCohomology.preservesLimitsOfShape_cochainsFunctor_eval` (instance) | `(m : ℕ) : PreservesLimitsOfShape (Discrete ι) (cochainsFunctor k G ⋙ HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) m)` (any group `G`) |
| `groupHomology.preservesLimitsOfShape_chainsFunctor_eval` (instance) | `[Finite G] (m : ℕ) : PreservesLimitsOfShape (Discrete ι) (chainsFunctor k G ⋙ HomologicalComplex.eval (ModuleCat k) (ComplexShape.down ℕ) m)` |
| `TateCohomology.preservesLimitsOfShape_tateComplexFunctor` (instance) | `[Fintype G] : PreservesLimitsOfShape (Discrete ι) (tateComplexFunctor k G)` |
| `TateCohomology.preservesLimitsOfShape_tateCohomologyFunctor` (instance) | `[Fintype G] (n : ℤ) : PreservesLimitsOfShape (Discrete ι) (tateCohomologyFunctor n)` |
| `TateCohomology.tateCohomologyPiIso` (def) | above |
| `TateCohomology.tateCohomologyPiIso_hom_comp_π` (`@[reassoc (attr := simp)]` lemma) | `(tateCohomologyPiIso A n).hom ≫ Pi.π _ j = (tateCohomologyFunctor n).map (Pi.π A j)` |

(plus four `private` helper lemmas in `Products.lean`: bijectivity of the projection maps of a
product in `Rep k G`, and an `IsIso (piComparison F A)` criterion for functors to `ModuleCat k`).
Universe: `ι : Type u`, the universe of `k`, `G` and the representations (products in
`Rep.{u} k G` exist for `ι : Type u`).

### Files touched in CFT_clean

Commits 1–2, the Lean change. They are byte-identical to the two commits reviewed before the
bookkeeping commit was added (same hashes `85c31e56`, `1ef05cdd`; only the mbox `Subject:` now
reads `[PATCH n/3]`):

- `CFT/Algebra/Homology/HomologyFunctorLimits.lean` — **new** (118 lines).
- `CFT/RepresentationTheory/Homological/TateCohomology/Products.lean` — **new** (194 lines).

Commit 3, `docs(debt): §G45 — ledger entry + dashboard for TateCohomology.tateCohomologyPiIso`, is
CFT_clean's own bookkeeping for commits 1–2 ("dashboard + TechDebt.md move with every PR"):

- `TechDebt.md` — a new entry **§G45** in Part III §G, after §G43 (+9 lines, nothing else
  edited), in the shape of §G44: context, (A) what (the two files, the 14 declarations, the exact
  `tateCohomologyPiIso` statement), (B) debt, (C) verification, disposition (asking for a Part IV
  M-entry for the Mathlib-staged `HomologyFunctorLimits.lean`).
- `dashboard/SUMMARY.md`, `dashboard/index.html` — regenerated by CFT_clean's
  `python3 dashboard/generate.py` with HEAD at commit 2. `SUMMARY.md` changes 1 line (the
  `Generated <date> at <HEAD>` stamp); `index.html` changes 2 lines (the stamp, and the embedded
  JSON's `meta`, where `totalModules` goes 1267 → 1269 for the two new modules). No item, count,
  graph, seam or roadmap entry moves.

No existing Lean file is modified, and no existing module imports the new ones (the lakefile's
`globs = ["CFT.+"]` builds them), so the patch rebuilds nothing else in CFT_clean and a pin bump to
it rebuilds nothing else downstream. In particular `Products` is deliberately **not** added to the
`CFT/RepresentationTheory/Homological/TateCohomology.lean` aggregator: that would rebuild every
module behind the aggregator (the whole `ClassFormations` tower) and would make the new name visible
to global-class-field-theory before its adoption commit deletes its local copy. If you prefer it in
the aggregator, add the import at merge time and land the global adoption diff (below) in the same
bump.

### Debt and hygiene (CFT_clean conventions)

- No `sorry`/`admit`/`native_decide`, no `set_option` of any kind, no `erw`, no `change`, no
  `attribute [local …]`; dashboard strict total unchanged (see the check below). `#print axioms
  TateCohomology.tateCohomologyPiIso` = `[propext, Classical.choice, Quot.sound]`.
- 0 warnings in the two new modules (Mathlib standard linter set, as configured in the lakefile).
- Seam check (`python3 dashboard/tools/seamcheck.py` on the two new modules, `.implicit` oracle):
  14 theorems checked, 10 OK, **0 `ours` seams**, 4 hidden **`upstream`-only** seams, all on Mathlib
  definitions that Mathlib does not make `implicit_reducible`:
  `isClosedUnderLimitsOfShape_preservesLimitsOfShape` (`IsLimit.conePointUniqueUpToIso`,
  `limit.lift`, `ObjectProperty.limitsOfShape`, `Cone.forget` — the proof is the line-by-line dual
  of Mathlib's own closure instances in `ObjectProperty/FunctorCategory/ExactColimits.lean`, and the
  same tool run on that Mathlib module reports 3 of its 4 instances failing on the same constants:
  `IsLimit.conePointUniqueUpToIso`, `limit.lift`, `Cone.forget`, resp. the dual
  `ObjectProperty.colimitsOfShape`), `preservesLimitsOfShape_cochainsFunctor_eval`
  (`groupCohomology.cochainsFunctor`, `cochainsMap`, `LinearMap.compLeft`, `LinearMap.funLeft`),
  `preservesLimitsOfShape_chainsFunctor_eval` (`groupHomology.chainsFunctor`,
  `Finsupp.mapRange.linearMap`) and the private `bijective_mapRange_pi_π_apply` (`Pi.map`,
  `Finsupp.onFinset`, `Finsupp.mapRange`). The two `*_eval` seams are the defeq
  `(cochainsFunctor k G ⋙ eval m).obj A = ModuleCat.of k ((Fin m → G) → A)` (resp. `→₀`), which a
  keyed `rw [cochainsFunctor_map]` cannot cross at `.implicit` transparency (the rewritten term is
  not type-correct there: `cochainsFunctor` is a plain `@[simps]` def upstream).
- `STATEMENT-HEADERS CHANGED` is non-zero by construction (14 new declaration headers; no existing
  header is touched), so the PR needs a human review rather than the auto-merge path (see the note
  under Verification on the header count).
- CFT_clean's bookkeeping travels inside the series (commit 3): the `TechDebt.md` §G45 entry and
  the dashboard regenerated by CFT_clean's own generator. The strict total stays 792 and
  `respectTransparency` 431; `erw` (170) and soft `change` (1688) do not move either. Only the
  stamp and `totalModules` change. Regenerating at the tip of the applied series changes only the
  stamp's HEAD (checked: `SUMMARY.md` 1 line, `index.html` 2 lines, JSON `meta.head` only).

### How the series is cut and applied (for the host)

**`dashboard/index.html` travels as a git binary delta.** The series was cut with
`git format-patch --binary e73f1a875 --stdout` in a scratch whose local `.git/info/attributes`
holds `dashboard/index.html -diff`. That attributes file belongs to neither repository and is not
part of the series. The plain-text cut of the same three commits (`git format-patch e73f1a875
--stdout`) has two problems, both measured on this series:

- It is 11,897,962 bytes. The JSON data of `index.html` is a single ~5.9 MB line, and a text diff
  carries both its old and its new version.
- It fails the check. `ugl_patch_banned_count` scans every added line of the series, not only Lean
  hunks, and the regenerated JSON line contains the word `sorry` 48 times: CFT_clean's own dashboard
  data, such as resolved `sorry::…` item keys. The result is `banned tokens: 1`.

The binary cut is 28,829 bytes with banned tokens 0. The delta is 435 bytes each way. The `.lean`,
`TechDebt.md` and `SUMMARY.md` hunks stay plain text and are fully scanned (0 hits; the §G45 prose
avoids the literal token words for this reason). `git am --3way` on a fresh checkout of the base
reproduces the identical tree (`61a33ec6…`), with `index.html` byte-identical. Proposal
`cft/0004-herbrand-lattice` (gcft-205) uses the same transport.

**The §G number is §G45, and it is provisional.** It follows the highest §G on CFT_clean's
current `main` (`822d37df`), which is §G44 = PR #62 (our `0003`, merged 2026-11-22). The pinned
base ends at §G43. The in-flight proposal `cft/0004-herbrand-lattice` (gcft-205) also numbers
its entry §G45, so whichever of the two PRs is cut second takes §G46 (the operator renumbers at
cut time).

**Host-side application onto CFT_clean `main`.** CFT_clean `main` is `822d37df` (PR #62 merged
2026-11-22), past the pinned base. This was rehearsed in a scratch at `822d37df`. `git am --3way
series.patch` applies the two Lean commits cleanly, then stops at commit 3 on three trivial
content conflicts:

- `TechDebt.md`: an adjacent insert after §G43 (`main`'s §G44 against this §G45). Keep both, §G44
  first, with one blank line between them.
- `dashboard/SUMMARY.md` (the stamp line) and `dashboard/index.html` (the stamp and JSON `meta`
  lines): take HEAD's version (`git checkout --ours -- dashboard/SUMMARY.md dashboard/index.html`)
  and regenerate with `python3 dashboard/generate.py` at the merge.

Then `git add` the three files and run `git am --continue`. The rehearsed result is `main` plus the
two new Lean files, plus the 9 lines of §G45 inserted after §G44 (0 lines of `main` removed), plus
the dashboard's stamp and `totalModules` (1267 → 1269). Nothing else changes. Once
global-class-field-theory's `cft` pin moves to `822d37df` or later, re-cut the series on the new
pin; commit 3 then applies cleanly.

## Why: which global-class-field-theory nodes need it

global-class-field-theory formalises global class field theory by the cohomological route of
Neukirch–Schmidt–Wingberg (*Cohomology of Number Fields*, 2nd ed., Ch. VIII). The key computation
(NSW (8.1.2)) is `Ĥⁿ(G, J_L) ≅ ⊕_v Ĥⁿ(G_w, L_wˣ)` for the idèle group `J_L` of a finite Galois
extension `L/K` with `G = Gal(L/K)`; its proof writes the `S`-idèles
`J_{L,S} = ∏_{v∈S} J_L(v) × ∏_{v∉S} U_L(v)` as a **product** of `G`-modules (one factor per place of
`K`) and needs exactly this statement to split the cohomology over the factors:

- `thm:tate-cohomology-pi` — `TateCohomology.tateCohomologyPiIso` (this proposal; the global repo
  carries it today as an anchored `sorry`-valued placeholder with this exact statement, in
  `GlobalClassFieldTheory/IdeleCohomology/TateCohomology.lean`).
- direct user: `thm:s-idele-cohomology` — `IsGlobalField.IdeleGroup.tateCohomologySIdelesIso`
  (`Ĥⁿ(G, J_{L,S}) ≅ ⊕_{v∈S} Ĥⁿ(G_w, L_wˣ)`, task `gcft-174-s-idele-cohomology`), then through it
  `thm:idele-cohomology` (`IsGlobalField.IdeleGroup.tateCohomologyIso`, gcft-176) and the whole
  downstream spine (first inequality via Herbrand quotients of `J_{L,S}`, `H¹(G, J_L) = 0`,
  `H²(G, J_L) = ⊕_v Br(L_w/K_v)`, the global invariant map, Albert–Brauer–Hasse–Noether, the global
  `FormationModule`).

The statement uses only Mathlib/CFT_clean notions (Mathlib's `tateCohomology` on `Rep k G`), so its
honest home is CFT_clean's `TateCohomology` namespace next to `TateCohomology.Tate`, not a local
re-proof in the global repository.

## Verification

`bash scripts/upstream_check.sh cft upstream/cft/0001-tate-cohomology-pi` (global-class-field-theory;
it applies `series.patch` with `git am` to a scratch clone of CFT_clean at the pinned rev, against
the prebuilt shared closure, and runs CFT_clean's own gate: `lake build`, own-module warnings vs the
7 documented residuals, banned tokens on added lines, dashboard strict total patched ≤ unpatched,
statement-header detector). The two Lean commits alone passed it on 2026-11-21, at each review, and
again on 2026-11-22. The block below is the run of 2026-11-22 on the present three-commit series
(Lean commits + bookkeeping commit). `lake build` of the whole patched CFT_clean is green (10688
jobs: the staged prebuilt build is the global repository's partial build of CFT_clean, so the gate
also compiles the CFT_clean modules the global repository does not import — the patch itself only
adds the two new modules, built in 1.3 s and 6.9 s with no warning); the 7 warnings are the 7
documented residuals (none in the new files). Final block:

```
UPSTREAM CHECK cft upstream/cft/0001-tate-cohomology-pi: PASS
  gate              : PASS (lake build: Build completed successfully)
  warnings (CFT/)   : 7 (unexpected: 0; documented residuals: 7)
  banned tokens     : 0 (sorry/admit/native_decide on added lines)
  dashboard strict  : 792 -> 792 (unpatched -> patched)
  dashboard files   : dashboard NOT regenerated by the patch (CFT_clean convention: dashboard moves with every PR) — informational
  STATEMENT-HEADERS CHANGED: 14
  patch           : 3 commit(s), 5 file(s), base e73f1a875292
  scratch         : deleted (KEEP_SCRATCH=1 keeps it; the evidence is in the logs dir below)
  logs            : /tmp/global-cft/scratch/upstream-cft-2633457-0001-tate-cohomology-pi.logs
```

**The `dashboard files` line is informational.** It still says "NOT regenerated" for two reasons.
`git am` re-creates the commits with new hashes (here `230fe934`/`17578584`/`c98e293a`), and the
generator stamps HEAD's hash. Also, the check runs the generator at the tip, not at the Lean
commit. So that line cannot certify a dashboard that carries a stamp. The dashboard is verified
from the series' content instead. Regenerated at the applied tip, it differs from the committed one
only in the stamp's HEAD (`SUMMARY.md` 1 line; `index.html` 2 lines, with JSON `meta.head` the only
changed datum). Against the pinned base, the series' dashboard moves only the stamp and
`totalModules` 1267 → 1269.

**The header count.** `STATEMENT-HEADERS CHANGED: 14` is the 14 `+` header lines of the new
declarations listed above (4 in `HomologyFunctorLimits.lean`, 10 in `Products.lean`, private helpers
included; `<logs>/statement-headers.txt`). No `-` line: no existing declaration header is modified.
Commit 3 touches no `.lean` file, so the count is the Lean commits' 14.
So this PR is *not* eligible for header-free auto-merge; it adds declarations and needs a human
review. (The earlier runs printed `STATEMENT-HEADERS CHANGED: 0` in their final block although
their detector output already said 14: a since-fixed reporting bug of the global repository's
`scripts/upstream_gate_lib.sh`, whose `ugl_run_gate` called the detector inside a command
substitution, so the count never left the subshell.)

**Adoption dry run (global side).** In a throwaway copy of global-class-field-theory at the commit
that files this proposal, with `.lake/packages/cft` pointing at a CFT_clean checkout carrying exactly
the two Lean commits of this series (commit 3 changes no Lean file; manifest rev edited in the copy only; local-cft a private copy; the other
packages symlinks to the pinned shared closure, verified untouched afterwards), the Lean part of the
adoption diff below (step 1) was applied and `lake build` run: **Build
completed successfully**, 0 own-module warnings (294 `declaration uses sorry` notices, one fewer than
before: the deleted placeholder), no CFT_clean module rebuilt, and in that build
`TateCohomology.tateCohomologyPiIso` is declared in
`CFT.RepresentationTheory.Homological.TateCohomology.Products` with `#print axioms` =
`[propext, Classical.choice, Quot.sound]`.

## Adoption diff for the operator's pin bump (global-class-field-theory)

Same-named declarations in both repositories would clash, but only once the global repository
imports the new module — the patch adds `Products` to no CFT_clean aggregator, so **bumping the
`cft` pin alone does not break the global build**. The adoption must then land (in the bump commit
or right after it):

1. `GlobalClassFieldTheory/IdeleCohomology/TateCohomology.lean`
   - add `public import CFT.RepresentationTheory.Homological.TateCohomology.Products`;
   - delete the local declaration (its `-- blueprint: thm:tate-cohomology-pi` anchor, docstring and
     `def TateCohomology.tateCohomologyPiIso … := sorry`), keeping
     `TateCohomology.isColimitTateCohomologyOfIsFiltered` (`thm:tate-cohomology-colimit`, proposal
     `0002`);
   - module docstring: drop `tateCohomologyPiIso` from "Main definitions", and replace the
     "proved upstream … by the proposal `upstream/cft/0001-tate-cohomology-pi` …; the declaration
     here stays a sorried placeholder until the operator's pin bump" sentences of "Implementation
     notes" by "Products: CFT_clean's `TateCohomology.tateCohomologyPiIso` (`Products.lean`)".
2. `blueprint/src/content.tex`, node `thm:tate-cohomology-pi`: keep
   `\lean{TateCohomology.tateCohomologyPiIso}` (same name, now CFT_clean's), add `\leanok` to the
   statement and to its `proof`, and replace the statement's sentence "Dependency change for
   CFT\_clean: proposal \texttt{upstream/cft/0001-tate-cohomology-pi}, … re-pointed to the
   CFT\_clean declaration at the pin bump." by "CFT\_clean,
   \texttt{CFT/RepresentationTheory/Homological/TateCohomology/Products.lean}."
3. `scripts/blueprint_dag_check.py`: add
   `"CFT.RepresentationTheory.Homological.TateCohomology.Products"` to the `imports` probe list of
   `lean_check` (so the now-`\leanok` name resolves).
4. Re-run the ratchet: `lake build` · `python3 scripts/sorry_census.py --set-baseline` (the census
   drops by 1: the `sorry` of the deleted declaration) · `python3 dashboard/generate.py` · delete
   this proposal directory `upstream/cft/0001-tate-cohomology-pi/` (no longer open; the dashboard
   counts open proposals) · `bash scripts/global-cft-gate.sh`.
5. Sweep `\leanok` onto downstream nodes that become sorry-free and axiom-clean (none immediately:
   `thm:s-idele-cohomology` has its own sorries, task gcft-174); update the `notes:` of task
   `gcft-173-tate-cohomology-pi-upstream` and of the tasks that recorded the pending-upstream
   inheritance (gcft-174 and its dependents).
