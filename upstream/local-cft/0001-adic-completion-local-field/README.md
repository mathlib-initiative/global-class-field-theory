# Completions of Dedekind domains are local fields (`IsDedekindDomain.HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion`)

**Dependency-change proposal** `upstream/local-cft/0001-adic-completion-local-field` of
global-class-field-theory (task `gcft-113-adic-is-local-field-upstream`, blueprint node
`thm:adic-is-local-field`, "the gateway") for **local-class-field-theory**.
Base: `3a963635f03a1e8c2a9526fcd086c77c3ce8b1c7` (`main`, the rev pinned by
global-class-field-theory). Series: 2 commits, 5 files, +432 / −5 lines — the feature commit and
local-cft's own bookkeeping commit (`TechDebt.md`). No existing declaration, statement or proof is
changed; the only edit to an existing Lean file is one import line (plus the module list) in the
root `LocalClassFieldTheory.lean`.

## What

Let `R` be a Dedekind domain with fraction field `K` whose quotients by nonzero ideals are finite
(Mathlib's `Ring.HasFiniteQuotients R`: the ring of integers of a number field, or of a global
function field), and `v` a height-one prime of `R`. Then the completion `K_v = v.adicCompletion K`,
with Mathlib's valuative relation and valuation topology, is a nonarchimedean local field.

A new file `LocalClassFieldTheory/Foundations/AdicCompletion.lean` (194 lines, **Mathlib imports
only**: `NumberTheory.LocalField.Basic`, `RingTheory.DedekindDomain.AdicValuation.Completion`,
`RingTheory.Valuation.Discrete.RankOne`) with eight declarations in namespace
`IsDedekindDomain.HeightOneSpectrum`, all sorry-free and axiom-clean
(`[propext, Classical.choice, Quot.sound]`):

```lean
variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

theorem ker_residue_comp_algebraMap_adicCompletionIntegers :
    RingHom.ker ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap R (v.adicCompletionIntegers K))) = v.asIdeal
theorem residue_comp_algebraMap_adicCompletionIntegers_surjective :
    Function.Surjective ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap R (v.adicCompletionIntegers K)))
def residueFieldEquivAdicCompletion :
    R ⧸ v.asIdeal ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K)
@[simp] theorem residueFieldEquivAdicCompletion_mk (r : R) :
    residueFieldEquivAdicCompletion K v (Ideal.Quotient.mk v.asIdeal r) =
      IsLocalRing.residue (v.adicCompletionIntegers K) (algebraMap R _ r)
theorem finite_residueField_adicCompletionIntegers [Ring.HasFiniteQuotients R] :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
instance instCompactSpaceAdicCompletionIntegers [Ring.HasFiniteQuotients R] :
    CompactSpace (v.adicCompletionIntegers K)
instance instLocallyCompactSpaceAdicCompletion [Ring.HasFiniteQuotients R] :
    LocallyCompactSpace (v.adicCompletion K)
/-- **Completions are local fields.** -/
instance instIsNonarchimedeanLocalFieldAdicCompletion [Ring.HasFiniteQuotients R] :
    IsNonarchimedeanLocalField (v.adicCompletion K)
```

Proofs. *Residue field:* `R → 𝒪_v → κ(𝒪_v)` has kernel `v` (an element of `R` is a
non-unit of `𝒪_v` iff its `v`-adic valuation is `< 1`), and is surjective: for `x ∈ 𝒪_v` the density
of `K` in `K_v` (`denseRange_algebraMap`) gives `k ∈ K` with `|k − x|_v < 1`, so `|k|_v ≤ 1`, and
`exists_valuation_sub_lt_of_integer` gives `a ∈ R` with `|a − k|_v < 1`; the equivalence is the
quotient by the kernel, so `residueFieldEquivAdicCompletion_mk` is `rfl`. *Compactness:* `𝒪_v` is closed
in the complete `K_v`, a discrete valuation ring and has finite residue field `R ⧸ v`, which is
Mathlib's criterion
`Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField`
(fed with any rank-one normalisation, `Valuation.IsRankOneDiscrete.rankOne _ (e := 2)`); `𝒪_v` is a
compact open neighbourhood of `0`, so `K_v` is locally compact. *Local field:* the topology is the
valuation topology (Mathlib's `IsValuativeTopology` instance on `adicCompletion`), `K_v` is locally
compact, and the valuation is nontrivial because a uniformiser of `v`
(`valuation_exists_uniformizer`) has valuation `exp (-1)`.

Files touched:

* commit 1 `feat(Foundations/AdicCompletion): completions of Dedekind domains are local fields`
  * `LocalClassFieldTheory/Foundations/AdicCompletion.lean` — new (194 lines);
  * `LocalClassFieldTheory.lean` — `public import LocalClassFieldTheory.Foundations.AdicCompletion`
    (after `Foundations.Basic`) and the module list of the docstring (+3 −1);
  * `blueprint/src/content.tex` — a new section "Completions of Dedekind domains" closing the first
    section block of `chap:foundations` (+85 −1): the Mathlib reuse nodes `def:adic-completion`,
    `thm:compactness-criterion`, and the nodes `thm:adic-residue-finite`, `thm:adic-locally-compact`,
    `thm:adic-is-local-field`, `\leanok` on statement and proof; item 0 of the overview names it;
  * `dashboard/SUMMARY.md` — regenerated (`_Scanned 24 module(s)._`, was 23; still 0 sorries,
    0 strict, 6 soft);
* commit 2 `docs(debt): Part III entry and M29 for completions of Dedekind domains (PR from
  global-class-field-theory)` — local-cft's "dashboard + `TechDebt.md` move with every PR":
  * `TechDebt.md` (+149 −2) — a Part III entry at the end of Part III (scope, gate, mirror, debt
    added/removed: none, net strict 0 → 0, soft 6 → 6, frontier 0 → 0) and a Part IV Mathlib TODO
    **M29** (the module is Mathlib-only: target a new
    `Mathlib/RingTheory/DedekindDomain/AdicValuation/LocalField.lean`), with its index row and one
    sentence in the cross-reference paragraph.

## Why

global-class-field-theory proves global class field theory by the cohomological route of
Neukirch–Schmidt–Wingberg (Chapter VIII), applying this repository's local theory at every
completion `K_v` of a global field: `Ĥ^q(G, J_L) = ⊕_v Ĥ^q(G_w, L_wˣ)` by Shapiro's lemma, the local
invariants `LocalField.inv` summed into the global invariant map, the local reciprocity maps for
local–global compatibility. No `LocalField.*` result applies at a completion before `K_v` is an
`IsNonarchimedeanLocalField`; global-class-field-theory's spec brief (§4, row 1) names this instance as
the single dependency change between local-cft and global fields, to live next to
`LocalField.isNonarchimedeanLocalField_of_finite`. Upstream is its honest home: the statement is
generic (any Dedekind domain with finite quotients), local-cft is where `IsNonarchimedeanLocalField`
instances are provided for the users of its API, and any other user of local-cft at a completion of a
global field would otherwise have to prove it again.

The chain is the one global-class-field-theory proved itself (tasks gcft-111 and gcft-112:
`thm:adic-residue-finite`, `thm:adic-locally-compact`, axiom-clean there, Mathlib-only) plus the
gateway step (task gcft-113), moved verbatim with the same names and statements, because
local-cft cannot import global-class-field-theory.

Global nodes that need it:

* `thm:adic-is-local-field` — `IsDedekindDomain.HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion`
  (`GlobalClassFieldTheory/Foundations/LocalFieldAtPlace.lean`), an anchored `sorry` downstream until
  the pin bump, which deletes it together with its seven sorry-free companions (adoption below);
* `thm:finite-place-local-field` — `IsGlobalField.FinitePlace.instIsNonarchimedeanLocalFieldCompletion`,
  the gateway applied to the discrete valuation ring of a finite place of a global field;
* through instance resolution, every node that applies `LocalField.*` at a completion: the kernel
  walk of the global build finds **48** constants (43 non-internal) reaching the gateway, e.g. the
  uniform local invariant `IsGlobalField.Place.inv` (`def:place-inv`, with `inv_inf`/`inv_res`), the
  sum of local invariants `IsGlobalField.IdeleGroup.inv` (`def:sum-local-inv`,
  `thm:sum-local-inv-inf-res`, `thm:sum-local-inv-surjective`),
  `IsGlobalField.IdeleGroup.localUnitsRepIsoCoind`
  (`thm:local-factor-induced`), the local Frobenius comparison (`thm:frobenius-compare`), the
  reciprocity law and Brauer–Hasse–Noether (`thm:sum-inv-zero`, `thm:abhn`), and local–global
  compatibility of the Artin map (`thm:artin-map-local`).

## Notes for the local-cft reviewer

* **Names and statements are global-class-field-theory's**, verbatim (its scaffold's `\lean{}` names;
  Mathlib style, namespace `IsDedekindDomain.HeightOneSpectrum` where Mathlib's adic-completion API
  lives). A kernel-level comparison of the eight constants in the two builds (types with the hygienic
  names of anonymous instance binders erased, the value of the one `def`, universe parameters,
  `instance`/`simp` attributes and priorities) finds them identical. Same-named declarations cannot be
  imported together, so the downstream adoption deletes its copies in the same pin bump (below).
* **Placement.** Its own file in `Foundations/`, next to `Foundations/Basic.lean` (home of
  `isNonarchimedeanLocalField_of_finite`), imported by the root only. `Foundations.Basic` does not
  import it: the file needs nothing from local-cft, so importing it there would only enlarge the import
  closure of every module (a full rebuild of local-cft and of every downstream module at the bump);
  as it stands no existing module's closure changes. A downstream user imports
  `LocalClassFieldTheory.Foundations.AdicCompletion` (or the root).
* **Generality.** `R`, `K : Type*` as in Mathlib's adic-completion API (the file is about Dedekind
  domains, not about this repository's `K : Type` local fields). The three instances are
  `Prop`-valued, at default priority, and their conclusions mention `adicCompletion` /
  `adicCompletionIntegers`, so they fire on no type of this repository.
* **Mathlib candidate (M29).** Nothing here is specific to class field theory; M29 records the Mathlib
  PR. Two measured, uncounted items (recorded in the Part III entry): the compactness proof restates,
  as a proof-local `have`, Mathlib's instance `IsRankOneDiscrete (Valued.v : Valuation (v.adicCompletion
  K) ℤᵐ⁰)` (three lines; Mathlib keeps it in `NumberTheory/NumberField/Completion/FinitePlace.lean`
  although it holds for every Dedekind domain, and that file's closure is the number-field library),
  and installs a `RankOne` normalisation as a proof-local `let` (no data leaves the proof). M29's PR
  moves that instance to `AdicValuation/Completion.lean` first, which retires the restatement.
  global-class-field-theory files the same Mathlib change as its M1; whichever of that and this PR
  lands first retires the other.
* **Debt.** No `sorry`/`admit`/`native_decide`, no `set_option`, `erw`, `attribute`, `change` or
  `convert` on an added line: strict 0 → 0, soft 6 → 6. `#lint in LocalClassFieldTheory`: 0 errors
  (462 declarations).
* **Statement headers.** The detector reports 8: the `+` headers of the eight new declarations,
  and no `-` line (no existing header is touched).
* **Bookkeeping on current `main`.** On local-cft `main` at the time of writing (`f6463bf`, the merge
  of PR #2) the series applies with `git am --3way` (rehearsed): PR #2's module already took the
  scanned-module count to 24, so the 3-way merge takes this series' 23 → 24 as applied — regenerate
  `dashboard/SUMMARY.md` there (`python3 dashboard/generate.py` writes 25; nothing else moves). Part III
  still ends at the 2026-11-20 bump entry and M28 is still the last Part IV entry there, so the entry
  and M29 apply as written; another proposal appending at the same place (e.g. global-class-field-theory's
  in-flight `0003-local-pow-index`) conflicts as text only: keep both, newest last, renumber a second
  M29.

## Verification

Worker side (global-class-field-theory task gcft-113), 2026-11-22:

1. `bash scripts/upstream_check.sh local-cft upstream/local-cft/0001-adic-completion-local-field`
   (global repo): a scratch clone of local-cft at the base rev, `git am --3way` of this series (2
   commits, 5 files), then local-cft's own gate `scripts/local-cft-gate.sh` — **`LOCAL-CFT GATE PASS`**:
   build green (10457 jobs), census 0 ≤ baseline 0, dashboard fresh (24 modules, 0 sorries, 0 strict),
   aggregator OK, `AXIOM SWEEP PASS — 963 project decls scanned, 0 use sorryAx`, blueprint anchoring
   OK, naming lint OK, 0 own-module standard-linter notices. Final block at the end.
2. `#print axioms` of each of the eight declarations — `[propext, Classical.choice, Quot.sound]`.
3. `#lint in LocalClassFieldTheory` (Batteries) — `Found 0 errors in 462 declarations`.
4. A root-importing probe: `IsNonarchimedeanLocalField (v.adicCompletion K)` by `inferInstance` for
   `v` a height-one prime of `𝓞 K`, `K` a number field, and `LocalField.addVal_surjective` applies at
   that completion.
5. Statement identity with the downstream copies: the same kernel dump (type with anonymous
   instance-binder names erased, the `def`'s value, universe parameters, instance/simp attributes and
   priority) run against `LocalClassFieldTheory.Foundations.AdicCompletion` (patched local-cft) and
   against `GlobalClassFieldTheory.Foundations.LocalFieldAtPlace` (global build) prints identical
   output for all eight constants.
6. Blueprint (recorded in the Part III entry): the PDF builds (33 pages, was 32) with no undefined
   control sequence or reference; `scripts/blueprint_uses_walk.py --deep` passes, every edge of the
   new names `same-node` or `direct`.
7. **Bump-alone dry run.** The bumped global tree without the adoption does not build: `lake build`
   with the patched local-cft (worker scratch of an earlier state of the task branch, `36b48f4`) stops
   at the root module `GlobalClassFieldTheory.lean`, the only global module importing the local-cft
   root (every global content module imports specific local-cft modules, none of which the series
   changes):
   ```
   error: GlobalClassFieldTheory.lean:6:0: import GlobalClassFieldTheory.Foundations.LocalFieldAtPlace
   failed, environment already contains 'IsDedekindDomain.HeightOneSpectrum.residueFieldEquivAdicCompletion'
   from LocalClassFieldTheory.Foundations.AdicCompletion
   ```
   Re-checked on the tree this proposal is committed with (`4cd556f`): its root module, compiled with
   `lean` against the patched local-cft build and the global build, fails with the same error, and
   compiles against the pinned local-cft. So **the pin bump must land together with the adoption
   below**; it cannot go in alone.
8. **Adoption dry run** (global-class-field-theory `main@e95bb0f` merged into the task branch,
   `4cd556f`, the tree this proposal is committed with): a scratch with the pin bump simulated
   (`lake-manifest.json` and `scripts/.dependency-pins` → `565d03d`, the head of this series applied
   on the base in the worker's local-cft scratch, which is the scratch's
   `.lake/packages/localClassFieldTheory`), the adoption diff below, the proposal directory deleted,
   `dashboard/SUMMARY.md` regenerated and the census baseline reset: `lake build` green (10938 jobs),
   0 own-module warnings (249 `declaration uses 'sorry'` notices, was 250), and
   **`GLOBAL-CFT GATE PASS`** — census 315 ≤ 315 (was 316), axiom sweep 1270 project declarations /
   347 using `sorryAx` (was 1285 / 348), debt 0 strict sites, pins OK.
   `python3 scripts/blueprint_dag_check.py --lean`: OK; `\leanok` nodes 64 → 65 (reused upstream
   35 → 38, proved in-repo 29 → 27), `\lean` names reused upstream 242 → 250, proved in-repo
   171 → 164, to prove 302 → 301, critical-path depth 38 → 37; the eight names resolve to
   `LocalClassFieldTheory.Foundations.AdicCompletion`.
9. Kernel walk of the global build at `4cd556f` (every project constant, the sorried constants it
   reaches): of 1285 project constants, 48 reach the gateway and **none reaches `sorryAx` only
   through it**, so the bump makes no further global node axiom-clean (no `\leanok` sweep beyond
   the three nodes of the diff).
   *Update (gcft-115, 2026-11-22, `main@9e1c1d8` + gcft-115):* `IsGlobalField.FinitePlace.instHasFiniteQuotients`
   is now proved (axiom-clean, via `Ring.HasFiniteQuotients.of_isDiscreteValuationRing`), so the
   same walk on that tree (1390 project constants, 323 reaching `sorryAx`, 57 reaching the gateway)
   finds one declaration reaching `sorryAx` **only through the gateway**:
   `IsGlobalField.FinitePlace.instIsNonarchimedeanLocalFieldCompletion` (besides the gateway itself
   and four auxiliary `_proof_` constants of `FinitePlace.frobenius`,
   `IdeleGroup.localUnitsRepIsoCoind`, `Place.invComap` and `Place.localSymbolComap`, whose parents
   reach other sorries). The bump therefore makes node `thm:finite-place-local-field` axiom-clean
   (its other two names are already): adoption step 4 sweeps `\leanok` onto it.

## Adoption at the pin bump (global-class-field-theory; operator)

**The declarations that become duplicates** — all eight, in
`GlobalClassFieldTheory/Foundations/LocalFieldAtPlace.lean`, namespace
`IsDedekindDomain.HeightOneSpectrum`, with the same names and statements as here:

| declaration | global node | global status before the bump |
|---|---|---|
| `ker_residue_comp_algebraMap_adicCompletionIntegers` | `thm:adic-residue-finite` | proved (gcft-111) |
| `residue_comp_algebraMap_adicCompletionIntegers_surjective` | `thm:adic-residue-finite` | proved (gcft-111) |
| `residueFieldEquivAdicCompletion` | `thm:adic-residue-finite` | proved (gcft-111) |
| `residueFieldEquivAdicCompletion_mk` | `thm:adic-residue-finite` | proved (gcft-111) |
| `finite_residueField_adicCompletionIntegers` | `thm:adic-residue-finite` | proved (gcft-111) |
| `instCompactSpaceAdicCompletionIntegers` | `thm:adic-locally-compact` | proved (gcft-112) |
| `instLocallyCompactSpaceAdicCompletion` | `thm:adic-locally-compact` | proved (gcft-112) |
| `instIsNonarchimedeanLocalFieldAdicCompletion` | `thm:adic-is-local-field` | `sorry` (gcft-113) |

Besides `IsGlobalField.FinitePlace.instIsNonarchimedeanLocalFieldCompletion` (same file), which
applies the gateway by name and is unchanged by the adoption (the name then resolves to local-cft's
instance), no global declaration names them: everything else reaches them by instance resolution
through the import of `LocalFieldAtPlace.lean`, which the adoption keeps. The pin bump that brings this
PR in lands together with:

1. **the diff below** (`git apply --check` passes on the global tree as committed with this
   proposal): `LocalFieldAtPlace.lean` replaces its two Mathlib imports by
   `public import LocalClassFieldTheory.Foundations.AdicCompletion`, deletes the eight declarations
   from its `namespace IsDedekindDomain.HeightOneSpectrum` block (which keeps its `variable` line and
   the two `valuationSubringAtPrime` lemmas that follow them, gcft-114's) and updates its module
   docstring; in `blueprint/src/content.tex` the three nodes keep their `\lean{}` names, which
   now resolve to local-cft (reused upstream, `\leanok`): `thm:adic-is-local-field` gains `\leanok` on
   statement and proof, `thm:adic-residue-finite` and `thm:adic-locally-compact` (already `\leanok`)
   cite local-cft's file, and `rem:lean-conventions` item 8 says "local-cft's instance" instead of
   "an in-repo instance";
2. delete this proposal directory `upstream/local-cft/0001-adic-completion-local-field/` and regenerate
   `dashboard/SUMMARY.md` (`python3 dashboard/generate.py`; open proposals −1, sorries −1);
3. `python3 scripts/sorry_census.py --set-baseline` — the census falls by exactly 1 (the gateway's
   `sorry`; 316 → 315 on the tree above);
4. `\leanok` sweep: `thm:finite-place-local-field` (statement and proof; since gcft-115, see the update
   under verification item 9 — re-check with `python3 scripts/blueprint_dag_check.py --lean`, whose
   informational line lists it as ready for `\leanok` once the gateway is local-cft's), nothing else
   beyond the diff; the downstream task files that recorded
   the pending-upstream inheritance from `gcft-113-adic-is-local-field-upstream` (the "Pending upstream"
   bullet naming `instIsNonarchimedeanLocalFieldAdicCompletion`) drop that bullet;
5. `dashboard/upstream-suggestions.md`: S2–S4 become "landed in local-cft
   (`LocalClassFieldTheory/Foundations/AdicCompletion.lean`)"; the Mathlib PR (global M1, local-cft
   M29) now retires local-cft's file instead of the global declarations;
6. `bash scripts/global-cft-gate.sh` → `GLOBAL-CFT GATE PASS` (verification item 8 ran exactly this).

If `LocalFieldAtPlace.lean` or the three blueprint nodes have changed by the time of the bump, re-cut
the diff by the same rule: delete the eight declarations, import
`LocalClassFieldTheory.Foundations.AdicCompletion`, `\leanok` the gateway node, point the three nodes'
text at local-cft.

*Update (gcft-145 revision, 2026-11-23):* `LocalFieldAtPlace.lean` changed after the diff below was
cut, so its `LocalFieldAtPlace.lean` hunks no longer apply verbatim; re-cut them by the rule above.
The namespace block now opens with two `Prop` instances that are NOT among the eight and stay:
`adicCompletion.instIsRankOneDiscrete` (`IsRankOneDiscrete (Valued.v : Valuation (v.adicCompletion
K) ℤᵐ⁰)`) and `instIsDiscreteValuationRingAdicCompletionIntegers` (`IsDiscreteValuationRing
(v.adicCompletionIntegers K)`) — Mathlib's instances of `NumberField/Completion/FinitePlace.lean`,
stated once for the Dedekind-form development and anchored to `def:finite-place-intrinsic`, which
stays in-repo (so no node becomes mixed at the bump); `instCompactSpaceAdicCompletionIntegers` uses
them instead of its proof-local `have` (local-cft's copy keeps the `have`; the eight statements are
unchanged, so the clash by name and the deletion are as described), and the module docstring says
so. local-cft's file declares neither name, and `Prop` instances cannot diamond. In
`blueprint/src/content.tex`, `thm:adic-locally-compact`'s proof now `\uses{def:finite-place-intrinsic}`
(the DVR instance); after the bump local-cft's proof keeps its own `have`, so the adoption may drop
that edge.

```diff
diff --git a/GlobalClassFieldTheory/Foundations/LocalFieldAtPlace.lean b/GlobalClassFieldTheory/Foundations/LocalFieldAtPlace.lean
index e12a981..731639c 100644
--- a/GlobalClassFieldTheory/Foundations/LocalFieldAtPlace.lean
+++ b/GlobalClassFieldTheory/Foundations/LocalFieldAtPlace.lean
@@ -6,32 +6,24 @@ Authors: Global Class Field Theory contributors
 module
 
 public import GlobalClassFieldTheory.Foundations.Place
-public import Mathlib.NumberTheory.LocalField.Basic
-public import Mathlib.RingTheory.Valuation.Discrete.RankOne
+public import LocalClassFieldTheory.Foundations.AdicCompletion
 
 /-!
 # Completions of global fields are local fields
 
 For a Dedekind domain `R` with finite quotients and fraction field `K`, the completion `K_v` at a
-height-one prime `v` is a nonarchimedean local field: its valuation ring is compact (complete,
-discrete, with finite residue field `R ⧸ v`). This is the gateway between global fields and the
-local class field theory of `local-class-field-theory`: no `LocalField.*` result applies at a place
-before `IsDedekindDomain.HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion`.
+height-one prime `v` is a nonarchimedean local field: this is local-cft's instance
+`IsDedekindDomain.HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion`
+(`LocalClassFieldTheory/Foundations/AdicCompletion.lean`), the gateway between global fields and
+the local class field theory of `local-class-field-theory`. This file applies it at the finite
+places of a global field.
 
 ## Main definitions
 
-* `IsDedekindDomain.HeightOneSpectrum.residueFieldEquivAdicCompletion`: `R ⧸ v ≃+* κ(𝒪_v)`.
 * `RatFunc.invert`: the automorphism `t ↦ t⁻¹` of `F(t)`.
 
 ## Main statements
 
-* `IsDedekindDomain.HeightOneSpectrum.ker_residue_comp_algebraMap_adicCompletionIntegers`,
-  `IsDedekindDomain.HeightOneSpectrum.residue_comp_algebraMap_adicCompletionIntegers_surjective`:
-  `R → κ(𝒪_v)` is surjective with kernel `v`.
-* `IsDedekindDomain.HeightOneSpectrum.finite_residueField_adicCompletionIntegers`,
-  `IsDedekindDomain.HeightOneSpectrum.instCompactSpaceAdicCompletionIntegers`,
-  `IsDedekindDomain.HeightOneSpectrum.instLocallyCompactSpaceAdicCompletion`.
-* `IsDedekindDomain.HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion`: the gateway.
 * `IsGlobalField.isDiscreteValuationRing_of_ne_top`,
   `IsGlobalField.FinitePlace.finite_residueField`,
   `IsGlobalField.Place.eventually_algebraMap_mem_integers`: the places of a global field; on the
@@ -47,20 +39,12 @@ before `IsDedekindDomain.HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCom
 ## Implementation notes
 
 This file formalises the section "Places and completions" (second half) of blueprint chapter
-`chap:foundations` (nodes `thm:adic-residue-finite`, `thm:adic-locally-compact`,
-`thm:adic-is-local-field`, `thm:global-valuation-subring-dvr`, `thm:finite-place-local-field`).
-The gateway instance is a dependency change for local-cft (spec brief §4), filed as
-`upstream/local-cft/0001-adic-completion-local-field`: local-cft's new
-`LocalClassFieldTheory/Foundations/AdicCompletion.lean` proves it, with the same name and
-statement, together with the chain `ker_residue_comp_algebraMap_adicCompletionIntegers` …
-`instLocallyCompactSpaceAdicCompletion` of this file (same names, statements and proofs). Until
-the pin bump the gateway stays `sorry` here; the bump deletes the eight declarations of
-`namespace IsDedekindDomain.HeightOneSpectrum` below and imports that module instead (the
-proposal's README spells out the diff). The compactness of `𝒪_v` is Mathlib's criterion
-`Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField`;
-the discreteness of the valuation of `K_v` it needs is restated inside the proof, because Mathlib
-proves it in `NumberTheory/NumberField/Completion/FinitePlace.lean`, which this file does not
-import (upstream suggestion S10).
+`chap:foundations` (nodes `thm:global-valuation-subring-dvr`, `thm:finite-place-local-field`). The
+nodes `thm:adic-residue-finite`, `thm:adic-locally-compact` and `thm:adic-is-local-field` before
+them name local-cft's declarations: the residue field of `𝒪_v` is `R ⧸ v`
+(`IsDedekindDomain.HeightOneSpectrum.residueFieldEquivAdicCompletion`), `𝒪_v` is compact, `K_v` is
+locally compact and a nonarchimedean local field. They were proved here first and moved to
+local-cft by the dependency change `upstream/local-cft/0001-adic-completion-local-field`.
 
 A valuation subring `A ≠ K` of a global field is the localisation `R_v` of a Dedekind domain `R`
 with finite quotients at a height-one prime: `R = 𝓞 K` for a number field, and for a function field
@@ -88,127 +72,6 @@ namespace IsDedekindDomain.HeightOneSpectrum
 variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
   [IsFractionRing R K] (v : HeightOneSpectrum R)
 
-/-- The kernel of `R → 𝒪_v → κ(𝒪_v)` is `v`: an element `r ∈ R` lies in the maximal ideal of
-`𝒪_v` iff it is not a unit of `𝒪_v`, i.e. iff its `v`-adic valuation is `< 1`. (Not in NSW;
-standard.) -/
--- blueprint: thm:adic-residue-finite
-theorem ker_residue_comp_algebraMap_adicCompletionIntegers :
-    RingHom.ker ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
-      (algebraMap R (v.adicCompletionIntegers K))) = v.asIdeal := by
-  ext r
-  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
-    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, adicCompletionIntegers.isUnit_iff_valued_eq_one,
-    algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
-    valuation_eq_one_iff_notMem, not_not]
-
-/-- The map `R → 𝒪_v → κ(𝒪_v)` is surjective: approximate `x ∈ 𝒪_v` to within `< 1` by some
-`k ∈ K` (density of `K` in `K_v`), so that `k` is `v`-integral, and then approximate `k` to within
-`< 1` by some `a ∈ R` (`exists_valuation_sub_lt_of_integer`). (Not in NSW; standard.) -/
--- blueprint: thm:adic-residue-finite
-theorem residue_comp_algebraMap_adicCompletionIntegers_surjective :
-    Function.Surjective ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
-      (algebraMap R (v.adicCompletionIntegers K))) := by
-  have hval (k : K) : Valued.v (algebraMap K (v.adicCompletion K) k) = v.valuation K k :=
-    valuedAdicCompletion_eq_valuation' v k
-  intro y
-  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
-  have hnhds : {z : v.adicCompletion K | Valued.v (z - x) < 1} ∈ nhds (x : v.adicCompletion K) :=
-    Valued.mem_nhds.mpr ⟨1, fun z hz ↦ by simpa using hz⟩
-  obtain ⟨_, hk, k, rfl⟩ := mem_closure_iff_nhds.mp (denseRange_algebraMap K v x) _ hnhds
-  have hk : Valued.v (algebraMap K (v.adicCompletion K) k - x) < 1 := hk
-  have hk1 : v.valuation K k ≤ 1 := by
-    rw [← hval, ← sub_add_cancel (algebraMap K (v.adicCompletion K) k) (x : v.adicCompletion K)]
-    exact (Valued.v.map_add _ _).trans (max_le hk.le x.property)
-  obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer v hk1 1
-  refine ⟨a, ?_⟩
-  rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
-    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, adicCompletionIntegers.isUnit_iff_valued_eq_one]
-  have ha' : Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K a - k)) < 1 := by
-    rw [hval]
-    exact_mod_cast ha
-  have hsum : ((algebraMap R (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
-      v.adicCompletion K) = algebraMap K (v.adicCompletion K) (algebraMap R K a - k) +
-        (algebraMap K (v.adicCompletion K) k - x) := by
-    rw [map_sub, sub_add_sub_cancel]
-    rfl
-  rw [hsum]
-  exact ((Valued.v.map_add _ _).trans_lt (max_lt ha' hk)).ne
-
-/-- The residue field of the completed valuation ring `𝒪_v` is `R ⧸ v`: the map
-`R → 𝒪_v → κ(𝒪_v)` is surjective (density of `K` in `K_v`) with kernel `v`. (Not in NSW;
-standard.) -/
--- blueprint: thm:adic-residue-finite
-def residueFieldEquivAdicCompletion :
-    R ⧸ v.asIdeal ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
-  (Ideal.quotEquivOfEq (ker_residue_comp_algebraMap_adicCompletionIntegers K v).symm).trans
-    (RingHom.quotientKerEquivOfSurjective
-      (residue_comp_algebraMap_adicCompletionIntegers_surjective K v))
-
-/-- `residueFieldEquivAdicCompletion` sends the class of `r ∈ R` to the residue class of
-`r ∈ 𝒪_v`. -/
--- blueprint: thm:adic-residue-finite
-@[simp]
-theorem residueFieldEquivAdicCompletion_mk (r : R) :
-    residueFieldEquivAdicCompletion K v (Ideal.Quotient.mk v.asIdeal r) =
-      IsLocalRing.residue (v.adicCompletionIntegers K) (algebraMap R _ r) :=
-  rfl
-
-/-- If `R` has finite quotients, the residue field of `𝒪_v` is finite: it is `R ⧸ v`
-(`residueFieldEquivAdicCompletion`), and `v ≠ 0`. -/
--- blueprint: thm:adic-residue-finite
-theorem finite_residueField_adicCompletionIntegers [Ring.HasFiniteQuotients R] :
-    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
-  have : Finite (R ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
-  .of_equiv _ (residueFieldEquivAdicCompletion K v).toEquiv
-
-open scoped WithZero in
-open Valued.integer in
-/-- If `R` has finite quotients, the valuation ring `𝒪_v` of `K_v` is compact: it is complete, a
-discrete valuation ring and has finite residue field. (Not in NSW; standard.) -/
--- blueprint: thm:adic-locally-compact
-instance instCompactSpaceAdicCompletionIntegers [Ring.HasFiniteQuotients R] :
-    CompactSpace (v.adicCompletionIntegers K) := by
-  -- The valuation of `K_v` is discrete. Mathlib proves this instance in
-  -- `NumberTheory/NumberField/Completion/FinitePlace.lean`, which this file does not import (it
-  -- belongs in `AdicValuation/Completion.lean`, see upstream suggestion S10): same three lines.
-  have : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).IsRankOneDiscrete := by
-    have h : (v.valuation K).IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' _
-    exact ⟨⟨h.generator, by rw [h.generator_zpowers_eq_valueGroup,
-      adicCompletion_valueGroup_eq], h.generator_lt_one⟩⟩
-  -- Mathlib's compactness criterion wants a rank-one normalisation; any one will do.
-  let : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).RankOne :=
-    Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two
-  -- `𝒪_v` is closed in the complete field `K_v`, a discrete valuation ring (its valuation is
-  -- discrete) and has finite residue field `R ⧸ v`.
-  exact compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.mpr
-    ⟨(Valued.isClosed_valuationSubring _).completeSpace_coe,
-      inferInstanceAs (IsDiscreteValuationRing Valued.v.valuationSubring),
-      finite_residueField_adicCompletionIntegers K v⟩
-
-/-- If `R` has finite quotients, `K_v` is locally compact: `𝒪_v` is a compact open neighbourhood
-of `0`. (Not in NSW; standard.) -/
--- blueprint: thm:adic-locally-compact
-instance instLocallyCompactSpaceAdicCompletion [Ring.HasFiniteQuotients R] :
-    LocallyCompactSpace (v.adicCompletion K) :=
-  have hc : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
-    isCompact_iff_compactSpace.mpr (instCompactSpaceAdicCompletionIntegers K v)
-  hc.locallyCompactSpace_of_mem_nhds_of_addGroup <|
-    (Valued.isOpen_valuationSubring (v.adicCompletion K)).mem_nhds (zero_mem _)
-
-/-- **The gateway.** For a Dedekind domain `R` with finite quotients and fraction field `K`, and a
-height-one prime `v`, the completion `K_v` (with Mathlib's `ValuativeRel` and
-`IsValuativeTopology`) is a nonarchimedean local field. (NSW VII §1's standing hypothesis on
-`k_𝔭`.) Pending dependency change: the proposal
-`upstream/local-cft/0001-adic-completion-local-field/` adds this instance, with this name and
-statement, to local-cft (`LocalClassFieldTheory/Foundations/AdicCompletion.lean`, next to
-`LocalField.isNonarchimedeanLocalField_of_finite`), proved there from the locally compact
-space above and a uniformiser of `v`; this declaration stays `sorry` until the pin bump, which
-deletes it (the proposal's README spells out the adoption diff). -/
--- blueprint: thm:adic-is-local-field
-instance instIsNonarchimedeanLocalFieldAdicCompletion [Ring.HasFiniteQuotients R] :
-    IsNonarchimedeanLocalField (v.adicCompletion K) :=
-  sorry
-
 /-- The residue field of the localisation `R_v = valuationSubringAtPrime K v` of a Dedekind domain
 `R` at a height-one prime `v` is `R ⧸ v` (`IsLocalization.AtPrime.equivQuotMaximalIdeal`, `v` being
 maximal), hence finite if `R` has finite quotients. (Not in NSW; standard.) -/
diff --git a/blueprint/src/content.tex b/blueprint/src/content.tex
index d02dc89..1e30a9e 100644
--- a/blueprint/src/content.tex
+++ b/blueprint/src/content.tex
@@ -155,7 +155,7 @@ record the corrections found while checking the brief against NSW and the pinned
     (NSW: $C=\varinjlim_K C_K$). Discreteness and $C^U=C_{F_U}$ are theorems. The layer bridge mirrors
     local-cft's \texttt{SeparableClosure.layerCohH2UnitsIso} line by line.
   \item \emph{Local fields at places.} \texttt{IsNonarchimedeanLocalField (v.adicCompletion K)} for
-    every Dedekind $R$ with \texttt{Ring.HasFiniteQuotients R} is an in-repo instance (the gateway,
+    every Dedekind $R$ with \texttt{Ring.HasFiniteQuotients R} is local-cft's instance (the gateway,
     Theorem~\ref{thm:adic-is-local-field}); it applies to the completion at a finite place of a
     global field because the place's discrete valuation ring has finite residue field
     (Theorem~\ref{thm:finite-place-local-field}). For $w\mid v$ finite, $L_w/K_v$ carries
@@ -629,7 +629,8 @@ local field is local and the normalised valuation $v_K:K^\times\to\Z$. (Mathlib,
 \leanok
 \uses{def:finite-place}
 For $R$ Dedekind and $v$ a height-one prime, the residue field of $\OO_v$ is isomorphic to $R/v$;
-hence it is finite when \texttt{Ring.HasFiniteQuotients R}. (Not in NSW; standard.)
+hence it is finite when \texttt{Ring.HasFiniteQuotients R}. (Not in NSW; standard. local-cft,
+\texttt{Foundations/AdicCompletion.lean}.)
 \end{theorem}
 \begin{proof}
 \leanok
@@ -644,7 +645,7 @@ with kernel $v$.
 \leanok
 \uses{thm:adic-residue-finite, thm:local-field-of-compactSpace}
 If \texttt{Ring.HasFiniteQuotients R}, then $\OO_v$ is compact and $K_v$ is locally compact. (Not in
-NSW; standard.)
+NSW; standard. local-cft, \texttt{Foundations/AdicCompletion.lean}.)
 \end{theorem}
 \begin{proof}
 \leanok
@@ -658,19 +659,20 @@ residue field is $R/v$ (Theorem~\ref{thm:adic-residue-finite}).
 \begin{theorem}[Completions are nonarchimedean local fields]
 \label{thm:adic-is-local-field}
 \lean{IsDedekindDomain.HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion}
+\leanok
 \uses{thm:adic-locally-compact, def:local-field}
 For a Dedekind domain $R$ with \texttt{Ring.HasFiniteQuotients R} and fraction field $K$, and $v$ a
 height-one prime, \texttt{IsNonarchimedeanLocalField (v.adicCompletion K)} (with Mathlib's
 \texttt{ValuativeRel} and \texttt{IsValuativeTopology} instances on the completion). \textbf{The
 gateway node}: no \texttt{LocalField.*} result applies at a place before it. (NSW VII~\S1's standing
-hypothesis on $k_\mathfrak p$. Dependency change for local-cft, filed as
-\texttt{upstream/local-cft/0001-adic-completion-local-field}: local-cft's new
-\texttt{Foundations/AdicCompletion.lean}, next to \texttt{isNonarchimedeanLocalField\_of\_finite},
-proves this instance with the same name and statement, together with the declarations of
-Theorems~\ref{thm:adic-residue-finite} and~\ref{thm:adic-locally-compact}; at the pin bump the
-declarations here are deleted and the three nodes name the local-cft declarations.)
+hypothesis on $k_\mathfrak p$. local-cft, \texttt{Foundations/AdicCompletion.lean}, next to
+\texttt{isNonarchimedeanLocalField\_of\_finite}, with the declarations of
+Theorems~\ref{thm:adic-residue-finite} and~\ref{thm:adic-locally-compact}; landed from the
+dependency change \texttt{upstream/local-cft/0001-adic-completion-local-field}, which moved them
+there from this repository.)
 \end{theorem}
 \begin{proof}
+\leanok
 Locally compact (Theorem~\ref{thm:adic-locally-compact}), valuative topology (Mathlib), and the
 valuation is nontrivial (a uniformiser of $v$ has valuation $<1$).
 \end{proof}
```

## `upstream_check.sh` — final block

Run on the worker's tree (global-class-field-theory task branch, 2026-11-22), series unchanged since:

```
=== (gate) statement-change detector (3a96363..HEAD, *.lean) ===
+theorem ker_residue_comp_algebraMap_adicCompletionIntegers :
+theorem residue_comp_algebraMap_adicCompletionIntegers_surjective :
+def residueFieldEquivAdicCompletion :
+theorem residueFieldEquivAdicCompletion_mk (r : R) :
+theorem finite_residueField_adicCompletionIntegers [Ring.HasFiniteQuotients R] :
+instance instCompactSpaceAdicCompletionIntegers [Ring.HasFiniteQuotients R] :
+instance instLocallyCompactSpaceAdicCompletion [Ring.HasFiniteQuotients R] :
+instance instIsNonarchimedeanLocalFieldAdicCompletion [Ring.HasFiniteQuotients R] :
STATEMENT-HEADERS CHANGED: 8

UPSTREAM CHECK localClassFieldTheory upstream/local-cft/0001-adic-completion-local-field: PASS
  gate              : PASS (local-cft-gate.sh: LOCAL-CFT GATE PASS)
  warnings (own)    : 0 (LocalClassFieldTheory/ linter notices; tracked debt, not a failure)
  STATEMENT-HEADERS CHANGED: 8
  patch           : 2 commit(s), 5 file(s), base 3a963635f03a
  scratch         : deleted (KEEP_SCRATCH=1 keeps it; the evidence is in the logs dir below)
  logs            : /tmp/global-cft/scratch/upstream-localClassFieldTheory-3837117-0001-adic-completion-local-field.logs
```
