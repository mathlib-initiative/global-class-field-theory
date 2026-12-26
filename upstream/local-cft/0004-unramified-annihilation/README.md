# feat(TateDuality): unramified classes annihilate each other under local Tate duality (NSW (7.2.15))

Proposal `upstream/local-cft/0004-unramified-annihilation`, filed by global-class-field-theory task
`gcft-407-pt-global-pairing` (worker session 4, 2026-12-26; revised in session 5, see *Revision*
below), against local-cft `d74da79` (the pin). Two commits: the feature commit and the dependency's
own ledger entry (`TechDebt.md` §V.5, the Poitou–Tate track log; `dashboard/SUMMARY.md` regenerated
in the feature commit). The directory also holds `adoption.diff`, the global repository's side of
the pin bump, dry-run verified (see *Adoption*).

## What

A new module `LocalClassFieldTheory/TateDuality/UnramifiedAnnihilation.lean` (1023 lines, imported
by the root only), with two blueprint nodes closing `chap:poitou-tate`, `\leanok` on statement and
proof. 36 declarations, all proved, axiom-clean `[propext, Classical.choice, Quot.sound]`:

* `def:inertia-subgroup-sha` — the inertia subgroup of the absolute Galois group of a
  nonarchimedean local field:

  ```lean
  def Field.absoluteGaloisGroup.inertiaSubgroup (K : Type) [Field K] [ValuativeRel K]
      [TopologicalSpace K] [IsNonarchimedeanLocalField K] : Subgroup (absoluteGaloisGroup K) :=
    (LocalField.maximalUnramified K (SeparableClosure K)).fixingSubgroup.comap
      (restrictSeparableClosure K : absoluteGaloisGroup K →* Gal(SeparableClosure K/K))
  ```

  with `mem_inertiaSubgroup_iff`, the instance `instNormalInertiaSubgroup` and
  `isClosed_inertiaSubgroup`;

* `thm:unramified-annihilation-sha` — **the annihilation half of NSW (7.2.15)**:

  ```lean
  theorem LocalField.localTatePairingSha_unramified_eq_zero (F : Type) [Field F] [ValuativeRel F]
      [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (A : TopRep ℤ (Field.absoluteGaloisGroup F)) [Finite A] [DiscreteTopology A]
      (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) (hi : i ≤ 2)
      (x : continuousCohomology i ((TopRep.relInvariantsFunctor ℤ
        (Field.absoluteGaloisGroup.inertiaSubgroup F)).obj (cartierDualSha F A)))
      (y : continuousCohomology (2 - i) ((TopRep.relInvariantsFunctor ℤ
        (Field.absoluteGaloisGroup.inertiaSubgroup F)).obj A)) :
      localTatePairingSha F A hA i hi
          ((continuousInf (cartierDualSha F A) i
            (Field.absoluteGaloisGroup.inertiaSubgroup F)).hom x)
          ((continuousInf A (2 - i) (Field.absoluteGaloisGroup.inertiaSubgroup F)).hom y) = 0
  ```

  the unramified classes `H^i_nr(F, A') = im(H^i(G_F ⧸ I_F, A'^{I_F}) → H^i(G_F, A'))` and
  `H^{2-i}_nr(F, A)` (NSW (7.2.14)) annihilate each other under `localTatePairingSha`, in every
  degree `0 ≤ i ≤ 2` and with no hypothesis on `A` beyond finiteness — and its 31 helpers:
  Mathlib-shaped (`QuotientGroup.totallyDisconnectedSpace_of_isClosed`, `OpenNormalSubgroup.comap`,
  `OpenNormalSubgroup.mem_comap`, `Rep.exists_comp_eq_of_injective`,
  `Rep.tensor_nsmul_eq_zero_of_right`, `Rep.tensor_nsmul_eq_zero_of_left`; the three `Rep`
  lemmas over any commutative ring `k`, with `k` and `G` in arbitrary universes), CFT_clean-shaped
  (`ContinuousCohomology.isDiscrete_toRep_relInvariants`, `coeffInfInf`,
  `continuousInf_comp_continuousInf`, `exists_layer_continuousInf_eq_of_discreteTopology`,
  `tateProfiniteι_hom_eq_of_le`, `eqToHom_tateProfiniteι`), on local-cft's transport
  (`coeffInfTransport`, `continuousCohomologyTransportDiscreteModel_hom_eq_map`,
  `continuousInf_comp_continuousCohomologyTransportDiscreteModel_hom`) and in `LocalField`
  (`integerUnitsRepHom`, `integerUnitsRepHom_hom_apply`,
  `exists_integerUnitsRepIncl_eq_of_nsmul_eq_zero`,
  `tateCohomologyFunctor_map_eq_zero_of_isUnramified`, `profiniteLayerCup_eq_zero_of_isUnramified`,
  `localTatePairing_eq_zero_of_isUnramified_of_nonpos` / `_of_two_le` / `_of_eq_one`,
  `continuousCohomologyShaIso_succ_hom`, `exists_continuousCohomologyShaIso_continuousInf_eq`,
  `exists_continuousCohomologyCartierDualShaIso_continuousInf_eq`,
  `exists_le_fixedField_eq_unramifiedOfDegree`,
  `localTatePairing_tateProfiniteι_eq_zero_of_nonpos` / `_of_two_le` / `_of_eq_one`,
  `localTatePairingSha_apply`).

The proof is NSW's proof of (7.2.15) (the cup product of two unramified classes factors through
`H²(Γ, Õˣ) = 0`, NSW (7.1.2)(i)), read on the finite layers of `G'_F = Gal(Fˢᵉᵖ/F)` through which
local-cft defines the pairing: (i) the quotient `G_F ⧸ I_F` is profinite and `A^{I_F}` discrete, so
an unramified class is inflated from a finite layer of `G_F ⧸ I_F`, i.e. from `G_F ⧸ V` for an open
normal `V ⊇ I_F`; `continuousCohomologyShaIso` (the transport along
`absoluteGaloisGroupEquivGalSepGeneral`, a single `ContinuousCohomology.map`, then
`tateProfiniteContinuousCohomologyIso`, on a finite layer the coprojection `tateProfiniteι`) carries
it to the class of a layer `U ⊇ I'_F` of `G'_F`, shrunk to one with fixed field the unramified `F_m`;
(ii) there CFT_clean's reflections (`dualityPairing_reflection`, `dualityPairing₁_reflection`,
`dualityPairing₂_reflection`) give the pairing as the invariant of the finite-layer cup product,
which factors through the map induced on Tate cohomology by the coefficient map
`(A' ⊗ A)^U → C^U = F_Uˣ` (`profiniteLayerCup_eq_map`); (iii) that map vanishes: its values are
roots of unity, hence units, so it factors through `integerUnitsRep F F_U`, Tate-trivial for `F_U / F`
unramified (`IsUnramified.tateTrivial_integerUnits`).

## Why

Global Poitou–Tate duality (NSW VIII §6). global-class-field-theory's node `def:pt-global-pairing`
realises the global Tate pairing `P^i(K, A') × P^{2-i}(K, A) → ℚ/ℤ` of a finite discrete
`G_K`-module `A` as `RestrictedProduct.sumPairing` of the local pairings at all places
(`ContinuousCohomology.globalTatePairing`, local-cft's `localTatePairingSha` at the finite places
through the comparison of Cartier duals); the sum is finite because, at every finite place, the
unramified classes annihilate each other — this theorem, applied at each completion
(`ContinuousCohomology.localTatePairingFinitePlace_eq_zero_of_mem_unramifiedSubgroup`). It is the
LAST `sorryAx` of `globalTatePairing`. The theorem is about local-cft's pairing, so the global
reviewer ruled that it belongs here (global `dashboard/upstream-suggestions.md`, S111(c), and the
gcft-407 third review: "rule 8 applies the day it is proved"). The hypothesis-free form is needed:
for a global function field of characteristic `p` and `p ∣ #A`, NSW's form (`#tor(A)` prime to the
residue characteristic) applies at no place, while the sum must be finite at every place.

## Statement-change policy

Additive: one new file, the root import and its docstring list, two blueprint nodes, one
`SUMMARY.md` line (scanned modules 57 → 58), one ledger entry. No existing statement changes: the
statement-change detector lists exactly the 36 `+` headers of the new declarations
(`STATEMENT-HEADERS CHANGED: 36`) and no `-` line. The two own-module notices are the base's
`Ideal.ramificationIdx'` deprecations in `Foundations/Basic.lean`.

## Revision (gcft-407 worker session 5)

The cut-time cosmetics of the fourth global review, applied to the feature commit (a code diff of
the module against the reviewed series: 7 lines; no proof, no other declaration and no other file
changed): the `Rep` section is universe-polymorphic, `variable {k G : Type*} [CommRing k] [Group G]`
(it read `{k G : Type}`), and `Rep.tensor_nsmul_eq_zero_of_right` / `_of_left` are stated for
`A B : Rep k G` over any commutative ring `k` (they read `Rep ℤ G`; the module applies them at
`k = ℤ` unchanged); and the docstrings of `exists_continuousCohomologyShaIso_continuousInf_eq` and
`exists_continuousCohomologyCartierDualShaIso_continuousInf_eq` say that the comparison sends the
inflation of `x` to "the image of" (it read "the class of") a finite-layer class, so that no
docstring line begins with the keyword `class`: the statement-change detector's count is now the
number of new declarations, 36 (it was 37 with that false positive). The ledger commit says so
(`STATEMENT-HEADERS CHANGED: 36`; the `Rep` lemmas' generality). The theorem, the inertia subgroup and
the joint surjectivity are byte-identical to the reviewed series, so the global side's kernel-level
statement comparison of the fourth review stands; the module is still 1023 lines, `#lint` 0 errors
in 36 declarations, and `dashboard/SUMMARY.md` is unchanged.

## Adoption in global-class-field-theory at the pin bump

Same-named declarations cannot be imported together, so the bump and the adoption land together;
global-class-field-theory deletes its copies (identical statements; the proofs here are the global
ones, copied verbatim, anchors renamed). The Lean and blueprint side is `adoption.diff` (this
directory; `git apply` on the global tree, clean on `main` @ `306db63`):

1. `GlobalClassFieldTheory/PoitouTate/GlobalPairing.lean`: delete the sorried
   `LocalField.localTatePairingSha_unramified_eq_zero` (its `namespace LocalField … end LocalField`
   block); `localTatePairingFinitePlace_eq_zero_of_mem_unramifiedSubgroup` then resolves to
   local-cft's theorem unchanged (same binders, called as `@…unramified_eq_zero v.completion _
   inferInstance …`); module docstring: the theorem is local-cft's.
2. `GlobalClassFieldTheory/PoitouTate/RestrictedProduct.lean`: delete
   `Field.absoluteGaloisGroup.inertiaSubgroup`, `mem_inertiaSubgroup_iff`,
   `instNormalInertiaSubgroup` (global suggestion S106 — this series is its carrier), and replace
   the imports of `LocalClassFieldTheory.TateDuality.AbsoluteGaloisGroupDuality` and
   `LocalClassFieldTheory.Unramified.MaximalUnramified` by
   `public import LocalClassFieldTheory.TateDuality.UnramifiedAnnihilation` (which imports both
   publicly). The import is REQUIRED — the session-4 list of steps missed it, the dry run found it:
   without it the module fails with `Unknown constant Field.absoluteGaloisGroup.inertiaSubgroup`, as
   the global modules import named local-cft modules, not the root; `Localization.lean` and
   `GlobalPairing.lean` see the new module through this public import.
3. `GlobalClassFieldTheory/PoitouTate/Localization.lean`: delete
   `ContinuousCohomology.exists_layer_continuousInf_eq_of_discreteTopology` (its `section Discrete`;
   global suggestion S109(c)) and the private import of CFT_clean's `JointSurjectivity`, which only
   its proof used; module docstring and one lemma docstring: the lemma is local-cft's.
4. Blueprint (`blueprint/src/content.tex`; a `\leanok` node may not mix upstream and in-repo names,
   and no NEW name may exist upstream): the five names leave `def:pt-unramified-subgroup`,
   `def:pt-localization-map` and `def:pt-global-pairing` for three reused-upstream `\leanok` nodes,
   `def:pt-inertia-subgroup` (the inertia subgroup, its two lemmas and `isClosed_inertiaSubgroup`),
   `thm:pt-layer-inflation` (the joint surjectivity) and `thm:pt-unramified-annihilation` (the
   theorem), in a new last section of `chap:poitou-tate`, "Inputs from local class field theory" —
   at the end of the chapter so that no existing node is renumbered (inserted before their users, they
   would renumber `def:pt-row` 14.9 → 14.12, and its first line then overflows by 3.8pt) —, with
   `\uses` edges from the three global nodes (statement of `def:pt-unramified-subgroup`, proofs of
   `def:pt-localization-map` and `def:pt-global-pairing`); `def:pt-global-pairing` takes `\leanok`
   on its statement and a new `\leanok` proof environment (the finiteness argument), and its
   "Lean status" paragraph says the pairing is axiom-clean.

Then the bookkeeping, by hand:

5. `python3 scripts/sorry_census.py --set-baseline` (10 → 9: the deleted theorem's one anchored
   `sorry`), delete this directory `upstream/local-cft/0004-unramified-annihilation/` (the dashboard
   counts every directory under `upstream/<pkg>/` as an open proposal: 1 → 0), `python3
   dashboard/generate.py`;
6. `dashboard/upstream-suggestions.md`: S106, S109(c) and S111(c) adopted (local-cft PR, pin);
7. `tasks/gcft-407-pt-global-pairing.yaml`: `status: complete` — every declaration of the task is
   then axiom-clean (`globalTatePairing`, `globalTatePairing_apply`,
   `eventually_localTatePairingPlace_eq_zero`,
   `localTatePairingFinitePlace_eq_zero_of_mem_unramifiedSubgroup`).

**Dry run (gcft-407 worker session 5, 2026-12-26).** A scratch clone of the global repository at
`main` @ `306db63` (first at `21f3693`; re-run after `main` merged gcft-406), whose
`.lake/packages/localClassFieldTheory` was a scratch of local-cft at `d74da79` with this series
applied (head `c3e1883`, the module built there: 10 s) and whose other packages were the shared
closure's (every manifest revision checked against its checkout before any `lake` run), with
`lake-manifest.json` and `scripts/.dependency-pins` of the scratch set to that head (simulating the
bump), the global prebuilt build copied, and steps 1–5 applied (`adoption.diff` = the scratch's
adoption commit): `lake build` green (11651 jobs; on the first run only
`PoitouTate/RestrictedProduct`, `Localization`, `GlobalPairing`, `ExactSequence`, `ShaDuality`,
`GmTemplate` and the root rebuilt, in 24 s; 7 anchored `declaration uses sorry` notices, was 8; no
other own-module warning); `#print axioms` `[propext, Classical.choice, Quot.sound]` for
`ContinuousCohomology.globalTatePairing`, `globalTatePairing_apply`,
`eventually_localTatePairingPlace_eq_zero`,
`localTatePairingFinitePlace_eq_zero_of_mem_unramifiedSubgroup` and local-cft's
`LocalField.localTatePairingSha_unramified_eq_zero` (`globalTatePairing_perfect`: its own `sorryAx`,
task gcft-408); `bash scripts/global-cft-gate.sh` → `GLOBAL-CFT GATE PASS` (census 9 ≤ 9, dashboard
fresh — 0 open proposals —, aggregator OK, `AXIOM SWEEP PASS — 4345 project decls scanned, 7 use
sorryAx` (`main` @ `306db63`: 4355 / 12; at `21f3693`: 4343 vs 4353), anchoring OK, naming OK, 0
own-module warnings, 0 strict sites, pins OK for the simulated pin); `python3
scripts/blueprint_dag_check.py --lean` → OK (255 nodes, 244 `\leanok` = 49 reused upstream + 195
proved in-repo, 10 to-prove; all 2431 `\leanok` names resolve, 372 upstream, 2059 in-repo
axiom-clean; critical-path depth 4); the blueprint PDF (`latexmk`, in a scratch) 134 pages (`main`
133), 0 undefined references, 201 overfull boxes, the same multiset as `main`'s. `adoption.diff`
(the diff of the re-run, hunks identical to the first run's but for line numbers) applies cleanly
(`git apply --check`, no offset) to `main` @ `306db63`. If `main` moves in the three modules or the
chapter before the bump, re-run the dry run (or `git apply --3way` and re-check): the hunks are
docstrings, deletions and the import line. The real bump moves the pin to local-cft's merge commit
of this PR, which may carry other changes than this series: run the global gate on the bumped tree
before pushing it.

## Verification

Developed in a scratch clone of local-cft at `d74da79` (the global repo's shared closure, siblings
symlinked, prebuilt build copied). The local-cft gate's axiom sweep (`collectAxioms` per declaration,
2447 declarations) takes about 35 minutes on this box. On the feature commit: `bash
scripts/local-cft-gate.sh` → `LOCAL-CFT GATE PASS` (build green, 10927 jobs; census 0 ≤ 0; dashboard
fresh; aggregator OK; `AXIOM SWEEP PASS — 2447 project decls scanned, 0 use sorryAx`; anchoring OK;
naming OK; 2 own-module notices, the base's `Ideal.ramificationIdx'` deprecations); `#lint in
LocalClassFieldTheory.TateDuality.UnramifiedAnnihilation`: 0 errors in 36 declarations (re-run on the
session-5 revision, with `#print axioms` `[propext, Classical.choice, Quot.sound]` for the theorem
and the three `Rep` lemmas). The same proof was first built and gated in global-class-field-theory
(commit `967f28f` of the gcft-407 branch: `GLOBAL-CFT GATE PASS`, census 10 → 9,
`globalTatePairing` axiom-clean) before being moved here; the adoption is dry-run verified (see
*Adoption*).

`bash scripts/upstream_check.sh local-cft upstream/local-cft/0004-unramified-annihilation` on the
session-5 revision (final block; the session-4 run on the first version also passed, with
`STATEMENT-HEADERS CHANGED: 37`, the docstring false positive included):

```
=== (gate) statement-change detector (d74da79..HEAD, *.lean) ===
+theorem totallyDisconnectedSpace_of_isClosed (N : Subgroup G) [N.Normal]
+def comap (f : G →* N) (hf : Continuous f) (H : OpenNormalSubgroup N) : OpenNormalSubgroup G where
… (the 36 `+` header lines of the new declarations, ending with)
+theorem localTatePairingSha_unramified_eq_zero (A : TopRep ℤ (Field.absoluteGaloisGroup F))
STATEMENT-HEADERS CHANGED: 36

UPSTREAM CHECK localClassFieldTheory upstream/local-cft/0004-unramified-annihilation: PASS
  gate              : PASS (local-cft-gate.sh: LOCAL-CFT GATE PASS)
  warnings (own)    : 2 (LocalClassFieldTheory/ linter notices; tracked debt, not a failure)
  STATEMENT-HEADERS CHANGED: 36
  patch           : 2 commit(s), 5 file(s), base d74da79f3ff0
  scratch         : deleted (KEEP_SCRATCH=1 keeps it; the evidence is in the logs dir below)
  logs            : /tmp/global-cft/scratch/upstream-localClassFieldTheory-2024462-0004-unramified-annihilation.logs
```

(Inside the gate: build green, 10927 jobs,
`Built LocalClassFieldTheory.TateDuality.UnramifiedAnnihilation (10s)`; census 0 ≤ 0; dashboard
fresh, 58 modules; aggregator OK; `AXIOM SWEEP PASS — 2447 project decls scanned, 0 use sorryAx`;
anchoring OK; naming OK; the two own-module notices are the base's deprecations in
`Foundations/Basic.lean`.)
