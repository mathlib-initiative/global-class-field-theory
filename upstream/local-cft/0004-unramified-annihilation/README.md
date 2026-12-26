# feat(TateDuality): unramified classes annihilate each other under local Tate duality (NSW (7.2.15))

Proposal `upstream/local-cft/0004-unramified-annihilation`, filed by global-class-field-theory task
`gcft-407-pt-global-pairing` (worker session 4, 2026-12-26), against local-cft `d74da79` (the pin).
Two commits: the feature commit and the dependency's own ledger entry (`TechDebt.md` §V.5, the
Poitou–Tate track log; `dashboard/SUMMARY.md` regenerated in the feature commit).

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
  `Rep.tensor_nsmul_eq_zero_of_right`, `Rep.tensor_nsmul_eq_zero_of_left`), CFT_clean-shaped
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
statement-change detector's 37 lines are the 36 `+` headers of the new declarations and one
docstring line of the new file that begins with the word `class` (a false positive of its
keyword match); it lists no `-` line. The two own-module notices are the base's
`Ideal.ramificationIdx'` deprecations in `Foundations/Basic.lean`.

## Adoption in global-class-field-theory at the pin bump

Same-named declarations cannot be imported together; at the bump global-class-field-theory deletes
its copies (identical statements; the proofs here are the global ones, copied verbatim, anchors
renamed):

1. `GlobalClassFieldTheory/PoitouTate/GlobalPairing.lean`: delete the sorried
   `LocalField.localTatePairingSha_unramified_eq_zero` (its `namespace LocalField … end LocalField`
   block); `localTatePairingFinitePlace_eq_zero_of_mem_unramifiedSubgroup` then resolves to
   local-cft's theorem unchanged (same binders, called as `@…unramified_eq_zero v.completion _
   inferInstance …`). Census −1; `globalTatePairing`, `globalTatePairing_apply`,
   `eventually_localTatePairingPlace_eq_zero` and the finite-place lemma become axiom-clean.
2. `GlobalClassFieldTheory/PoitouTate/RestrictedProduct.lean`: delete
   `Field.absoluteGaloisGroup.inertiaSubgroup`, `mem_inertiaSubgroup_iff`,
   `instNormalInertiaSubgroup` (global suggestion S106 — this series is its carrier).
3. `GlobalClassFieldTheory/PoitouTate/Localization.lean`: delete
   `ContinuousCohomology.exists_layer_continuousInf_eq_of_discreteTopology` (its `section Discrete`;
   global suggestion S109(c)).
4. Blueprint (`blueprint/src/content.tex`; a `\leanok` node may not mix upstream and in-repo
   names): move the three inertia names out of `def:pt-unramified-subgroup`'s `\lean{}`,
   `exists_layer_continuousInf_eq_of_discreteTopology` out of `def:pt-localization-map`'s, and
   `localTatePairingSha_unramified_eq_zero` out of `def:pt-global-pairing`'s, into reused-upstream
   `\leanok` nodes mirroring `def:inertia-subgroup-sha` / `thm:unramified-annihilation-sha`, with
   `\uses` edges from the three global nodes; then `def:pt-global-pairing` takes `\leanok`.
5. `dashboard/upstream-suggestions.md`: S106, S109(c) and S111(c) adopted.

## Verification

Developed in a scratch clone of local-cft at `d74da79` (the global repo's shared closure, siblings
symlinked, prebuilt build copied). The local-cft gate's axiom sweep (`collectAxioms` per declaration,
2447 declarations) takes about 40 minutes on this box. On the feature commit: `bash scripts/local-cft-gate.sh` →
`LOCAL-CFT GATE PASS` (build green, 10927 jobs; census 0 ≤ 0; dashboard fresh; aggregator OK;
`AXIOM SWEEP PASS — 2447 project decls scanned, 0 use sorryAx`; anchoring OK; naming OK; 2
own-module notices, the base's `Ideal.ramificationIdx'` deprecations); `#lint in
LocalClassFieldTheory.TateDuality.UnramifiedAnnihilation`: 0 errors in 36 declarations. The same
proof was first built and gated in global-class-field-theory (commit `967f28f` of the gcft-407 branch:
`GLOBAL-CFT GATE PASS`, census 10 → 9,
`globalTatePairing` axiom-clean) before being moved here.

`bash scripts/upstream_check.sh local-cft upstream/local-cft/0004-unramified-annihilation`
(final block):

```
=== (gate) statement-change detector (d74da79..HEAD, *.lean) ===
+theorem totallyDisconnectedSpace_of_isClosed (N : Subgroup G) [N.Normal]
… (36 `+` header lines of the new declarations, and one docstring line of
   `exists_continuousCohomologyCartierDualShaIso_continuousInf_eq` that begins with the word
   `class`; no `-` line)
STATEMENT-HEADERS CHANGED: 37

UPSTREAM CHECK localClassFieldTheory upstream/local-cft/0004-unramified-annihilation: PASS
  gate              : PASS (local-cft-gate.sh: LOCAL-CFT GATE PASS)
  warnings (own)    : 2 (LocalClassFieldTheory/ linter notices; tracked debt, not a failure)
  STATEMENT-HEADERS CHANGED: 37
  patch           : 2 commit(s), 5 file(s), base d74da79f3ff0
  scratch         : deleted (KEEP_SCRATCH=1 keeps it; the evidence is in the logs dir below)
  logs            : /tmp/global-cft/scratch/upstream-localClassFieldTheory-1699989-0004-unramified-annihilation.logs
```
