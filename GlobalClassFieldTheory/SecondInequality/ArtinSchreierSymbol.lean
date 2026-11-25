/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import LocalClassFieldTheory.Reciprocity

/-!
# The local Artin–Schreier symbol: unramified normalisation and local duality

local-cft's profinite local reciprocity map `LocalField.localReciprocityMap K : Kˣ → G_Kᵃᵇ` is
CFT_clean's `ClassFieldTheory.recMul` for the local formation module; its finite-level
counterpart is the norm residue isomorphism `LocalField.normResidueMulEquiv K L`, whose
unramified normalisation `LocalField.normResidueMulEquiv_unramified` (a uniformiser maps to
Frobenius) local-cft proves. This file proves that the two agree on every finite layer: the image
of `rec_K(x)` in `Gal(F_U/K)ᵃᵇ` is `normResidueMulEquiv K F_U x`. Hence the unramified
normalisation of local-cft's Artin–Schreier symbol `[c, x) = χ_c(rec_K(x))`:
`[c, x) = v_K(x) · Tr_{𝓀_K/𝔽_p}(c̄)` for `c ∈ 𝒪_K`, the local input (U) of the Artin–Schreier
reciprocity law. The file also collects the local Artin–Schreier facts used by the second
inequality: Artin–Schreier extensions with an integral parameter are unramified, and the local
duality between `𝓂_K^{-k} / (𝓂_K^{-k} ∩ ℘(K))` and `Kˣ / U_K^{(k+1)} Kˣᵖ`.

## Main statements

* `ClassFieldTheory.finiteRec_eq_of_H2π_eq`: CFT_clean's finite reciprocity map depends only on
  the class of the fundamental cocycle.
* `ClassFieldTheory.map_finiteRec_H0Iso_inv_of_compatiblePair`,
  `ClassFieldTheory.map_recLayerHom_of_compatiblePair`: the finite reciprocity map is transported
  along a compatible pair (group isomorphism, isomorphism of class modules) carrying one
  fundamental class to the other.
* `LocalField.map_fundamentalClass_eq_fundamentalClassLayer`: the layer bridge
  `G_K/U ≃* Gal(F_U/K)`, `F_Uˣ = (Kˢᵉᵖˣ)^U` carries local-cft's fundamental class `u_{F_U/K}` to
  the fundamental class of the layer `U` of the local formation module.
* `LocalField.map_abelianizedProj_localReciprocityMap`: the local reciprocity map on the finite
  layer `G_K/U` is the norm residue isomorphism of `F_U / K`.
* `LocalField.frobenius_apply_of_pow_sub_eq`: Frobenius moves an unramified Artin–Schreier root
  `β` (`β ^ p - β = c ∈ 𝒪_K`) by `Tr_{𝓀_K/𝔽_p}(c̄)`.
* `LocalField.artinSchreierSymbol_localReciprocityMap_of_valuation_le_one`: the unramified
  normalisation `[c, x) = v_K(x) · Tr_{𝓀_K/𝔽_p}(c̄)` of the Artin–Schreier symbol.
* `LocalField.artinSchreierSymbol_apply_norm_eq_one_of_apply_eq_one`,
  `LocalField.artinSchreierSymbol_norm_eq_of_apply_eq`,
  `LocalField.artinSchreierSymbol_norm_of_not_dvd_inertiaDeg`: norm functoriality
  `[b, N_{E/K}(y))_K = [b, y)_E` of the symbol — the kernel comparison, its propagation from one
  evaluation, and the case `p ∤ f(E/K)`.
* `LocalField.addVal_norm`: `v_K(N_{L/K}(z)) = f(L/K) · v_L(z)`.
* `LocalField.isUnramified_of_pow_sub_eq`: an Artin–Schreier extension of a local field with an
  integral parameter is unramified.
* `LocalField.index_higherUnitGroup_sup_eq_relIndex_and_exists_eq`,
  `LocalField.mem_higherUnitGroup_sup_iff`: local Artin–Schreier duality between
  `𝓂_K^{-k} / (𝓂_K^{-k} ∩ ℘(K))` and `Kˣ / U_K^{(k+1)} Kˣᵖ`; with the two counting lemmas shared
  with the global duality, `AddMonoidHom.surjective_of_ker_le_of_card_le` (a map to the characters
  of a finite group `Q` with `#Q` bounded by the index of a subgroup containing its kernel is onto)
  and `Subgroup.exists_monoidHom_zmod_ne_one_of_notMem` (characters to `𝔽_p` separate the points
  of a quotient of exponent `p`).

## Implementation notes

The layer comparison is formal once the layer fundamental classes are matched: both maps are
CFT_clean's `ClassFieldTheory.finiteRec` (the layer map `ClassFieldTheory.recLayerHom` through
which `rec_K` factors, and the map defining `normResidueMulEquiv`), and CFT_clean's
`ClassFieldTheory.rec_naturality_square` transports `finiteRec` along the compatible pair of
local-cft's layer bridge `SeparableClosure.quotientUnitsHom`. The fundamental classes are matched
through the invariant maps: the formation module's layer invariant map `invLayer` is local-cft's
`LocalField.inv` of `F_U / F_⊤` (the fixed field of `⊤`, a copy of `K`), which is the `inv` of
`F_U / K` by `LocalField.inv_res` (`[F_⊤ : K] = 1`).

Everything here is a statement about the dependencies' objects (CFT_clean's finite reciprocity
map, local-cft's layer bridge, reciprocity map and Artin–Schreier symbol); the lemmas are
dependency-change candidates for CFT_clean and local-cft, recorded in
`dashboard/upstream-suggestions.md`. The heavy terms of the layer bridge make unification
expensive: the comparison is split into small lemmas, each stated so that its uses unify
syntactically (abstract compatible-pair statements instantiated once).

This file formalises steps of the node `thm:second-inequality-artin-schreier` of blueprint
chapter `chap:second-inequality`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.1); the
  local statements here are not in NSW (the layer comparison is a compatibility between two
  formalised constructions of local reciprocity; the Artin–Schreier facts are standard)

## Tags

local reciprocity, norm residue symbol, class formation, finite layer, Artin–Schreier symbol,
unramified, Frobenius, local duality
-/

@[expose] public section

open CategoryTheory ClassFieldTheory ContinuousCohomology IntermediateField TateCohomology
  groupCohomology

namespace ClassFieldTheory

/-- **The finite reciprocity map depends only on the fundamental class**: for a class module `C`
of a finite group `G` and two `2`-cocycles `c, c'` with the same class in `H²(G, C)`,
`ClassFieldTheory.finiteRec C c = ClassFieldTheory.finiteRec C c'`. Both satisfy the character
identity `χ(rec(a)) = I(f_a* (δχ))` of `ClassFieldTheory.hOneQModZIsoHom_finiteRec_H0Iso_inv`
with the same `I : H²(G, C) → ℚ/ℤ` (the invariant map of `c`, which sends the common class to
`1 / #G`), and the characters separate the points of `Gᵃᵇ`. (Not in NSW; bookkeeping for
CFT_clean's `finiteRec`. Dependency-change candidate for CFT_clean.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem finiteRec_eq_of_H2π_eq {G : Type} [Group G] [Finite G] [DecidableEq G]
    (C : Rep ℤ G) {c c' : cocycles₂ C} (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (hγ' : IsFundamentalClass C (tateClassOfCocycle C c'))
    (h : (H2π C).hom c = (H2π C).hom c') :
    finiteRec C c hC hγ = finiteRec C c' hC hγ' := by
  let I : groupCohomology C 2 →+ ℚ ⧸ Submodule.span ℤ {(1 : ℚ)} :=
    zmodQZ.comp ((invTop C c hC hγ).toAddMonoidHom.comp
      (tateCohomologyIsoGroupCohomology C 2).inv.hom.toAddMonoidHom)
  have hI : I ((H2π C).hom c) = Submodule.Quotient.mk ((1 : ℚ) / Nat.card G) := by
    have h1 : (tateCohomologyIsoGroupCohomology C 2).inv.hom ((H2π C).hom c) =
        tateClassOfCocycle C c := rfl
    simp only [I, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, h1,
      AddEquiv.coe_toAddMonoidHom, invTop_tateClass]
    simpa using zmodQZ_intCast (G := G) 1
  have hI' : I ((H2π C).hom c') = Submodule.Quotient.mk ((1 : ℚ) / Nat.card G) := h ▸ hI
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  obtain ⟨a, rfl⟩ : ∃ a, (groupCohomology.H0Iso C).inv.hom a = y :=
    ⟨(groupCohomology.H0Iso C).hom.hom y, by simp⟩
  refine TateCohomology.eq_of_hOneQModZIsoHom_apply_eq fun χ => ?_
  rw [hOneQModZIsoHom_finiteRec_H0Iso_inv C c hC hγ I hI a χ,
    hOneQModZIsoHom_finiteRec_H0Iso_inv C c' hC hγ' I hI' a χ]

end ClassFieldTheory

namespace TateCohomology

/-- The degree-`0` transport `TateCohomology.groupCohomologyIsoOfCompatiblePair` of a compatible
pair `(e, ψ)`, with `ψ : Res_e(B) ⟶ A` an isomorphism, sends the invariant `a₁ ∈ Aᴴ¹` to the
invariant `a₂ ∈ Bᴴ²` with `ψ(a₂) = a₁` (read in `H⁰`). (Not in NSW; bookkeeping for CFT_clean's
compatible-pair transport. Dependency-change candidate for CFT_clean.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem groupCohomologyIsoOfCompatiblePair_asIso_hom_H0Iso_inv {k H₁ H₂ : Type}
    [CommRing k] [Group H₁] [Group H₂] (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (ψ : Rep.res e.toMonoidHom B ⟶ A) [IsIso ψ] (a₁ : A.ρ.invariants) (a₂ : B.ρ.invariants)
    (h : ψ.hom a₂.val = a₁.val) :
    (groupCohomologyIsoOfCompatiblePair e (asIso ψ) 0).hom.hom ((H0Iso A).inv.hom a₁) =
      (H0Iso B).inv.hom a₂ := by
  apply (ModuleCat.mono_iff_injective (H0Iso B).hom).1 inferInstance
  rw [Iso.inv_hom_id_apply, groupCohomologyIsoOfCompatiblePair_hom]
  apply Subtype.ext
  have hf := groupCohomology.map_H0Iso_hom_f_apply (f := e.symm.toMonoidHom)
    (φ := compatResSymmHom e (asIso ψ)) ((H0Iso A).inv.hom a₁)
  simp only [groupCohomology.shortComplexH0_f, Iso.inv_hom_id_apply] at hf
  refine hf.trans ?_
  apply ((ConcreteCategory.isIso_iff_bijective ψ).1 inferInstance).1
  rw [h]
  exact IsIso.inv_hom_id_apply ψ a₁.val

end TateCohomology

namespace ClassFieldTheory

/-- **Transport of the finite reciprocity map along a compatible pair**: for a group isomorphism
`e : G₁ ≃* G₂`, an isomorphism `ψ : Res_e(C₂) ⟶ C₁` of class modules and fundamental cocycles
`c₁`, `c₂` with `[c₁] = ψ_*[c₂]`, the reciprocity maps are intertwined by `e`:
`e(rec_{G₁}(a₁)) = rec_{G₂}(a₂)` whenever `ψ(a₂) = a₁`. This is CFT_clean's
`ClassFieldTheory.rec_naturality_square` at the transported cocycle `ψ_*(c₂)`, which has the class
of `c₁` (`ClassFieldTheory.finiteRec_eq_of_H2π_eq`), read on invariants
(`TateCohomology.groupCohomologyIsoOfCompatiblePair_asIso_hom_H0Iso_inv`). (Not in NSW; bookkeeping
for CFT_clean's `finiteRec`. Dependency-change candidate for CFT_clean.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem map_finiteRec_H0Iso_inv_of_compatiblePair {G₁ G₂ : Type} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] [DecidableEq G₁] [DecidableEq G₂] (e : G₁ ≃* G₂) {C₁ : Rep ℤ G₁}
    {C₂ : Rep ℤ G₂} (ψ : Rep.res e.toMonoidHom C₂ ⟶ C₁) [IsIso ψ] (c₁ : cocycles₂ C₁)
    (c₂ : cocycles₂ C₂) (hC₁ : IsClassModule C₁) (hC₂ : IsClassModule C₂)
    (hγ₁ : IsFundamentalClass C₁ (tateClassOfCocycle C₁ c₁))
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (hc : (H2π C₁).hom c₁ = (groupCohomology.map e.toMonoidHom ψ 2).hom ((H2π C₂).hom c₂))
    (a₁ : C₁.ρ.invariants) (a₂ : C₂.ρ.invariants) (ha : ψ.hom a₂.val = a₁.val) :
    Group.Abelianization.map e.toMonoidHom
        (Additive.toMul ((finiteRec C₁ c₁ hC₁ hγ₁).hom ((H0Iso C₁).inv.hom a₁))) =
      Additive.toMul ((finiteRec C₂ c₂ hC₂ hγ₂).hom ((H0Iso C₂).inv.hom a₂)) := by
  -- the transported cocycle `c₁' = ψ_*(c₂)` has the class of `c₁`
  set c₁' := (mapCocycles₂ e.toMonoidHom ψ).hom c₂ with hc₁'
  have hc' : (H2π C₁).hom c₁' = (H2π C₁).hom c₁ := by
    rw [hc, hc₁', ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      H2π_comp_map]
  have hγ₁' : IsFundamentalClass C₁ (tateClassOfCocycle C₁ c₁') := by
    rwa [tateClassOfCocycle, hc']
  rw [finiteRec_eq_of_H2π_eq C₁ hC₁ hγ₁ hγ₁' hc'.symm]
  have hkey := ConcreteCategory.congr_hom
    (rec_naturality_square e (asIso ψ).symm c₂ hC₂ hγ₂ hC₁ hγ₁') ((H0Iso C₁).inv.hom a₁)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, Iso.symm_symm_eq,
    TateCohomology.groupCohomologyIsoOfCompatiblePair_asIso_hom_H0Iso_inv e ψ a₁ a₂ ha] at hkey
  have habMap (y : Additive (Group.Abelianization G₁)) : Additive.toMul ((abMapModule e).hom y) =
      Group.Abelianization.map e.toMonoidHom (Additive.toMul y) := by
    simp only [abMapModule, TateCohomology.abMap, TateCohomology.abMapLin, ModuleCat.hom_ofHom,
      AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_apply_apply]
    rfl
  rw [← habMap]
  exact congrArg Additive.toMul hkey

/-- Unfolding CFT_clean's finite-layer reciprocity map `ClassFieldTheory.recLayerHom`: it is
`ClassFieldTheory.finiteRec` of the layer class module `C^U` at the chosen fundamental cocycle,
at the invariant `v ∈ C^G = (C^U)^{G/U}`. (Not in NSW; unfolding.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem recLayerHom_apply {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {A : Rep ℤ G} (fm : FormationModule A)
    (U : OpenNormalSubgroup G) (v : classInv A) :
    recLayerHom fm U v =
      (@finiteRec _ _ _ (Classical.decEq _) (Rep.quotientToInvariants A (U : Subgroup G))
        (fundamentalCocycleLayer fm U.toOpenSubgroup) (fixedRep_isClassModule fm U.toOpenSubgroup)
        (@fundamentalCocycleLayer_isFundamental _ _ _ _ fm U.toOpenSubgroup _ _
          (Classical.decEq _))).hom
        ((H0Iso _).inv.hom ((fixedInvariantsEquiv A (U : Subgroup G)).symm v)) :=
  rfl

/-- **The finite-layer reciprocity map of a class formation, transported along a compatible
pair**: if `e : G/U ≃* G₂` and an isomorphism `ψ : Res_e(C₂) ⟶ C^U` carry a fundamental cocycle
`c₂` of the class module `C₂` to the layer fundamental class (`[c_U] = ψ_*[c₂]`), then
`e(rec_{G/U}(v)) = rec_{G₂}(a₂)` for `ψ(a₂) = v`
(`ClassFieldTheory.map_finiteRec_H0Iso_inv_of_compatiblePair`). (Not in NSW; bookkeeping for
CFT_clean's `recLayerHom`. Dependency-change candidate for CFT_clean.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem map_recLayerHom_of_compatiblePair {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {A : Rep ℤ G}
    (fm : FormationModule A) (U : OpenNormalSubgroup G) {G₂ : Type} [Group G₂] [Finite G₂]
    (e : G ⧸ (U : Subgroup G) ≃* G₂) {C₂ : Rep ℤ G₂}
    (ψ : Rep.res e.toMonoidHom C₂ ⟶ Rep.quotientToInvariants A (U : Subgroup G)) [IsIso ψ]
    (c₂ : cocycles₂ C₂) (hC₂ : IsClassModule C₂)
    (hγ₂ : IsFundamentalClass C₂ (tateClassOfCocycle C₂ c₂))
    (hc : (H2π _).hom (fundamentalCocycleLayer fm U.toOpenSubgroup) =
      (groupCohomology.map e.toMonoidHom ψ 2).hom ((H2π C₂).hom c₂))
    (v : classInv A) (a₂ : C₂.ρ.invariants)
    (ha : ψ.hom a₂.val = ((fixedInvariantsEquiv A (U : Subgroup G)).symm v).val) :
    letI : DecidableEq G₂ := Classical.decEq _
    Group.Abelianization.map e.toMonoidHom (Additive.toMul (recLayerHom fm U v)) =
      Additive.toMul ((finiteRec C₂ c₂ hC₂ hγ₂).hom ((H0Iso C₂).inv.hom a₂)) := by
  rw [recLayerHom_apply]
  exact @map_finiteRec_H0Iso_inv_of_compatiblePair _ _ _ _ _ _ (Classical.decEq _)
    (Classical.decEq _) e _ _ ψ _ _ c₂ _ hC₂ _ hγ₂ hc _ a₂ ha

end ClassFieldTheory

namespace SeparableClosure

variable (K : Type) [Field K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- On the layer `⊤/V` (`V ⊴ G_K` open), restriction `Gal(F_V/F_⊤) → Gal(F_V/K)` after the layer
isomorphism `⊤/V ≃* Gal(F_V/F_⊤)` is the quotient isomorphism `G_K/V ≃* Gal(F_V/K)` after the
reindexing `⊤/V ≃* G_K/V`: both send the class of `σ` to `σ|_{F_V}`. (Not in NSW; bookkeeping for
local-cft's layer bridge. Dependency-change candidate for local-cft.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem galoisRestrictHom_comp_layerMulEquiv_top (V : OpenNormalSubgroup G_K) :
    letI := fixedFieldAlgebra K
      (show (V : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
    haveI : IsScalarTower K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
    haveI := isGalois_fixedField K V
    (galoisRestrictHom K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) (fixedField (V : Subgroup G_K))).comp
      (layerMulEquiv K ⊤ V.toOpenSubgroup le_top).toMonoidHom =
    (InfiniteGalois.normalAutEquivQuotient
        (⟨(V : Subgroup G_K), V.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom.comp
      (qEquiv V.toOpenSubgroup).toMonoidHom := by
  let := fixedFieldAlgebra K
    (show (V : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
  have : IsScalarTower K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
      (fixedField (V : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
  have := isGalois_fixedField K V
  refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun σ => AlgEquiv.ext fun y =>
    Subtype.ext ?_)
  have h1 := layerMulEquiv_mk_apply K ⊤ V.toOpenSubgroup le_top σ y
  have h2 := AlgEquiv.restrictNormal_commutes
    (AlgEquiv.restrictScalars K
      (layerMulEquiv K ⊤ V.toOpenSubgroup le_top (QuotientGroup.mk σ)))
    (fixedField (V : Subgroup G_K)) y
  have h3 := AlgEquiv.restrictNormal_commutes (σ : G_K) (fixedField (V : Subgroup G_K)) y
  exact (congrArg Subtype.val h2).trans (h1.trans h3.symm)

/-- On the layer `⊤/V` (`V ⊴ G_K` open), the bridge `H²(Gal(F_V/F_⊤), F_Vˣ) → Ĥ²(⊤/V, C_K^V)`
after restriction `H²(Gal(F_V/K), F_Vˣ) → H²(Gal(F_V/F_⊤), F_Vˣ)` is the quotient bridge
`H²(Gal(F_V/K), F_Vˣ) → H²(G_K/V, C_K^V)` followed by the reindexing
`H²(G_K/V, C_K^V) ≅ Ĥ²(⊤/V, C_K^V)` (`ClassFieldTheory.wholeGroupLayerIso`): both are induced by
`σ ↦ σ|_{F_V}` and the inclusion `F_Vˣ ⊆ (Kˢᵉᵖ)ˣ`. (Not in NSW; bookkeeping for local-cft's layer
bridge. Dependency-change candidate for local-cft.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem galoisUnitsMap_comp_map_layerCoeffUnitsHom_top (V : OpenNormalSubgroup G_K) :
    letI := fixedFieldAlgebra K
      (show (V : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
    haveI : IsScalarTower K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
    haveI := isGalois_fixedField K V
    groupCohomology.galoisUnitsMap K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) (fixedField (V : Subgroup G_K)) 2 ≫
      groupCohomology.map (layerMulEquiv K ⊤ V.toOpenSubgroup le_top).toMonoidHom
        (layerCoeffUnitsHom K ⊤ V.toOpenSubgroup le_top) 2 =
      groupCohomology.map (InfiniteGalois.normalAutEquivQuotient
          (⟨(V : Subgroup G_K), V.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
          (quotientUnitsHom K V) 2 ≫
        (wholeGroupLayerIso (unitsRep K) V.toOpenSubgroup).inv := by
  let := fixedFieldAlgebra K
    (show (V : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
  have : IsScalarTower K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
      (fixedField (V : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
  have := isGalois_fixedField K V
  refine ((groupCohomology.map_comp _ _ _ _ 2).symm.trans
    (groupCohomology.map_congr (galoisRestrictHom_comp_layerMulEquiv_top K V) ?_ 2)).trans
    (groupCohomology.map_comp _ _ _ _ 2)
  ext y
  rfl

/-- Unfolding the inverse of the layer bridge `SeparableClosure.layerCohH2UnitsIso`: it is the map
induced by the compatible pair (`U/V ≃* Gal(F_V/F_U)`, `F_Vˣ = C_K^V`). (Not in NSW; bookkeeping
for local-cft's layer bridge.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem layerCohH2UnitsIso_inv (U V : OpenSubgroup G_K) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal] :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    (layerCohH2UnitsIso K U V hVU).inv =
      groupCohomology.map (layerMulEquiv K U V hVU).toMonoidHom (layerCoeffUnitsHom K U V hVU) 2 :=
  rfl

/-- **The layer bridge on `⊤/V` against the quotient bridge**: for an open normal `V ⊴ G_K` and
`z ∈ H²(Gal(F_V/K), F_Vˣ)`, the class `z` carried to `H²(G_K/V, C_K^V)` by the quotient bridge,
then to `Ĥ²(⊤/V, C_K^V)` by the reindexing `ClassFieldTheory.wholeGroupLayerIso`, is read by the
layer bridge `SeparableClosure.layerCohH2UnitsIso` as the restriction of `z` to
`Gal(F_V/F_⊤)`. (Not in NSW; bookkeeping for local-cft's layer bridge. Dependency-change candidate
for local-cft.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem layerCohH2UnitsIso_wholeGroupLayerIso_map (V : OpenNormalSubgroup G_K)
    (z : groupCohomology (Rep.ofAlgebraAutOnUnits K (fixedField (V : Subgroup G_K))) 2) :
    letI := fixedFieldAlgebra K
      (show (V : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
    haveI : IsScalarTower K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
    haveI := isGalois_fixedField K V
    (layerCohH2UnitsIso K ⊤ V.toOpenSubgroup le_top).hom.hom
      ((wholeGroupLayerIso (unitsRep K) V.toOpenSubgroup).inv.hom
        ((groupCohomology.map (InfiniteGalois.normalAutEquivQuotient
          (⟨(V : Subgroup G_K), V.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
          (quotientUnitsHom K V) 2).hom z)) =
      (groupCohomology.galoisUnitsMap K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) (fixedField (V : Subgroup G_K)) 2).hom z := by
  let := fixedFieldAlgebra K
    (show (V : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
  have : IsScalarTower K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
      (fixedField (V : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
  have := isGalois_fixedField K V
  exact ModuleCat.hom_apply_eq_of_inv_comp_eq (Iso.refl _)
    (layerCohH2UnitsIso K ⊤ V.toOpenSubgroup le_top)
    ((Category.id_comp _).trans (galoisUnitsMap_comp_map_layerCoeffUnitsHom_top K V).symm) z

end SeparableClosure

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- `inv_{L/K'} ∘ res = inv_{L/K}` for an extension `K'/K` of degree `1`: local-cft's
`LocalField.inv_res` with `[K' : K] = 1`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem coe_inv_galoisUnitsMap_of_finrank_eq_one (K' : Type) [Field K'] [ValuativeRel K']
    [TopologicalSpace K'] [IsNonarchimedeanLocalField K'] [Algebra K K'] [ValuativeExtension K K']
    [FiniteDimensional K K'] (hK' : Module.finrank K K' = 1) (L : Type) [Field L] [Algebra K L]
    [Algebra K' L] [IsScalarTower K K' L] [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional K' L] [IsGalois K' L] (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    (inv K' L ((groupCohomology.galoisUnitsMap K K' L L 2).hom x) : QModZ) = inv K L x := by
  rw [inv_res K K' L x, hK', one_smul]

open SeparableClosure in
/-- The invariant map of the layer `⊤/V` of the local formation module is the invariant map of
`F_V / K`: `inv_{F_V/F_⊤}(res z) = inv_{F_V/K}(z)`, the fixed field `F_⊤` of `⊤` being a copy of
`K` (`[F_⊤ : K] = 1`). (Not in NSW; bookkeeping for local-cft's formation module.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem coe_inv_galoisUnitsMap_top (V : OpenNormalSubgroup G_K)
    (z : groupCohomology (Rep.ofAlgebraAutOnUnits K (fixedField (V : Subgroup G_K))) 2) :
    letI := fixedFieldAlgebra K
      (show (V : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
    haveI : IsScalarTower K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
    haveI := finiteDimensional_fixedField K (⊤ : OpenSubgroup G_K)
    haveI := finiteDimensional_fixedField K V.toOpenSubgroup
    haveI := isGalois_fixedField K V
    letI := valuativeRelOfFinite K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
    letI := ValuativeRel.topologicalSpace (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
    haveI : IsNonarchimedeanLocalField (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K)) :=
      isNonarchimedeanLocalField_of_finite K _
    haveI := (isGalois_fixedField_of_normal K ⊤ V.toOpenSubgroup le_top).1
    haveI := (isGalois_fixedField_of_normal K ⊤ V.toOpenSubgroup le_top).2
    (inv (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K)) (fixedField (V : Subgroup G_K))
      ((groupCohomology.galoisUnitsMap K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) (fixedField (V : Subgroup G_K)) 2).hom z) : QModZ) =
      inv K (fixedField (V : Subgroup G_K)) z := by
  let := fixedFieldAlgebra K
    (show (V : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
  have : IsScalarTower K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
      (fixedField (V : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
  have := finiteDimensional_fixedField K (⊤ : OpenSubgroup G_K)
  have := finiteDimensional_fixedField K V.toOpenSubgroup
  have := isGalois_fixedField K V
  let := valuativeRelOfFinite K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
  let := ValuativeRel.topologicalSpace (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
  have : IsNonarchimedeanLocalField (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K)) :=
    isNonarchimedeanLocalField_of_finite K _
  have := valuativeExtension_valuativeRelOfFinite K
    (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
  have := (isGalois_fixedField_of_normal K ⊤ V.toOpenSubgroup le_top).1
  have := (isGalois_fixedField_of_normal K ⊤ V.toOpenSubgroup le_top).2
  refine coe_inv_galoisUnitsMap_of_finrank_eq_one K _ ?_ _ z
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,
    InfiniteGalois.fixingSubgroup_fixedField ⟨((⊤ : OpenSubgroup G_K) : Subgroup G_K),
      (⊤ : OpenSubgroup G_K).isClosed⟩]
  exact Subgroup.index_top

/-- `inv_{L/K}(u_{L/K}) = 1 / [L : K]` in `ℚ/ℤ`. (Not in NSW; bookkeeping for local-cft's
`LocalField.fundamentalClass`.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem coe_inv_fundamentalClass (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] :
    (inv K L (fundamentalClass K L) : QModZ) = cyclicGen (Module.finrank K L) := by
  rw [fundamentalClass, AddEquiv.apply_symm_apply]

open SeparableClosure in
/-- **The fundamental classes of the layers**: for an open normal `U ⊴ G_K`, the quotient bridge
(`G_K/U ≃* Gal(F_U/K)`, `F_Uˣ = C_K^U`) carries local-cft's fundamental class `u_{F_U/K}` to the
fundamental class `γ_U = inv_{G_K/U}⁻¹(1/[G_K : U])` of the layer `U` of the local formation
module: its layer invariant is `inv_{F_U/F_⊤}(res u_{F_U/K}) = inv_{F_U/K}(u_{F_U/K}) =
1/[F_U : K] = 1/[G_K : U]` (`SeparableClosure.layerCohH2UnitsIso_wholeGroupLayerIso_map`,
`LocalField.coe_inv_galoisUnitsMap_top`). (Not in NSW; bookkeeping for local-cft's formation
module. Dependency-change candidate for local-cft.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem map_fundamentalClass_eq_fundamentalClassLayer (U : OpenNormalSubgroup G_K) :
    haveI := finiteDimensional_fixedField K U.toOpenSubgroup
    haveI := isGalois_fixedField K U
    (groupCohomology.map (InfiniteGalois.normalAutEquivQuotient
        (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
      (quotientUnitsHom K U) 2).hom (fundamentalClass K (fixedField (U : Subgroup G_K))) =
      fundamentalClassLayer (formationModule K) U.toOpenSubgroup := by
  have := finiteDimensional_fixedField K U.toOpenSubgroup
  have := isGalois_fixedField K U
  rw [fundamentalClassLayer_eq, AddEquiv.eq_symm_apply]
  apply Subtype.ext
  rw [invLayer_apply, coe_cyclicTarget_cast]
  let := fixedFieldAlgebra K
    (show (U : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
  have : IsScalarTower K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
      (fixedField (U : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
  have := finiteDimensional_fixedField K (⊤ : OpenSubgroup G_K)
  let := valuativeRelOfFinite K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
  let := ValuativeRel.topologicalSpace (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
  have : IsNonarchimedeanLocalField (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K)) :=
    isNonarchimedeanLocalField_of_finite K _
  have := (isGalois_fixedField_of_normal K ⊤ U.toOpenSubgroup le_top).1
  have := (isGalois_fixedField_of_normal K ⊤ U.toOpenSubgroup le_top).2
  have h1 := coe_layerInv_apply K ⊤ U.toOpenSubgroup le_top
    ((wholeGroupLayerIso (unitsRep K) U.toOpenSubgroup).inv.hom
      ((groupCohomology.map (InfiniteGalois.normalAutEquivQuotient
        (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
        (quotientUnitsHom K U) 2).hom (fundamentalClass K (fixedField (U : Subgroup G_K)))))
  have h3 := congrArg (fun t => (inv (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
    (fixedField (U : Subgroup G_K)) t : QModZ))
    (layerCohH2UnitsIso_wholeGroupLayerIso_map K U
      (fundamentalClass K (fixedField (U : Subgroup G_K))))
  have hU : Module.finrank K (fixedField (U : Subgroup G_K)) = (U : Subgroup G_K).index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      InfiniteGalois.fixingSubgroup_fixedField ⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩]
  refine h1.trans (h3.trans ((coe_inv_galoisUnitsMap_top K U _).trans ?_))
  rw [coe_inv_fundamentalClass, hU]

/-- `normResidueMulEquiv K L` at `x ∈ Kˣ` is CFT_clean's `finiteRec` of the class module `Lˣ` at
any cocycle `c` representing local-cft's fundamental class `u_{L/K}`, evaluated at the invariant
`x ∈ (Lˣ)^{Gal(L/K)}` (the definition of `normResidueMulEquiv` uses one such cocycle;
`ClassFieldTheory.finiteRec_eq_of_H2π_eq`). (Not in NSW; unfolding local-cft's
`LocalField.normResidueMulEquiv`.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem normResidueMulEquiv_mk_eq_finiteRec (L : Type) [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (c : cocycles₂ (Rep.ofAlgebraAutOnUnits K L))
    (hc : (H2π (Rep.ofAlgebraAutOnUnits K L)).hom c = fundamentalClass K L)
    (hγ : IsFundamentalClass (Rep.ofAlgebraAutOnUnits K L)
      (tateClassOfCocycle (Rep.ofAlgebraAutOnUnits K L) c)) (x : Kˣ) :
    letI : DecidableEq Gal(L/K) := Classical.decEq _
    normResidueMulEquiv K L (QuotientGroup.mk x) =
      Additive.toMul ((finiteRec (Rep.ofAlgebraAutOnUnits K L) c (isClassModule_units K L) hγ).hom
        ((H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv.hom
          ⟨Additive.ofMul (Units.map (algebraMap K L : K →* L) x),
            fun σ => Additive.toMul.injective <| Units.ext <| σ.commutes _⟩)) := by
  have hc' := (ModuleCat.epi_iff_surjective (H2π (Rep.ofAlgebraAutOnUnits K L))).1 inferInstance
    (fundamentalClass K L)
  have hγ' : IsFundamentalClass (Rep.ofAlgebraAutOnUnits K L)
      (tateClassOfCocycle (Rep.ofAlgebraAutOnUnits K L) hc'.choose) := by
    rw [tateClassOfCocycle, hc'.choose_spec]
    exact isFundamentalClass_fundamentalClass K L
  -- the definition of `normResidueMulEquiv`, at the cocycle `hc'.choose` it chooses
  have hdef : normResidueMulEquiv K L (QuotientGroup.mk x) =
      Additive.toMul ((@finiteRec _ _ _ (Classical.decEq _) _ hc'.choose
        (isClassModule_units K L) hγ').hom
        ((H0Iso (Rep.ofAlgebraAutOnUnits K L)).inv.hom
          ⟨Additive.ofMul (Units.map (algebraMap K L : K →* L) x),
            fun σ => Additive.toMul.injective <| Units.ext <| σ.commutes _⟩)) :=
    rfl
  rw [hdef, @ClassFieldTheory.finiteRec_eq_of_H2π_eq _ _ _ (Classical.decEq _) _ _ _
    (isClassModule_units K L) _ hγ (hc'.choose_spec.trans hc.symm)]

/-- The image of `rec_K(x)` in `(G_K/U)ᵃᵇ` is the finite-layer reciprocity map
`ClassFieldTheory.recLayerHom` of the local formation module at the invariant `x`. (Not in NSW;
unfolding local-cft's `LocalField.localReciprocityMap`, as in
`LocalField.abelianizedProj_localReciprocityMap_eq_one_iff`.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem abelianizedProj_localReciprocityMap_eq_recLayerHom (U : OpenNormalSubgroup G_K) (x : Kˣ) :
    profiniteAbelianization.abelianizedProj _ U (localReciprocityMap K x) =
      Additive.toMul (recLayerHom (formationModule K) U
        ((SeparableClosure.unitsRepInvariantsEquiv K).symm (Additive.ofMul x))) := by
  rw [localReciprocityMap_apply,
    ← ContinuousCohomology.profiniteAbelianization.toAbelianizedLimit_val_apply,
    toAbelianizedLimit_recMul, recToLimit_apply_val]

open SeparableClosure in
/-- **The local reciprocity map on a finite layer is the norm residue isomorphism**: for an open
normal `U ⊴ G_K` with fixed field `F_U`, the image of `rec_K(x)` in `(G_K/U)ᵃᵇ`, carried to
`Gal(F_U/K)ᵃᵇ` by `G_K/U ≃* Gal(F_U/K)`, is `normResidueMulEquiv K F_U x`. Both are CFT_clean's
finite reciprocity map, of the layer class module `C_K^U` at the layer fundamental class
(`ClassFieldTheory.recLayerHom`) and of `F_Uˣ` at `u_{F_U/K}` (`LocalField.normResidueMulEquiv`);
the layer bridge `SeparableClosure.quotientUnitsHom` is a compatible pair carrying `u_{F_U/K}` to
the layer fundamental class (`LocalField.map_fundamentalClass_eq_fundamentalClassLayer`), along
which `finiteRec` is transported (`ClassFieldTheory.map_recLayerHom_of_compatiblePair`). In
particular `rec_K` inherits the unramified normalisation of `normResidueMulEquiv`
(`LocalField.normResidueMulEquiv_unramified`). (Not in NSW: the compatibility of local-cft's two
constructions of local reciprocity. Dependency-change candidate for local-cft.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem map_abelianizedProj_localReciprocityMap (U : OpenNormalSubgroup G_K) (x : Kˣ) :
    haveI := finiteDimensional_fixedField K U.toOpenSubgroup
    haveI := isGalois_fixedField K U
    Group.Abelianization.map (InfiniteGalois.normalAutEquivQuotient
        (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
      (profiniteAbelianization.abelianizedProj _ U (localReciprocityMap K x)) =
      normResidueMulEquiv K (fixedField (U : Subgroup G_K)) (QuotientGroup.mk x) := by
  have := finiteDimensional_fixedField K U.toOpenSubgroup
  have := isGalois_fixedField K U
  have : IsIso (quotientUnitsHom K U) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_quotientUnitsHom K U)
  obtain ⟨c₂, hc₂⟩ := (ModuleCat.epi_iff_surjective
    (H2π (Rep.ofAlgebraAutOnUnits K (fixedField (U : Subgroup G_K))))).1 inferInstance
    (fundamentalClass K (fixedField (U : Subgroup G_K)))
  have hγ₂ : IsFundamentalClass (Rep.ofAlgebraAutOnUnits K (fixedField (U : Subgroup G_K)))
      (tateClassOfCocycle _ c₂) := by
    rw [tateClassOfCocycle, hc₂]
    exact isFundamentalClass_fundamentalClass K _
  have hc : (H2π _).hom (fundamentalCocycleLayer (formationModule K) U.toOpenSubgroup) =
      (groupCohomology.map (InfiniteGalois.normalAutEquivQuotient
        (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
        (quotientUnitsHom K U) 2).hom ((H2π _).hom c₂) :=
    (fundamentalCocycleLayer_H2π _ _).trans
      ((map_fundamentalClass_eq_fundamentalClassLayer K U).symm.trans (congrArg _ hc₂.symm))
  rw [abelianizedProj_localReciprocityMap_eq_recLayerHom,
    normResidueMulEquiv_mk_eq_finiteRec K _ c₂ hc₂ hγ₂ x]
  exact map_recLayerHom_of_compatiblePair (formationModule K) U _ (quotientUnitsHom K U) c₂
    (isClassModule_units K _) hγ₂ hc _ _ rfl

end LocalField

/-- Two characters `f, g : G → ℤ/p` with `ker f ≤ ker g` are proportional: `g = c · f` for some
`c ∈ ℤ/p` (`G/ker f` is cyclic of order `1` or `p`). (Not in NSW; standard.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem MonoidHom.exists_toAdd_apply_eq_mul_of_ker_le {G : Type*} [Group G] {p : ℕ}
    [Fact p.Prime] (f g : G →* Multiplicative (ZMod p)) (h : f.ker ≤ g.ker) :
    ∃ c : ZMod p, ∀ x, Multiplicative.toAdd (g x) = c * Multiplicative.toAdd (f x) := by
  by_cases hf : ∀ x, f x = 1
  · refine ⟨0, fun x => ?_⟩
    rw [h (hf x), toAdd_one, zero_mul]
  push Not at hf
  obtain ⟨x₀, hx₀⟩ := hf
  have ha₀ : Multiplicative.toAdd (f x₀) ≠ 0 := fun h0 => hx₀ (toAdd_eq_zero.1 h0)
  refine ⟨Multiplicative.toAdd (g x₀) / Multiplicative.toAdd (f x₀), fun x => ?_⟩
  set k := (Multiplicative.toAdd (f x) / Multiplicative.toAdd (f x₀)).val
  have hk : ((k : ℕ) : ZMod p) = Multiplicative.toAdd (f x) / Multiplicative.toAdd (f x₀) :=
    ZMod.natCast_zmod_val _
  have hmem : x * (x₀ ^ k)⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, ← toAdd_eq_zero, toAdd_mul, toAdd_inv,
      toAdd_pow, nsmul_eq_mul, hk, div_mul_cancel₀ _ ha₀, add_neg_cancel]
  have hg := h hmem
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, mul_inv_eq_one] at hg
  rw [hg, toAdd_pow, nsmul_eq_mul, hk]
  field_simp

/-- **Comparison of two additive families of characters**: let `χ, ψ : A → Hom(G, ℤ/p)` be additive
in `a ∈ A`, with `ker χ_a ≤ ker ψ_a` for every `a`. If `ψ_{a₀}(x₀) = χ_{a₀}(x₀) ≠ 0` at one point,
then `ψ = χ`. By proportionality `ψ_a = λ_a χ_a`, with `λ_{a₀} = 1`; if `ker χ_{a₀} ≤ ker χ_a`, then
`χ_a = c χ_{a₀}` and `χ_{a - c a₀} = 0` forces `ψ_{a - c a₀} = 0`; otherwise comparing `ψ_{a + a₀}`
at a point of `ker χ_{a₀}` outside `ker χ_a` and at `x₀` gives `λ_a = λ_{a + a₀} = 1`. (Not in NSW;
the propagation step of the norm functoriality of the Artin–Schreier symbol.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem MonoidHom.eq_of_ker_le_of_apply_eq {A G : Type*} [AddGroup A] [Group G] {p : ℕ}
    [Fact p.Prime] (χ ψ : A → G →* Multiplicative (ZMod p))
    (hχ : ∀ a a', χ (a + a') = χ a * χ a') (hψ : ∀ a a', ψ (a + a') = ψ a * ψ a')
    (hker : ∀ a, (χ a).ker ≤ (ψ a).ker) {a₀ : A} {x₀ : G} (hx₀ : χ a₀ x₀ ≠ 1)
    (h₀ : ψ a₀ x₀ = χ a₀ x₀) (a : A) : ψ a = χ a := by
  -- `ψ a = λ_a χ a`, and `λ_{a₀} = 1`
  choose c hc using fun a => MonoidHom.exists_toAdd_apply_eq_mul_of_ker_le (χ a) (ψ a) (hker a)
  have hne : Multiplicative.toAdd (χ a₀ x₀) ≠ 0 := fun h => hx₀ (toAdd_eq_zero.1 h)
  have hc₀ : c a₀ = 1 := by
    have := hc a₀ x₀
    rw [h₀] at this
    exact (mul_eq_right₀ hne).1 this.symm
  refine MonoidHom.ext fun x => Multiplicative.toAdd.injective ?_
  by_cases hk : (χ a₀).ker ≤ (χ a).ker
  · -- `χ a = c χ a₀`, so `χ (a - c • a₀) = 0`, hence `ψ (a - c • a₀) = 0`
    obtain ⟨d, hd⟩ := MonoidHom.exists_toAdd_apply_eq_mul_of_ker_le (χ a₀) (χ a) hk
    have hsub (f : A → G →* Multiplicative (ZMod p)) (hf : ∀ a a', f (a + a') = f a * f a')
        (y : G) : Multiplicative.toAdd (f (a - d.val • a₀) y) =
          Multiplicative.toAdd (f a y) - d * Multiplicative.toAdd (f a₀ y) := by
      have hsmul : ∀ n : ℕ, f (n • a₀) = f a₀ ^ n := fun n => by
        induction n with
        | zero =>
          have := hf 0 0
          rw [add_zero] at this
          rw [zero_smul, pow_zero]
          exact (mul_eq_left.1 this.symm)
        | succ n ih => rw [succ_nsmul, hf, ih, pow_succ]
      have h1 := hf (a - d.val • a₀) (d.val • a₀)
      rw [sub_add_cancel, hsmul] at h1
      rw [h1, MonoidHom.mul_apply, MonoidHom.pow_apply, toAdd_mul, toAdd_pow, nsmul_eq_mul,
        ZMod.natCast_zmod_val]
      ring
    have hχ0 : ∀ y, χ (a - d.val • a₀) y = 1 := fun y => by
      rw [← toAdd_eq_zero, hsub χ hχ, hd, sub_self]
    have hψ0 := hker (a - d.val • a₀) (show x ∈ (χ (a - d.val • a₀)).ker from hχ0 x)
    rw [MonoidHom.mem_ker, ← toAdd_eq_zero, hsub ψ hψ, sub_eq_zero] at hψ0
    rw [hψ0, hc a₀, hc₀, one_mul, hd]
  · -- otherwise compare with `a + a₀`
    obtain ⟨x₁, hx₁, hx₁'⟩ := IsConcreteLE.not_le_iff_exists.1 hk
    rw [MonoidHom.mem_ker] at hx₁ hx₁'
    have hne₁ : Multiplicative.toAdd (χ a x₁) ≠ 0 := fun h => hx₁' (toAdd_eq_zero.1 h)
    have hsum (y : G) := hc (a + a₀) y
    simp only [hψ, hχ, MonoidHom.mul_apply, toAdd_mul] at hsum
    have h1 := hsum x₁
    rw [hc a x₁, hc a₀ x₁, hx₁, toAdd_one, mul_zero, add_zero, add_zero] at h1
    have hca : c a = c (a + a₀) := mul_right_cancel₀ hne₁ h1
    have h2 := hsum x₀
    rw [hc a x₀, hc a₀ x₀, hc₀, ← hca] at h2
    have hca1 : c a = 1 := by
      have : (c a - 1) * Multiplicative.toAdd (χ a₀ x₀) = 0 := by linear_combination -h2
      rcases mul_eq_zero.1 this with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h hne
    rw [hc a x, hca1, one_mul]

/-- In a commutative ring of characteristic `p`, a root `β` of `X ^ p - X - c` satisfies
`β ^ (p ^ i) = β + ∑_{j < i} c ^ (p ^ j)`. (Not in NSW; standard.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem pow_char_pow_eq_add_sum_of_pow_sub_eq {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] {β c : R} (h : β ^ p - β = c) (i : ℕ) :
    β ^ p ^ i = β + ∑ j ∈ Finset.range i, c ^ p ^ j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, add_pow_char, sum_pow_char, Finset.sum_range_succ', pow_zero,
      pow_one]
    simp only [← pow_mul, ← pow_succ]
    rw [← h]
    ring

namespace LocalField

open Polynomial IntermediateField ValuativeRel

section ArtinSchreier

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

local notation "G_K" => Gal(SeparableClosure K/K)

/-- **Artin–Schreier extensions with an integral parameter are unramified**: for a finite
extension `L = K⟮α⟯` of a nonarchimedean local field `K` of characteristic `p` with
`α ^ p - α = b ∈ 𝒪_K`, `L / K` is unramified. If `b ∈ ℘(K)`, then `α ∈ K` and `L = K`. Otherwise
`[L : K] = p` (`X ^ p - X - b` is irreducible), `α` is integral, and its residue is a root of
`X ^ p - X - b̄`, which has no root in `𝓀_K`: a root would lift, by Hensel's lemma for `℘`
(`LocalField.exists_pow_sub_eq_of_valuation_lt_one`), to a root of `X ^ p - X - b`. So
`X ^ p - X - b̄` is irreducible over `𝓀_K`, `p ∣ [𝓀_L : 𝓀_K] = f(L / K) ≤ [L : K] = p`, and
`f(L / K) = [L : K]`. (Not in NSW; standard. A step of the Artin–Schreier case of NSW (8.1.1).
Dependency-change candidate for local-cft, next to
`LocalField.isUnramified_iff_of_pow_eq_of_adjoin_eq_top`.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem isUnramified_of_pow_sub_eq (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
    (p : ℕ) [Fact p.Prime] [CharP K p] {b : K} (hb : valuation K b ≤ 1) {α : L}
    (hα : α ^ p - α = algebraMap K L b) (hgen : K⟮α⟯ = ⊤) : IsUnramified K L := by
  have hp := (Fact.out : p.Prime)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  rw [isUnramified_iff_inertiaDeg_eq_finrank]
  have hef := ramificationIdx_mul_inertiaDeg K L
  by_cases hroot : ∃ e : K, e ^ p - e = b
  · -- `α ∈ K`, so `L = K`
    obtain ⟨e, he⟩ := hroot
    obtain ⟨i, hi⟩ := CharP.exists_castHom_eq_sub_of_pow_sub_eq p (x := α)
      (y := algebraMap K L e) (by rw [hα, ← map_pow, ← map_sub, he])
    have hαK : α ∈ (⊥ : IntermediateField K L) := by
      rw [← sub_add_cancel α (algebraMap K L e), ← hi, ← map_zmodCastHom p (algebraMap K L)]
      exact add_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.algebraMap_mem _ _)
    have hbot : (⊥ : IntermediateField K L) = ⊤ := by
      rw [← hgen]; exact (adjoin_simple_eq_bot_iff.2 hαK).symm
    have h1 : Module.finrank K L = 1 := by
      rw [← bot_eq_top_iff_finrank_eq_one]; exact hbot
    rw [h1] at hef ⊢
    exact Nat.eq_one_of_mul_eq_one_left hef
  push Not at hroot
  -- `[L : K] = p`: `X ^ p - X - b` is irreducible
  have hirr := irreducible_X_pow_sub_X_sub_C p hroot
  have hf0 : aeval α (X ^ p - X - C b : K[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]; rw [hα, sub_self]
  have hmin : minpoly K α = X ^ p - X - C b := (minpoly.eq_of_irreducible_of_monic hirr hf0
    (monic_X_pow_sub_X_sub_C p b)).symm
  have hfin : Module.finrank K L = p := by
    have h := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K) α)
    rw [hgen, IntermediateField.finrank_top', hmin, natDegree_X_pow_sub_X_sub_C] at h
    exact h
  rw [hfin]
  -- `α` is integral: `v(α) > 1` would give `v(αᵖ - α) = v(α)ᵖ > 1 ≥ v(b)`
  have hbL : valuation L (algebraMap K L b) ≤ 1 := by
    rw [← (valuation L).vle_one_iff, ← map_one (algebraMap K L), ValuativeExtension.vle_iff_vle,
      (valuation K).vle_one_iff]
    exact hb
  have hαint : α ∈ 𝒪[L] := by
    rw [Valuation.mem_integer_iff]
    by_contra! h
    have hlt : valuation L α < valuation L α ^ p :=
      lt_self_pow₀ h hp.one_lt
    have h2 := (valuation L).map_sub_eq_of_lt_right (x := α) (y := α ^ p) (by rwa [map_pow])
    rw [← neg_sub, Valuation.map_neg, hα, map_pow] at h2
    exact absurd (h2 ▸ hbL) (not_le.2 ((one_lt_pow₀ h hp.ne_zero)))
  -- the residue `ᾱ` is a root of `X ^ p - X - b̄`, which has no root in `𝓀[K]` (Hensel)
  set b' : 𝒪[K] := ⟨b, (Valuation.mem_integer_iff _ _).2 hb⟩
  set α' : 𝒪[L] := ⟨α, hαint⟩
  have : CharP 𝓀[K] p := charP_residueField K p
  have hres : IsLocalRing.residue 𝒪[L] α' ^ p - IsLocalRing.residue 𝒪[L] α' =
      algebraMap 𝓀[K] 𝓀[L] (IsLocalRing.residue 𝒪[K] b') := by
    rw [IsLocalRing.ResidueField.algebraMap_residue, ← map_pow, ← map_sub]
    congr 1
    exact Subtype.ext hα
  have hnoroot : ∀ c : 𝓀[K], c ^ p - c ≠ IsLocalRing.residue 𝒪[K] b' := by
    intro c hc
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective c
    have hmem : b' - (c ^ p - c) ∈ 𝓂[K] := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, ← hc, map_sub, map_pow, sub_self]
    have hv : valuation K ((b' : K) - ((c : K) ^ p - c)) < 1 := by
      have := Valuation.Integer.not_isUnit_iff_valuation_lt_one.1
        ((IsLocalRing.mem_maximalIdeal _).1 hmem)
      simpa using this
    obtain ⟨d, -, hd⟩ := exists_pow_sub_eq_of_valuation_lt_one K p hv
    refine hroot ((c : K) + d) ?_
    rw [add_pow_char]
    linear_combination hd
  -- `[𝓀[L] : 𝓀[K]]` is divisible by `p`, and equals `f(L / K)`
  have hirr' := irreducible_X_pow_sub_X_sub_C p hnoroot
  have hf0' : aeval (IsLocalRing.residue 𝒪[L] α') (X ^ p - X - C (IsLocalRing.residue 𝒪[K] b')
      : 𝓀[K][X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]; rw [hres, sub_self]
  have hmin' := (minpoly.eq_of_irreducible_of_monic hirr' hf0' (monic_X_pow_sub_X_sub_C p _)).symm
  have : Finite 𝓀[L] := inferInstance
  have : Module.Finite 𝓀[K] 𝓀[L] := Module.Finite.of_finite
  have hdeg : p ∣ Module.finrank 𝓀[K] 𝓀[L] := by
    have h := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := 𝓀[K])
      (IsLocalRing.residue 𝒪[L] α'))
    rwa [hmin', natDegree_X_pow_sub_X_sub_C] at h
  have hq : 2 ≤ Nat.card 𝓀[K] := Finite.one_lt_card
  have hfeq : inertiaDeg K L = Module.finrank 𝓀[K] 𝓀[L] :=
    Nat.pow_right_injective hq (by
      simp only
      rw [← natCard_residueField_eq_pow_inertiaDeg K L]
      exact Module.natCard_eq_pow_finrank)
  rw [hfin] at hef
  have hfpos : inertiaDeg K L ≠ 0 := fun h ↦ by rw [h, mul_zero] at hef; exact hp.ne_zero hef.symm
  have hle : inertiaDeg K L ≤ p := hef ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero
    fun h ↦ by rw [h, zero_mul] at hef; exact hp.ne_zero hef.symm)
  exact le_antisymm hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hfpos) (hfeq ▸ hdeg))

/-- The local reciprocity map kills the norms of the finite layers
(`LocalField.abelianizedProj_localReciprocityMap_eq_one_iff`), so local-cft's Artin–Schreier
symbol `[a, x) = χ_a(rec_K(x))` of `rec_K` has the properties proved under
`LocalField.KillsLayerNorms`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem killsLayerNorms_localReciprocityMap : KillsLayerNorms (localReciprocityMap K) :=
  fun U x hx ↦ (abelianizedProj_localReciprocityMap_eq_one_iff K U x).2 hx

variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The symbols `[a, ·)`, `a ∈ 𝓂_K^{-k}`, of the local reciprocity map kill `U_K^{(k+1)} Kˣᵖ`: the
units by the conductor bound (`LocalField.artinSchreierSymbol_apply_eq_one_of_valuation_lt_one`),
the `p`-th powers because the symbol has exponent `p`. (Not in NSW; the easy half of the local
Artin–Schreier duality, as in local-cft's
`LocalField.containsNormSubgroup_of_index_eq_charP_of_denseRange`.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem higherUnitGroup_sup_le_ker_artinSchreierSymbol (k : ℕ) {a : K}
    (ha : a ∈ poleSubgroup K k) :
    higherUnitGroup K (k + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range ≤
      (artinSchreierSymbol p (localReciprocityMap K) a).ker := by
  have hγ0 := valuation_uniformizerUnit_pos K
  refine sup_le (fun x hx ↦ ?_) ?_
  · refine artinSchreierSymbol_apply_eq_one_of_valuation_lt_one K p _
      (killsLayerNorms_localReciprocityMap K) ?_
    rw [map_mul]
    have hx' := (mem_higherUnitGroup_iff K k.succ_ne_zero x).1 hx
    calc valuation K a * valuation K ((x : K) - 1)
        ≤ valuation K (uniformizerUnit K : K) ^ (-(k : ℤ)) *
            valuation K (uniformizerUnit K : K) ^ (k + 1) :=
          mul_le_mul' ((mem_poleSubgroup K).1 ha) hx'
      _ = valuation K (uniformizerUnit K : K) := by
        rw [← zpow_natCast, ← zpow_add₀ hγ0.ne', show -(k : ℤ) + ((k + 1 : ℕ) : ℤ) = 1 by omega,
          zpow_one]
      _ < 1 := valuation_uniformizerUnit_lt_one K
  · rintro _ ⟨y, rfl⟩
    have hpow (z : Multiplicative (ZMod p)) : z ^ p = 1 := by
      simpa [Nat.card_eq_fintype_card, ZMod.card] using pow_card_eq_one' (x := z)
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow, hpow]

/-- **A character group bounded by a quotient is reached**: a homomorphism
`Ψ : V → Hom(Q, 𝔽_p)` to the characters of a finite commutative group `Q`, whose kernel lies in a
subgroup `A` with `#Q ≤ [V : A]`, is onto: `#Hom(Q, 𝔽_p) ≤ #Q ≤ [V : A] ≤ [V : ker Ψ] = #range Ψ`
(local-cft's `CommGroup.card_monoidHom_multiplicative_zmod_le`). (`Q` is a `Group` with a
commutativity hypothesis, so that the lemma applies to quotients without unifying instances
through their `CommGroup` structure.) (Not in NSW; standard. The counting of the local and the
global Artin–Schreier dualities in the Artin–Schreier case of NSW (8.1.1).) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem _root_.AddMonoidHom.surjective_of_ker_le_of_card_le {V Q : Type*} [AddCommGroup V]
    [Group Q] [Finite Q] (hQ : ∀ a b : Q, a * b = b * a) {p : ℕ} [NeZero p]
    (Ψ : V →+ Additive (Q →* Multiplicative (ZMod p))) {A : AddSubgroup V} (hker : Ψ.ker ≤ A)
    (hcard : Nat.card Q ≤ A.index) : Function.Surjective Ψ := by
  let : CommGroup Q := { ‹Group Q› with mul_comm := hQ }
  have : Finite (Q →* Multiplicative (ZMod p)) := Finite.of_injective _ DFunLike.coe_injective
  have hΨfin : Ψ.ker.index ≠ 0 := by
    rw [AddSubgroup.index_ker]
    exact Nat.card_pos.ne'
  have hrange : Nat.card Ψ.range = Nat.card (Additive (Q →* Multiplicative (ZMod p))) := by
    refine le_antisymm (AddSubgroup.card_le_card_addGroup _) ?_
    calc Nat.card (Additive (Q →* Multiplicative (ZMod p)))
        = Nat.card (Q →* Multiplicative (ZMod p)) := Nat.card_congr Additive.toMul
      _ ≤ Nat.card Q := CommGroup.card_monoidHom_multiplicative_zmod_le Q p
      _ ≤ A.index := hcard
      _ ≤ Ψ.ker.index :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hΨfin) (AddSubgroup.index_dvd_of_le hker)
      _ = Nat.card Ψ.range := AddSubgroup.index_ker Ψ
  exact AddMonoidHom.range_eq_top.1 (AddSubgroup.eq_top_of_card_eq _ hrange)

/-- **Local Artin–Schreier duality, level `k`**: for a nonarchimedean local field `K` of
characteristic `p`, the pairing `𝓂_K^{-k} / (𝓂_K^{-k} ∩ ℘(K)) × Kˣ / U_K^{(k+1)} Kˣᵖ → 𝔽_p`,
`(a, x) ↦ [a, x)`, of the local reciprocity map is perfect: the two groups have the same order,
and every character of `Kˣ / U_K^{(k+1)} Kˣᵖ` is a symbol `[a, ·)` with `a ∈ 𝓂_K^{-k}`. Counting:
`a ↦ [a, ·)` is injective modulo `℘(K)` (`LocalField.artinSchreierSymbol_eq_one_iff`, the local
reciprocity map having dense image), so `[𝓂_K^{-k} : 𝓂_K^{-k} ∩ ℘(K)]` is at most the number of
characters, which is at most `[Kˣ : U_K^{(k+1)} Kˣᵖ]`, which is at most
`[𝓂_K^{-k} : 𝓂_K^{-k} ∩ ℘(K)]` (local-cft's `LocalField.index_higherUnitGroup_sup_le`); so the map
is onto (`AddMonoidHom.surjective_of_ker_le_of_card_le`). (Not in
NSW; the counting inside local-cft's
`LocalField.containsNormSubgroup_of_index_eq_charP_of_denseRange`, stated as a lemma: the local
input of the Artin–Schreier case of NSW (8.1.1). Dependency-change candidate for local-cft.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem index_higherUnitGroup_sup_eq_relIndex_and_exists_eq (k : ℕ) :
    (higherUnitGroup K (k + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range).index =
      (artinSchreierRange K p).relIndex (poleSubgroup K k) ∧
    ∀ χ : Kˣ ⧸ (higherUnitGroup K (k + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range) →*
        Multiplicative (ZMod p),
      ∃ a ∈ poleSubgroup K k, ∀ x : Kˣ,
        artinSchreierSymbol p (localReciprocityMap K) a x = χ (QuotientGroup.mk x) := by
  classical
  set r := localReciprocityMap K
  set B := higherUnitGroup K (k + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range
  obtain ⟨hB0, hBle⟩ := index_higherUnitGroup_sup_le K p k
  set V := poleSubgroup K k
  set A := artinSchreierRange K p
  have hkill (a : V) : B ≤ (artinSchreierSymbol p r (a : K)).ker :=
    higherUnitGroup_sup_le_ker_artinSchreierSymbol K p k a.property
  -- `Ψ : V_k → Hom(Kˣ / B, ℤ/p)`, `a ↦ [a, ·)`, injective modulo `℘(K)`
  let Ψ : V →+ Additive (Kˣ ⧸ B →* Multiplicative (ZMod p)) :=
    { toFun a := Additive.ofMul (QuotientGroup.lift B (artinSchreierSymbol p r a) (hkill a))
      map_zero' := by
        apply Additive.toMul.injective
        refine QuotientGroup.monoidHom_ext B (MonoidHom.ext fun x ↦ ?_)
        rw [toMul_ofMul, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.lift_mk,
          ZeroMemClass.coe_zero, artinSchreierSymbol_eq_one_of_pow_sub_eq p r (b := 0)
            (by rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero]), MonoidHom.one_apply,
          toMul_zero, MonoidHom.comp_apply, MonoidHom.one_apply]
      map_add' a b := by
        apply Additive.toMul.injective
        refine QuotientGroup.monoidHom_ext B (MonoidHom.ext fun x ↦ ?_)
        simp only [toMul_ofMul, toMul_add, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          MonoidHom.mul_apply, QuotientGroup.lift_mk, AddMemClass.coe_add,
          artinSchreierSymbol_add] }
  have hΨ (a : V) (x : Kˣ) :
      Additive.toMul (Ψ a) (QuotientGroup.mk x) = artinSchreierSymbol p r a x := rfl
  have hΨker : Ψ.ker ≤ A.addSubgroupOf V := by
    intro a ha
    rw [AddMonoidHom.mem_ker] at ha
    have h1 : artinSchreierSymbol p r a = 1 := MonoidHom.ext fun x ↦ by
      rw [← hΨ, ha, toMul_zero, MonoidHom.one_apply, MonoidHom.one_apply]
    rw [AddSubgroup.mem_addSubgroupOf]
    exact (artinSchreierSymbol_eq_one_iff p r (denseRange_localReciprocityMap K) a).1 h1
  -- counting: `|V / V ∩ ℘(K)| ≤ |range Ψ| ≤ |Hom(Kˣ / B, ℤ/p)| ≤ |Kˣ / B| ≤ |V / V ∩ ℘(K)|`
  have : Finite (Kˣ ⧸ B) := Nat.finite_of_card_ne_zero hB0
  have : Finite (Kˣ ⧸ B →* Multiplicative (ZMod p)) :=
    Finite.of_injective _ DFunLike.coe_injective
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hΨfin : Ψ.ker.index ≠ 0 := by
    rw [AddSubgroup.index_ker]
    exact Nat.card_pos.ne'
  have hchain : Nat.card Ψ.range ≤ Nat.card (Kˣ ⧸ B) :=
    calc Nat.card Ψ.range ≤ Nat.card (Additive (Kˣ ⧸ B →* Multiplicative (ZMod p))) :=
          AddSubgroup.card_le_card_addGroup _
      _ = Nat.card (Kˣ ⧸ B →* Multiplicative (ZMod p)) := Nat.card_congr Additive.toMul
      _ ≤ Nat.card (Kˣ ⧸ B) := CommGroup.card_monoidHom_multiplicative_zmod_le (Kˣ ⧸ B) p
  have hlow : A.relIndex V ≤ Nat.card Ψ.range :=
    calc A.relIndex V ≤ Ψ.ker.index :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hΨfin) (AddSubgroup.index_dvd_of_le hΨker)
      _ = Nat.card Ψ.range := AddSubgroup.index_ker Ψ
  have hBidx : B.index = Nat.card (Kˣ ⧸ B) := (Subgroup.index_eq_card B)
  refine ⟨le_antisymm hBle (hlow.trans (hchain.trans hBidx.ge)), fun χ ↦ ?_⟩
  -- `Ψ` is onto
  obtain ⟨a, ha⟩ := AddMonoidHom.surjective_of_ker_le_of_card_le (fun c d ↦ mul_comm c d) Ψ
    hΨker (hBidx.symm.trans_le hBle) (Additive.ofMul χ)
  refine ⟨a, a.property, fun x ↦ ?_⟩
  rw [← hΨ, ha, toMul_ofMul]

/-- **Characters to `𝔽_p` separate the points of an elementary abelian quotient**: in a
commutative group `G`, if a subgroup `H` contains every `p`-th power (`p` prime), every `x ∉ H`
has a character `χ : G → 𝔽_p` trivial on `H` with `χ x ≠ 0`: `G / H` is an `𝔽_p`-vector space
(`AddCommGroup.zmodModule`) whose dual separates points (`Module.forall_dual_apply_eq_zero_iff`).
(Not in NSW; standard. Used by the local and the global Artin–Schreier dualities in the
Artin–Schreier case of NSW (8.1.1).) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem _root_.Subgroup.exists_monoidHom_zmod_ne_one_of_notMem {G : Type*} [CommGroup G] {p : ℕ}
    [Fact p.Prime] {H : Subgroup G} (hH : ∀ g : G, g ^ p ∈ H) {x : G} (hx : x ∉ H) :
    ∃ χ : G →* Multiplicative (ZMod p), H ≤ χ.ker ∧ χ x ≠ 1 := by
  -- `G / H` has exponent `p`, so it is an `𝔽_p`-vector space whose dual separates points
  have hexp (g : Additive (G ⧸ H)) : p • g = 0 := by
    induction g using Additive.rec with
    | ofMul g =>
      induction g using QuotientGroup.induction_on with
      | H y =>
        rw [← ofMul_pow, ← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff (y ^ p)).2 (hH y),
          ofMul_one]
  let _ : Module (ZMod p) (Additive (G ⧸ H)) :=
    AddCommGroup.zmodModule (n := p) (G := Additive (G ⧸ H)) hexp
  have hx0 : Additive.ofMul (QuotientGroup.mk x : G ⧸ H) ≠ 0 := by
    rw [Ne, ← ofMul_one, Additive.ofMul.injective.eq_iff, QuotientGroup.eq_one_iff]
    exact hx
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual (ZMod p) (Additive (G ⧸ H)),
      φ (Additive.ofMul (QuotientGroup.mk x)) ≠ 0 := by
    by_contra! h0
    exact hx0 ((Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 h0)
  refine ⟨(AddMonoidHom.toMultiplicativeRight φ.toAddMonoidHom).comp (QuotientGroup.mk' H),
    fun y hy ↦ ?_, fun h ↦ hφ (Multiplicative.ofAdd.injective h)⟩
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    (QuotientGroup.eq_one_iff y).2 hy, map_one]

/-- **The orthogonal of the classes of conductor at most `k + 1`**: `x ∈ U_K^{(k+1)} Kˣᵖ` iff
`[a, x) = 0` for every `a ∈ 𝓂_K^{-k}`. One direction is
`LocalField.higherUnitGroup_sup_le_ker_artinSchreierSymbol`; conversely, `Kˣ / U_K^{(k+1)} Kˣᵖ` has
exponent `p`, so its characters to `𝔽_p` separate points
(`Subgroup.exists_monoidHom_zmod_ne_one_of_notMem`), and each of them is a symbol
(`LocalField.index_higherUnitGroup_sup_eq_relIndex_and_exists_eq`). (Not in NSW; local
Artin–Schreier duality, the form used in the Artin–Schreier case of NSW (8.1.1).) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem mem_higherUnitGroup_sup_iff (k : ℕ) (x : Kˣ) :
    x ∈ higherUnitGroup K (k + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range ↔
      ∀ a ∈ poleSubgroup K k, artinSchreierSymbol p (localReciprocityMap K) a x = 1 := by
  set B := higherUnitGroup K (k + 1) ⊔ (powMonoidHom p : Kˣ →* Kˣ).range
  refine ⟨fun hx a ha ↦ higherUnitGroup_sup_le_ker_artinSchreierSymbol K p k ha hx, fun h ↦ ?_⟩
  by_contra hx
  -- a character of `Kˣ / B` separates `x` from `B`; it is a symbol `[a, ·)`, `a ∈ 𝓂_K^{-k}`
  obtain ⟨χ, hχB, hχx⟩ := Subgroup.exists_monoidHom_zmod_ne_one_of_notMem
    (fun y ↦ Subgroup.mem_sup_right (MonoidHom.mem_range.2 ⟨y, rfl⟩)) hx
  obtain ⟨a, ha, hax⟩ := (index_higherUnitGroup_sup_eq_relIndex_and_exists_eq K p k).2
    (QuotientGroup.lift B χ hχB)
  exact hχx ((hax x).symm.trans (h a ha))


/-- The pole subgroups increase: `𝓂_K^{-j} ≤ 𝓂_K^{-k}` for `j ≤ k`. (Not in NSW; bookkeeping for
local-cft's `LocalField.poleSubgroup`, which has the successor case `poleSubgroup_le_succ`.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem poleSubgroup_mono {j k : ℕ} (h : j ≤ k) : poleSubgroup K j ≤ poleSubgroup K k := by
  intro a ha
  rw [mem_poleSubgroup] at ha ⊢
  refine ha.trans (zpow_le_zpow_right_of_le_one₀ (valuation_uniformizerUnit_pos K)
    (valuation_uniformizerUnit_lt_one K).le (by omega))

/-- `𝓂_K^0 = 𝒪_K`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem mem_poleSubgroup_zero_iff {a : K} : a ∈ poleSubgroup K 0 ↔ a ∈ 𝒪[K] := by
  rw [mem_poleSubgroup, Nat.cast_zero, neg_zero, zpow_zero, Valuation.mem_integer_iff]

/-- Every element of `K` has a pole of bounded order: `a ∈ 𝓂_K^{-k}` for some `k`, as
`v(π)^k → 0`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem exists_mem_poleSubgroup (a : K) : ∃ k : ℕ, a ∈ poleSubgroup K k := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, zero_mem _⟩
  have hv : valuation K a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  obtain ⟨k, hk⟩ := exists_pow_lt₀ (valuation_uniformizerUnit_lt_one K)
    (Units.mk0 (valuation K a)⁻¹ (inv_ne_zero hv))
  refine ⟨k, ?_⟩
  rw [mem_poleSubgroup, zpow_neg, zpow_natCast]
  have hpos : 0 < valuation K (uniformizerUnit K : K) ^ k :=
    pow_pos (valuation_uniformizerUnit_pos K) k
  rw [Units.val_mk0] at hk
  exact ((lt_inv_comm₀ hpos (pos_iff_ne_zero.2 hv)).1 hk).le


open IsLocalRing in
/-- **Frobenius on an unramified Artin–Schreier root**: for an extension `L / K` of nonarchimedean
local fields of characteristic `p`, Galois, and `β ∈ L` with `β ^ p - β = c`, `c ∈ 𝒪_K`,
`Frob_{L/K}(β) = β + Tr_{𝓀_K/𝔽_p}(c̄)`. `Frob β` is again a root of `X ^ p - X - c`, so
`Frob β - β ∈ 𝔽_p`; modulo `𝓂_L` it is `β ^ q - β = ∑_{i < f} c ^ (p ^ i)` (`q = p ^ f = #𝓀_K`,
`LocalField.isArithFrobAt_frobenius`), whose residue is the trace
(`FiniteField.algebraMap_trace_eq_sum_pow`). (Not in NSW; standard. Dependency-change candidate
for local-cft.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem frobenius_apply_of_pow_sub_eq (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
    [IsGalois K L] {c : K} (hc : valuation K c ≤ 1) {β : L} (hβ : β ^ p - β = algebraMap K L c) :
    haveI : CharP 𝓀[K] p := charP_residueField K p
    letI : Algebra (ZMod p) 𝓀[K] := ZMod.algebra _ _
    haveI : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    frobenius K L β = β + ZMod.castHom (dvd_refl p) L
      (Algebra.trace (ZMod p) 𝓀[K] (residue 𝒪[K] ⟨c, (Valuation.mem_integer_iff _ _).2 hc⟩)) := by
  have hp := (Fact.out : p.Prime)
  have : CharP 𝓀[K] p := charP_residueField K p
  let : Algebra (ZMod p) 𝓀[K] := ZMod.algebra _ _
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : CharP 𝓀[L] p := charP_residueField L p
  set c' : 𝒪[K] := ⟨c, (Valuation.mem_integer_iff _ _).2 hc⟩
  set t := residue 𝒪[K] c'
  -- `Frob β` is again a root of `X ^ p - X - c`, so `Frob β = β + j` with `j ∈ 𝔽_p`
  obtain ⟨j, hj⟩ := CharP.exists_castHom_eq_sub_of_pow_sub_eq p (x := frobenius K L β) (y := β)
    (by rw [← map_pow, ← map_sub, hβ, AlgEquiv.commutes])
  -- `β` is integral: `v(β) > 1` would give `v(βᵖ - β) = v(β)ᵖ > 1 ≥ v(c)`
  have hβint : β ∈ 𝒪[L] := by
    have hcL : valuation L (algebraMap K L c) ≤ 1 := by
      rw [← (valuation L).vle_one_iff, ← map_one (algebraMap K L), ValuativeExtension.vle_iff_vle,
        (valuation K).vle_one_iff]
      exact hc
    rw [Valuation.mem_integer_iff]
    by_contra! h
    have hlt : valuation L β < valuation L β ^ p := lt_self_pow₀ h hp.one_lt
    have h2 := (valuation L).map_sub_eq_of_lt_right (x := β) (y := β ^ p) (by rwa [map_pow])
    rw [← neg_sub, Valuation.map_neg, hβ, map_pow] at h2
    exact absurd (h2 ▸ hcL) (not_le.2 (one_lt_pow₀ h hp.ne_zero))
  set β' : 𝒪[L] := ⟨β, hβint⟩
  -- the Frobenius congruence `Frob β ≡ β ^ q (mod 𝓂_L)`, `q = #𝓀[K] = p ^ f`
  have hfrob := (isArithFrobAt_frobenius K L).mk_apply β'
  have : CharP 𝒪[L] p := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff L p n, ← map_natCast 𝒪[L].subtype n,
      map_eq_zero_iff _ Subtype.val_injective]⟩
  -- `q = p ^ f`, `f = [𝓀[K] : 𝔽_p]`
  have hq : Nat.card (𝒪[K] ⧸ Ideal.under 𝒪[K] 𝓂[L]) = p ^ Module.finrank (ZMod p) 𝓀[K] := by
    rw [← Ideal.over_def 𝓂[L] 𝓂[K]]
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := 𝓀[K])
    rwa [Nat.card_zmod] at h
  -- in `𝒪[L]`: `Frob β = β + j` and `β ^ q = β + ∑_{i < f} c ^ (p ^ i)`
  have h1 : (MulSemiringAction.toAlgHom 𝒪[K] 𝒪[L] (frobenius K L)) β' =
      β' + ZMod.castHom (dvd_refl p) 𝒪[L] j := by
    apply Subtype.ext
    rw [Subring.coe_add, show ((ZMod.castHom (dvd_refl p) 𝒪[L] j : 𝒪[L]) : L) =
      ZMod.castHom (dvd_refl p) L j from map_zmodCastHom p 𝒪[L].subtype j, hj,
      MulSemiringAction.toAlgHom_apply, coe_smul_integer]
    exact (add_sub_cancel β _).symm
  have h2 : β' ^ (p ^ Module.finrank (ZMod p) 𝓀[K]) =
      β' + ∑ i ∈ Finset.range (Module.finrank (ZMod p) 𝓀[K]),
        (algebraMap 𝒪[K] 𝒪[L] c') ^ p ^ i :=
    pow_char_pow_eq_add_sum_of_pow_sub_eq p (Subtype.ext hβ) _
  rw [h1, hq, ← map_pow, h2, map_add, map_add, add_right_inj, map_sum] at hfrob
  -- reduce modulo `𝓂[L]`, through `ι : 𝓀[K] → 𝒪[L] ⧸ 𝓂[L]`
  have : CharP (𝒪[L] ⧸ 𝓂[L]) p := inferInstanceAs (CharP 𝓀[L] p)
  let ι : 𝓀[K] →+* 𝒪[L] ⧸ 𝓂[L] :=
    Ideal.quotientMap 𝓂[L] (algebraMap 𝒪[K] 𝒪[L]) (Ideal.over_def 𝓂[L] 𝓂[K]).le
  have hι : ∀ x, Ideal.Quotient.mk 𝓂[L] ((algebraMap 𝒪[K] 𝒪[L]) c' ^ p ^ x) = ι t ^ p ^ x :=
    fun x => by rw [map_pow]; rfl
  have htr := congrArg ι (FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) 𝓀[K] t)
  rw [Nat.card_zmod, map_sum] at htr
  simp only [map_pow] at htr
  rw [Finset.sum_congr rfl fun x _ => hι x, ← htr, map_zmodCastHom p (Ideal.Quotient.mk 𝓂[L]),
    show ι (algebraMap (ZMod p) 𝓀[K] (Algebra.trace (ZMod p) 𝓀[K] t)) =
      ZMod.castHom (dvd_refl p) (𝒪[L] ⧸ 𝓂[L]) (Algebra.trace (ZMod p) 𝓀[K] t) from
      RingHom.congr_fun (RingHom.ext_zmod (ι.comp (algebraMap (ZMod p) 𝓀[K])) _) _] at hfrob
  rw [← ZMod.castHom_injective (𝒪[L] ⧸ 𝓂[L]) hfrob, hj]
  ring

open SeparableClosure in
/-- For an open normal `U ⊴ G_K` whose fixed field `F_U` is unramified over `K` and `g ∈ G_K`
representing `rec_K(x)`, the restriction of `g` to `F_U` is `Frob_{F_U/K} ^ v_K(x)`: the layer
comparison `LocalField.map_abelianizedProj_localReciprocityMap` and local-cft's unramified
normalisation `LocalField.normResidueMulEquiv_unramified`, `Gal(F_U/K)` being cyclic. (Not in NSW;
the unramified normalisation of `rec_K`.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem normalAutEquivQuotient_mk_eq_frobenius_zpow (U : OpenNormalSubgroup G_K)
    (x : Kˣ) (g : G_K) (hg : (QuotientGroup.mk g : profiniteAbelianization G_K) =
      localReciprocityMap K x) :
    haveI := finiteDimensional_fixedField K U.toOpenSubgroup
    haveI := isGalois_fixedField K U
    letI := valuativeRelOfFinite K (fixedField (U : Subgroup G_K))
    letI := ValuativeRel.topologicalSpace (fixedField (U : Subgroup G_K))
    haveI : IsNonarchimedeanLocalField (fixedField (U : Subgroup G_K)) :=
      isNonarchimedeanLocalField_of_finite K _
    haveI := valuativeExtension_valuativeRelOfFinite K (fixedField (U : Subgroup G_K))
    IsUnramified K (fixedField (U : Subgroup G_K)) →
      InfiniteGalois.normalAutEquivQuotient
          (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)
          (QuotientGroup.mk' (U : Subgroup G_K) g) =
        frobenius K (fixedField (U : Subgroup G_K)) ^ addVal K (Additive.ofMul x) := by
  have := finiteDimensional_fixedField K U.toOpenSubgroup
  have := isGalois_fixedField K U
  let := valuativeRelOfFinite K (fixedField (U : Subgroup G_K))
  let := ValuativeRel.topologicalSpace (fixedField (U : Subgroup G_K))
  have : IsNonarchimedeanLocalField (fixedField (U : Subgroup G_K)) :=
    isNonarchimedeanLocalField_of_finite K _
  have := valuativeExtension_valuativeRelOfFinite K (fixedField (U : Subgroup G_K))
  intro hunr
  have : IsCyclic Gal(fixedField (U : Subgroup G_K)/K) := IsUnramified.isCyclic K _ hunr
  have hlayer := map_abelianizedProj_localReciprocityMap K U x
  have hproj : profiniteAbelianization.abelianizedProj _ U (QuotientGroup.mk g) =
      Group.Abelianization.of (QuotientGroup.mk' (U : Subgroup G_K) g) := rfl
  rw [← hg, hproj, Group.Abelianization.map_of,
    normResidueMulEquiv_unramified K _ hunr x] at hlayer
  have hinj : Function.Injective
      (Group.Abelianization.of : Gal(fixedField (U : Subgroup G_K)/K) →* _) := by
    rw [injective_iff_map_eq_one]
    intro a ha
    have hmem : a ∈ commutator Gal(fixedField (U : Subgroup G_K)/K) := by
      rw [← Group.Abelianization.ker_of]; exact ha
    rwa [commutator_eq_bot, Subgroup.mem_bot] at hmem
  exact hinj hlayer

open IsLocalRing SeparableClosure in
/-- **The unramified normalisation of the Artin–Schreier symbol**: on a nonarchimedean local
field `K` of characteristic `p`, for `c ∈ 𝒪_K` and `x ∈ Kˣ`,
`[c, x) = v_K(x) · Tr_{𝓀_K/𝔽_p}(c̄)` for local-cft's symbol `[c, x) = χ_c(rec_K(x))` of the local
reciprocity map. `K(℘⁻¹ c) = F_U` is unramified (`LocalField.isUnramified_of_pow_sub_eq`),
`rec_K(x)` restricts to `Frob ^ v_K(x)` on it
(`LocalField.normalAutEquivQuotient_mk_eq_frobenius_zpow`), and `Frob` moves the root by `Tr(c̄)`
(`LocalField.frobenius_apply_of_pow_sub_eq`). In particular `[c, u) = 0` for units `u`, and
`[c, π) = Tr(c̄)` for a uniformiser `π`. (Not in NSW; the local input (U) of the Artin–Schreier
reciprocity law in the Artin–Schreier case of NSW (8.1.1). Dependency-change candidate for
local-cft.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem artinSchreierSymbol_localReciprocityMap_of_valuation_le_one {c : K}
    (hc : valuation K c ≤ 1) (x : Kˣ) :
    haveI : CharP 𝓀[K] p := charP_residueField K p
    letI : Algebra (ZMod p) 𝓀[K] := ZMod.algebra _ _
    artinSchreierSymbol p (localReciprocityMap K) c x =
      Multiplicative.ofAdd (addVal K (Additive.ofMul x) •
        Algebra.trace (ZMod p) 𝓀[K] (residue 𝒪[K] ⟨c, (Valuation.mem_integer_iff _ _).2 hc⟩)) := by
  have : CharP 𝓀[K] p := charP_residueField K p
  let : Algebra (ZMod p) 𝓀[K] := ZMod.algebra _ _
  -- the Artin–Schreier extension `M = K(β)`, `βᵖ - β = c`, and its layer `U`
  set β := artinSchreierRoot K p c
  have hβ := artinSchreierRoot_pow_sub K p c
  have := finiteDimensional_adjoin_simple_of_pow_sub_eq p hβ
  have := isGalois_adjoin_simple_of_pow_sub_eq p hβ
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_coe_eq K K⟮β⟯
  have hFM : fixedField (U : Subgroup G_K) = K⟮β⟯ := by
    rw [hU]; exact InfiniteGalois.fixedField_fixingSubgroup _
  have hβF : β ∈ fixedField (U : Subgroup G_K) := hFM ▸ mem_adjoin_simple_self K β
  -- `F_U = K(β)` with its local-field structure; it is unramified over `K`
  have := finiteDimensional_fixedField K U.toOpenSubgroup
  have := isGalois_fixedField K U
  let := valuativeRelOfFinite K (fixedField (U : Subgroup G_K))
  let := ValuativeRel.topologicalSpace (fixedField (U : Subgroup G_K))
  have : IsNonarchimedeanLocalField (fixedField (U : Subgroup G_K)) :=
    isNonarchimedeanLocalField_of_finite K _
  have := valuativeExtension_valuativeRelOfFinite K (fixedField (U : Subgroup G_K))
  set β' : fixedField (U : Subgroup G_K) := ⟨β, hβF⟩
  have hβ' : β' ^ p - β' = algebraMap K (fixedField (U : Subgroup G_K)) c := Subtype.ext hβ
  have hgen : K⟮β'⟯ = ⊤ := lift_injective _ (by rw [lift_adjoin_simple, lift_top]; exact hFM.symm)
  have hunr : IsUnramified K (fixedField (U : Subgroup G_K)) :=
    isUnramified_of_pow_sub_eq K _ p hc hβ' hgen
  -- `rec_K(x) = [g]` with `g|_{F_U} = Frob ^ v(x)`; a lift `ĝ` of `Frob`
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (localReciprocityMap K x)
  have hres := normalAutEquivQuotient_mk_eq_frobenius_zpow K U x g hg hunr
  obtain ⟨q, hq⟩ := (InfiniteGalois.normalAutEquivQuotient
    (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).surjective
    (frobenius K (fixedField (U : Subgroup G_K)))
  induction q using QuotientGroup.induction_on with | H ĝ => ?_
  -- `g` and `ĝ ^ v(x)` agree on `β ∈ F_U`
  have happly (σ : G_K) : σ β = algebraMap (fixedField (U : Subgroup G_K)) (SeparableClosure K)
      (InfiniteGalois.normalAutEquivQuotient
        (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)
        (QuotientGroup.mk' (U : Subgroup G_K) σ) β') :=
    (AlgEquiv.restrictNormal_commutes σ _ β').symm
  have hgβ : g β = (ĝ ^ addVal K (Additive.ofMul x)) β := by
    rw [happly, happly (ĝ ^ _), map_zpow, map_zpow]
    exact congrArg _ (congrArg (fun τ => τ β') (hres.trans (congrArg (· ^ _) hq.symm)))
  -- `ĝ(β) = β + Tr(c̄)`: Frobenius on an unramified Artin–Schreier root
  have hĝβ : ĝ β - β = ZMod.castHom (dvd_refl p) (SeparableClosure K)
      (Algebra.trace (ZMod p) 𝓀[K] (residue 𝒪[K] ⟨c, (Valuation.mem_integer_iff _ _).2 hc⟩)) := by
    have : CharP (fixedField (U : Subgroup G_K)) p :=
      charP_of_injective_algebraMap (algebraMap K _).injective p
    rw [happly, show QuotientGroup.mk' (U : Subgroup G_K) ĝ = QuotientGroup.mk ĝ from rfl, hq,
      frobenius_apply_of_pow_sub_eq K p _ hc hβ', map_add,
      map_zmodCastHom p (algebraMap (fixedField (U : Subgroup G_K)) (SeparableClosure K))]
    exact add_sub_cancel_left _ _
  rw [artinSchreierSymbol_apply, ← hg, artinSchreierCharAb_mk]
  apply Multiplicative.toAdd.injective
  apply ZMod.castHom_injective (SeparableClosure K)
  rw [castHom_artinSchreierChar, hgβ, ← castHom_artinSchreierChar, map_zpow, toAdd_zpow,
    toAdd_ofAdd, map_zsmul, map_zsmul, castHom_artinSchreierChar, hĝβ]

open SeparableClosure in
/-- **Norms from a field containing an Artin–Schreier root are killed by the symbol**: if a finite
extension `M / K` contains a root `e` of `X ^ p - X - b`, then `[b, N_{M/K}(z)) = 0` for every
`z ∈ Mˣ`. If `b ∉ ℘(K)`, `K⟮e⟯ ≅ K⟮β⟯` for the Artin–Schreier root `β ∈ Kˢᵉᵖ` (same minimal
polynomial), so `N_{M/K}(z) = N_{K⟮e⟯/K}(N_{M/K⟮e⟯}(z))` is a norm from `K⟮β⟯`, killed by the symbol
(local-cft's `LocalField.artinSchreierSymbol_apply_eq_one_of_mem_range_norm`). (Not in NSW; the
kernel step of the norm functoriality of the Artin–Schreier symbol.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem artinSchreierSymbol_apply_norm_eq_one_of_pow_sub_eq (M : Type) [Field M] [Algebra K M]
    [FiniteDimensional K M] {b : K} {e : M} (he : e ^ p - e = algebraMap K M b) (z : Mˣ) :
    artinSchreierSymbol p (localReciprocityMap K) b
      (Units.map (Algebra.norm K : M →* K) z) = 1 := by
  by_cases hb : ∃ e' : K, e' ^ p - e' = b
  · obtain ⟨e', he'⟩ := hb
    rw [artinSchreierSymbol_eq_one_of_pow_sub_eq p _ he', MonoidHom.one_apply]
  push Not at hb
  -- `K⟮e⟯ ≅ K⟮β⟯` for the Artin–Schreier root `β ∈ Kˢᵉᵖ`: both have minimal polynomial
  -- `X ^ p - X - b`
  set β := artinSchreierRoot K p b
  have hβ := artinSchreierRoot_pow_sub K p b
  have := finiteDimensional_adjoin_simple_of_pow_sub_eq p hβ
  have := isGalois_adjoin_simple_of_pow_sub_eq p hβ
  have hirr := irreducible_X_pow_sub_X_sub_C p hb
  have hmin (E : Type) [Field E] [Algebra K E] (x : E) (hx : x ^ p - x = algebraMap K E b) :
      minpoly K x = X ^ p - X - C b := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_X_sub_C p b)).symm
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [hx, sub_self]
  have hie : IsIntegral K e := Algebra.IsIntegral.isIntegral e
  have hiβ : IsIntegral K β := Algebra.IsIntegral.isIntegral β
  let iso : K⟮e⟯ ≃ₐ[K] K⟮β⟯ := (adjoinRootEquivAdjoin K hie).symm.trans <|
    (AdjoinRoot.algEquivOfEq _ _ _ ((hmin M e he).trans (hmin _ β hβ).symm)).trans
      (adjoinRootEquivAdjoin K hiβ)
  -- `N_{M/K}(z) = N_{K⟮e⟯/K}(N_{M/K⟮e⟯} z)` is a norm from `K⟮β⟯`
  refine artinSchreierSymbol_apply_eq_one_of_mem_range_norm p _
    (killsLayerNorms_localReciprocityMap K) K⟮β⟯ (mem_adjoin_simple_self K β) ?_
  refine ⟨Units.map (iso : K⟮e⟯ →* K⟮β⟯) (Units.map (Algebra.norm K⟮e⟯ : M →* K⟮e⟯) z),
    Units.ext ?_⟩
  simp only [Units.coe_map, MonoidHom.coe_ofClass]
  rw [Algebra.norm_eq_of_algEquiv, Algebra.norm_norm]

open SeparableClosure in
/-- **The kernel comparison**: for a finite extension `E / K` of nonarchimedean local fields of
characteristic `p`, `b ∈ K` and `y ∈ Eˣ`, if `[b, y)_E = 0` then `[b, N_{E/K}(y))_K = 0`. If
`b ∈ ℘(E)` this is `LocalField.artinSchreierSymbol_apply_norm_eq_one_of_pow_sub_eq` for `E`;
otherwise `y` is a norm from `E(β) = F_U` (`β ^ p - β = b`; local-cft's kernel of `rec_E` on the
layer `U`), and `N_{E/K}(N_{F_U/E}(w)) = N_{F_U/K}(w)` with `β ∈ F_U`. (Not in NSW; the kernel step
of the norm functoriality of the Artin–Schreier symbol.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem artinSchreierSymbol_apply_norm_eq_one_of_apply_eq_one (E : Type) [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra K E]
    [FiniteDimensional K E] {b : K} {y : Eˣ}
    (hy : haveI : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
      artinSchreierSymbol p (localReciprocityMap E) (algebraMap K E b) y = 1) :
    artinSchreierSymbol p (localReciprocityMap K) b
      (Units.map (Algebra.norm K : E →* K) y) = 1 := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  by_cases hb : ∃ e : E, e ^ p - e = algebraMap K E b
  · obtain ⟨e, he⟩ := hb
    exact artinSchreierSymbol_apply_norm_eq_one_of_pow_sub_eq K p E he y
  push Not at hb
  -- `y` is a norm from `E(β)`, `β ^ p - β = b`
  set β := artinSchreierRoot E p (algebraMap K E b)
  have hβ := artinSchreierRoot_pow_sub E p (algebraMap K E b)
  have := finiteDimensional_adjoin_simple_of_pow_sub_eq p hβ
  have := isGalois_adjoin_simple_of_pow_sub_eq p hβ
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_coe_eq E E⟮β⟯
  have hFM : fixedField (U : Subgroup Gal(SeparableClosure E/E)) = E⟮β⟯ := by
    rw [hU]; exact InfiniteGalois.fixedField_fixingSubgroup _
  have hβF : β ∈ fixedField (U : Subgroup Gal(SeparableClosure E/E)) :=
    hFM ▸ mem_adjoin_simple_self E β
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (localReciprocityMap E y)
  have hgβ : g β = β := by
    rw [artinSchreierSymbol_apply, ← hg, artinSchreierCharAb_mk,
      artinSchreierChar_apply_eq_one_iff] at hy
    exact hy
  have hgU : g ∈ (U : Subgroup Gal(SeparableClosure E/E)) := by
    rw [hU]
    have hst : Subgroup.zpowers g ≤ MulAction.stabilizer Gal(SeparableClosure E/E) β :=
      Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 hgβ)
    have hle : E⟮β⟯ ≤ fixedField (Subgroup.zpowers g) := by
      rw [adjoin_simple_le_iff, mem_fixedField_iff]
      exact fun h hh => MulAction.mem_stabilizer_iff.1 (hst hh)
    exact (le_fixedField_iff_le_fixingSubgroup _ _).1 hle (Subgroup.mem_zpowers g)
  have hproj : ContinuousCohomology.profiniteAbelianization.abelianizedProj _ U
      (localReciprocityMap E y) = 1 := by
    have h1 : ContinuousCohomology.profiniteAbelianization.abelianizedProj _ U
        (QuotientGroup.mk g) =
          Group.Abelianization.of (QuotientGroup.mk' (U : Subgroup Gal(SeparableClosure E/E)) g) :=
      rfl
    rw [← hg, h1, show QuotientGroup.mk' (U : Subgroup Gal(SeparableClosure E/E)) g = 1 from
      (QuotientGroup.eq_one_iff g).2 hgU, map_one]
  obtain ⟨w, hw⟩ := (abelianizedProj_localReciprocityMap_eq_one_iff E U y).1 hproj
  -- `N_{E/K}(y) = N_{F_U/K}(w)` with `β ∈ F_U`
  have := finiteDimensional_fixedField E U.toOpenSubgroup
  have : FiniteDimensional K (fixedField (U : Subgroup Gal(SeparableClosure E/E))) :=
    FiniteDimensional.trans K E (fixedField (U : Subgroup Gal(SeparableClosure E/E)))
  have h := artinSchreierSymbol_apply_norm_eq_one_of_pow_sub_eq K p
    (fixedField (U : Subgroup Gal(SeparableClosure E/E))) (e := ⟨β, hβF⟩) (b := b)
    (Subtype.ext (hβ.trans (IsScalarTower.algebraMap_apply K E (SeparableClosure E) b).symm)) w
  rw [← hw]
  refine (congrArg (artinSchreierSymbol p (localReciprocityMap K) b) (Units.ext ?_)).trans h
  simp only [Units.coe_map]
  exact Algebra.norm_norm

/-- **The valuation of a norm**: `v_K(N_{L/K}(z)) = f(L/K) · v_L(z)` for a finite extension
`L / K` of nonarchimedean local fields. `z ∈ 𝒪_L` iff `N(z) ∈ 𝒪_K` (the valuative relation of `L`
is that of the norm), so `v_K ∘ N` and `v_L` have the same kernel and `v_K ∘ N = c · v_L`; at
`z = π_K`, `c · e = [L : K] = e f`. (Not in NSW; standard. Dependency-change candidate for
local-cft.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem addVal_norm (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
    (z : Lˣ) :
    addVal K (Additive.ofMul (Units.map (Algebra.norm K : L →* K) z)) =
      inertiaDeg K L * addVal L (Additive.ofMul z) := by
  -- `z ∈ 𝒪[L] ↔ N(z) ∈ 𝒪[K]` (the valuative relation of `L` is that of the norm)
  have hint : ∀ y : L, Algebra.norm K y ∈ 𝒪[K] ↔ y ∈ 𝒪[L] := by
    intro y
    have h := valuativeRel_eq_valuativeRelOfFinite K L ‹ValuativeRel L› ‹ValuativeExtension K L›
    subst h
    let := valuativeRelOfFinite K L
    rw [Valuation.mem_integer_iff, ← Valuation.vle_one_iff, Valuation.mem_integer_iff,
      ← Valuation.vle_one_iff, vle_valuativeRelOfFinite_iff, map_one]
  -- the homomorphism `φ = v_K ∘ N` has the kernel of `v_L` (the units)
  let φ : Additive Lˣ →+ ℤ := (addVal K).comp
    (Units.map (Algebra.norm K : L →* K)).toAdditive
  have hunit (F : Type) [Field F] [ValuativeRel F] (x : Fˣ) :
      (∃ u : 𝒪[F]ˣ, Units.map (𝒪[F].subtype : 𝒪[F] →* F) u = x) ↔
        (x : F) ∈ 𝒪[F] ∧ ((x⁻¹ : Fˣ) : F) ∈ 𝒪[F] := by
    refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · rw [← hu]
      exact ⟨(u : 𝒪[F]).property, (u⁻¹ : 𝒪[F]ˣ).val.property⟩
    · refine ⟨⟨⟨x, h1⟩, ⟨_, h2⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩, Units.ext rfl⟩
  have hval (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (x : Fˣ) :
      addVal F (Additive.ofMul x) = 0 ↔ (x : F) ∈ 𝒪[F] ∧ ((x⁻¹ : Fˣ) : F) ∈ 𝒪[F] := by
    rw [← AddMonoidHom.mem_ker, ker_addVal, Additive.mem_toAddSubgroup, MonoidHom.mem_range,
      hunit]
    exact Iff.rfl
  have hφ (y : Lˣ) : φ (Additive.ofMul y) = 0 ↔ addVal L (Additive.ofMul y) = 0 := by
    rw [hval L]
    refine (hval K _).trans ?_
    simp only [Units.coe_map, Units.val_inv_eq_inv_val, ← Algebra.norm_inv, hint]
    exact Iff.rfl
  -- so `φ = c · v_L` with `c = φ(π_L)`, and `c · e = φ(π_K) = [L : K] = e f`
  have hlin (y : Lˣ) : φ (Additive.ofMul y) =
      addVal L (Additive.ofMul y) * φ (Additive.ofMul (uniformizerUnit L)) := by
    set k := addVal L (Additive.ofMul y)
    have h0 : addVal L (Additive.ofMul (y * uniformizerUnit L ^ (-k))) = 0 := by
      rw [ofMul_mul, map_add, ofMul_zpow, map_zsmul, addVal_uniformizerUnit, smul_eq_mul,
        mul_one, add_neg_cancel]
    have h1 := (hφ _).2 h0
    rw [ofMul_mul, map_add, ofMul_zpow, map_zsmul, smul_eq_mul, add_eq_zero_iff_eq_neg] at h1
    rw [h1]
    ring
  have hπK := hlin (Units.map (algebraMap K L : K →* L) (uniformizerUnit K))
  rw [addVal_algebraMap, addVal_uniformizerUnit, mul_one] at hπK
  have hnorm : φ (Additive.ofMul (Units.map (algebraMap K L : K →* L) (uniformizerUnit K))) =
      Module.finrank K L := by
    have : Units.map (Algebra.norm K : L →* K) (Units.map (algebraMap K L : K →* L)
        (uniformizerUnit K)) = uniformizerUnit K ^ Module.finrank K L :=
      Units.ext (by simp [Algebra.norm_algebraMap])
    simp only [φ, AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul, this,
      ofMul_pow, map_nsmul, addVal_uniformizerUnit, nsmul_eq_mul, mul_one]
  rw [hnorm, ← ramificationIdx_mul_inertiaDeg K L] at hπK
  have he : (ramificationIdx K L : ℤ) ≠ 0 := by
    have := ramificationIdx_mul_inertiaDeg K L
    have hpos : 0 < Module.finrank K L := Module.finrank_pos
    intro h0
    rw [Nat.cast_eq_zero.1 h0, zero_mul] at this
    omega
  have hc : φ (Additive.ofMul (uniformizerUnit L)) = inertiaDeg K L := by
    push_cast at hπK
    exact (mul_left_cancel₀ he hπK).symm
  rw [show addVal K (Additive.ofMul (Units.map (Algebra.norm K : L →* K) z)) =
    φ (Additive.ofMul z) from rfl, hlin, hc, mul_comm]

open IsLocalRing in
/-- `Tr_{𝓀_L/𝔽_p}(x̄) = f(L/K) · Tr_{𝓀_K/𝔽_p}(x̄)` for `x̄ ∈ 𝓀_K` (transitivity of traces,
`[𝓀_L : 𝓀_K] = f(L/K)`). (Not in NSW; standard.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem trace_algebraMap_residueField (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
    (x : 𝓀[K]) :
    haveI : CharP 𝓀[K] p := charP_residueField K p
    letI : Algebra (ZMod p) 𝓀[K] := ZMod.algebra _ _
    haveI : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    haveI : CharP 𝓀[L] p := charP_residueField L p
    letI : Algebra (ZMod p) 𝓀[L] := ZMod.algebra _ _
    Algebra.trace (ZMod p) 𝓀[L] (algebraMap 𝓀[K] 𝓀[L] x) =
      inertiaDeg K L • Algebra.trace (ZMod p) 𝓀[K] x := by
  have : CharP 𝓀[K] p := charP_residueField K p
  let : Algebra (ZMod p) 𝓀[K] := ZMod.algebra _ _
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : CharP 𝓀[L] p := charP_residueField L p
  let : Algebra (ZMod p) 𝓀[L] := ZMod.algebra _ _
  have : IsScalarTower (ZMod p) 𝓀[K] 𝓀[L] :=
    IsScalarTower.of_algebraMap_eq fun y => RingHom.congr_fun (RingHom.ext_zmod
      (algebraMap (ZMod p) 𝓀[L]) ((algebraMap 𝓀[K] 𝓀[L]).comp (algebraMap (ZMod p) 𝓀[K]))) y
  have : Finite 𝓀[L] := inferInstance
  have : Module.Finite 𝓀[K] 𝓀[L] := Module.Finite.of_finite
  have hq : 2 ≤ Nat.card 𝓀[K] := Finite.one_lt_card
  have hfeq : inertiaDeg K L = Module.finrank 𝓀[K] 𝓀[L] :=
    Nat.pow_right_injective hq (by
      simp only
      rw [← natCard_residueField_eq_pow_inertiaDeg K L]
      exact Module.natCard_eq_pow_finrank)
  rw [← Algebra.trace_trace (S := 𝓀[K]), Algebra.trace_algebraMap, map_nsmul, hfeq]

/-- **Norm functoriality of the symbol from one evaluation**: for a finite extension `E / K` of
nonarchimedean local fields of characteristic `p`, if `[b₀, N_{E/K}(y₀))_K = [b₀, y₀)_E ≠ 0` for
one pair, then `[b, N_{E/K}(y))_K = [b, y)_E` for all `b ∈ K`, `y ∈ Eˣ`
(`MonoidHom.eq_of_ker_le_of_apply_eq`, the kernels being nested by
`LocalField.artinSchreierSymbol_apply_norm_eq_one_of_apply_eq_one`). (Not in NSW; the propagation
step of the norm functoriality of the Artin–Schreier symbol.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem artinSchreierSymbol_norm_eq_of_apply_eq (E : Type) [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra K E] [FiniteDimensional K E]
    {b₀ : K} {y₀ : Eˣ}
    (hy₀ : haveI : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
      artinSchreierSymbol p (localReciprocityMap E) (algebraMap K E b₀) y₀ ≠ 1)
    (h₀ : haveI : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
      artinSchreierSymbol p (localReciprocityMap K) b₀
        (Units.map (Algebra.norm K : E →* K) y₀) =
      artinSchreierSymbol p (localReciprocityMap E) (algebraMap K E b₀) y₀)
    (b : K) (y : Eˣ) :
    haveI : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
    artinSchreierSymbol p (localReciprocityMap K) b (Units.map (Algebra.norm K : E →* K) y) =
      artinSchreierSymbol p (localReciprocityMap E) (algebraMap K E b) y := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have h := MonoidHom.eq_of_ker_le_of_apply_eq
    (fun b : K => artinSchreierSymbol p (localReciprocityMap E) (algebraMap K E b))
    (fun b : K => (artinSchreierSymbol p (localReciprocityMap K) b).comp
      (Units.map (Algebra.norm K : E →* K)))
    (fun a a' => by simp only [map_add, artinSchreierSymbol_add])
    (fun a a' => by simp only [artinSchreierSymbol_add, MonoidHom.mul_comp])
    (fun b y hy => artinSchreierSymbol_apply_norm_eq_one_of_apply_eq_one K p E hy) hy₀ h₀ b
  exact DFunLike.congr_fun h y

open IsLocalRing in
/-- **Norm functoriality of the Artin–Schreier symbol when `p ∤ f(L/K)`**: for a finite extension
`L / K` of nonarchimedean local fields of characteristic `p` whose inertia degree is prime to `p`
(e.g. totally ramified), `[b, N_{L/K}(y))_K = [b, y)_L`. Both sides at `b = c ∈ 𝒪_K` with
`Tr_{𝓀_K/𝔽_p}(c̄) = 1` and `y = π_L` are `f(L/K) ≠ 0` by the unramified normalisation
(`LocalField.artinSchreierSymbol_localReciprocityMap_of_valuation_le_one`,
`LocalField.addVal_norm`, `LocalField.trace_algebraMap_residueField`); this one evaluation
propagates (`LocalField.artinSchreierSymbol_norm_eq_of_apply_eq`). (Not in NSW; step (i) of the
Artin–Schreier reciprocity law in the Artin–Schreier case of NSW (8.1.1).) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem artinSchreierSymbol_norm_of_not_dvd_inertiaDeg (L : Type) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [FiniteDimensional K L] (hf : ¬ p ∣ inertiaDeg K L) (b : K) (y : Lˣ) :
    haveI : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    artinSchreierSymbol p (localReciprocityMap K) b (Units.map (Algebra.norm K : L →* K) y) =
      artinSchreierSymbol p (localReciprocityMap L) (algebraMap K L b) y := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : CharP 𝓀[K] p := charP_residueField K p
  let : Algebra (ZMod p) 𝓀[K] := ZMod.algebra _ _
  have : CharP 𝓀[L] p := charP_residueField L p
  let : Algebra (ZMod p) 𝓀[L] := ZMod.algebra _ _
  -- `c ∈ 𝒪_K` with `Tr_{𝓀_K/𝔽_p}(c̄) ≠ 0`
  obtain ⟨t, ht⟩ := Algebra.trace_surjective (ZMod p) 𝓀[K] 1
  obtain ⟨c, rfl⟩ := residue_surjective t
  have hcK : valuation K (c : K) ≤ 1 := (Valuation.mem_integer_iff _ _).1 c.property
  have hcL : valuation L (algebraMap K L c) ≤ 1 := by
    rw [← (valuation L).vle_one_iff, ← map_one (algebraMap K L), ValuativeExtension.vle_iff_vle,
      (valuation K).vle_one_iff]
    exact hcK
  -- both sides at `(c, π_L)` are `f(L/K) · Tr(c̄)` (the unramified normalisation)
  have hres : residue 𝒪[L] ⟨algebraMap K L c, (Valuation.mem_integer_iff _ _).2 hcL⟩ =
      algebraMap 𝓀[K] 𝓀[L] (residue 𝒪[K] c) := by
    rw [IsLocalRing.ResidueField.algebraMap_residue]
    rfl
  have hL : artinSchreierSymbol p (localReciprocityMap L) (algebraMap K L c)
      (uniformizerUnit L) = Multiplicative.ofAdd ((inertiaDeg K L : ZMod p)) := by
    rw [artinSchreierSymbol_localReciprocityMap_of_valuation_le_one L p hcL, hres,
      trace_algebraMap_residueField K p L, ht, addVal_uniformizerUnit, one_smul, nsmul_eq_mul,
      mul_one]
  have hK : artinSchreierSymbol p (localReciprocityMap K) c
      (Units.map (Algebra.norm K : L →* K) (uniformizerUnit L)) =
        Multiplicative.ofAdd ((inertiaDeg K L : ZMod p)) := by
    rw [artinSchreierSymbol_localReciprocityMap_of_valuation_le_one K p hcK, ht,
      addVal_norm K L, addVal_uniformizerUnit, mul_one, zsmul_eq_mul, mul_one, Int.cast_natCast]
  refine artinSchreierSymbol_norm_eq_of_apply_eq K p L (b₀ := c) (y₀ := uniformizerUnit L)
    ?_ (hK.trans hL.symm) b y
  rw [hL, Ne, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
    ZMod.natCast_eq_zero_iff]
  exact hf

end ArtinSchreier

end LocalField
