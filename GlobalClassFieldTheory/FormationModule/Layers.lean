/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.FormationModule.IdeleClassRep
public import GlobalClassFieldTheory.Cohomology.H1Trivial

/-!
# The idèle class layer bridge

For open subgroups `V ⊴ U ≤ G_K`, CFT_clean's layer groups `Ĥⁿ(U/V, C^V)` of the idèle class
module `C` are identified with the Galois cohomology `Hⁿ(Gal(F_V/F_U), C_{F_V})` of the finite
layer, compatibly with inflation and restriction; and `H¹` of every layer vanishes (axiom (I)).
This mirrors local-cft's units bridge `SeparableClosure.layerCohH2UnitsIso` line by line.

## Main definitions

* `SeparableClosure.layerCoeffIdeleClassHom`, `SeparableClosure.quotientIdeleClassHom`: the
  coefficient inclusions `C_{F_V} ↪ C^V`.
* `SeparableClosure.layerCohH2IdeleClassIso`, `SeparableClosure.layerCohH1IdeleClassIso`,
  `SeparableClosure.quotientCohH2IdeleClassIso`: the layer bridge.

## Main statements

* `SeparableClosure.bijective_layerCoeffIdeleClassHom`,
  `SeparableClosure.bijective_quotientIdeleClassHom`: the coefficient inclusions are bijective
  (`C^V = C_{F_V}`).
* `SeparableClosure.layerCohH2IdeleClassIso_inf`, `SeparableClosure.layerCohH2IdeleClassIso_res`:
  the bridge carries `ClassFieldTheory.layerInf`, `ClassFieldTheory.layerRes` to the inflation and
  restriction maps `IsGlobalField.IdeleClassGroup.galoisMap`; the squares of morphisms behind them,
  `SeparableClosure.layerCohH2IdeleClassIso_inv_comp_layerInf`,
  `SeparableClosure.layerCohH2IdeleClassIso_inv_comp_layerRes`, with their coefficient halves
  `SeparableClosure.of_openNormalCore_map_map`, `SeparableClosure.of_openNormalCore_map_self` and
  `IsGlobalField.IdeleClassGroup.map_self_apply` (`C_F → C_F` along the identity is the identity).
* `SeparableClosure.isZero_layerCohH1_ideleClassRep`: axiom (I).

## Implementation notes

This file formalises the nodes `thm:layer-coeff-iso`, `thm:layer-coeff-iso-inf-res` and
`thm:h1-layer-trivial` of blueprint chapter `chap:formation-module`. The bridges are induced by the
compatible pairs (local-cft's `SeparableClosure.layerMulEquiv : U/V ≃* Gal(F_V/F_U)`, resp.
`InfiniteGalois.normalAutEquivQuotient`, and the coefficient inclusions) through
`groupCohomology.isIso_map_of_mulEquiv`, with the bijectivity of the coefficient maps as the proof
obligation. The change-of-layer map `IsGlobalField.IdeleClassGroup.galoisMap` is defined with the
transition maps (`GlobalClassFieldTheory.IdeleCohomology.GaloisAction`).
The coefficient map `C_{F_V} → C^V` is the transition map into the layer of the open normal core
`W ≤ V` followed by the inclusion of that layer. It lands in the `V`-invariants
(`SeparableClosure.ideleClassLayerAction_map_of_mem`); it is equivariant because, for `σ ∈ U`,
`σ|_{F_W}` and the image `σ|_{F_V}` of `σ` in `Gal(F_V/F_U)` (local-cft's
`SeparableClosure.layerMulEquiv_mk_apply`) are compatible along `F_V ⊆ F_W`
(`IsGlobalField.IdeleClassGroup.smul_map_eq_map_smul`); and it is bijective because the transition
maps are injective, the layers embed in `C` (`Module.DirectLimit.of_injective`) and
`C^V = C_{F_V}` (`SeparableClosure.exists_of_openNormalCore_eq`). For an open normal `U` the
coefficient map is the inclusion of the `U`-layer: `U` acts trivially on it
(`SeparableClosure.ideleClassLayerAction_eq_id_of_mem`), the class of `σ` in
`G_K/U ≃* Gal(F_U/K)` is `σ|_{F_U}`, through which `σ` acts on the layer
(`SeparableClosure.ideleClassRep_ρ_apply_of`), and `C_{F_U} → C_{F_W} → C` is the inclusion of the
`U`-layer (`Module.DirectLimit.of_f`).
Inflation and restriction, as for the units: each side of the squares
`inf ∘ bridge⁻¹ = bridge⁻¹ ∘ inf` and `res ∘ bridge⁻¹ = bridge⁻¹ ∘ res` is the map induced by a
composite pair (`groupCohomology.map_comp`), and the two pairs agree (`groupCohomology.map_congr`):
the group maps by local-cft's `SeparableClosure.layerMulEquiv_mk_apply`, the coefficient maps
because the open normal core of `W ≤ V` lies in that of `V` (inflation) and because the transition
map `C_{F_W} → C_{F_W}` along the identity is the identity (restriction). The pointwise statements
follow by local-cft's `ModuleCat.hom_apply_eq_of_inv_comp_eq`. The squares are separate lemmas whose
statements take the instances of the tower `F_U ⊆ F_V ⊆ F_W` from proof terms
(`SeparableClosure.isScalarTower_fixedField_fixedField`, ...): the pinned pointwise statements,
whose `haveI`s and `galoisMap` instances are found by instance search, already cost about 108k
(inflation) and 60k (restriction) of the default 200k heartbeats, which a theorem's statement and
proof share; proved inline, the inflation square takes its theorem to the limit (196k measured).
Axiom (I) is `thm:h1-idele-class-trivial`
(`IsGlobalField.IdeleClassGroup.isZero_groupCohomology_one`) for the finite Galois extension
`F_V / F_U` of global fields (local-cft's `SeparableClosure.isGalois_fixedField_of_normal`,
`SeparableClosure.isGlobalField_fixedField`), transported along the degree-one bridge, as
local-cft's `SeparableClosure.isZero_layerCohH1_unitsRep` transports Hilbert 90.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1,
  (8.1.12), (8.1.13), (8.1.22)

## Tags

layer bridge, idèle class group, inflation, restriction, class formation
-/

@[expose] public noncomputable section

open CategoryTheory IntermediateField ClassFieldTheory

namespace SeparableClosure

variable (K : Type) [Field K] [IsGlobalField K]

/-- `G_K = Gal(Kˢᵉᵖ/K)`. -/
local notation "G_K" => Gal(SeparableClosure K/K)

open Classical in
/-- The layer coefficient inclusion `C_{F_V} ↪ C^V`, as a morphism of `U/V`-representations from the
restriction of `C_{F_V}` along `SeparableClosure.layerMulEquiv` to CFT_clean's layer coefficients
(`C_{F_V}` enters `C` through the layer of the open normal core of `V`). -/
-- blueprint: thm:layer-coeff-iso
def layerCoeffIdeleClassHom (U V : OpenSubgroup G_K) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal] :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    Rep.res (layerMulEquiv K U V hVU).toMonoidHom
        (IsGlobalField.IdeleClassGroup.galRep (fixedField (U : Subgroup G_K))
          (fixedField (V : Subgroup G_K))) ⟶
      layerCoeff (ideleClassRep K) U V :=
  letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
  letI := fixedFieldAlgebra K (openNormalCore_le K V)
  haveI := finiteDimensional_fixedField K V
  haveI : FiniteDimensional (fixedField (V : Subgroup G_K))
      (fixedField ((openNormalCore K V : OpenNormalSubgroup G_K) : Subgroup G_K)) :=
    FiniteDimensional.right K _ _
  Rep.ofHom
    { toLinearMap := LinearMap.codRestrict _
        ((Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
            (OrderDual.toDual (openNormalCore K V))).comp
          (IsGlobalField.IdeleClassGroup.map (fixedField (V : Subgroup G_K))
            (fixedField ((openNormalCore K V : OpenNormalSubgroup G_K) :
              Subgroup G_K))).toAdditive.toIntLinearMap)
        -- `σ ∈ V` fixes the image of `C_{F_V}` in the layer of the open normal core `W ≤ V`
        fun x => (Representation.mem_invariants _ _).2 fun g =>
          (ideleClassRep_ρ_apply_of K g.val.val (OrderDual.toDual (openNormalCore K V)) _).trans
            (congrArg _ (ideleClassLayerAction_map_of_mem K V
              (OrderDual.toDual (openNormalCore K V)) (openNormalCore_le K V)
              (Subgroup.mem_subgroupOf.1 g.property) x.toMul))
      isIntertwining' := fun g => LinearMap.ext fun x => Subtype.ext <| by
        induction g using QuotientGroup.induction_on with | H σ => ?_
        -- `σ|_{F_W}` and the image `σ|_{F_V}` of `σ` in `Gal(F_V/F_U)` are compatible along
        -- `F_V ⊆ F_W` (both are `σ` on `F_V ⊆ Kˢᵉᵖ`), so the transition map intertwines them
        exact (congrArg (Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
            (OrderDual.toDual (openNormalCore K V))) (congrArg Additive.ofMul
              (IsGlobalField.IdeleClassGroup.smul_map_eq_map_smul
                (L := fixedField ((openNormalCore K V : OpenNormalSubgroup G_K) : Subgroup G_K))
                (fun a => Subtype.ext ((AlgEquiv.restrictNormal_apply _ σ.val _).trans
                  (layerMulEquiv_mk_apply K U V hVU σ a).symm)) x.toMul).symm)).trans
          (ideleClassRep_ρ_apply_of K σ.val _ _).symm }

open Classical in
/-- The layer coefficient inclusion `C_{F_V} ↪ C^V` is bijective. Injective: the transition map
`C_{F_V} → C_{F_W}` is (`IsGlobalField.IdeleClassGroup.map_injective`), `W` the open normal core
of `V`, and the layer of `W` embeds in `C` (`Module.DirectLimit.of_injective`). Surjective: a
`V`-invariant element of `C` comes from `C_{F_V}` (`SeparableClosure.exists_of_openNormalCore_eq`).
(NSW VIII §1: `C^V = C_{F_V}`. Mirrors local-cft's
`SeparableClosure.bijective_layerCoeffUnitsHom`.) -/
-- blueprint: thm:layer-coeff-iso
theorem bijective_layerCoeffIdeleClassHom (U V : OpenSubgroup G_K) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal] :
    Function.Bijective (layerCoeffIdeleClassHom K U V hVU).hom := by
  let := fixedFieldAlgebra K (openNormalCore_le K V)
  have := finiteDimensional_fixedField_of_le K (openNormalCore K V).toOpenSubgroup
    (openNormalCore_le K V)
  refine ⟨fun x y h => Additive.toMul.injective <| IsGlobalField.IdeleClassGroup.map_injective
    (fixedField (V : Subgroup G_K))
    (fixedField ((openNormalCore K V : OpenNormalSubgroup G_K) : Subgroup G_K)) <|
      congrArg Additive.toMul (Module.DirectLimit.of_injective
        (ideleClassTransition_injective K) _ (congrArg Subtype.val h)), fun c => ?_⟩
  exact (exists_of_openNormalCore_eq K V c.val fun σ hσ =>
    (Representation.mem_invariants _ _).1 c.property
      ⟨⟨σ, hVU hσ⟩, Subgroup.mem_subgroupOf.2 hσ⟩).elim
        fun x hx => ⟨Additive.ofMul x, Subtype.ext hx⟩

/-- **Layer bridge, degree two**: for open `V ≤ U` with `V` normal in `U`,
`Ĥ²(U/V, C^V) ≅ H²(Gal(F_V/F_U), C_{F_V})`, induced by the compatible pair
(`U/V ≃* Gal(F_V/F_U)`, `C_{F_V} = C^V`). (Mirrors local-cft's
`SeparableClosure.layerCohH2UnitsIso`.) -/
-- blueprint: thm:layer-coeff-iso
def layerCohH2IdeleClassIso (U V : OpenSubgroup G_K) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal] :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    layerCohH2 (ideleClassRep K) U V hVU ≅
      groupCohomology (IsGlobalField.IdeleClassGroup.galRep (fixedField (U : Subgroup G_K))
        (fixedField (V : Subgroup G_K))) 2 :=
  letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
  (@asIso _ _ _ _ (groupCohomology.map (layerMulEquiv K U V hVU).toMonoidHom
    (layerCoeffIdeleClassHom K U V hVU) 2)
    (groupCohomology.isIso_map_of_mulEquiv _ _ (bijective_layerCoeffIdeleClassHom K U V hVU)
      2)).symm

/-- **Layer bridge, degree one**: for open `V ≤ U` with `V` normal in `U`,
`Ĥ¹(U/V, C^V) ≅ H¹(Gal(F_V/F_U), C_{F_V})`. -/
-- blueprint: thm:layer-coeff-iso
def layerCohH1IdeleClassIso (U V : OpenSubgroup G_K) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal] :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    layerCohH1 (ideleClassRep K) U V hVU ≅
      groupCohomology (IsGlobalField.IdeleClassGroup.galRep (fixedField (U : Subgroup G_K))
        (fixedField (V : Subgroup G_K))) 1 :=
  letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
  (@asIso _ _ _ _ (groupCohomology.map (layerMulEquiv K U V hVU).toMonoidHom
    (layerCoeffIdeleClassHom K U V hVU) 1)
    (groupCohomology.isIso_map_of_mulEquiv _ _ (bijective_layerCoeffIdeleClassHom K U V hVU)
      1)).symm

open Classical in
/-- The coefficient inclusion `C_{F_U} ↪ C^U` for an open normal `U ⊴ G_K` (the `U`-layer), as a
morphism of `G_K/U`-representations from the restriction of `C_{F_U}` along
`InfiniteGalois.normalAutEquivQuotient`. -/
-- blueprint: thm:layer-coeff-iso
def quotientIdeleClassHom (U : OpenNormalSubgroup G_K) :
    Rep.res (InfiniteGalois.normalAutEquivQuotient
          (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
        (IsGlobalField.IdeleClassGroup.galRep K (fixedField (U : Subgroup G_K))) ⟶
      Rep.quotientToInvariants (ideleClassRep K) (U : Subgroup G_K) :=
  Rep.ofHom
    { toLinearMap := LinearMap.codRestrict _
        (Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
          (OrderDual.toDual U))
          -- `σ ∈ U` acts trivially on the `U`-layer
          fun x => (Representation.mem_invariants _ _).2 fun σ =>
            (ideleClassRep_ρ_apply_of K σ.val (OrderDual.toDual U) x).trans (congrArg _
              (LinearMap.congr_fun (ideleClassLayerAction_eq_id_of_mem K (U := OrderDual.toDual U)
                σ.property) x))
      isIntertwining' := fun g => LinearMap.ext fun x => Subtype.ext <| by
        induction g using QuotientGroup.induction_on with | H σ => ?_
        -- the class of `σ` acts on `C_{F_U}` through `σ|_{F_U}`, as `σ` does on the `U`-layer
        exact (ideleClassRep_ρ_apply_of K σ _ x).symm }

open Classical in
/-- The coefficient inclusion `C_{F_U} ↪ C^U` for an open normal `U ⊴ G_K` is bijective. Injective:
the `U`-layer embeds in `C` (`Module.DirectLimit.of_injective`). Surjective: a `U`-invariant element
of `C` comes from `C_{F_U}` through the layer of the open normal core `W` of `U`
(`SeparableClosure.exists_of_openNormalCore_eq`), and `C_{F_U} → C_{F_W} → C` is the inclusion of
the `U`-layer (`Module.DirectLimit.of_f`). (NSW VIII §1: `C^U = C_{F_U}`. Mirrors local-cft's
`SeparableClosure.bijective_quotientUnitsHom`.) -/
-- blueprint: thm:layer-coeff-iso
theorem bijective_quotientIdeleClassHom (U : OpenNormalSubgroup G_K) :
    Function.Bijective (quotientIdeleClassHom K U).hom := by
  refine ⟨fun x y h => Module.DirectLimit.of_injective (ideleClassTransition_injective K) _
    (congrArg Subtype.val h), fun c => ?_⟩
  exact (exists_of_openNormalCore_eq K U.toOpenSubgroup c.val fun σ hσ =>
    (Representation.mem_invariants _ _).1 c.property ⟨σ, hσ⟩).elim fun x hx =>
      ⟨Additive.ofMul x, Subtype.ext ((Module.DirectLimit.of_f
        (hij := fun _ hg => openNormalCore_le K U.toOpenSubgroup hg)).symm.trans hx)⟩

/-- **Layer bridge for the colimit system**: for an open normal `U ⊴ G_K`,
`H²(G_K/U, C^U) ≅ H²(Gal(F_U/K), C_{F_U})`. (Mirrors local-cft's
`SeparableClosure.quotientCohH2UnitsIso`.) -/
-- blueprint: thm:layer-coeff-iso
def quotientCohH2IdeleClassIso (U : OpenNormalSubgroup G_K) :
    groupCohomology (Rep.quotientToInvariants (ideleClassRep K) (U : Subgroup G_K)) 2 ≅
      groupCohomology (IsGlobalField.IdeleClassGroup.galRep K (fixedField (U : Subgroup G_K))) 2 :=
  (@asIso _ _ _ _ (groupCohomology.map (InfiniteGalois.normalAutEquivQuotient
      (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
    (quotientIdeleClassHom K U) 2)
    (groupCohomology.isIso_map_of_mulEquiv _ _ (bijective_quotientIdeleClassHom K U) 2)).symm

open Classical in
/-- The layer coefficient inclusions are compatible with the transition maps: for open `W ≤ V`, the
image in `C` of `x ∈ C_{F_V}` (through the layer of the open normal core of `V`) is the image of its
image in `C_{F_W}` (through the layer of the open normal core of `W`). The core of `W` lies in that
of `V` (Mathlib's `Subgroup.normalCore_mono`) and both elements are the image of `x` in the layer of
the core of `W` (`IsGlobalField.IdeleClassGroup.map_comp`, `Module.DirectLimit.of_f`). (NSW VIII §1:
`C^V ⊆ C^W` is `C_{F_V} ⊆ C_{F_W}`; the coefficient half of
`SeparableClosure.layerCohH2IdeleClassIso_inv_comp_layerInf`.) -/
-- blueprint: thm:layer-coeff-iso-inf-res
theorem of_openNormalCore_map_map (V W : OpenSubgroup G_K) (hWV : W ≤ V)
    (x : IsGlobalField.IdeleClassGroup (fixedField (V : Subgroup G_K))) :
    letI := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ V from hWV)
    letI := fixedFieldAlgebra K (openNormalCore_le K V)
    letI := fixedFieldAlgebra K (openNormalCore_le K W)
    haveI := finiteDimensional_fixedField_of_le K W hWV
    haveI := finiteDimensional_fixedField_of_le K (openNormalCore K V).toOpenSubgroup
      (openNormalCore_le K V)
    haveI := finiteDimensional_fixedField_of_le K (openNormalCore K W).toOpenSubgroup
      (openNormalCore_le K W)
    Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
        (OrderDual.toDual (openNormalCore K W))
        (Additive.ofMul (IsGlobalField.IdeleClassGroup.map (fixedField (W : Subgroup G_K))
          (fixedField ((openNormalCore K W : OpenNormalSubgroup G_K) : Subgroup G_K))
          (IsGlobalField.IdeleClassGroup.map (fixedField (V : Subgroup G_K))
            (fixedField (W : Subgroup G_K)) x))) =
      Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
        (OrderDual.toDual (openNormalCore K V))
        (Additive.ofMul (IsGlobalField.IdeleClassGroup.map (fixedField (V : Subgroup G_K))
          (fixedField ((openNormalCore K V : OpenNormalSubgroup G_K) : Subgroup G_K)) x)) := by
  -- the open normal core of `W` lies in that of `V`
  have h₁ : ((openNormalCore K W : OpenNormalSubgroup G_K) : Subgroup G_K) ≤
      (openNormalCore K V : OpenNormalSubgroup G_K) :=
    Subgroup.normalCore_mono hWV
  have h₂ : ((openNormalCore K V : OpenNormalSubgroup G_K) : Subgroup G_K) ≤ V :=
    openNormalCore_le K V
  have h₃ : ((openNormalCore K W : OpenNormalSubgroup G_K) : Subgroup G_K) ≤ W :=
    openNormalCore_le K W
  let := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ V from hWV)
  let := fixedFieldAlgebra K h₁
  let := fixedFieldAlgebra K h₂
  let := fixedFieldAlgebra K h₃
  let := fixedFieldAlgebra K (h₁.trans h₂)
  have := isScalarTower_fixedField_fixedField K hWV h₃
  have := isScalarTower_fixedField_fixedField K h₂ h₁
  have := finiteDimensional_fixedField_of_le K W hWV
  have := finiteDimensional_fixedField_of_le K (openNormalCore K V).toOpenSubgroup h₂
  have := finiteDimensional_fixedField_of_le K (openNormalCore K W).toOpenSubgroup h₃
  have := finiteDimensional_fixedField_of_le K (openNormalCore K W).toOpenSubgroup h₁
  have := finiteDimensional_fixedField_of_le K (openNormalCore K W).toOpenSubgroup (h₁.trans h₂)
  -- both sides are the image of `x` in the layer of the open normal core of `W`
  exact (congrArg _ (congrArg Additive.ofMul ((DFunLike.congr_fun
    (IsGlobalField.IdeleClassGroup.map_comp (fixedField (V : Subgroup G_K))
      (fixedField (W : Subgroup G_K))
      (M := fixedField ((openNormalCore K W : OpenNormalSubgroup G_K) : Subgroup G_K))) x).trans
    (DFunLike.congr_fun (IsGlobalField.IdeleClassGroup.map_comp (fixedField (V : Subgroup G_K))
      (fixedField ((openNormalCore K V : OpenNormalSubgroup G_K) : Subgroup G_K))
      (M := fixedField ((openNormalCore K W : OpenNormalSubgroup G_K) : Subgroup G_K)))
        x).symm))).trans
    (Module.DirectLimit.of_f (hij := OrderDual.toDual_le_toDual.2 fun _ hg => h₁ hg))

/-- **The bridge and inflation, as a square of morphisms**: for open `W ≤ V ≤ U` normal in `U`,
`inf ∘ bridge_V⁻¹ = bridge_W⁻¹ ∘ inf_{F_V/F_U → F_W/F_U}` on `H²(Gal(F_V/F_U), C_{F_V})`. Both
composites are induced by compatible pairs over `U/W` (`groupCohomology.map_comp`): the group maps
`U/W → Gal(F_V/F_U)` agree, both sending the class of `σ ∈ U` to `σ|_{F_V}` (local-cft's
`SeparableClosure.layerMulEquiv_mk_apply`, Mathlib's `AlgEquiv.restrictNormal_commutes`), and the
coefficient maps `C_{F_V} → C^W` agree (`SeparableClosure.of_openNormalCore_map_map`). (NSW VIII §1,
implicit in (8.1.22). Mirrors the proof of local-cft's `SeparableClosure.layerCohH2UnitsIso_inf`.
Stated with the instances of the tower `F_U ⊆ F_V ⊆ F_W` as `haveI`s whose types come from their
proof terms, which keeps the statement cheap to elaborate.) -/
-- blueprint: thm:layer-coeff-iso-inf-res
theorem layerCohH2IdeleClassIso_inv_comp_layerInf (U V W : OpenSubgroup G_K) (hWV : W ≤ V)
    (hVU : V ≤ U) [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal]
    [((W : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal] :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    letI := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ U from hWV.trans hVU)
    letI := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ V from hWV)
    haveI := isScalarTower_fixedField_fixedField K hVU hWV
    haveI := (isGalois_fixedField_of_normal K U V hVU).2.to_normal
    haveI := finiteDimensional_fixedField_of_le K W hWV
    (layerCohH2IdeleClassIso K U V hVU).inv ≫ layerInf (ideleClassRep K) U V W hWV hVU =
      IsGlobalField.IdeleClassGroup.galoisMap (fixedField (U : Subgroup G_K))
        (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K))
        (fixedField (W : Subgroup G_K)) 2 ≫
        (layerCohH2IdeleClassIso K U W (hWV.trans hVU)).inv := by
  refine ((groupCohomology.map_comp _ _ _ _ 2).symm.trans
    (groupCohomology.map_congr ?_ ?_ 2)).trans (groupCohomology.map_comp _ _ _ _ 2)
  · let := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    let := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ U from hWV.trans hVU)
    let := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ V from hWV)
    have := isScalarTower_fixedField_fixedField K hVU hWV
    have := (isGalois_fixedField_of_normal K U V hVU).2.to_normal
    -- the class of `σ ∈ U` goes to `σ|_{F_V}` both ways
    refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun σ => AlgEquiv.ext fun y =>
      Subtype.ext ?_)
    have h₁ := layerMulEquiv_mk_apply K U V hVU σ y
    have h₂ := layerMulEquiv_mk_apply K U W (hWV.trans hVU) σ
      (algebraMap (fixedField (V : Subgroup G_K)) (fixedField (W : Subgroup G_K)) y)
    exact h₁.trans (h₂.symm.trans (congrArg Subtype.val
      (AlgEquiv.restrictNormal_commutes _ (fixedField (V : Subgroup G_K)) y)).symm)
  · exact LinearMap.ext fun y => Subtype.ext (of_openNormalCore_map_map K V W hWV y.toMul).symm

/-- The layer bridge carries the inflation `ClassFieldTheory.layerInf` to the inflation
`IsGlobalField.IdeleClassGroup.galoisMap` for `F_U ⊆ F_V ⊆ F_W`, for open `W ≤ V ≤ U` normal in
`U` (`SeparableClosure.layerCohH2IdeleClassIso_inv_comp_layerInf` at a point, local-cft's
`ModuleCat.hom_apply_eq_of_inv_comp_eq`). (NSW VIII §1, implicit in (8.1.22): with `C^V = C_{F_V}`
the inflation maps of the class formation `C` are those of the `H²(Gal(F_V/F_U), C_{F_V})`. Mirrors
local-cft's `SeparableClosure.layerCohH2UnitsIso_inf`.) -/
-- blueprint: thm:layer-coeff-iso-inf-res
theorem layerCohH2IdeleClassIso_inf (U V W : OpenSubgroup G_K) (hWV : W ≤ V) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal]
    [((W : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal]
    (x : layerCohH2 (ideleClassRep K) U V hVU) :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    letI := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ U from hWV.trans hVU)
    letI := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ V from hWV)
    haveI : IsScalarTower (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K))
        (fixedField (W : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
    haveI := (isGalois_fixedField_of_normal K U V hVU).2
    haveI := finiteDimensional_fixedField K W
    haveI : FiniteDimensional (fixedField (V : Subgroup G_K)) (fixedField (W : Subgroup G_K)) :=
      FiniteDimensional.right K _ _
    (layerCohH2IdeleClassIso K U W (hWV.trans hVU)).hom.hom
        ((layerInf (ideleClassRep K) U V W hWV hVU).hom x) =
      (IsGlobalField.IdeleClassGroup.galoisMap (fixedField (U : Subgroup G_K))
        (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K))
        (fixedField (W : Subgroup G_K)) 2).hom
        ((layerCohH2IdeleClassIso K U V hVU).hom.hom x) :=
  ModuleCat.hom_apply_eq_of_inv_comp_eq _ _
    (layerCohH2IdeleClassIso_inv_comp_layerInf K U V W hWV hVU) x

/-- The transition map `C_F → C_F` along the identity of `F` is the identity: it is idempotent
(`IsGlobalField.IdeleClassGroup.map_comp` for `F ⊆ F ⊆ F`) and injective
(`IsGlobalField.IdeleClassGroup.map_injective`). (NSW VIII §1, implicit in `C = lim→ C_K`.) -/
-- blueprint: thm:layer-coeff-iso-inf-res
theorem _root_.IsGlobalField.IdeleClassGroup.map_self_apply {F : Type} [Field F]
    [IsGlobalField F] (x : IsGlobalField.IdeleClassGroup F) :
    IsGlobalField.IdeleClassGroup.map F F x = x :=
  IsGlobalField.IdeleClassGroup.map_injective F F
    (DFunLike.congr_fun (IsGlobalField.IdeleClassGroup.map_comp F F) x)

open Classical in
/-- The image in `C` of `x ∈ C_{F_W}`, through the layer of the open normal core of `W`, is that
of its image under the transition map `C_{F_W} → C_{F_W}` along the identity
(`IsGlobalField.IdeleClassGroup.map_self_apply`). (NSW VIII §1, implicit in `C = lim→ C_K`; the
coefficient half of `SeparableClosure.layerCohH2IdeleClassIso_inv_comp_layerRes`.) -/
-- blueprint: thm:layer-coeff-iso-inf-res
theorem of_openNormalCore_map_self (W : OpenSubgroup G_K)
    (x : IsGlobalField.IdeleClassGroup (fixedField (W : Subgroup G_K))) :
    letI := fixedFieldAlgebra K (openNormalCore_le K W)
    haveI := finiteDimensional_fixedField_of_le K (openNormalCore K W).toOpenSubgroup
      (openNormalCore_le K W)
    Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
        (OrderDual.toDual (openNormalCore K W))
        (Additive.ofMul (IsGlobalField.IdeleClassGroup.map (fixedField (W : Subgroup G_K))
          (fixedField ((openNormalCore K W : OpenNormalSubgroup G_K) : Subgroup G_K))
          (IsGlobalField.IdeleClassGroup.map (fixedField (W : Subgroup G_K))
            (fixedField (W : Subgroup G_K)) x))) =
      Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
        (OrderDual.toDual (openNormalCore K W))
        (Additive.ofMul (IsGlobalField.IdeleClassGroup.map (fixedField (W : Subgroup G_K))
          (fixedField ((openNormalCore K W : OpenNormalSubgroup G_K) : Subgroup G_K)) x)) := by
  let := fixedFieldAlgebra K (openNormalCore_le K W)
  have := finiteDimensional_fixedField_of_le K (openNormalCore K W).toOpenSubgroup
    (openNormalCore_le K W)
  exact congrArg (fun z => Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
    (OrderDual.toDual (openNormalCore K W))
    (Additive.ofMul (IsGlobalField.IdeleClassGroup.map (fixedField (W : Subgroup G_K))
      (fixedField ((openNormalCore K W : OpenNormalSubgroup G_K) : Subgroup G_K)) z)))
    (IsGlobalField.IdeleClassGroup.map_self_apply x)

/-- **The bridge and restriction, as a square of morphisms**: for open `W ≤ V ≤ U` with `V, W`
normal in `U` and `W` normal in `V`,
`res ∘ bridge_{U/W}⁻¹ = bridge_{V/W}⁻¹ ∘ res_{F_W/F_U → F_W/F_V}` on `H²(Gal(F_W/F_U), C_{F_W})`.
Both composites are induced by compatible pairs over `V/W` (`groupCohomology.map_comp`): the group
maps `V/W → Gal(F_W/F_U)` agree, both sending the class of `σ ∈ V` to `σ|_{F_W}` (local-cft's
`SeparableClosure.layerMulEquiv_mk_apply`, Mathlib's `AlgEquiv.restrictNormal_commutes`), and the
coefficient maps `C_{F_W} → C^W` agree (`SeparableClosure.of_openNormalCore_map_self`). (NSW VIII
§1, implicit in (8.1.22). Mirrors the proof of local-cft's
`SeparableClosure.layerCohH2UnitsIso_res`; instances as in
`SeparableClosure.layerCohH2IdeleClassIso_inv_comp_layerInf`.) -/
-- blueprint: thm:layer-coeff-iso-inf-res
theorem layerCohH2IdeleClassIso_inv_comp_layerRes (U V W : OpenSubgroup G_K) (hWV : W ≤ V)
    (hVU : V ≤ U) [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal]
    [((W : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal]
    [((W : Subgroup G_K).subgroupOf (V : Subgroup G_K)).Normal] :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    letI := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ U from hWV.trans hVU)
    letI := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ V from hWV)
    haveI := isScalarTower_fixedField_fixedField K hVU hWV
    haveI := (isGalois_fixedField_of_normal K U W (hWV.trans hVU)).2.to_normal
    (layerCohH2IdeleClassIso K U W (hWV.trans hVU)).inv ≫
        layerRes (ideleClassRep K) U V W hWV hVU =
      IsGlobalField.IdeleClassGroup.galoisMap (fixedField (U : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) (fixedField (W : Subgroup G_K))
        (fixedField (W : Subgroup G_K)) 2 ≫ (layerCohH2IdeleClassIso K V W hWV).inv := by
  refine ((groupCohomology.map_comp _ _ _ _ 2).symm.trans
    (groupCohomology.map_congr ?_ ?_ 2)).trans (groupCohomology.map_comp _ _ _ _ 2)
  · let := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    let := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ U from hWV.trans hVU)
    let := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ V from hWV)
    have := isScalarTower_fixedField_fixedField K hVU hWV
    have := (isGalois_fixedField_of_normal K U W (hWV.trans hVU)).2.to_normal
    -- the class of `σ ∈ V` goes to `σ|_{F_W}` both ways
    refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun σ => AlgEquiv.ext fun y =>
      Subtype.ext ?_)
    have h₁ := layerMulEquiv_mk_apply K U W (hWV.trans hVU) ⟨σ.val, hVU σ.property⟩ y
    have h₂ := layerMulEquiv_mk_apply K V W hWV σ y
    exact h₁.trans (h₂.symm.trans (congrArg Subtype.val (AlgEquiv.restrictNormal_commutes
      (AlgEquiv.restrictScalars (fixedField (U : Subgroup G_K))
        (layerMulEquiv K V W hWV (QuotientGroup.mk σ))) (fixedField (W : Subgroup G_K)) y)).symm)
  · exact LinearMap.ext fun y => Subtype.ext (of_openNormalCore_map_self K W y.toMul).symm

/-- The layer bridge carries the restriction `ClassFieldTheory.layerRes` to the restriction
`IsGlobalField.IdeleClassGroup.galoisMap` for `F_U ⊆ F_V ⊆ F_W`, for open `W ≤ V ≤ U` with `V, W`
normal in `U` and `W` normal in `V` (`SeparableClosure.layerCohH2IdeleClassIso_inv_comp_layerRes`
at a point, local-cft's `ModuleCat.hom_apply_eq_of_inv_comp_eq`). (NSW VIII §1, implicit in
(8.1.22): with `C^W = C_{F_W}` the restriction maps of the class formation `C` are those of the
`H²(Gal(F_W/F_U), C_{F_W})`. Mirrors local-cft's `SeparableClosure.layerCohH2UnitsIso_res`.) -/
-- blueprint: thm:layer-coeff-iso-inf-res
theorem layerCohH2IdeleClassIso_res (U V W : OpenSubgroup G_K) (hWV : W ≤ V) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal]
    [((W : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal]
    [((W : Subgroup G_K).subgroupOf (V : Subgroup G_K)).Normal]
    (x : layerCohH2 (ideleClassRep K) U W (hWV.trans hVU)) :
    letI := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
    letI := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ U from hWV.trans hVU)
    letI := fixedFieldAlgebra K (show (W : Subgroup G_K) ≤ V from hWV)
    haveI : IsScalarTower (fixedField (U : Subgroup G_K)) (fixedField (V : Subgroup G_K))
        (fixedField (W : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
    haveI := (isGalois_fixedField_of_normal K U W (hWV.trans hVU)).2
    (layerCohH2IdeleClassIso K V W hWV).hom.hom
        ((layerRes (ideleClassRep K) U V W hWV hVU).hom x) =
      (IsGlobalField.IdeleClassGroup.galoisMap (fixedField (U : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) (fixedField (W : Subgroup G_K))
        (fixedField (W : Subgroup G_K)) 2).hom
        ((layerCohH2IdeleClassIso K U W (hWV.trans hVU)).hom.hom x) :=
  ModuleCat.hom_apply_eq_of_inv_comp_eq _ _
    (layerCohH2IdeleClassIso_inv_comp_layerRes K U V W hWV hVU) x

/-- **Axiom (I)**: `Ĥ¹(U/V, C^V) = 0` for open `V ⊴ U` (`H¹(Gal(F_V/F_U), C_{F_V}) = 0` and the
degree-one bridge). `F_V / F_U` is a finite Galois extension of global fields (local-cft's
`SeparableClosure.isGalois_fixedField_of_normal`, `SeparableClosure.isGlobalField_fixedField`), so
`H¹(Gal(F_V/F_U), C_{F_V}) = 0` (`IsGlobalField.IdeleClassGroup.isZero_groupCohomology_one`), and
`SeparableClosure.layerCohH1IdeleClassIso` transports the vanishing. (NSW (8.1.12), (8.1.13).
Mirrors local-cft's `SeparableClosure.isZero_layerCohH1_unitsRep`.) -/
-- blueprint: thm:h1-layer-trivial
theorem isZero_layerCohH1_ideleClassRep (U V : OpenSubgroup G_K) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal] :
    Limits.IsZero (layerCohH1 (ideleClassRep K) U V hVU) := by
  let := fixedFieldAlgebra K (show (V : Subgroup G_K) ≤ U from hVU)
  -- `F_V / F_U` is finite Galois, `F_U` and `F_V` are global fields (`isGlobalField_fixedField`)
  have := (isGalois_fixedField_of_normal K U V hVU).1
  have := (isGalois_fixedField_of_normal K U V hVU).2
  -- transport `H¹(Gal(F_V/F_U), C_{F_V}) = 0` along the degree-one layer bridge
  exact (IsGlobalField.IdeleClassGroup.isZero_groupCohomology_one _ _).of_iso
    (layerCohH1IdeleClassIso K U V hVU)

end SeparableClosure
