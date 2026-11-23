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
* `SeparableClosure.layerCohH2IdeleClassIso_inf`, `SeparableClosure.layerCohH2IdeleClassIso_res`.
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

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1,
  (8.1.12), (8.1.13)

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

/-- The layer bridge carries the inflation `ClassFieldTheory.layerInf` to the inflation
`IsGlobalField.IdeleClassGroup.galoisMap` for `F_U ⊆ F_V ⊆ F_W`, for open `W ≤ V ≤ U` normal in
`U`. (Mirrors local-cft's `SeparableClosure.layerCohH2UnitsIso_inf`.) -/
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
  sorry

/-- The layer bridge carries the restriction `ClassFieldTheory.layerRes` to the restriction
`IsGlobalField.IdeleClassGroup.galoisMap` for `F_U ⊆ F_V ⊆ F_W`, for open `W ≤ V ≤ U` with `V, W`
normal in `U` and `W` normal in `V`. (Mirrors local-cft's
`SeparableClosure.layerCohH2UnitsIso_res`.) -/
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
  sorry

/-- **Axiom (I)**: `Ĥ¹(U/V, C^V) = 0` for open `V ⊴ U` (`H¹(Gal(F_V/F_U), C_{F_V}) = 0` and the
degree-one bridge). (NSW (8.1.12), (8.1.13).) -/
-- blueprint: thm:h1-layer-trivial
theorem isZero_layerCohH1_ideleClassRep (U V : OpenSubgroup G_K) (hVU : V ≤ U)
    [((V : Subgroup G_K).subgroupOf (U : Subgroup G_K)).Normal] :
    Limits.IsZero (layerCohH1 (ideleClassRep K) U V hVU) :=
  sorry

end SeparableClosure
