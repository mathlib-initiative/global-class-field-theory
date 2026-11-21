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
        sorry
      isIntertwining' := sorry }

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
    (groupCohomology.isIso_map_of_mulEquiv _ _ sorry 2)).symm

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
    (groupCohomology.isIso_map_of_mulEquiv _ _ sorry 1)).symm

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
          (OrderDual.toDual U)) sorry
      isIntertwining' := sorry }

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
    (groupCohomology.isIso_map_of_mulEquiv _ _ sorry 2)).symm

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
