/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.FormationModule.Layers
public import GlobalClassFieldTheory.InvariantMap.Basic

/-!
# The global formation module

The idèle class module `C` of a global field `K` is a formation module in the sense of CFT_clean
(NSW (8.1.22)): the layer invariant maps `inv_{U/V} : Ĥ²(U/V, C^V) ≃+ (1/[U:V])ℤ/ℤ` are the global
invariant maps `inv_{F_V/F_U}` transported along the layer bridge, axiom (I) is `H¹ = 0` on the
layers, and axiom (II) follows from the compatibility of the global invariant maps with inflation
and restriction. Hence `(G_K, C)` is a class formation.

## Main definitions

* `IsGlobalField.layerInv`: the layer invariant maps.
* `IsGlobalField.formationModule`: `C` as a `ClassFieldTheory.FormationModule`.

## Main statements

* `IsGlobalField.IdeleClassGroup.inv_inf`, `IsGlobalField.IdeleClassGroup.inv_res`.
* `IsGlobalField.layerInv_inf`, `IsGlobalField.layerInv_res`: axiom (II).
* `IsGlobalField.isClassFormation`: `(G_K, C)` is a class formation.

## Implementation notes

This file formalises the nodes `thm:global-inv-inf-res`, `def:layer-inv`, `thm:layer-inv-inf-res`,
`def:global-formation-module` and `thm:is-class-formation` of blueprint chapter
`chap:formation-module` (`rem:lean-conventions`, item 11). It mirrors local-cft's
`LocalField.layerInv` and `LocalField.formationModule`; `IsGlobalField.layerInv` and
`IsGlobalField.formationModule` are explicit (no `sorry` of their own), the fixed fields carrying
their global-field structure through `SeparableClosure.isGlobalField_fixedField`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.21), (8.1.22)

## Tags

class formation, formation module, invariant map, idèle class group
-/

@[expose] public noncomputable section

open CategoryTheory IntermediateField ClassFieldTheory

namespace IsGlobalField

/-- **The global invariant map and inflation**: for `K ⊆ L ⊆ L'` with `L / K`, `L' / K` finite
Galois, `inv_{L'/K} ∘ inf = inv_{L/K}` in `ℚ/ℤ`. (NSW (8.1.21), the compatibility "which follows
from (8.1.10)".) -/
-- blueprint: thm:global-inv-inf-res
theorem IdeleClassGroup.inv_inf (K L L' : Type) [Field K] [Field L] [Field L'] [Algebra K L]
    [Algebra K L'] [Algebra L L'] [IsScalarTower K L L'] [IsGlobalField K] [IsGlobalField L]
    [IsGlobalField L'] [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K L']
    [IsGalois K L'] [FiniteDimensional L L'] (x : groupCohomology (IdeleClassGroup.galRep K L) 2) :
    (IdeleClassGroup.inv K L' ((IdeleClassGroup.galoisMap K K L L' 2).hom x) : QModZ) =
      IdeleClassGroup.inv K L x :=
  sorry

/-- **The global invariant map and restriction**: for `K ⊆ K' ⊆ L` with `L / K` finite Galois,
`inv_{L/K'} ∘ res = [K' : K] · inv_{L/K}` in `ℚ/ℤ`. (NSW (8.1.21).) -/
-- blueprint: thm:global-inv-inf-res
theorem IdeleClassGroup.inv_res (K K' L : Type) [Field K] [Field K'] [Field L] [Algebra K K']
    [Algebra K L] [Algebra K' L] [IsScalarTower K K' L] [IsGlobalField K] [IsGlobalField K']
    [IsGlobalField L] [FiniteDimensional K K'] [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional K' L] [IsGalois K' L] (x : groupCohomology (IdeleClassGroup.galRep K L) 2) :
    (IdeleClassGroup.inv K' L ((IdeleClassGroup.galoisMap K K' L L 2).hom x) : QModZ) =
      Module.finrank K K' • (IdeleClassGroup.inv K L x : QModZ) :=
  sorry

variable (K : Type) [Field K] [IsGlobalField K]

/-- The **layer invariant map** `inv_{U/V} : Ĥ²(U/V, C^V) ≃+ (1/[U:V])ℤ/ℤ` for open `V ⊴ U ≤ G_K`:
the transport of `IsGlobalField.IdeleClassGroup.inv (F_U) (F_V)` along the layer bridge
`SeparableClosure.layerCohH2IdeleClassIso` and `[U : V] = [F_V : F_U]`
(`SeparableClosure.layerIndex_eq_finrank`). (NSW (8.1.21)–(8.1.22); mirrors
`LocalField.layerInv`.) -/
-- blueprint: def:layer-inv
def layerInv (U V : OpenSubgroup Gal(SeparableClosure K/K)) (hVU : V ≤ U)
    [((V : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal] :
    layerCohH2 (SeparableClosure.ideleClassRep K) U V hVU ≃+ cyclicTarget (layerIndex U V) :=
  letI := SeparableClosure.fixedFieldAlgebra K
    (show (V : Subgroup Gal(SeparableClosure K/K)) ≤ U from hVU)
  haveI := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).1
  haveI := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).2
  (SeparableClosure.layerCohH2IdeleClassIso K U V hVU).toLinearEquiv.toAddEquiv.trans
    ((IdeleClassGroup.inv (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
        (fixedField (V : Subgroup Gal(SeparableClosure K/K)))).trans
      (AddEquiv.addSubgroupCongr
        (congrArg cyclicTarget (SeparableClosure.layerIndex_eq_finrank K U V hVU).symm)))

/-- The layer invariant map, as a value in `ℚ/ℤ`, is `inv_{F_V/F_U}` of the image of `x` under the
layer bridge. -/
-- blueprint: def:layer-inv
theorem coe_layerInv_apply (U V : OpenSubgroup Gal(SeparableClosure K/K)) (hVU : V ≤ U)
    [((V : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal]
    (x : layerCohH2 (SeparableClosure.ideleClassRep K) U V hVU) :
    letI := SeparableClosure.fixedFieldAlgebra K
      (show (V : Subgroup Gal(SeparableClosure K/K)) ≤ U from hVU)
    haveI := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).1
    haveI := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).2
    (layerInv K U V hVU x : QModZ) =
      IdeleClassGroup.inv (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
        (fixedField (V : Subgroup Gal(SeparableClosure K/K)))
        ((SeparableClosure.layerCohH2IdeleClassIso K U V hVU).hom.hom x) :=
  rfl

/-- **Axiom (II), inflation square**: `inv_{U/W} ∘ layerInf = cyclicIncl ∘ inv_{U/V}` for open
`W ≤ V ≤ U` normal in `U` (the shape of `ClassFieldTheory.FormationModule.inf_square`). (NSW
(8.1.22); mirrors `LocalField.layerInv_inf`.) -/
-- blueprint: thm:layer-inv-inf-res
theorem layerInv_inf (U V W : OpenSubgroup Gal(SeparableClosure K/K)) (hWV : W ≤ V) (hVU : V ≤ U)
    [((V : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal]
    [((W : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal]
    (x : layerCohH2 (SeparableClosure.ideleClassRep K) U V hVU) :
    layerInv K U W (hWV.trans hVU)
        ((layerInf (SeparableClosure.ideleClassRep K) U V W hWV hVU).hom x) =
      cyclicIncl (layerIndex_dvd_inf hWV hVU)
        (SeparableClosure.layerIndex_ne_zero K U W (hWV.trans hVU)) (layerInv K U V hVU x) :=
  sorry

/-- **Axiom (II), restriction square**: `inv_{V/W} ∘ layerRes = (·[U:V]) ∘ inv_{U/W}` for open
`W ≤ V ≤ U` with `V, W` normal in `U` and `W` normal in `V` (the shape of
`ClassFieldTheory.FormationModule.res_square`). (NSW (8.1.22); mirrors
`LocalField.layerInv_res`.) -/
-- blueprint: thm:layer-inv-inf-res
theorem layerInv_res (U V W : OpenSubgroup Gal(SeparableClosure K/K)) (hWV : W ≤ V) (hVU : V ≤ U)
    [((V : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal]
    [((W : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal]
    [((W : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (V : Subgroup Gal(SeparableClosure K/K))).Normal]
    (x : layerCohH2 (SeparableClosure.ideleClassRep K) U W (hWV.trans hVU)) :
    layerInv K V W hWV ((layerRes (SeparableClosure.ideleClassRep K) U V W hWV hVU).hom x) =
      cyclicMul (layerIndex U V) (layerIndex V W)
        (SeparableClosure.layerIndex_ne_zero K U V hVU)
        (SeparableClosure.layerIndex_ne_zero K V W hWV)
        (layerIndex_mul hWV hVU ▸ layerInv K U W (hWV.trans hVU) x) :=
  sorry

/-- **The global formation module**: `C = SeparableClosure.ideleClassRep K` with the layer invariant
maps `IsGlobalField.layerInv`, axiom (I) from `H¹ = 0` on the layers and axiom (II) from
`layerInv_inf`, `layerInv_res`. (NSW (8.1.22): "`C` is a formation module".) -/
-- blueprint: def:global-formation-module
def formationModule : FormationModule (SeparableClosure.ideleClassRep K) where
  inv U V hVU _ := layerInv K U V hVU
  index_ne_zero := SeparableClosure.layerIndex_ne_zero K
  h1_trivial U V hVU _ := SeparableClosure.isZero_layerCohH1_ideleClassRep K U V hVU
  inf_square U V W hWV hVU _ _ x := layerInv_inf K U V W hWV hVU x
  res_square U V W hWV hVU _ _ _ x := layerInv_res K U V W hWV hVU x

/-- **The global class formation**: `(G_K, C)` is a class formation. (NSW (8.1.22).) -/
-- blueprint: thm:is-class-formation
theorem isClassFormation : IsClassFormation (SeparableClosure.ideleClassRep K) :=
  ⟨formationModule K⟩

end IsGlobalField
