/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.IdeleCohomology.GaloisAction
public import LocalClassFieldTheory.UnitsCohomology.Basic

/-!
# Local factors of the idèle group

For a finite Galois extension `L / K` of global fields and a place `v` of `K`, the local factor
`J_L(v) = ∏_{w ∣ v} L_wˣ` and its unit part `U_L(v) = ∏_{w ∣ v} 𝒪_wˣ` are `Gal(L/K)`-submodules of
`J_L`, coinduced from the local Galois modules `L_wˣ` and `𝒪_wˣ` of a chosen `w ∣ v` (NSW VIII §1:
`I_K(𝔭) = Ind_G^{G_𝔭}(K_𝔭ˣ)`); so by Shapiro `Ĥ^q(G, J_L(v)) ≅ Ĥ^q(Gal(L_w/K_v), L_wˣ)`, and
`U_L(v)` is cohomologically trivial when `v` is unramified in `L` (NSW (7.1.2)(i)).

## Main definitions

* `IsGlobalField.IdeleGroup.localFactorRep`, `IsGlobalField.IdeleGroup.localUnitsRep`: `J_L(v)`,
  `U_L(v)` as `Rep ℤ Gal(L/K)`.
* `IsGlobalField.IdeleGroup.localFactorRepIsoCoind`,
  `IsGlobalField.IdeleGroup.localUnitsRepIsoCoind`: local factors are coinduced.
* `IsGlobalField.IdeleGroup.groupCohomologyLocalFactorIso`,
  `IsGlobalField.IdeleGroup.tateCohomologyLocalFactorIso`: Shapiro for local factors.

## Main statements

* `IsGlobalField.IdeleGroup.tateTrivial_localUnitsRep_of_isUnramifiedIn`.

## Implementation notes

This file formalises the local-factor part of blueprint chapter `chap:idele-cohomology` (nodes
`def:local-factor-rep`, `thm:local-factor-induced`, `thm:local-factor-shapiro`,
`thm:local-units-unramified-trivial`). The local factors are the subgroups of idèles concentrated
at the places over `v`. Deviation from NSW's formulation: the coinduction is along the injective
restriction `Gal(L_w/K_v) → Gal(L/K)` (`IsGlobalField.Place.restrictGal`, image `G_w`) rather than
along `G_w ↪ Gal(L/K)` after identifying `G_w ≅ Gal(L_w/K_v)`; the two modules are isomorphic.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1
  (before (8.1.2)), (7.1.2)

## Tags

idèle group, local factor, coinduced module, Shapiro's lemma, cohomologically trivial
-/

@[expose] public noncomputable section

open CategoryTheory

namespace IsGlobalField.IdeleGroup

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The idèles concentrated at the places over `v`: `J_L(v) = ∏_{w ∣ v} L_wˣ ≤ J_L`. -/
def localFactor [FiniteDimensional K L] (v : Place K) : Subgroup (IdeleGroup L) :=
  ⨅ (w : Place L) (_ : w.comap K ≠ v), (⊥ : Subgroup (w.completion)ˣ).comap (component L w)

/-- The unit idèles concentrated at the places over `v`: `U_L(v) = ∏_{w ∣ v} 𝒪_wˣ ≤ J_L`. -/
def localUnits [FiniteDimensional K L] (v : Place K) : Subgroup (IdeleGroup L) :=
  localFactor K L v ⊓
    ⨅ (w : Place L) (_ : w.comap K = v), (w.integers.toSubmonoid.units).comap (component L w)

/-- The local factor `J_L(v) = ∏_{w ∣ v} L_wˣ` as a `Gal(L/K)`-representation (a submodule of
`J_L`). (NSW VIII §1: `I_K(𝔭)`.) -/
-- blueprint: def:local-factor-rep
def localFactorRep [FiniteDimensional K L] (v : Place K) : Rep ℤ Gal(L/K) :=
  letI : MulDistribMulAction Gal(L/K) (localFactor K L v) :=
    { smul := fun σ x => ⟨σ • (x : IdeleGroup L), sorry⟩
      one_smul := sorry
      mul_smul := sorry
      smul_mul := sorry
      smul_one := sorry }
  Rep.ofMulDistribMulAction Gal(L/K) (localFactor K L v)

/-- The local units `U_L(v) = ∏_{w ∣ v} 𝒪_wˣ` as a `Gal(L/K)`-representation (`U_L(v) = J_L(v)` for
infinite `v`). (NSW VIII §1: `U_K(𝔭)`.) -/
-- blueprint: def:local-factor-rep
def localUnitsRep [FiniteDimensional K L] (v : Place K) : Rep ℤ Gal(L/K) :=
  letI : MulDistribMulAction Gal(L/K) (localUnits K L v) :=
    { smul := fun σ x => ⟨σ • (x : IdeleGroup L), sorry⟩
      one_smul := sorry
      mul_smul := sorry
      smul_mul := sorry
      smul_one := sorry }
  Rep.ofMulDistribMulAction Gal(L/K) (localUnits K L v)

/-- **Local factors are coinduced**: `J_L(v) ≅ Coind (L_wˣ)` for the chosen place `w = over L v`,
coinduced along the restriction `Gal(L_w/K_v) → Gal(L/K)` (orbit–stabiliser
`G / G_w ≅ {w' ∣ v}`). (NSW VIII §1: `I_K(𝔭) = Ind_G^{G_𝔭}(K_𝔭ˣ)`; hard node 2 (a).) -/
-- blueprint: thm:local-factor-induced
def localFactorRepIsoCoind [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) :
    localFactorRep K L v ≅
      Rep.coind (Place.restrictGal v (Place.over L v))
        (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) :=
  sorry

/-- **Local units are coinduced**: for a finite place `w` of `L` over `v = w|_K`,
`U_L(v) ≅ Coind (𝒪_wˣ)` along the restriction `Gal(L_w/K_v) → Gal(L/K)`. -/
-- blueprint: thm:local-factor-induced
def localUnitsRepIsoCoind [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (w : FinitePlace L) :
    localUnitsRep K L (Sum.inl (w.comap K)) ≅
      Rep.coind ((Place.decompositionGroup K (Sum.inl w)).subtype.comp
          (FinitePlace.restrictDecompositionGroup K w))
        (LocalField.integerUnitsRep (w.comap K).completion w.completion) :=
  sorry

/-- **Shapiro for local factors**: `H^q(G, J_L(v)) ≅ H^q(Gal(L_w/K_v), L_wˣ)` for `q ≥ 0` (`w` the
chosen place over `v`). (NSW VIII §1 before (8.1.2).) -/
-- blueprint: thm:local-factor-shapiro
def groupCohomologyLocalFactorIso [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (n : ℕ) :
    groupCohomology (localFactorRep K L v) n ≅
      groupCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n :=
  sorry

/-- **Shapiro for local factors**, Tate cohomology: `Ĥ^q(G, J_L(v)) ≅ Ĥ^q(Gal(L_w/K_v), L_wˣ)` for
`q ∈ ℤ`. -/
-- blueprint: thm:local-factor-shapiro
def tateCohomologyLocalFactorIso [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (n : ℤ) :
    tateCohomology (localFactorRep K L v) n ≅
      tateCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n :=
  sorry

/-- **Unramified local units are cohomologically trivial**: if the finite place `v` is unramified
in `L`, then `U_L(v)` is cohomologically trivial. (NSW VIII §1 before (8.1.2), by (7.1.2)(i).) -/
-- blueprint: thm:local-units-unramified-trivial
theorem tateTrivial_localUnitsRep_of_isUnramifiedIn [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (v : FinitePlace K) (hv : v.IsUnramifiedIn L) :
    groupCohomology.TateTrivial (localUnitsRep K L (Sum.inl v)) :=
  sorry

end IsGlobalField.IdeleGroup
