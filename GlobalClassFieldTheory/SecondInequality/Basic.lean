/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.SecondInequality.Chevalley
public import GlobalClassFieldTheory.SecondInequality.ArtinSchreier

/-!
# The second inequality and the class field axiom

For every cyclic extension `L / K` of global fields of degree `n`, `[C_K : N_{L/K} C_L] ≤ n`: the
Kummer case (`μ_p ⊆ K`, prime degree `p ≠ char K`) and the Artin–Schreier case (`p = char K`)
extend to all cyclic extensions by base change to `K(μ_p)` (degree prime to `p`) and by induction
along a composition series. With the first inequality this is NSW's class field axiom (8.1.1):
`#Ĥ⁰(G, C_L) = [C_K : N C_L] = n`, `Ĥ^{-1}(G, C_L) = 0`, hence `H¹(G, C_L) = 0` and
`#H²(G, C_L) = n`.

## Main definitions

* `IsGlobalField.IdeleClassGroup.galRepResIso`: `C_L` restricted to `Gal(L/K') ≤ Gal(L/K)` is the
  `Gal(L/K')`-module `C_L`.

## Main statements

* `IsGlobalField.IdeleClassGroup.norm_map_eq_prod_smul`: `C_{K'} → C_K → C_L` is `x ↦ ∏_σ σ x`.
* `IsGlobalField.IdeleClassGroup.index_norm_le_of_isCyclic_prime`,
  `IsGlobalField.IdeleClassGroup.index_norm_le_of_isCyclic`: the second inequality.
* `IsGlobalField.IdeleClassGroup.index_norm_eq_finrank_of_isCyclic`,
  `IsGlobalField.IdeleClassGroup.isZero_groupCohomology_one_of_isCyclic`,
  `IsGlobalField.IdeleClassGroup.natCard_groupCohomology_two_of_isCyclic`: the class field axiom.

## Implementation notes

This file formalises the nodes `thm:idele-class-base-change`, `thm:second-inequality-reduction` and
`thm:second-inequality` of blueprint chapter `chap:second-inequality`. The corestriction in degree
`0` is stated with a left transversal of `Gal(L/K') ≤ Gal(L/K)` (`Subgroup.IsComplement`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1,
  (8.1.1); the proof of (8.1.1) is not in NSW

## Tags

second inequality, class field axiom, idèle class group, norm index
-/

@[expose] public noncomputable section

open CategoryTheory

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- **Base change for idèle classes**: for `K ⊆ K' ⊆ L`, the restriction of the `Gal(L/K)`-module
`C_L` along `Gal(L/K') ≤ Gal(L/K)` is the `Gal(L/K')`-module `C_L` (the identity of `C_L`: the
Galois action on `J_L` does not depend on the base). (NSW VIII §1.) -/
-- blueprint: thm:idele-class-base-change
def IdeleClassGroup.galRepResIso (K' : Type) [Field K'] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] [IsGlobalField L] :
    Rep.res (AlgEquiv.restrictScalarsHom K : Gal(L/K') →* Gal(L/K))
        (IdeleClassGroup.galRep K L) ≅
      IdeleClassGroup.galRep K' L :=
  Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℤ _) sorry)

/-- **Corestriction in degree `0`**: for `K ⊆ K' ⊆ L` with `L / K` Galois and a left transversal
`T` of `Gal(L/K') ≤ Gal(L/K)`, the composite `C_{K'} → C_K → C_L` of the norm and the transition
map is `x ↦ ∏_{σ ∈ T} σ x`. (NSW VIII §1.) -/
-- blueprint: thm:idele-class-base-change
theorem IdeleClassGroup.norm_map_eq_prod_smul (K' : Type) [Field K'] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] [IsGlobalField K] [IsGlobalField K'] [IsGlobalField L]
    [FiniteDimensional K K'] [FiniteDimensional K' L] [FiniteDimensional K L] [IsGalois K L]
    (T : Finset Gal(L/K))
    (hT : Subgroup.IsComplement (T : Set Gal(L/K))
      (AlgEquiv.restrictScalarsHom K : Gal(L/K') →* Gal(L/K)).range)
    (x : IdeleClassGroup K') :
    IdeleClassGroup.map K L (IdeleClassGroup.norm K K' x) =
      ∏ σ ∈ T, σ • IdeleClassGroup.map K' L x :=
  sorry

/-- **The second inequality, prime degree**: for `L / K` cyclic of prime degree `p`,
`[C_K : N_{L/K} C_L] ≤ p` (reduction to `μ_p ⊆ K` by base change to `K(μ_p)`, and to the
Artin–Schreier case if `p = char K`). (NSW (8.1.1); proof not in NSW.) -/
-- blueprint: thm:second-inequality-reduction
theorem IdeleClassGroup.index_norm_le_of_isCyclic_prime [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] (p : ℕ) [Fact p.Prime]
    (hL : Module.finrank K L = p) :
    (IdeleClassGroup.norm K L).range.index ≤ p :=
  sorry

/-- **The second inequality**: for every cyclic `L / K` of degree `n`, `[C_K : N_{L/K} C_L] ≤ n`
(induction along a composition series of the cyclic group). (NSW (8.1.1); proof not in NSW.) -/
-- blueprint: thm:second-inequality-reduction
theorem IdeleClassGroup.index_norm_le_of_isCyclic [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    (IdeleClassGroup.norm K L).range.index ≤ Module.finrank K L :=
  sorry

/-- **The class field axiom**, degree `0`: for `L / K` cyclic of degree `n`,
`[C_K : N_{L/K} C_L] = #Ĥ⁰(G, C_L) = n`. (NSW (8.1.1); proof not in NSW.) -/
-- blueprint: thm:second-inequality
theorem IdeleClassGroup.index_norm_eq_finrank_of_isCyclic [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    (IdeleClassGroup.norm K L).range.index = Module.finrank K L :=
  sorry

/-- **The class field axiom**, degree `1`: for `L / K` cyclic, `H¹(G, C_L) = 0`
(`Ĥ^{-1}(G, C_L) = 0` by the Herbrand quotient, and periodicity). -/
-- blueprint: thm:second-inequality
theorem IdeleClassGroup.isZero_groupCohomology_one_of_isCyclic [IsGlobalField K]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    Limits.IsZero (groupCohomology (IdeleClassGroup.galRep K L) 1) :=
  sorry

/-- **The class field axiom**, degree `2`: for `L / K` cyclic of degree `n`, `#H²(G, C_L) = n`. -/
-- blueprint: thm:second-inequality
theorem IdeleClassGroup.natCard_groupCohomology_two_of_isCyclic [IsGlobalField K]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    Nat.card (groupCohomology (IdeleClassGroup.galRep K L) 2) = Module.finrank K L :=
  sorry

end IsGlobalField
