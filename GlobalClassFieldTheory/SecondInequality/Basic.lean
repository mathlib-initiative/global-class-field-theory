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

None: this file only states theorems.

## Main statements

* `IsGlobalField.IdeleClassGroup.index_norm_le_of_isCyclic_prime`,
  `IsGlobalField.IdeleClassGroup.index_norm_le_of_isCyclic`: the second inequality.
* `IsGlobalField.IdeleClassGroup.index_norm_eq_finrank_of_isCyclic`,
  `IsGlobalField.IdeleClassGroup.isZero_groupCohomology_one_of_isCyclic`,
  `IsGlobalField.IdeleClassGroup.natCard_groupCohomology_two_of_isCyclic`: the class field axiom.

## Implementation notes

This file formalises the nodes `thm:second-inequality-reduction` and `thm:second-inequality` of
blueprint chapter `chap:second-inequality`. The base change for idèle classes that the reduction
steps use (`thm:idele-class-base-change`: the restriction of `C_L` to `Gal(L/K') ≤ Gal(L/K)` and
the corestriction in degree `0`) was first proved in this file and lives in
`GlobalClassFieldTheory.IdeleCohomology.BaseChange`, upstream of
`GlobalClassFieldTheory.FirstInequality.Basic`, whose norm-index form of the first inequality needs
the corestriction formula too; it reaches this file through
`GlobalClassFieldTheory.FirstInequality.Basic`.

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
