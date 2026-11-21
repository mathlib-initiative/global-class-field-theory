/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.IdealTheoretic.CongruenceSubgroup

/-!
# Conductors of abelian extensions

For a finite abelian extension `L / K` of number fields, the conductor `𝔣(L/K)` is the smallest
modulus `𝔪` with `C_K^𝔪 ≤ N_{L/K} C_L`; a finite place divides it iff it ramifies in `L`, and a real
place belongs to it iff it becomes complex in `L`.

## Main definitions

* `NumberField.conductor`: `𝔣(L/K)`.

## Main statements

* `NumberField.congruenceSubgroup_conductor_le_range_norm`: the defining property.
* `NumberField.dvd_conductor_iff_isRamified`: the conductor detects ramification.

## Implementation notes

This file formalises the nodes `def:conductor` and `thm:conductor-ramified` of blueprint chapter
`chap:ideal-theoretic` (not in NSW; NSW VIII §3 cites the local theory). The conductor is
`sorry`-valued data pinned by `congruenceSubgroup_conductor_le_range_norm` (it is the least modulus
with that property, for divisibility of moduli).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §3

## Tags

conductor, modulus, ramification, abelian extension
-/

@[expose] public noncomputable section

open NumberField IsDedekindDomain

namespace NumberField

/-- The **conductor** `𝔣(L/K)` of a finite abelian extension of number fields: the smallest modulus
`𝔪` with `C_K^𝔪 ≤ N_{L/K} C_L`. Pinned by `congruenceSubgroup_conductor_le_range_norm`. -/
-- blueprint: def:conductor
def conductor (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] : Modulus K :=
  sorry

/-- `C_K^{𝔣(L/K)} ≤ N_{L/K} C_L`, and `𝔣(L/K)` divides every modulus `𝔪` with
`C_K^𝔪 ≤ N_{L/K} C_L`. -/
-- blueprint: def:conductor
theorem congruenceSubgroup_conductor_le_range_norm (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] :
    (conductor K L).congruenceSubgroup ≤ (IsGlobalField.IdeleClassGroup.norm K L).range ∧
      ∀ 𝔪 : Modulus K, 𝔪.congruenceSubgroup ≤ (IsGlobalField.IdeleClassGroup.norm K L).range →
        (conductor K L).finite ∣ 𝔪.finite ∧ (conductor K L).infinite ⊆ 𝔪.infinite :=
  sorry

/-- **The conductor detects ramification**: a finite place divides `𝔣(L/K)` iff it ramifies in `L`,
and a real place lies in `𝔣_∞` iff it becomes complex in `L`. (NSW VIII §3, citing the local
theory.) -/
-- blueprint: thm:conductor-ramified
theorem dvd_conductor_iff_isRamified (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] :
    (∀ P : HeightOneSpectrum (𝓞 K),
      P.asIdeal ∣ (conductor K L).finite ↔ ¬ (P.toFinitePlace K).IsUnramifiedIn L) ∧
    ∀ v : {v : InfinitePlace K // v.IsReal}, v ∈ (conductor K L).infinite ↔
      ∃ w : InfinitePlace L, w.comap (algebraMap K L) = v.val ∧ w.IsComplex :=
  sorry

end NumberField
