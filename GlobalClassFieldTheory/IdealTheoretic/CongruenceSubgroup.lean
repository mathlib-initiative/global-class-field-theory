/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.IdealTheoretic.Modulus
public import GlobalClassFieldTheory.Reciprocity.NormGroups

/-!
# Congruence subgroups of the idèle class group

For a modulus `𝔪` of a number field `K`, the congruence subgroup `C_K^𝔪 ≤ C_K` is the image of
`∏_{v ∣ 𝔪_f} U_v^{(n_v)} × ∏_{v ∈ 𝔪_∞} ℝ_{>0} × ∏_{v ∤ 𝔪} 𝒪_vˣ` (all of `K_vˣ` at the other
archimedean places); it is open, every open subgroup of finite index of `C_K` contains some
`C_K^𝔪`, and `C_K / C_K^𝔪 ≅ Cl_𝔪`, a uniformiser at `v ∤ 𝔪` going to the class of the prime of `v`
(NSW (8.3.14) proof).

## Main definitions

* `NumberField.Modulus.congruenceSubgroup`: `C_K^𝔪`.
* `NumberField.Modulus.quotientCongruenceSubgroupEquivRayClassGroup`: `C_K / C_K^𝔪 ≃* Cl_𝔪`.

## Main statements

* `NumberField.Modulus.isOpen_congruenceSubgroup`,
  `NumberField.Modulus.exists_congruenceSubgroup_le`.
* `NumberField.Modulus.quotientCongruenceSubgroupEquivRayClassGroup_uniformizer`.

## Implementation notes

This file formalises the nodes `def:congruence-subgroup`, `thm:congruence-subgroups-basis` and
`thm:idele-class-ray-class` of blueprint chapter `chap:ideal-theoretic`. The finite places of `K`
are the `toFinitePlace P` for the height-one primes `P` of `𝓞 K` (`NumberField.finitePlaceEquiv`);
`n_P` is the exponent of `P` in `𝔪_f`, and `U_v^{(n)} = {u ∈ 𝒪_vˣ : v(u - 1) ≥ n}`. The isomorphism
`C_K / C_K^𝔪 ≃* Cl_𝔪` is `sorry`-valued data pinned by its values on uniformisers, which generate.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.3.14)

## Tags

congruence subgroup, modulus, ray class group, idèle class group
-/

@[expose] public noncomputable section

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace NumberField.Modulus

variable {K : Type} [Field K] [NumberField K]

open Classical in
/-- The **congruence subgroup** `C_K^𝔪 ≤ C_K`: the image of the idèles `α` with `α_v ∈ U_v^{(n_v)}`
at the finite places (`n_v` the exponent of `v` in `𝔪_f`, `U_v^{(0)} = 𝒪_vˣ`) and `α_v > 0` at the
real places of `𝔪_∞`. (NSW (8.3.14) proof: `U_k`.) -/
-- blueprint: def:congruence-subgroup
def congruenceSubgroup (𝔪 : Modulus K) : Subgroup (IsGlobalField.IdeleClassGroup K) :=
  Subgroup.map (QuotientGroup.mk' (IsGlobalField.IdeleGroup.principalSubgroup K))
    { carrier := {α | (∀ P : HeightOneSpectrum (𝓞 K),
          (show ((P.toFinitePlace K).completion)ˣ from
              IsGlobalField.IdeleGroup.component K (Sum.inl (P.toFinitePlace K)) α) ∈
            (P.toFinitePlace K).integers.toSubring.toSubmonoid.units ∧
          (Valued.v ((show (P.toFinitePlace K).completion from
              (IsGlobalField.IdeleGroup.component K (Sum.inl (P.toFinitePlace K)) α :
                IsGlobalField.Place.completion (Sum.inl (P.toFinitePlace K)))) - 1) ≤
            ((Multiplicative.ofAdd
              (-((Associates.mk P.asIdeal).count (Associates.mk 𝔪.finite).factors : ℤ)) :
              Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ∨
          (Associates.mk P.asIdeal).count (Associates.mk 𝔪.finite).factors = 0)) ∧
        ∀ v ∈ 𝔪.infinite, 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal v.property
          (show v.val.Completion from (IsGlobalField.IdeleGroup.component K (Sum.inr v.val) α :
            IsGlobalField.Place.completion (Sum.inr v.val)))}
      one_mem' := sorry
      mul_mem' := sorry
      inv_mem' := sorry }

/-- `C_K^𝔪` is open in `C_K`. -/
-- blueprint: def:congruence-subgroup
theorem isOpen_congruenceSubgroup (𝔪 : Modulus K) :
    IsOpen (𝔪.congruenceSubgroup : Set (IsGlobalField.IdeleClassGroup K)) :=
  sorry

/-- **Congruence subgroups are cofinal**: every open subgroup of finite index of `C_K` contains some
`C_K^𝔪`. (NSW (8.3.14) proof.) -/
-- blueprint: thm:congruence-subgroups-basis
theorem exists_congruenceSubgroup_le (H : Subgroup (IsGlobalField.IdeleClassGroup K))
    (hH : IsOpen (H : Set (IsGlobalField.IdeleClassGroup K))) (hfin : H.FiniteIndex) :
    ∃ 𝔪 : Modulus K, 𝔪.congruenceSubgroup ≤ H :=
  sorry

/-- **Idèle classes and ray classes**: `C_K / C_K^𝔪 ≃* Cl_𝔪`, sending the class of a uniformiser at
`v ∤ 𝔪` to the class of the prime of `v` (weak approximation). Pinned by
`quotientCongruenceSubgroupEquivRayClassGroup_uniformizer`. (NSW (8.3.14) proof.) -/
-- blueprint: thm:idele-class-ray-class
def quotientCongruenceSubgroupEquivRayClassGroup (𝔪 : Modulus K) :
    IsGlobalField.IdeleClassGroup K ⧸ 𝔪.congruenceSubgroup ≃* RayClassGroup 𝔪 :=
  sorry

/-- The isomorphism `C_K / C_K^𝔪 ≃* Cl_𝔪` sends the class of a uniformiser `π` at a prime `P ∤ 𝔪_f`
to the ray class of `P`. -/
-- blueprint: thm:idele-class-ray-class
theorem quotientCongruenceSubgroupEquivRayClassGroup_uniformizer (𝔪 : Modulus K)
    (P : HeightOneSpectrum (𝓞 K)) (hP : ¬ P.asIdeal ∣ 𝔪.finite)
    (π : ((P.toFinitePlace K).completion)ˣ)
    (hπ : LocalField.addVal (P.toFinitePlace K).completion (Additive.ofMul π) = 1)
    (I : 𝔪.idealsCoprime) (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (P.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) :
    quotientCongruenceSubgroupEquivRayClassGroup 𝔪
        (QuotientGroup.mk
          (IsGlobalField.IdeleClassGroup.ofCompletion K (Sum.inl (P.toFinitePlace K)) π)) =
      (QuotientGroup.mk I : RayClassGroup 𝔪) :=
  sorry

end NumberField.Modulus
