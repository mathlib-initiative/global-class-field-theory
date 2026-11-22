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

The subgroup axioms of `congruenceSubgroup` are proved for units of `w.completion` (resp.
`v.Completion`) and applied to the components of idèles up to the definitional unfolding
`Place.completion (Sum.inl w) = w.completion`. Instance search fails on
`Place.completion (Sum.inl w)` itself (`Place K` is a `def`, so `Sum.inl w` of type
`FinitePlace K ⊕ InfinitePlace K` does not match the binder `v : Place K` of
`Place.instFieldCompletion` at instance transparency): `map_mul` rewrites the components, whose
instances come from the type of `IdeleGroup.component`, but `Units.val_mul` does not. In
`isOpen_congruenceSubgroup` the continuity of `α ↦ α_v - 1` is taken at a variable place
`v : Place K`, where `ContinuousSub` comes from the topological ring `Place.completion v`: at
`w.completion` itself, instance search would find it through Mathlib's normed-field structure on
`adicCompletion` (`NumberField.HeightOneSpectrum.instNormedFieldValuedAdicCompletion`), i.e. through
`IsGlobalField.FinitePlace.instHasFiniteQuotients`, which is not proved yet.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.3.14)

## Tags

congruence subgroup, modulus, ray class group, idèle class group
-/

@[expose] public noncomputable section

open NumberField IsDedekindDomain
open scoped nonZeroDivisors Topology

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
      -- Each step is proved for units of `w.completion` and applied to the components up to the
      -- unfolding `Place.completion (Sum.inl w) = w.completion` (see the implementation notes).
      one_mem' := by
        refine ⟨fun P ↦ ⟨?_, Or.inl ?_⟩, fun v _ ↦ ?_⟩ <;> rw [map_one]
        · exact one_mem _
        · have h (γ : WithZero (Multiplicative ℤ)) : Valued.v
              (((1 : ((P.toFinitePlace K).completion)ˣ) : (P.toFinitePlace K).completion) - 1) ≤
                γ := by
            rw [Units.val_one, sub_self, map_zero]
            exact zero_le
          exact h _
        · have h : 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal v.property
              ((1 : (v.val.Completion)ˣ) : v.val.Completion) := by
            rw [Units.val_one, map_one]
            exact one_pos
          exact h
      mul_mem' := by
        intro a b ha hb
        refine ⟨fun P ↦ ⟨?_, ?_⟩, fun v hv ↦ ?_⟩ <;> rw [map_mul]
        · exact mul_mem (ha.1 P).1 (hb.1 P).1
        · -- `v(xy - 1) = v(x (y - 1) + (x - 1)) ≤ max (v(x) v(y - 1)) (v(x - 1))`, and `v(x) ≤ 1`
          have h (u u' : ((P.toFinitePlace K).completion)ˣ)
              (hu : u ∈ (P.toFinitePlace K).integers.toSubring.toSubmonoid.units)
              {γ : WithZero (Multiplicative ℤ)}
              (h1 : Valued.v ((u : (P.toFinitePlace K).completion) - 1) ≤ γ)
              (h2 : Valued.v ((u' : (P.toFinitePlace K).completion) - 1) ≤ γ) :
              Valued.v (((u * u' : ((P.toFinitePlace K).completion)ˣ) :
                (P.toFinitePlace K).completion) - 1) ≤ γ := by
            rw [Units.val_mul, ← sub_add_sub_cancel _ (u : (P.toFinitePlace K).completion),
              ← mul_sub_one]
            refine Valuation.map_add_le _ ?_ h1
            rw [Valuation.map_mul]
            exact (mul_le_mul' ((Submonoid.mem_units_iff _ _).1 hu).1 h2).trans_eq (one_mul _)
          rcases (ha.1 P).2 with ha' | h0
          · exact (hb.1 P).2.imp (h _ _ (ha.1 P).1 ha') id
          · exact Or.inr h0
        · have h (u u' : (v.val.Completion)ˣ)
              (h1 : 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal v.property u)
              (h2 : 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal v.property u') :
              0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal v.property
                ((u * u' : (v.val.Completion)ˣ) : v.val.Completion) := by
            rw [Units.val_mul, map_mul]
            exact mul_pos h1 h2
          exact h _ _ (ha.2 v hv) (hb.2 v hv)
      inv_mem' := by
        intro a ha
        refine ⟨fun P ↦ ⟨?_, ?_⟩, fun v hv ↦ ?_⟩ <;> rw [map_inv]
        · exact inv_mem (ha.1 P).1
        · -- `v(x⁻¹ - 1) = v(-(x⁻¹ (x - 1))) = v(x⁻¹) v(x - 1)`, and `v(x⁻¹) ≤ 1`
          have h (u : ((P.toFinitePlace K).completion)ˣ)
              (hu : u ∈ (P.toFinitePlace K).integers.toSubring.toSubmonoid.units)
              {γ : WithZero (Multiplicative ℤ)}
              (h1 : Valued.v ((u : (P.toFinitePlace K).completion) - 1) ≤ γ) :
              Valued.v (((u⁻¹ : ((P.toFinitePlace K).completion)ˣ) :
                (P.toFinitePlace K).completion) - 1) ≤ γ := by
            rw [← neg_sub, ← Units.inv_mul u, ← mul_sub_one, Valuation.map_neg, Valuation.map_mul]
            exact (mul_le_mul' ((Submonoid.mem_units_iff _ _).1 hu).2 h1).trans_eq (one_mul _)
          exact (ha.1 P).2.imp (h _ (ha.1 P).1) id
        · have h (u : (v.val.Completion)ˣ)
              (h1 : 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal v.property u) :
              0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal v.property
                ((u⁻¹ : (v.val.Completion)ˣ) : v.val.Completion) := by
            rw [Units.val_inv_eq_inv_val, map_inv₀]
            exact inv_pos.2 h1
          exact h _ (ha.2 v hv) }

/-- `C_K^𝔪` is open in `C_K` (NSW (8.3.14) proof). The quotient map `J_K → C_K` is open, and the
subgroup of idèles defining `C_K^𝔪` is open, being a neighbourhood of `1`: near `1` an idèle is a
unit at every finite place (the `∅`-idèles `J_{K,∅}` are open, `IdeleGroup.isOpen_sIdeles`), and the
remaining conditions are finitely many open ones — `v(α_v - 1) ≤ q_v^{-n_v}` at the primes `v ∣ 𝔪_f`
(a closed ball of the valued field `K_v` is open), and `α_v > 0` at the real places of `𝔪_∞`. -/
-- blueprint: def:congruence-subgroup
theorem isOpen_congruenceSubgroup (𝔪 : Modulus K) :
    IsOpen (𝔪.congruenceSubgroup : Set (IsGlobalField.IdeleClassGroup K)) := by
  classical
  let f (w : IsGlobalField.FinitePlace K) : IsGlobalField.IdeleGroup K →* (w.completion)ˣ :=
    IsGlobalField.IdeleGroup.component K (Sum.inl w)
  let g (w : InfinitePlace K) : IsGlobalField.IdeleGroup K →* (w.Completion)ˣ :=
    IsGlobalField.IdeleGroup.component K (Sum.inr w)
  have hev (v : IsGlobalField.Place K) :
      Continuous fun α : IsGlobalField.IdeleGroup K ↦ (α : IsGlobalField.AdeleRing K) v :=
    (RestrictedProduct.continuous_eval v).comp Units.continuous_val
  -- stated at a variable place, so that `ContinuousSub` comes from `Place.completion`'s
  -- topological ring structure
  have hsub (v : IsGlobalField.Place K) :
      Continuous fun α : IsGlobalField.IdeleGroup K ↦ (α : IsGlobalField.AdeleRing K) v - 1 :=
    (hev v).sub continuous_const
  have hf (w : IsGlobalField.FinitePlace K) : Continuous fun α ↦ (f w α : w.completion) - 1 :=
    hsub (Sum.inl w)
  have hg (w : InfinitePlace K) : Continuous fun α ↦ (g w α : w.Completion) :=
    hev (Sum.inr w)
  rw [congruenceSubgroup, Subgroup.coe_map, QuotientGroup.coe_mk']
  refine QuotientGroup.isOpenMap_coe _ (Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_)
  -- units at every finite place: the `∅`-idèles
  have hS : (IsGlobalField.IdeleGroup.sIdeles K ∅ : Set (IsGlobalField.IdeleGroup K)) ∈ 𝓝 1 :=
    (IsGlobalField.IdeleGroup.isOpen_sIdeles K ∅).mem_nhds (one_mem _)
  -- the congruence conditions at the finitely many primes dividing `𝔪_f`
  have hfin : ∀ᶠ α in 𝓝 (1 : IsGlobalField.IdeleGroup K),
      ∀ P ∈ {P : HeightOneSpectrum (𝓞 K) | P.asIdeal ∣ 𝔪.finite},
        Valued.v ((f (P.toFinitePlace K) α : (P.toFinitePlace K).completion) - 1) ≤
          ((Multiplicative.ofAdd
            (-((Associates.mk P.asIdeal).count (Associates.mk 𝔪.finite).factors : ℤ)) :
            Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
    refine (Filter.eventually_all_finite (Ideal.finite_factors 𝔪.finite_ne_bot)).2 fun P _ ↦ ?_
    obtain ⟨y, hy⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective K
      (P.toFinitePlace K).toHeightOneSpectrum
      ((Multiplicative.ofAdd
        (-((Associates.mk P.asIdeal).count (Associates.mk 𝔪.finite).factors : ℤ)) :
        Multiplicative ℤ) : WithZero (Multiplicative ℤ))
    have hball : IsOpen {x : (P.toFinitePlace K).completion | Valued.v x ≤ Valued.v y} := by
      have := Valued.isOpen_closedBall (P.toFinitePlace K).completion
        (r := Valued.v.restrict y)
        (by rw [Ne, Valuation.restrict_eq_zero_iff, hy]; exact WithZero.coe_ne_zero)
      simpa only [Valuation.restrict_le_iff] using this
    rw [← hy]
    refine (hball.preimage (hf (P.toFinitePlace K))).mem_nhds ?_
    simp
  -- positivity at the real places of `𝔪_∞`
  have hinf : ∀ᶠ α in 𝓝 (1 : IsGlobalField.IdeleGroup K), ∀ v ∈ 𝔪.infinite,
      0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal v.property
        (g v.val α : v.val.Completion) := by
    refine (Filter.eventually_all_finset _).2 fun v _ ↦ ?_
    refine Filter.Tendsto.eventually_const_lt one_pos ?_
    exact ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
      v.property).continuous.comp (hg v.val)).tendsto' 1 1 (by simp)
  filter_upwards [hS, hfin, hinf] with α h1 h2 h3
  refine ⟨fun P ↦ ⟨?_, ?_⟩, h3⟩
  · exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 h1 (Sum.inl (P.toFinitePlace K)))
      (Finset.notMem_empty _)
  · by_cases hP : P.asIdeal ∣ 𝔪.finite
    · exact Or.inl (h2 P hP)
    · exact Or.inr (not_ne_iff.1
        (mt (Associates.count_ne_zero_iff_dvd 𝔪.finite_ne_bot P.irreducible).1 hP))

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
