/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.SIdeles
public import GlobalClassFieldTheory.Foundations.WeakApproximation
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
* `IsGlobalField.IdeleGroup.toFractionalIdeal`: the fractional ideal `∏_P P^{v_P(α_P)}` of an
  idèle, a homomorphism `J_K →* I_K` (with `IsGlobalField.IdeleGroup.ordAt`: `v_P(α_P)`, and the
  components `IsGlobalField.IdeleGroup.finiteComponent`,
  `IsGlobalField.IdeleGroup.infiniteComponent` at finite and infinite places).
* `NumberField.Modulus.rayIdeles`: `J^𝔪`, the idèles `α` with `α_P ∈ U_P^{(n_P)}` at `P ∣ 𝔪_f` and
  `α_v > 0` at `v ∈ 𝔪_∞`.
* `NumberField.Modulus.quotientCongruenceSubgroupEquivRayClassGroup`: `C_K / C_K^𝔪 ≃* Cl_𝔪`.

## Main statements

* `NumberField.Modulus.isOpen_congruenceSubgroup`,
  `NumberField.Modulus.exists_congruenceSubgroup_le`.
* `NumberField.Modulus.congruenceSubgroup_eq_map`: `C_K^𝔪` is the image of `J^𝔪 ∩ J_{K,∅}`.
* `NumberField.Modulus.unitEmbedding_mem_rayIdeles_iff`: `Kˣ ∩ J^𝔪 = K_{𝔪,1}`.
* `NumberField.Modulus.exists_unitEmbedding_mul_mem_rayIdeles`: `J_K = Kˣ J^𝔪` (weak approximation).
* `IsGlobalField.IdeleGroup.toFractionalIdeal_unitEmbedding`,
  `IsGlobalField.IdeleGroup.toFractionalIdeal_eq_one_iff`: `J_K → I_K` sends `a ∈ Kˣ` to `(a)` and
  has kernel `J_{K,∅}`.
* `NumberField.Modulus.quotientCongruenceSubgroupEquivRayClassGroup_uniformizer`.
* `LocalField.addVal_eq_neg_log`: local-cft's normalised valuation of `K_P` is `-log` of Mathlib's
  valuation `Valued.v`.

## Implementation notes

This file formalises the nodes `def:congruence-subgroup`, `thm:congruence-subgroups-basis` and
`thm:idele-class-ray-class` of blueprint chapter `chap:ideal-theoretic`. The finite places of `K`
are the `toFinitePlace P` for the height-one primes `P` of `𝓞 K` (`NumberField.finitePlaceEquiv`);
`n_P` is the exponent of `P` in `𝔪_f`, and `U_v^{(n)} = {u ∈ 𝒪_vˣ : v(u - 1) ≥ n}`.

The isomorphism `C_K / C_K^𝔪 ≃* Cl_𝔪` is built as in the proof of NSW (8.3.14): the maps
`J^𝔪 → C_K / C_K^𝔪` and `J^𝔪 → Cl_𝔪`, `α ↦ [∏_P P^{v_P(α_P)}]`, are surjective (weak approximation,
resp. uniformisers) with the same kernel `(J^𝔪 ∩ J_{K,∅}) K_{𝔪,1}`, so the class of `α ∈ J^𝔪` goes
to the ray class of its fractional ideal. The fractional ideal `∏_P P^{v_P(α_P)}` is a `finprod`;
equalities of fractional ideals are checked on valuations (`FractionalIdeal.eq_of_count_eq`), the
valuation of a principal fractional ideal being the `P`-adic valuation
(`FractionalIdeal.count_spanSingleton_eq_neg_log_valuation`).

The subgroup axioms of `congruenceSubgroup` are proved for units of `w.completion` (resp.
`v.Completion`) and applied to the components of idèles up to the definitional unfolding
`Place.completion (Sum.inl w) = w.completion`. Instance search fails on
`Place.completion (Sum.inl w)` itself (`Place K` is a `def`, so `Sum.inl w` of type
`FinitePlace K ⊕ InfinitePlace K` does not match the binder `v : Place K` of
`Place.instFieldCompletion` at instance transparency): `map_mul` rewrites the components, whose
instances come from the type of `IdeleGroup.component`, but `Units.val_mul` does not. The later
declarations avoid this through `IdeleGroup.finiteComponent` and `IdeleGroup.infiniteComponent`,
the components with their values typed in `w.completion`, resp. `w.Completion`. The continuity of
the coordinates of `∏_{v ∈ S} K_v` (in `isOpen_congruenceSubgroup` and
`exists_unitEmbedding_mul_mem_rayIdeles`) is taken at a variable place, where the topological ring
structure comes from `Place.completion`: at `w.completion` itself, instance search finds
`ContinuousMul` through local-cft's `IsNonarchimedeanLocalField.instIsTopologicalDivisionRing`, i.e.
through the gateway `HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion`, which is
`sorry`ed until the pin bump. So the isomorphism is axiom-clean; only its pin
`quotientCongruenceSubgroupEquivRayClassGroup_uniformizer`, whose statement involves local-cft's
`LocalField.addVal` at `K_P`, depends on the gateway.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.3.14)

## Tags

congruence subgroup, modulus, ray class group, idèle class group
-/

@[expose] public noncomputable section

open NumberField IsDedekindDomain
open scoped nonZeroDivisors Topology WithZero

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

end NumberField.Modulus

/-! ### Dedekind-domain arithmetic: valuations and the factorisation of ideals -/

namespace FractionalIdeal

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The valuation at `v` of the principal fractional ideal of `x ≠ 0` is the `v`-adic valuation of
`x`, written additively: `v((x)) = -log v(x)`. Writing `x = a / b` with `a, b ∈ R`, both sides are
`v((a)) - v((b))` (`count_coeIdeal`, `HeightOneSpectrum.intValuation_if_neg`). (Not in NSW;
Dedekind-domain arithmetic.) -/
-- blueprint: thm:idele-class-ray-class
theorem count_spanSingleton_eq_neg_log_valuation {x : K} (hx : x ≠ 0) :
    count K v (spanSingleton R⁰ x) = -WithZero.log (v.valuation K x) := by
  classical
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hx
  have hspan (r : R) (hr : r ≠ 0) : count K v (spanSingleton R⁰ (algebraMap R K r)) =
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors := by
    rw [← coeIdeal_span_singleton, count_coeIdeal K v (by simpa using hr)]
  have hne (r : R) (hr : r ≠ 0) : spanSingleton R⁰ (algebraMap R K r) ≠ 0 := by
    rw [spanSingleton_ne_zero_iff]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr
  rw [div_eq_mul_inv, map_mul, ← spanSingleton_inv, count_mul K v (hne a ha0)
    (inv_ne_zero (hne b hb0)), count_inv, hspan a ha0, hspan b hb0, map_mul, map_inv₀,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_if_neg _ ha0, HeightOneSpectrum.intValuation_if_neg _ hb0,
    WithZero.inv_exp, ← WithZero.exp_add, WithZero.log_exp]
  ring

variable {K} in
/-- Two nonzero fractional ideals with the same valuations at every height-one prime are equal:
both are `∏_v v^{v(I)}` (`finprod_heightOneSpectrum_factorization'`). (Not in NSW; Dedekind-domain
arithmetic.) -/
-- blueprint: thm:idele-class-ray-class
theorem eq_of_count_eq {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, count K v I = count K v J) : I = J := by
  rw [← finprod_heightOneSpectrum_factorization' K hI,
    ← finprod_heightOneSpectrum_factorization' K hJ]
  exact finprod_congr fun v ↦ by rw [h v]

end FractionalIdeal

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

open Classical in
/-- In a Dedekind domain, `z` lies in a nonzero ideal `I` iff `v(z) ≥ v(I)` at every height-one
prime `v`, in the multiplicative form `intValuation z ≤ exp (-v(I))`: `I` is the intersection of
the `v ^ v(I)` (`Ideal.iInf_maxPowDividing_eq`). (Not in NSW; Dedekind-domain arithmetic.) -/
-- blueprint: thm:idele-class-ray-class
theorem mem_iff_forall_intValuation_le {I : Ideal R} (hI : I ≠ ⊥) (z : R) :
    z ∈ I ↔ ∀ v : HeightOneSpectrum R, v.intValuation z ≤
      WithZero.exp (-((Associates.mk v.asIdeal).count (Associates.mk I).factors : ℤ)) := by
  conv_lhs => rw [← Ideal.iInf_maxPowDividing_eq hI]
  rw [Submodule.mem_iInf]
  exact forall_congr' fun v ↦ (HeightOneSpectrum.intValuation_le_pow_iff_mem v z _).symm

end IsDedekindDomain

/-! ### Components of idèles, and the fractional ideal of an idèle -/

namespace IsGlobalField

/-- A unit `u` of the completion `K_w` at a finite place lies in `𝒪_wˣ` iff `v(u) = 1`. (Not in
NSW; standard.) -/
-- blueprint: thm:idele-class-ray-class
theorem FinitePlace.mem_units_integers_iff {K : Type*} [Field K] (w : FinitePlace K)
    (u : (w.completion)ˣ) :
    u ∈ w.integers.toSubring.toSubmonoid.units ↔ Valued.v (u : w.completion) = 1 := by
  have hu : 0 < Valued.v (u : w.completion) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
    exact u.ne_zero
  rw [Submonoid.mem_units_iff, Subring.mem_toSubmonoid, Subring.mem_toSubmonoid,
    ValuationSubring.mem_toSubring, ValuationSubring.mem_toSubring,
    HeightOneSpectrum.mem_adicCompletionIntegers, HeightOneSpectrum.mem_adicCompletionIntegers,
    Units.val_inv_eq_inv_val, map_inv₀, inv_le_one₀ hu, ← le_antisymm_iff]

namespace IdeleGroup

section components

variable (K : Type*) [Field K]

/-- The component `J_K → K_wˣ`, `α ↦ α_w`, at a finite place `w`: `component K (Sum.inl w)`,
with its values typed in `w.completion` (where instance search sees the valued field `K_w`). -/
-- blueprint: thm:idele-class-ray-class
def finiteComponent (w : FinitePlace K) : IdeleGroup K →* (w.completion)ˣ :=
  component K (Sum.inl w)

/-- The component `J_K → K_wˣ`, `α ↦ α_w`, at an infinite place `w`: `component K (Sum.inr w)`,
with its values typed in `w.Completion`. -/
-- blueprint: thm:idele-class-ray-class
def infiniteComponent (w : InfinitePlace K) : IdeleGroup K →* (w.Completion)ˣ :=
  component K (Sum.inr w)

variable {K}

/-- The component at a finite place of a principal idèle `a ∈ Kˣ` is `a ∈ K_w`. -/
-- blueprint: thm:idele-class-ray-class
theorem finiteComponent_unitEmbedding [IsGlobalField K] (w : FinitePlace K) (a : Kˣ) :
    (finiteComponent K w (unitEmbedding K a) : w.completion) = algebraMap K w.completion a :=
  rfl

/-- The component at an infinite place of a principal idèle `a ∈ Kˣ` is `a ∈ K_w`. -/
-- blueprint: thm:idele-class-ray-class
theorem infiniteComponent_unitEmbedding [IsGlobalField K] (w : InfinitePlace K) (a : Kˣ) :
    (infiniteComponent K w (unitEmbedding K a) : w.Completion) = algebraMap K w.Completion a :=
  rfl

/-- The idèle `x ∈ K_wˣ` (at the finite place `w`, `1` elsewhere) has component `x` at `w`. -/
-- blueprint: thm:idele-class-ray-class
@[simp]
theorem finiteComponent_ofCompletion_self (w : FinitePlace K) (x : (w.completion)ˣ) :
    finiteComponent K w (ofCompletion K (Sum.inl w) x) = x := by
  classical
  exact Units.ext (RestrictedProduct.mulSingle_eq_same (G := Place.completion)
    (fun v : Place K ↦ v.integers) (Sum.inl w) (x : w.completion))

/-- The idèle `x ∈ K_wˣ` (at the finite place `w`, `1` elsewhere) has component `1` at every other
finite place. -/
-- blueprint: thm:idele-class-ray-class
theorem finiteComponent_ofCompletion_of_ne {w w' : FinitePlace K} (h : w' ≠ w)
    (x : (w.completion)ˣ) : finiteComponent K w' (ofCompletion K (Sum.inl w) x) = 1 := by
  classical
  exact Units.ext (RestrictedProduct.mulSingle_eq_of_ne (G := Place.completion)
    (fun v : Place K ↦ v.integers) (i := Sum.inl w) (j := Sum.inl w') (x : w.completion)
    (fun h' ↦ h (Sum.inl_injective h')))

/-- The idèle `x ∈ K_wˣ` (at the finite place `w`, `1` elsewhere) has component `1` at every
infinite place. -/
-- blueprint: thm:idele-class-ray-class
@[simp]
theorem infiniteComponent_ofCompletion_inl (w : FinitePlace K) (w' : InfinitePlace K)
    (x : (w.completion)ˣ) : infiniteComponent K w' (ofCompletion K (Sum.inl w) x) = 1 := by
  classical
  exact Units.ext (RestrictedProduct.mulSingle_eq_of_ne (G := Place.completion)
    (fun v : Place K ↦ v.integers) (i := Sum.inl w) (j := Sum.inr w') (x : w.completion)
    Sum.inr_ne_inl)

end components

variable {K : Type} [Field K] [NumberField K]

/-- The valuation `v_P(α_P) ∈ ℤ` of the component of an idèle `α` at the finite place of a
height-one prime `P` of `𝓞 K`, normalised by `Valued.v α_P = exp (-v_P(α_P))`: a uniformiser of
`K_P` has `v_P = 1`. -/
-- blueprint: thm:idele-class-ray-class
def ordAt (P : HeightOneSpectrum (𝓞 K)) (α : IdeleGroup K) : ℤ :=
  -WithZero.log (Valued.v (finiteComponent K (P.toFinitePlace K) α :
    (P.toFinitePlace K).completion))

/-- `v_P((αβ)_P) = v_P(α_P) + v_P(β_P)`. -/
-- blueprint: thm:idele-class-ray-class
theorem ordAt_mul (P : HeightOneSpectrum (𝓞 K)) (α β : IdeleGroup K) :
    ordAt P (α * β) = ordAt P α + ordAt P β := by
  rw [ordAt, map_mul, Units.val_mul, Valuation.map_mul, WithZero.log_mul (by simp) (by simp),
    neg_add, ordAt, ordAt]

/-- `v_P(1) = 0`. -/
-- blueprint: thm:idele-class-ray-class
@[simp]
theorem ordAt_one (P : HeightOneSpectrum (𝓞 K)) : ordAt P (1 : IdeleGroup K) = 0 := by
  rw [ordAt, map_one, Units.val_one, Valuation.map_one, WithZero.log_one, neg_zero]

/-- `v_P(α_P) = 0` iff `α_P` is a unit of `𝒪_P`. -/
-- blueprint: thm:idele-class-ray-class
theorem ordAt_eq_zero_iff (P : HeightOneSpectrum (𝓞 K)) (α : IdeleGroup K) :
    ordAt P α = 0 ↔ finiteComponent K (P.toFinitePlace K) α ∈
      (P.toFinitePlace K).integers.toSubring.toSubmonoid.units := by
  rw [FinitePlace.mem_units_integers_iff, ordAt, neg_eq_zero, ← WithZero.exp_eq_one,
    WithZero.exp_log (by simp)]

/-- An idèle is a unit at almost every finite place: `v_P(α_P) = 0` for all but finitely many
`P` (restricted product). -/
-- blueprint: thm:idele-class-ray-class
theorem eventually_ordAt_eq_zero (α : IdeleGroup K) :
    ∀ᶠ P : HeightOneSpectrum (𝓞 K) in Filter.cofinite, ordAt P α = 0 := by
  have hinj : Function.Injective fun P : HeightOneSpectrum (𝓞 K) ↦
      (Sum.inl (P.toFinitePlace K) : Place K) :=
    Sum.inl_injective.comp (HeightOneSpectrum.toFinitePlace_injective K)
  filter_upwards [hinj.tendsto_cofinite.eventually
    ((α : AdeleRing K).property.and ((α⁻¹ : IdeleGroup K) : AdeleRing K).property)] with P hP
  rw [ordAt_eq_zero_iff, Submonoid.mem_units_iff]
  exact hP

/-- The **fractional ideal of an idèle**, `J_K → I_K`, `α ↦ ∏_P P^{v_P(α_P)}` (a finite product,
`eventually_ordAt_eq_zero`); it is a homomorphism since both sides have valuation
`v_P(α_P) + v_P(β_P)` at every `P` (`FractionalIdeal.eq_of_count_eq`). (NSW (8.3.14) proof: the
map `I_k → J_k` onto the ideal group.) -/
-- blueprint: thm:idele-class-ray-class
def toFractionalIdeal : IdeleGroup K →* (FractionalIdeal (𝓞 K)⁰ K)ˣ where
  toFun α := Units.mk0 (∏ᶠ P : HeightOneSpectrum (𝓞 K),
      (P.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ordAt P α)
    (finprod_induction (· ≠ 0) one_ne_zero (fun _ _ ↦ mul_ne_zero)
      fun P ↦ zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr P.ne_bot))
  map_one' := Units.ext <| by
    simp only [ordAt_one, zpow_zero, finprod_one, Units.val_mk0, Units.val_one]
  map_mul' α β := Units.ext <| by
    have h (γ : IdeleGroup K) (P : HeightOneSpectrum (𝓞 K)) :
        FractionalIdeal.count K P (∏ᶠ Q : HeightOneSpectrum (𝓞 K),
          (Q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ordAt Q γ) = ordAt P γ :=
      FractionalIdeal.count_finprod K P _ (eventually_ordAt_eq_zero γ)
    have hne (γ : IdeleGroup K) : (∏ᶠ Q : HeightOneSpectrum (𝓞 K),
        (Q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ ordAt Q γ) ≠ 0 :=
      finprod_induction (· ≠ 0) one_ne_zero (fun _ _ ↦ mul_ne_zero)
        fun P ↦ zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr P.ne_bot)
    simp only [Units.val_mk0, Units.val_mul]
    refine FractionalIdeal.eq_of_count_eq (hne _) (mul_ne_zero (hne _) (hne _)) fun P ↦ ?_
    rw [FractionalIdeal.count_mul K P (hne _) (hne _), h, h, h, ordAt_mul]

/-- The valuation at `P` of the fractional ideal of an idèle `α` is `v_P(α_P)`. -/
-- blueprint: thm:idele-class-ray-class
@[simp]
theorem count_toFractionalIdeal (P : HeightOneSpectrum (𝓞 K)) (α : IdeleGroup K) :
    FractionalIdeal.count K P (toFractionalIdeal α : FractionalIdeal (𝓞 K)⁰ K) = ordAt P α :=
  FractionalIdeal.count_finprod K P _ (eventually_ordAt_eq_zero α)

/-- The valuation at `P` of the principal idèle of `a ∈ Kˣ` is the `P`-adic valuation of `a`
(`HeightOneSpectrum.valuation_toHeightOneSpectrum_toFinitePlace`). -/
-- blueprint: thm:idele-class-ray-class
theorem ordAt_unitEmbedding (P : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    ordAt P (unitEmbedding K a) = -WithZero.log (P.valuation K a) := by
  rw [ordAt, finiteComponent_unitEmbedding,
    ← HeightOneSpectrum.valuation_toHeightOneSpectrum_toFinitePlace K P]
  exact congrArg (fun x ↦ -WithZero.log x)
    (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ (a : K))

/-- The fractional ideal of the principal idèle of `a ∈ Kˣ` is the principal ideal `(a)`: their
valuations agree (`FractionalIdeal.count_spanSingleton_eq_neg_log_valuation`). -/
-- blueprint: thm:idele-class-ray-class
@[simp]
theorem toFractionalIdeal_unitEmbedding (a : Kˣ) :
    toFractionalIdeal (unitEmbedding K a) = toPrincipalIdeal (𝓞 K) K a := by
  refine Units.ext (FractionalIdeal.eq_of_count_eq (Units.ne_zero _) (Units.ne_zero _) fun P ↦ ?_)
  rw [count_toFractionalIdeal, coe_toPrincipalIdeal,
    FractionalIdeal.count_spanSingleton_eq_neg_log_valuation K P a.ne_zero, ordAt_unitEmbedding]

/-- The kernel of `J_K → I_K` is the group `J_{K,∅}` of idèles which are units at every finite
place (every finite place of a number field is the place of a height-one prime of `𝓞 K`,
`NumberField.finitePlaceEquiv`). -/
-- blueprint: thm:idele-class-ray-class
theorem toFractionalIdeal_eq_one_iff (α : IdeleGroup K) :
    toFractionalIdeal α = 1 ↔ α ∈ sIdeles K ∅ := by
  rw [mem_sIdeles]
  refine ⟨fun h v _ ↦ ?_, fun h ↦ ?_⟩
  · rcases v with w | w
    · obtain ⟨P, rfl⟩ := (NumberField.finitePlaceEquiv K).surjective w
      have h0 : ordAt P α = 0 := by
        rw [← count_toFractionalIdeal, h, Units.val_one, FractionalIdeal.count_one]
      rw [ordAt_eq_zero_iff, Submonoid.mem_units_iff] at h0
      exact h0
    · exact ⟨trivial, trivial⟩
  · refine Units.ext (FractionalIdeal.eq_of_count_eq (Units.ne_zero _) one_ne_zero fun P ↦ ?_)
    rw [count_toFractionalIdeal, Units.val_one, FractionalIdeal.count_one, ordAt_eq_zero_iff,
      Submonoid.mem_units_iff]
    exact h (Sum.inl (P.toFinitePlace K)) (Finset.notMem_empty _)

/-- The fractional ideal of the idèle `x ∈ K_Pˣ` (at `P`, `1` elsewhere) is `P^{v_P(x)}`. -/
-- blueprint: thm:idele-class-ray-class
theorem coe_toFractionalIdeal_ofCompletion (P : HeightOneSpectrum (𝓞 K))
    (x : ((P.toFinitePlace K).completion)ˣ) :
    (toFractionalIdeal (ofCompletion K (Sum.inl (P.toFinitePlace K)) x) :
        FractionalIdeal (𝓞 K)⁰ K) =
      (P.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
        (-WithZero.log (Valued.v (x : (P.toFinitePlace K).completion))) := by
  refine FractionalIdeal.eq_of_count_eq (Units.ne_zero _)
    (zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr P.ne_bot)) fun Q ↦ ?_
  rw [count_toFractionalIdeal, FractionalIdeal.count_zpow, ordAt]
  by_cases hQ : Q = P
  · subst hQ
    rw [finiteComponent_ofCompletion_self, FractionalIdeal.count_self, mul_one]
  · rw [finiteComponent_ofCompletion_of_ne
      (fun h ↦ hQ (HeightOneSpectrum.toFinitePlace_injective K h)), Units.val_one,
      Valuation.map_one, WithZero.log_one, neg_zero,
      FractionalIdeal.count_maximal_coprime K Q (Ne.symm hQ), mul_zero]

end IdeleGroup

end IsGlobalField

/-! ### The idèles `≡ 1 mod^× 𝔪` and the isomorphism `C_K / C_K^𝔪 ≃* Cl_𝔪` -/

namespace NumberField.Modulus

variable {K : Type} [Field K] [NumberField K]

open Classical in
/-- `J^𝔪`: the idèles `α` with `α_P ∈ U_P^{(n_P)}` at the primes `P ∣ 𝔪_f` (`n_P` the exponent of
`P` in `𝔪_f`: `α_P ∈ 𝒪_Pˣ` and `v(α_P - 1) ≥ n_P`) and `α_v > 0` at the real places of `𝔪_∞`; no
condition at the other places. The principal idèles in `J^𝔪` are the elements of `K_{𝔪,1}`
(`unitEmbedding_mem_rayIdeles_iff`), and `C_K^𝔪` is the image of `J^𝔪 ∩ J_{K,∅}`
(`congruenceSubgroup_eq_map`). (NSW (8.3.14) proof, for `𝔪_f = 1` and `𝔪_∞` all real places.) -/
-- blueprint: thm:idele-class-ray-class
def rayIdeles (𝔪 : Modulus K) : Subgroup (IsGlobalField.IdeleGroup K) where
  carrier := {α | (∀ P : HeightOneSpectrum (𝓞 K), P.asIdeal ∣ 𝔪.finite →
      IsGlobalField.IdeleGroup.finiteComponent K (P.toFinitePlace K) α ∈
          (P.toFinitePlace K).integers.toSubring.toSubmonoid.units ∧
        Valued.v ((IsGlobalField.IdeleGroup.finiteComponent K (P.toFinitePlace K) α :
            (P.toFinitePlace K).completion) - 1) ≤
          WithZero.exp (-((Associates.mk P.asIdeal).count (Associates.mk 𝔪.finite).factors : ℤ))) ∧
    ∀ v ∈ 𝔪.infinite, 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal v.property
      (IsGlobalField.IdeleGroup.infiniteComponent K v.val α : v.val.Completion)}
  one_mem' := by
    refine ⟨fun P _ ↦ ⟨?_, ?_⟩, fun v _ ↦ ?_⟩ <;> rw [map_one]
    · exact one_mem _
    · rw [Units.val_one, sub_self, Valuation.map_zero]
      exact zero_le
    · rw [Units.val_one, map_one]
      exact one_pos
  mul_mem' := by
    rintro α β ⟨hαf, hαi⟩ ⟨hβf, hβi⟩
    refine ⟨fun P hP ↦ ⟨?_, ?_⟩, fun v hv ↦ ?_⟩ <;> rw [map_mul]
    · exact mul_mem (hαf P hP).1 (hβf P hP).1
    · -- `v(xy - 1) = v(x (y - 1) + (x - 1)) ≤ max (v(x) v(y - 1)) (v(x - 1))`, and `v(x) ≤ 1`
      rw [Units.val_mul, ← sub_add_sub_cancel _
        (IsGlobalField.IdeleGroup.finiteComponent K (P.toFinitePlace K) α :
          (P.toFinitePlace K).completion), ← mul_sub_one]
      refine Valuation.map_add_le _ ?_ (hαf P hP).2
      rw [Valuation.map_mul]
      exact (mul_le_mul' ((Submonoid.mem_units_iff _ _).1 (hαf P hP).1).1 (hβf P hP).2).trans_eq
        (one_mul _)
    · rw [Units.val_mul, map_mul]
      exact mul_pos (hαi v hv) (hβi v hv)
  inv_mem' := by
    rintro α ⟨hαf, hαi⟩
    refine ⟨fun P hP ↦ ⟨?_, ?_⟩, fun v hv ↦ ?_⟩ <;> rw [map_inv]
    · exact inv_mem (hαf P hP).1
    · -- `v(x⁻¹ - 1) = v(-(x⁻¹ (x - 1))) = v(x⁻¹) v(x - 1)`, and `v(x⁻¹) ≤ 1`
      rw [← neg_sub, ← Units.inv_mul (IsGlobalField.IdeleGroup.finiteComponent K
        (P.toFinitePlace K) α), ← mul_sub_one, Valuation.map_neg, Valuation.map_mul]
      exact (mul_le_mul' ((Submonoid.mem_units_iff _ _).1 (hαf P hP).1).2 (hαf P hP).2).trans_eq
        (one_mul _)
    · rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_pos.2 (hαi v hv)

open Classical in
/-- Membership in `J^𝔪`. -/
-- blueprint: thm:idele-class-ray-class
theorem mem_rayIdeles {𝔪 : Modulus K} {α : IsGlobalField.IdeleGroup K} :
    α ∈ 𝔪.rayIdeles ↔ (∀ P : HeightOneSpectrum (𝓞 K), P.asIdeal ∣ 𝔪.finite →
      IsGlobalField.IdeleGroup.finiteComponent K (P.toFinitePlace K) α ∈
          (P.toFinitePlace K).integers.toSubring.toSubmonoid.units ∧
        Valued.v ((IsGlobalField.IdeleGroup.finiteComponent K (P.toFinitePlace K) α :
            (P.toFinitePlace K).completion) - 1) ≤
          WithZero.exp (-((Associates.mk P.asIdeal).count (Associates.mk 𝔪.finite).factors : ℤ))) ∧
    ∀ v ∈ 𝔪.infinite, 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal v.property
      (IsGlobalField.IdeleGroup.infiniteComponent K v.val α : v.val.Completion) :=
  Iff.rfl

/-- `C_K^𝔪` is the image of `J^𝔪 ∩ J_{K,∅}`: an idèle satisfies the conditions defining `C_K^𝔪`
iff it lies in `J^𝔪` and is a unit at every finite place. -/
-- blueprint: thm:idele-class-ray-class
theorem congruenceSubgroup_eq_map (𝔪 : Modulus K) :
    𝔪.congruenceSubgroup = (𝔪.rayIdeles ⊓ IsGlobalField.IdeleGroup.sIdeles K ∅).map
      (QuotientGroup.mk' (IsGlobalField.IdeleGroup.principalSubgroup K)) := by
  classical
  rw [congruenceSubgroup]
  congr 1
  ext α
  rw [Subgroup.mem_inf, mem_rayIdeles, IsGlobalField.IdeleGroup.mem_sIdeles]
  refine ⟨fun h ↦ ⟨⟨fun P hP ↦ ⟨(h.1 P).1, (h.1 P).2.resolve_right ?_⟩, h.2⟩, fun v _ ↦ ?_⟩,
    fun h ↦ ⟨fun P ↦ ⟨?_, ?_⟩, h.1.2⟩⟩
  · exact (Associates.count_ne_zero_iff_dvd 𝔪.finite_ne_bot P.irreducible).2 hP
  · rcases v with w | w
    · obtain ⟨P, rfl⟩ := (NumberField.finitePlaceEquiv K).surjective w
      exact (Submonoid.mem_units_iff _ _).1 (h.1 P).1
    · exact ⟨trivial, trivial⟩
  · exact (Submonoid.mem_units_iff _ _).2
      (h.2 (Sum.inl (P.toFinitePlace K)) (Finset.notMem_empty _))
  · by_cases hP : P.asIdeal ∣ 𝔪.finite
    · exact Or.inl (h.1.1 P hP).2
    · exact Or.inr (not_ne_iff.1
        (mt (Associates.count_ne_zero_iff_dvd 𝔪.finite_ne_bot P.irreducible).1 hP))

/-- The principal idèle of `a ∈ Kˣ` lies in `J^𝔪` iff `a ∈ K_{𝔪,1}`: `v_P(a - 1) ≥ n_P` at the
primes `P ∣ 𝔪_f` iff `a = b / c` with `c` prime to `𝔪_f` and `b ≡ c mod 𝔪_f` (write `a = y / c` with
`c ≡ 1 mod 𝔪_f`, `IsDedekindDomain.exists_div_eq_of_count_nonneg`; then
`v_P(y - c) = v_P(a - 1)`, and `y - c ∈ 𝔪_f` by `IsDedekindDomain.mem_iff_forall_intValuation_le`),
and `a` is positive at a real place `v` iff its image in `K_v ≅ ℝ` is. -/
-- blueprint: thm:idele-class-ray-class
theorem unitEmbedding_mem_rayIdeles_iff (𝔪 : Modulus K) (a : Kˣ) :
    IsGlobalField.IdeleGroup.unitEmbedding K a ∈ 𝔪.rayIdeles ↔ a ∈ 𝔪.raySubgroup := by
  classical
  -- the valuation of `K_P` restricts to the `P`-adic valuation of `K`
  have hval (P : HeightOneSpectrum (𝓞 K)) (x : K) :
      Valued.v (algebraMap K (P.toFinitePlace K).completion x) = P.valuation K x := by
    rw [← HeightOneSpectrum.valuation_toHeightOneSpectrum_toFinitePlace K P]
    exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ x
  -- an element of `𝓞 K` prime to `𝔪_f` lies in no prime `P ∣ 𝔪_f`
  have hnotMem {c : 𝓞 K} (hc : IsCoprime (Ideal.span {c}) 𝔪.finite)
      {P : HeightOneSpectrum (𝓞 K)} (hP : P.asIdeal ∣ 𝔪.finite) : c ∉ P.asIdeal :=
    fun hcP ↦ P.isPrime.ne_top <| eq_top_iff.2 <| (Ideal.isCoprime_iff_sup_eq.1 hc).symm.le.trans
      (sup_le ((Ideal.span_singleton_le_iff_mem _).2 hcP) (Ideal.le_of_dvd hP))
  have hfin : (∀ P : HeightOneSpectrum (𝓞 K), P.asIdeal ∣ 𝔪.finite →
      P.valuation K (a : K) = 1 ∧ P.valuation K ((a : K) - 1) ≤
        WithZero.exp (-((Associates.mk P.asIdeal).count (Associates.mk 𝔪.finite).factors : ℤ))) ↔
      ∃ b c : 𝓞 K, IsCoprime (Ideal.span {c}) 𝔪.finite ∧ b - c ∈ 𝔪.finite ∧
        (a : K) = algebraMap (𝓞 K) K b / algebraMap (𝓞 K) K c := by
    constructor
    · intro h
      -- `a = y / c` with `c ≡ 1 mod 𝔪_f`
      obtain ⟨y, c, hc0, hc1, hyc⟩ := exists_div_eq_of_count_nonneg 𝔪.finite_ne_bot (x := (a : K))
        fun P hP ↦ by
          rw [FractionalIdeal.count_spanSingleton_eq_neg_log_valuation K P a.ne_zero, (h P hP).1,
            WithZero.log_one, neg_zero]
      have hc : IsCoprime (Ideal.span {c}) 𝔪.finite := by
        rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, show (1 : 𝓞 K) = c - (c - 1) by ring]
        exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self c))
          (Ideal.mem_sup_right hc1)
      have hc0' : algebraMap (𝓞 K) K c ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hc0
      refine ⟨y, c, hc, ?_, hyc.symm⟩
      -- `v_P(y - c) = v_P(a - 1) ≥ n_P` at the primes `P ∣ 𝔪_f`
      refine (mem_iff_forall_intValuation_le 𝔪.finite_ne_bot _).2 fun P ↦ ?_
      by_cases hP : P.asIdeal ∣ 𝔪.finite
      · have hcP : P.valuation K (algebraMap (𝓞 K) K c) = 1 :=
          (HeightOneSpectrum.valuation_eq_one_iff_notMem P).2 (hnotMem hc hP)
        have h1 : (a : K) - 1 = algebraMap (𝓞 K) K (y - c) / algebraMap (𝓞 K) K c := by
          rw [← hyc, map_sub]
          field_simp
        have h2 := (h P hP).2
        rwa [h1, map_div₀, hcP, div_one, HeightOneSpectrum.valuation_of_algebraMap] at h2
      · rw [not_ne_iff.1 (mt (Associates.count_ne_zero_iff_dvd 𝔪.finite_ne_bot P.irreducible).1 hP),
          Nat.cast_zero, neg_zero, WithZero.exp_zero]
        exact P.intValuation_le_one _
    · rintro ⟨b, c, hc, hbc, habc⟩ P hP
      have hcP := hnotMem hc hP
      have hbP : b ∉ P.asIdeal := fun hbP ↦ hcP <| by
        simpa using P.asIdeal.sub_mem hbP (Ideal.le_of_dvd hP hbc)
      have hc0 : algebraMap (𝓞 K) K c ≠ 0 := by
        rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)]
        rintro rfl
        exact hcP P.asIdeal.zero_mem
      have h1 : (a : K) - 1 = algebraMap (𝓞 K) K (b - c) / algebraMap (𝓞 K) K c := by
        rw [habc, map_sub]
        field_simp
      refine ⟨?_, ?_⟩
      · rw [habc, map_div₀, (HeightOneSpectrum.valuation_eq_one_iff_notMem P).2 hbP,
          (HeightOneSpectrum.valuation_eq_one_iff_notMem P).2 hcP, div_one]
      · rw [h1, map_div₀, (HeightOneSpectrum.valuation_eq_one_iff_notMem P).2 hcP, div_one,
          HeightOneSpectrum.valuation_of_algebraMap]
        exact (mem_iff_forall_intValuation_le 𝔪.finite_ne_bot _).1 hbc P
  rw [mem_rayIdeles, mem_raySubgroup, ← hfin]
  refine and_congr (forall₂_congr fun P _ ↦ ?_) (forall₂_congr fun v _ ↦ ?_)
  · rw [IsGlobalField.FinitePlace.mem_units_integers_iff,
      IsGlobalField.IdeleGroup.finiteComponent_unitEmbedding, hval,
      ← map_one (algebraMap K (P.toFinitePlace K).completion), ← map_sub, hval]
  · rw [IsGlobalField.IdeleGroup.infiniteComponent_unitEmbedding,
      AbsoluteValue.Completion.algebraMap_def,
      InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
    simp [WithAbs.algebraMap_right_apply]

/-- An idèle `x ∈ K_Pˣ` (at a prime `P ∤ 𝔪_f`, `1` elsewhere) lies in `J^𝔪`. -/
-- blueprint: thm:idele-class-ray-class
theorem ofCompletion_mem_rayIdeles (𝔪 : Modulus K) {P : HeightOneSpectrum (𝓞 K)}
    (hP : ¬P.asIdeal ∣ 𝔪.finite) (x : ((P.toFinitePlace K).completion)ˣ) :
    IsGlobalField.IdeleGroup.ofCompletion K (Sum.inl (P.toFinitePlace K)) x ∈ 𝔪.rayIdeles := by
  refine ⟨fun Q hQ ↦ ?_, fun v _ ↦ ?_⟩
  · have hQP : Q.toFinitePlace K ≠ P.toFinitePlace K :=
      fun h ↦ hP (HeightOneSpectrum.toFinitePlace_injective K h ▸ hQ)
    rw [IsGlobalField.IdeleGroup.finiteComponent_ofCompletion_of_ne hQP, Units.val_one, sub_self,
      Valuation.map_zero]
    exact ⟨one_mem _, zero_le⟩
  · rw [IsGlobalField.IdeleGroup.infiniteComponent_ofCompletion_inl, Units.val_one, map_one]
    exact one_pos

/-- The fractional ideal of an idèle of `J^𝔪` is prime to `𝔪_f`: its components at the primes
`P ∣ 𝔪_f` are units. -/
-- blueprint: thm:idele-class-ray-class
theorem toFractionalIdeal_mem_idealsCoprime {𝔪 : Modulus K} {α : IsGlobalField.IdeleGroup K}
    (hα : α ∈ 𝔪.rayIdeles) : IsGlobalField.IdeleGroup.toFractionalIdeal α ∈ 𝔪.idealsCoprime :=
  fun P hP ↦ by
    rw [IsGlobalField.IdeleGroup.count_toFractionalIdeal,
      IsGlobalField.IdeleGroup.ordAt_eq_zero_iff]
    exact (hα.1 P hP).1

/-- Every fractional ideal `I` prime to `𝔪_f` is the fractional ideal of an idèle of `J^𝔪`: the
idèle `∏_P π_P^{v_P(I)}` for uniformisers `π_P` of the `K_P` (a finite product, whose factors lie
in `J^𝔪` as `v_P(I) = 0` at the primes `P ∣ 𝔪_f`). -/
-- blueprint: thm:idele-class-ray-class
theorem exists_mem_rayIdeles_toFractionalIdeal_eq {𝔪 : Modulus K}
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (hI : I ∈ 𝔪.idealsCoprime) :
    ∃ α ∈ 𝔪.rayIdeles, IsGlobalField.IdeleGroup.toFractionalIdeal α = I := by
  -- a uniformiser `π_P` of every `K_P`
  have hπ (P : HeightOneSpectrum (𝓞 K)) : ∃ π : ((P.toFinitePlace K).completion)ˣ,
      Valued.v (π : (P.toFinitePlace K).completion) = WithZero.exp (-1) := by
    obtain ⟨x, hx⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective K
      (P.toFinitePlace K).toHeightOneSpectrum (WithZero.exp (-1))
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact WithZero.exp_ne_zero (hx.symm.trans (Valuation.map_zero _))
    exact ⟨Units.mk0 x hx0, hx⟩
  choose π hπ using hπ
  -- the idèle `∏_P π_P ^ v_P(I)`
  let f (P : HeightOneSpectrum (𝓞 K)) : IsGlobalField.IdeleGroup K :=
    IsGlobalField.IdeleGroup.ofCompletion K (Sum.inl (P.toFinitePlace K)) (π P) ^
      FractionalIdeal.count K P (I : FractionalIdeal (𝓞 K)⁰ K)
  have hf : Function.HasFiniteMulSupport f := by
    refine (Filter.eventually_cofinite.1 (FractionalIdeal.finite_factors
      (I : FractionalIdeal (𝓞 K)⁰ K))).subset fun P hP ↦ ?_
    intro h0
    exact hP (by simp only [f, h0, zpow_zero])
  refine ⟨∏ᶠ P, f P, finprod_induction (· ∈ 𝔪.rayIdeles) (one_mem _) (fun _ _ ↦ mul_mem)
    fun P ↦ ?_, Units.ext ?_⟩
  · by_cases hP : P.asIdeal ∣ 𝔪.finite
    · simp only [f, hI P hP, zpow_zero, one_mem]
    · exact zpow_mem (ofCompletion_mem_rayIdeles 𝔪 hP _) _
  · have h := MonoidHom.map_finprod
      ((Units.coeHom (FractionalIdeal (𝓞 K)⁰ K)).comp IsGlobalField.IdeleGroup.toFractionalIdeal) hf
    simp only [MonoidHom.comp_apply, Units.coeHom_apply] at h
    rw [h]
    conv_rhs => rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K I.ne_zero]
    refine finprod_congr fun P ↦ ?_
    rw [map_zpow, Units.val_zpow_eq_zpow_val,
      IsGlobalField.IdeleGroup.coe_toFractionalIdeal_ofCompletion, hπ, WithZero.log_exp, neg_neg,
      zpow_one]

/-- **Weak approximation for `J^𝔪`**: every idèle `β` becomes an idèle of `J^𝔪` after
multiplication by some `a ∈ Kˣ`, i.e. `J_K = Kˣ J^𝔪`. Approximate `(β_v⁻¹)_{v ∣ 𝔪}` by `a ∈ K` in
`∏_{v ∣ 𝔪} K_v` (`IsGlobalField.denseRange_algebraMap_pi_completion`): the conditions
`v(a β_P - 1) ≥ n_P` (`P ∣ 𝔪_f`) and `a β_v > 0` (`v ∈ 𝔪_∞`) are open. If no place divides `𝔪`,
`a = 0` is possible, and then `β ∈ J^𝔪` already. (NSW (8.3.14) proof.) -/
-- blueprint: thm:idele-class-ray-class
theorem exists_unitEmbedding_mul_mem_rayIdeles (𝔪 : Modulus K)
    (β : IsGlobalField.IdeleGroup K) :
    ∃ a : Kˣ, IsGlobalField.IdeleGroup.unitEmbedding K a * β ∈ 𝔪.rayIdeles := by
  -- `S`: the places dividing `𝔪`
  have hT : ((fun P : HeightOneSpectrum (𝓞 K) ↦
        (Sum.inl (P.toFinitePlace K) : IsGlobalField.Place K)) '' {P | P.asIdeal ∣ 𝔪.finite} ∪
      (fun v : {v : InfinitePlace K // v.IsReal} ↦ (Sum.inr v.val : IsGlobalField.Place K)) ''
        (𝔪.infinite : Set {v : InfinitePlace K // v.IsReal})).Finite :=
    ((Ideal.finite_factors 𝔪.finite_ne_bot).image _).union (𝔪.infinite.finite_toSet.image _)
  let S : Finset (IsGlobalField.Place K) := hT.toFinset
  have hSf (P : {P : HeightOneSpectrum (𝓞 K) // P.asIdeal ∣ 𝔪.finite}) :
      (Sum.inl (P.val.toFinitePlace K) : IsGlobalField.Place K) ∈ S :=
    hT.mem_toFinset.2 (Or.inl ⟨P.val, P.property, rfl⟩)
  have hSi (v : 𝔪.infinite) : (Sum.inr v.val.val : IsGlobalField.Place K) ∈ S :=
    hT.mem_toFinset.2 (Or.inr ⟨v.val, v.property, rfl⟩)
  have : Finite {P : HeightOneSpectrum (𝓞 K) // P.asIdeal ∣ 𝔪.finite} :=
    (Ideal.finite_factors 𝔪.finite_ne_bot).to_subtype
  -- the coordinates of `∏_{v ∈ S} K_v` at the places dividing `𝔪`
  let evf (P : {P : HeightOneSpectrum (𝓞 K) // P.asIdeal ∣ 𝔪.finite}) :
      ((v : S) → (v : IsGlobalField.Place K).completion) → (P.val.toFinitePlace K).completion :=
    fun y ↦ y ⟨_, hSf P⟩
  let evi (v : 𝔪.infinite) :
      ((v : S) → (v : IsGlobalField.Place K).completion) → v.val.val.Completion :=
    fun y ↦ y ⟨_, hSi v⟩
  -- the conditions on `a β` at the places of `S`, as an open subset of `∏_{v ∈ S} K_v`
  let U : Set ((v : S) → (v : IsGlobalField.Place K).completion) :=
    (⋂ P : {P : HeightOneSpectrum (𝓞 K) // P.asIdeal ∣ 𝔪.finite},
      (fun y ↦ evf P y * (IsGlobalField.IdeleGroup.finiteComponent K (P.val.toFinitePlace K)
        β : (P.val.toFinitePlace K).completion) - 1) ⁻¹'
        {x | Valued.v x ≤ WithZero.exp
          (-((Associates.mk P.val.asIdeal).count (Associates.mk 𝔪.finite).factors : ℤ))}) ∩
    ⋂ v : 𝔪.infinite,
      (fun y ↦ InfinitePlace.Completion.extensionEmbeddingOfIsReal v.val.property
        (evi v y * (IsGlobalField.IdeleGroup.infiniteComponent K v.val.val β :
          v.val.val.Completion))) ⁻¹' Set.Ioi 0
  -- continuity is taken at a variable place `i ∈ S`, so that the topological ring structure of
  -- `K_i` is `Place.completion`'s (see the implementation notes)
  have hcont (i : S) (c : (i : IsGlobalField.Place K).completion) :
      Continuous fun y : ((v : S) → (v : IsGlobalField.Place K).completion) ↦ y i * c :=
    (continuous_apply i).mul continuous_const
  have hcont' (i : S) (c : (i : IsGlobalField.Place K).completion) :
      Continuous fun y : ((v : S) → (v : IsGlobalField.Place K).completion) ↦ y i * c - 1 :=
    (hcont i c).sub continuous_const
  have hU : IsOpen U := by
    refine (isOpen_iInter_of_finite fun P ↦ ?_).inter (isOpen_iInter_of_finite fun v ↦ ?_)
    · obtain ⟨t, ht⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective K
        (P.val.toFinitePlace K).toHeightOneSpectrum (WithZero.exp
          (-((Associates.mk P.val.asIdeal).count (Associates.mk 𝔪.finite).factors : ℤ)))
      have hball : IsOpen {x : (P.val.toFinitePlace K).completion | Valued.v x ≤ Valued.v t} := by
        have := Valued.isOpen_closedBall (P.val.toFinitePlace K).completion
          (r := Valued.v.restrict t)
          (by rw [Ne, Valuation.restrict_eq_zero_iff, ht]; exact WithZero.exp_ne_zero)
        simpa only [Valuation.restrict_le_iff] using this
      rw [← ht]
      exact hball.preimage (hcont' ⟨_, hSf P⟩
        (IsGlobalField.IdeleGroup.finiteComponent K (P.val.toFinitePlace K) β :
          (P.val.toFinitePlace K).completion))
    · exact isOpen_Ioi.preimage ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
        v.val.property).continuous.comp (hcont ⟨_, hSi v⟩
          (IsGlobalField.IdeleGroup.infiniteComponent K v.val.val β : v.val.val.Completion)))
  -- `U` contains `(β_v⁻¹)_{v ∈ S}`
  have hne : U.Nonempty := by
    refine ⟨fun v ↦ ((IsGlobalField.IdeleGroup.component K v β)⁻¹ : (v.val.completion)ˣ),
      Set.mem_iInter.2 fun P ↦ ?_, Set.mem_iInter.2 fun v ↦ ?_⟩
    · change Valued.v ((((IsGlobalField.IdeleGroup.finiteComponent K (P.val.toFinitePlace K) β)⁻¹ :
          ((P.val.toFinitePlace K).completion)ˣ) : (P.val.toFinitePlace K).completion) *
          (IsGlobalField.IdeleGroup.finiteComponent K (P.val.toFinitePlace K) β :
            (P.val.toFinitePlace K).completion) - 1) ≤ _
      rw [Units.inv_mul, sub_self, Valuation.map_zero]
      exact zero_le
    · change 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal v.val.property
          ((((IsGlobalField.IdeleGroup.infiniteComponent K v.val.val β)⁻¹ :
            (v.val.val.Completion)ˣ) : v.val.val.Completion) *
          (IsGlobalField.IdeleGroup.infiniteComponent K v.val.val β : v.val.val.Completion))
      rw [Units.inv_mul, map_one]
      exact one_pos
  obtain ⟨a, ha⟩ := (IsGlobalField.denseRange_algebraMap_pi_completion K S).exists_mem_open hU hne
  have hfa (P : HeightOneSpectrum (𝓞 K)) (hP : P.asIdeal ∣ 𝔪.finite) :
      Valued.v (algebraMap K (P.toFinitePlace K).completion a *
        (IsGlobalField.IdeleGroup.finiteComponent K (P.toFinitePlace K) β :
          (P.toFinitePlace K).completion) - 1) ≤ WithZero.exp
          (-((Associates.mk P.asIdeal).count (Associates.mk 𝔪.finite).factors : ℤ)) :=
    Set.mem_iInter.1 ha.1 ⟨P, hP⟩
  have hia (v : {v : InfinitePlace K // v.IsReal}) (hv : v ∈ 𝔪.infinite) :
      0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal v.property
        (algebraMap K v.val.Completion a *
          (IsGlobalField.IdeleGroup.infiniteComponent K v.val β : v.val.Completion)) :=
    Set.mem_iInter.1 ha.2 ⟨v, hv⟩
  -- `exp (-n_P) < 1` at the primes `P ∣ 𝔪_f`
  have hlt (P : HeightOneSpectrum (𝓞 K)) (hP : P.asIdeal ∣ 𝔪.finite) :
      WithZero.exp (-((Associates.mk P.asIdeal).count (Associates.mk 𝔪.finite).factors : ℤ)) <
        1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero, Nat.cast_pos, Nat.pos_iff_ne_zero]
    exact (Associates.count_ne_zero_iff_dvd 𝔪.finite_ne_bot P.irreducible).2 hP
  by_cases ha0 : a = 0
  · -- then no place divides `𝔪`, and `β` itself will do
    subst ha0
    refine ⟨1, ?_⟩
    rw [map_one, one_mul]
    refine ⟨fun P hP ↦ absurd (hfa P hP) ?_, fun v hv ↦ absurd (hia v hv) ?_⟩
    · rw [map_zero, zero_mul, zero_sub, Valuation.map_neg, Valuation.map_one, not_le]
      exact hlt P hP
    · rw [map_zero, zero_mul, map_zero]
      exact lt_irrefl 0
  refine ⟨Units.mk0 a ha0, fun P hP ↦ ?_, fun v hv ↦ ?_⟩
  · rw [map_mul, IsGlobalField.FinitePlace.mem_units_integers_iff, Units.val_mul,
      IsGlobalField.IdeleGroup.finiteComponent_unitEmbedding, Units.val_mk0]
    refine ⟨?_, hfa P hP⟩
    -- `v(x - 1) < 1` forces `v(x) = 1`
    have h := Valuation.map_one_add_of_lt Valued.v ((hfa P hP).trans_lt (hlt P hP))
    rwa [add_sub_cancel] at h
  · rw [map_mul, Units.val_mul, IsGlobalField.IdeleGroup.infiniteComponent_unitEmbedding,
      Units.val_mk0]
    exact hia v hv

/-- The map `J^𝔪 → C_K / C_K^𝔪`, the restriction of the quotient map `J_K → C_K / C_K^𝔪`. -/
-- blueprint: thm:idele-class-ray-class
def rayIdelesToQuotient (𝔪 : Modulus K) :
    𝔪.rayIdeles →* IsGlobalField.IdeleClassGroup K ⧸ 𝔪.congruenceSubgroup :=
  (QuotientGroup.mk' _).comp ((QuotientGroup.mk' _).comp 𝔪.rayIdeles.subtype)

/-- The map `J^𝔪 → Cl_𝔪`, `α ↦ [∏_P P^{v_P(α_P)}]`, the ray class of the fractional ideal of `α`
(`toFractionalIdeal_mem_idealsCoprime`). (NSW (8.3.14) proof.) -/
-- blueprint: thm:idele-class-ray-class
def rayIdelesToRayClassGroup (𝔪 : Modulus K) : 𝔪.rayIdeles →* RayClassGroup 𝔪 :=
  (RayClassGroup.mk 𝔪).comp
    ((IsGlobalField.IdeleGroup.toFractionalIdeal.comp 𝔪.rayIdeles.subtype).codRestrict
      𝔪.idealsCoprime fun α ↦ toFractionalIdeal_mem_idealsCoprime α.property)

/-- `J^𝔪 → C_K / C_K^𝔪` is surjective: `J_K = Kˣ J^𝔪` (`exists_unitEmbedding_mul_mem_rayIdeles`). -/
-- blueprint: thm:idele-class-ray-class
theorem rayIdelesToQuotient_surjective (𝔪 : Modulus K) :
    Function.Surjective 𝔪.rayIdelesToQuotient := by
  intro x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨β, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨a, ha⟩ := 𝔪.exists_unitEmbedding_mul_mem_rayIdeles β
  refine ⟨⟨_, ha⟩, congrArg QuotientGroup.mk ((QuotientGroup.eq_iff_div_mem).2 ?_)⟩
  change IsGlobalField.IdeleGroup.unitEmbedding K a * β / β ∈ _
  rw [mul_div_cancel_right]
  exact ⟨a, rfl⟩

/-- `J^𝔪 → Cl_𝔪` is surjective (`exists_mem_rayIdeles_toFractionalIdeal_eq`). -/
-- blueprint: thm:idele-class-ray-class
theorem rayIdelesToRayClassGroup_surjective (𝔪 : Modulus K) :
    Function.Surjective 𝔪.rayIdelesToRayClassGroup := by
  intro x
  obtain ⟨I, rfl⟩ := RayClassGroup.mk_surjective 𝔪 x
  obtain ⟨α, hα, hαI⟩ := exists_mem_rayIdeles_toFractionalIdeal_eq I.property
  exact ⟨⟨α, hα⟩, congrArg (RayClassGroup.mk 𝔪) (Subtype.ext hαI)⟩

/-- The two maps out of `J^𝔪` have the same kernel, `(J^𝔪 ∩ J_{K,∅}) K_{𝔪,1}`. An `α ∈ J^𝔪` maps
to `C_K^𝔪` iff `α = a u` with `u ∈ J^𝔪 ∩ J_{K,∅}` and `a ∈ Kˣ` (`congruenceSubgroup_eq_map`);
then `a ∈ Kˣ ∩ J^𝔪 = K_{𝔪,1}` (`unitEmbedding_mem_rayIdeles_iff`) and `(α) = (a)`. Conversely, if
`(α) = (a)` with `a ∈ K_{𝔪,1}`, then `u = a⁻¹ α ∈ J^𝔪` has trivial fractional ideal, so it is a
unit at every finite place (`toFractionalIdeal_eq_one_iff`). (NSW (8.3.14) proof.) -/
-- blueprint: thm:idele-class-ray-class
theorem ker_rayIdelesToQuotient (𝔪 : Modulus K) :
    𝔪.rayIdelesToQuotient.ker = 𝔪.rayIdelesToRayClassGroup.ker := by
  ext ⟨α, hα⟩
  have hL : 𝔪.rayIdelesToQuotient ⟨α, hα⟩ = 1 ↔
      ∃ u ∈ 𝔪.rayIdeles ⊓ IsGlobalField.IdeleGroup.sIdeles K ∅,
        (QuotientGroup.mk u : IsGlobalField.IdeleClassGroup K) = QuotientGroup.mk α := by
    rw [rayIdelesToQuotient, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, congruenceSubgroup_eq_map, Subgroup.mem_map]
    rfl
  have hR : 𝔪.rayIdelesToRayClassGroup ⟨α, hα⟩ = 1 ↔
      IsGlobalField.IdeleGroup.toFractionalIdeal α ∈
        𝔪.raySubgroup.map (toPrincipalIdeal (𝓞 K) K) := by
    rw [rayIdelesToRayClassGroup, MonoidHom.comp_apply, RayClassGroup.mk_eq_one_iff]
    rfl
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hL, hR]
  constructor
  · rintro ⟨u, ⟨huJ, huS⟩, hu⟩
    -- `α = u a` with `a ∈ Kˣ`; then `a ∈ J^𝔪 ∩ Kˣ = K_{𝔪,1}` and `(α) = (a)`
    obtain ⟨a, ha⟩ := QuotientGroup.eq.1 hu
    refine ⟨a, (unitEmbedding_mem_rayIdeles_iff 𝔪 a).1 (ha ▸ mul_mem (inv_mem huJ) hα), ?_⟩
    rw [← IsGlobalField.IdeleGroup.toFractionalIdeal_unitEmbedding, ha, map_mul, map_inv,
      (IsGlobalField.IdeleGroup.toFractionalIdeal_eq_one_iff u).2 huS, inv_one, one_mul]
  · rintro ⟨a, ha, haα⟩
    -- `u = a⁻¹ α` is a unit at every finite place, and lies in `J^𝔪`
    refine ⟨(IsGlobalField.IdeleGroup.unitEmbedding K a)⁻¹ * α, Subgroup.mem_inf.2
      ⟨mul_mem (inv_mem ((unitEmbedding_mem_rayIdeles_iff 𝔪 a).2 ha)) hα, ?_⟩, ?_⟩
    · rw [← IsGlobalField.IdeleGroup.toFractionalIdeal_eq_one_iff, map_mul, map_inv,
        IsGlobalField.IdeleGroup.toFractionalIdeal_unitEmbedding, haα, inv_mul_cancel]
    · refine QuotientGroup.eq.2 ⟨a, ?_⟩
      rw [mul_inv_rev, inv_inv, mul_comm α⁻¹, inv_mul_cancel_right]

/-- **Idèle classes and ray classes**: `C_K / C_K^𝔪 ≃* Cl_𝔪`, sending the class of a uniformiser at
`v ∤ 𝔪` to the class of the prime of `v` (weak approximation). Pinned by
`quotientCongruenceSubgroupEquivRayClassGroup_uniformizer`. (NSW (8.3.14) proof.)

Construction: both `J^𝔪 → C_K / C_K^𝔪` (`rayIdelesToQuotient`) and `J^𝔪 → Cl_𝔪`,
`α ↦ [∏_P P^{v_P(α_P)}]` (`rayIdelesToRayClassGroup`) are surjective
(`rayIdelesToQuotient_surjective`: weak approximation; `rayIdelesToRayClassGroup_surjective`) with
the same kernel (`ker_rayIdelesToQuotient`), so `C_K / C_K^𝔪 ≃ J^𝔪 / ker ≃ Cl_𝔪`: the class of
`α ∈ J^𝔪` goes to the ray class of its fractional ideal. -/
-- blueprint: thm:idele-class-ray-class
def quotientCongruenceSubgroupEquivRayClassGroup (𝔪 : Modulus K) :
    IsGlobalField.IdeleClassGroup K ⧸ 𝔪.congruenceSubgroup ≃* RayClassGroup 𝔪 :=
  (QuotientGroup.quotientKerEquivOfSurjective _ 𝔪.rayIdelesToQuotient_surjective).symm.trans <|
    (QuotientGroup.quotientMulEquivOfEq 𝔪.ker_rayIdelesToQuotient).trans <|
      QuotientGroup.quotientKerEquivOfSurjective _ 𝔪.rayIdelesToRayClassGroup_surjective

open ValuativeRel in
/-- The normalised valuation of a nonarchimedean local field `F` is `-log v` for any compatible
surjective `v : Valuation F ℤᵐ⁰` (for `K_P`: Mathlib's `Valued.v`). Both are additive; by
local-cft's `LocalField.valuation_eq_zpow_addVal`, `v(y) = v(ϖ) ^ v_F(y)` for the chosen uniformiser
`ϖ`, and `v(ϖ) = exp (-1)` since an element of valuation `exp (-1)` exists and `v(ϖ) ≤ 1`. (Not in
NSW; standard.) -/
-- blueprint: thm:idele-class-ray-class
theorem _root_.LocalField.addVal_eq_neg_log {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {v : Valuation F ℤᵐ⁰} [v.Compatible]
    (hv : Function.Surjective v) (x : Fˣ) :
    LocalField.addVal F (Additive.ofMul x) = -WithZero.log (v x) := by
  -- `v` and the canonical valuation of `F` define the same order
  have hle (a b : F) : v a ≤ v b ↔ valuation F a ≤ valuation F b := by
    rw [← Valuation.Compatible.vle_iff_le, ← Valuation.Compatible.vle_iff_le]
  -- `v y = v(ϖ) ^ v_F(y)` for the chosen uniformiser `ϖ` of `F`
  have hpow (y : Fˣ) :
      v y = v (LocalField.uniformizerUnit F) ^ LocalField.addVal F (Additive.ofMul y) := by
    rw [← map_zpow₀, ← Units.val_zpow_eq_zpow_val]
    have h := LocalField.valuation_eq_zpow_addVal F y
    rw [← map_zpow₀, ← Units.val_zpow_eq_zpow_val] at h
    exact le_antisymm ((hle _ _).2 h.le) ((hle _ _).2 h.ge)
  -- `ϖ ∈ 𝒪[F]`, so `v ϖ ≤ 1`
  have hϖ1 : v (LocalField.uniformizerUnit F) ≤ 1 := by
    rw [← map_one v, hle, map_one]
    exact (IsDiscreteValuationRing.exists_irreducible 𝒪[F]).choose.property
  -- `v ϖ = exp (-1)`: an element of valuation `exp (-1)` has valuation `v(ϖ) ^ k`
  obtain ⟨t, ht⟩ := hv (WithZero.exp (-1))
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact WithZero.exp_ne_zero (ht.symm.trans (map_zero v))
  have hϖ0 : v (LocalField.uniformizerUnit F) ≠ 0 := by simp
  have hm := hpow (Units.mk0 t ht0)
  rw [Units.val_mk0, ht, ← WithZero.exp_log hϖ0, ← WithZero.exp_zsmul, WithZero.exp_inj,
    smul_eq_mul] at hm
  have hϖ : v (LocalField.uniformizerUnit F) = WithZero.exp (-1) := by
    rw [← WithZero.exp_log hϖ0, WithZero.exp_inj]
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one ((mul_comm _ _).trans hm.symm) with h | h
    · rw [← WithZero.exp_log hϖ0, h, ← WithZero.exp_zero, WithZero.exp_le_exp] at hϖ1
      exact absurd hϖ1 (by norm_num)
    · exact h
  rw [hpow, hϖ, ← WithZero.exp_zsmul, WithZero.log_exp, smul_eq_mul, mul_neg_one, neg_neg]

/-- The isomorphism `C_K / C_K^𝔪 ≃* Cl_𝔪` sends the class of a uniformiser `π` at a prime `P ∤ 𝔪_f`
to the ray class of `P`. The idèle `π` (at `P`, `1` elsewhere) lies in `J^𝔪`
(`ofCompletion_mem_rayIdeles`), and its fractional ideal is `P^{v_P(π)} = P`
(`coe_toFractionalIdeal_ofCompletion`, `LocalField.addVal_eq_neg_log`). -/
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
      (QuotientGroup.mk I : RayClassGroup 𝔪) := by
  -- the idèle `π` (at `P`, `1` elsewhere) lies in `J^𝔪`
  set α : 𝔪.rayIdeles := ⟨_, ofCompletion_mem_rayIdeles 𝔪 hP π⟩
  have hα : (QuotientGroup.mk
      (IsGlobalField.IdeleClassGroup.ofCompletion K (Sum.inl (P.toFinitePlace K)) π) :
        IsGlobalField.IdeleClassGroup K ⧸ 𝔪.congruenceSubgroup) = 𝔪.rayIdelesToQuotient α :=
    rfl
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective _ 𝔪.rayIdelesToQuotient_surjective).symm
      (𝔪.rayIdelesToQuotient α) = QuotientGroup.mk α := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [quotientCongruenceSubgroupEquivRayClassGroup, hα, MulEquiv.trans_apply,
    MulEquiv.trans_apply, h1, QuotientGroup.quotientMulEquivOfEq_mk]
  -- `v_P(π) = 1`, so the fractional ideal of `π` is `P`
  have hv : -WithZero.log (Valued.v (π : (P.toFinitePlace K).completion)) = 1 := by
    rw [← LocalField.addVal_eq_neg_log
      (HeightOneSpectrum.valuedAdicCompletion_surjective K _), hπ]
  refine congrArg (RayClassGroup.mk 𝔪) (Subtype.ext (Units.ext ?_))
  change (IsGlobalField.IdeleGroup.toFractionalIdeal
    (IsGlobalField.IdeleGroup.ofCompletion K (Sum.inl (P.toFinitePlace K)) π) :
      FractionalIdeal (𝓞 K)⁰ K) = _
  rw [IsGlobalField.IdeleGroup.coe_toFractionalIdeal_ofCompletion, hv, zpow_one, hI]

end NumberField.Modulus
