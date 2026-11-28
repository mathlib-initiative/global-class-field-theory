/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.IdealTheoretic.CongruenceSubgroup
public import Mathlib.NumberTheory.NumberField.HeckeLFunction
public import Mathlib.NumberTheory.NumberField.DedekindZeta

import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Ray class characters and their `L`-series

Characters `χ : Cl_𝔪 → ℂˣ` of a ray class group are the finite-order Hecke characters, and their
`L`-series `L(s, χ) = ∑_{𝔞 prime to 𝔪} χ(𝔞) N𝔞^{-s}` converge absolutely for `Re s > 1`, with
an Euler product.

## Main definitions

* `NumberField.RayClassGroup.ofIdeal`: the ray class of an integral ideal prime to `𝔪`.
* `NumberField.RayClassCharacter`, `NumberField.RayClassCharacter.toHeckeCharacter`,
  `NumberField.RayClassCharacter.LSeries`.
* `NumberField.RayClassCharacter.LSeries.term`: the summand `𝔞 ↦ χ(𝔞) N𝔞^{-s}` of `L(s, χ)`,
  extended by `0`, as a completely multiplicative function on the integral ideals.
* `IsDedekindDomain.factoredIdeals`: the nonzero ideals of a Dedekind domain whose prime factors lie
  in a given finite set of primes.

## Main statements

* `NumberField.RayClassCharacter.LSeries_hasSum_of_one_lt_re`,
  `NumberField.RayClassCharacter.LSeries_eulerProduct`: absolute convergence and the Euler product
  of `L(s, χ)` for `Re s > 1`.
* `NumberField.summable_absNorm_rpow_neg`: `∑_𝔞 N𝔞^{-σ}` converges for real `σ > 1`.
* `IsDedekindDomain.eulerProduct_completely_multiplicative_hasProd`: the Euler product
  `∏_P (1 - f P)⁻¹ = ∑_𝔞 f 𝔞` of an absolutely summable completely multiplicative function on the
  ideals of a Dedekind domain.

## Implementation notes

This file formalises the nodes `def:ray-class-character` and `thm:hecke-l-convergence` of blueprint
chapter `chap:analytic`, sequenced last: no node of chapters 8–10 depends on it. The Hecke
character of `χ` is `χ` composed with `C_K → C_K / C_K^𝔪 ≅ Cl_𝔪` on Mathlib's idèle class group
(`NumberField.IdeleClassGroup.isGlobalFieldMulEquiv`). It is continuous: `C_K^𝔪` is open
(`NumberField.Modulus.isOpen_congruenceSubgroup`), so `C_K / C_K^𝔪` is discrete, and
`isGlobalFieldMulEquiv` is induced by the topological isomorphism of adèle rings
`NumberField.AdeleRing.isGlobalFieldRingEquiv` (Mathlib's `Units.continuous_map`, and the universal
property of the quotient topology). The ray class `RayClassGroup.ofIdeal 𝔪 I` of a nonzero integral
ideal `I` prime to `𝔪_f` is the class of `I ∈ I^𝔪` (`Modulus.mem_idealsCoprime_iff_isCoprime`).

Absolute convergence for `Re s > 1` is domination by the Dedekind zeta series: the values of `χ`
are roots of unity (`Cl_𝔪` is finite), and `∑_𝔞 N𝔞^{-σ}` converges for `σ > 1` by Mathlib's count
of the ideals of bounded norm (`Ideal.tendsto_norm_le_div_atTop₀`), through the `L`-series of
`NumberField.dedekindZeta`. The Euler product is the Dedekind-domain analogue of Mathlib's
`EulerProduct.eulerProduct_completely_multiplicative_hasProd` (stated over `ℕ`), proved in the same
way: unique factorisation, one prime at a time
(`IsDedekindDomain.bijective_pow_mul_factoredIdeals`), turns a finite product of geometric series
into the sum over the ideals factored over a finite set of primes, and the tail of an absolutely
convergent sum is small. It is applied to `RayClassCharacter.LSeries.term`, whose Euler factors at
the primes dividing `𝔪_f` are `1`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.2), (9.1.3)
  (statements only; the analytic theory is not in NSW)

## Tags

Hecke character, ray class character, `L`-series, Euler product
-/

@[expose] public noncomputable section

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace NumberField

variable {K : Type} [Field K] [NumberField K]

open Classical in
/-- The ray class of a nonzero integral ideal `I` prime to `𝔪_f` (`1`, a junk value, otherwise):
the class in `Cl_𝔪 = I^𝔪 / P_{𝔪,1}` of `I`, which lies in `I^𝔪` by
`Modulus.mem_idealsCoprime_iff_isCoprime`. (Not in NSW, which has no chapter on `L`-series.) -/
-- blueprint: def:ray-class-character
def RayClassGroup.ofIdeal (𝔪 : Modulus K) (I : Ideal (𝓞 K)) : RayClassGroup 𝔪 :=
  if h : I ≠ ⊥ ∧ IsCoprime I 𝔪.finite then
    (QuotientGroup.mk
      (⟨Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) (by simpa using h.1),
        (Modulus.mem_idealsCoprime_iff_isCoprime (Units.val_mk0 _)).2 h.2⟩ :
        𝔪.idealsCoprime) : RayClassGroup 𝔪)
  else 1

/-- The **ray class characters** of modulus `𝔪`: characters `Cl_𝔪 → ℂˣ`. -/
-- blueprint: def:ray-class-character
abbrev RayClassCharacter (𝔪 : Modulus K) : Type :=
  RayClassGroup 𝔪 →* ℂˣ

/-- The finite-order Hecke character of a ray class character `χ`: `χ` composed with
`C_K → C_K / C_K^𝔪 ≅ Cl_𝔪` on Mathlib's idèle class group. It is continuous because `C_K^𝔪` is
open, so that it factors through the discrete group `C_K / C_K^𝔪`, and because the comparison
`IdeleClassGroup.isGlobalFieldMulEquiv` with Mathlib's idèle class group is induced by the
homeomorphism `AdeleRing.isGlobalFieldRingEquiv` of adèle rings. (Not in NSW, which has no chapter
on `L`-series; `C_K / C_K^𝔪 ≅ Cl_𝔪` is the proof of NSW (8.3.14).) -/
-- blueprint: def:ray-class-character
def RayClassCharacter.toHeckeCharacter {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) :
    HeckeCharacter (𝓞 K) K where
  toMonoidHom := (Units.coeHom ℂ).comp (χ.comp
    (𝔪.quotientCongruenceSubgroupEquivRayClassGroup.toMonoidHom.comp
      ((QuotientGroup.mk' _).comp (IdeleClassGroup.isGlobalFieldMulEquiv K).toMonoidHom)))
  continuous_toFun := by
    -- `C_K^𝔪` is open, so `C_K / C_K^𝔪` is discrete
    have : DiscreteTopology (IsGlobalField.IdeleClassGroup K ⧸ 𝔪.congruenceSubgroup) :=
      QuotientGroup.discreteTopology 𝔪.isOpen_congruenceSubgroup
    -- the comparison with Mathlib's idèle class group is induced by a homeomorphism of adèles
    have hcont : Continuous (IdeleClassGroup.isGlobalFieldMulEquiv K) := by
      rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
      exact QuotientGroup.continuous_mk.comp
        (Units.continuous_map (AdeleRing.isGlobalFieldRingEquiv K).continuous)
    exact (continuous_of_discreteTopology (f := fun y ↦
      ((χ (𝔪.quotientCongruenceSubgroupEquivRayClassGroup y) : ℂˣ) : ℂ))).comp
        (QuotientGroup.continuous_mk.comp hcont)

/-- The `L`-series `L(s, χ) = ∑_{𝔞 prime to 𝔪} χ(𝔞) N𝔞^{-s}` of a ray class character, the sum over
the nonzero integral ideals prime to `𝔪_f`. -/
-- blueprint: def:ray-class-character
def RayClassCharacter.LSeries {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) (s : ℂ) : ℂ :=
  ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I 𝔪.finite},
    (χ (RayClassGroup.ofIdeal 𝔪 I.val) : ℂ) * (Ideal.absNorm I.val : ℂ) ^ (-s)

/-- The ray class of a nonzero integral ideal `I` prime to `𝔪_f` is the image of `I ∈ I^𝔪` in
`Cl_𝔪`: the unfolding of `RayClassGroup.ofIdeal` off its junk value. (Not in NSW.) -/
-- blueprint: thm:hecke-l-convergence
theorem RayClassGroup.ofIdeal_eq_mk (𝔪 : Modulus K) {I : Ideal (𝓞 K)}
    (h : I ≠ ⊥ ∧ IsCoprime I 𝔪.finite) :
    RayClassGroup.ofIdeal 𝔪 I = RayClassGroup.mk 𝔪
      ⟨Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) (by simpa using h.1),
        (Modulus.mem_idealsCoprime_iff_isCoprime (Units.val_mk0 _)).2 h.2⟩ :=
  dite_eq_left h

/-- The ray class of the unit ideal is trivial. (Not in NSW.) -/
-- blueprint: thm:hecke-l-convergence
theorem RayClassGroup.ofIdeal_top (𝔪 : Modulus K) : RayClassGroup.ofIdeal 𝔪 ⊤ = 1 := by
  have h : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) 𝔪.finite :=
    ⟨top_ne_bot, by rw [← Ideal.one_eq_top]; exact isCoprime_one_left⟩
  rw [ofIdeal_eq_mk 𝔪 h, ← map_one (RayClassGroup.mk 𝔪)]
  congr 1
  ext1
  simp

/-- The ray class of a product of two nonzero integral ideals prime to `𝔪_f` is the product of
their ray classes (the class map `I^𝔪 → Cl_𝔪` is a homomorphism). (Not in NSW.) -/
-- blueprint: thm:hecke-l-convergence
theorem RayClassGroup.ofIdeal_mul (𝔪 : Modulus K) {I J : Ideal (𝓞 K)}
    (hI : I ≠ ⊥ ∧ IsCoprime I 𝔪.finite) (hJ : J ≠ ⊥ ∧ IsCoprime J 𝔪.finite) :
    RayClassGroup.ofIdeal 𝔪 (I * J) = RayClassGroup.ofIdeal 𝔪 I * RayClassGroup.ofIdeal 𝔪 J := by
  have hIJ : I * J ≠ ⊥ ∧ IsCoprime (I * J) 𝔪.finite :=
    ⟨by rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hI.1, hJ.1⟩,
      IsCoprime.mul_left_iff.mpr ⟨hI.2, hJ.2⟩⟩
  rw [ofIdeal_eq_mk 𝔪 hI, ofIdeal_eq_mk 𝔪 hJ, ofIdeal_eq_mk 𝔪 hIJ, ← map_mul]
  congr 1
  ext1
  simp [FractionalIdeal.coeIdeal_mul]

/-- The values of a ray class character are roots of unity, `Cl_𝔪` being finite
(`RayClassGroup.finite`); in particular they have norm `1`. (Not in NSW.) -/
-- blueprint: thm:hecke-l-convergence
theorem RayClassCharacter.norm_apply {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    (g : RayClassGroup 𝔪) : ‖(χ g : ℂ)‖ = 1 := by
  have := RayClassGroup.finite 𝔪
  refine Complex.norm_eq_one_of_pow_eq_one (n := Nat.card (RayClassGroup 𝔪)) ?_ Nat.card_pos.ne'
  rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]

open Filter Topology Asymptotics in
/-- **Convergence of the Dedekind zeta series.** For real `σ > 1`, `∑_{𝔞 ≠ 0} N𝔞^{-σ} < ∞` (the
term of `𝔞 = 0` vanishes): the number of ideals of norm at most `n` grows linearly in `n`
(Mathlib's `Ideal.tendsto_norm_le_div_atTop₀`, behind `NumberField.dedekindZeta_residue`), so the
`L`-series `∑_n #{N𝔞 = n} n^{-s}` of `NumberField.dedekindZeta` converges absolutely for `Re s > 1`
(`LSeriesSummable_of_sum_norm_bigO_and_nonneg`); grouping the ideals by their norm, whose fibres
are finite, gives the claim. (Not in NSW, which has no chapter on `L`-series.) -/
-- blueprint: thm:hecke-l-convergence
theorem summable_absNorm_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun I : Ideal (𝓞 K) ↦ (Ideal.absNorm I : ℝ) ^ (-σ)) := by
  -- the number of ideals of norm `≤ n` grows linearly (Mathlib's ideal-counting asymptotics; these
  -- lines are the first step of the proof of `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`)
  have hlim : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n,
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ)) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
      fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp,
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ ↦ Ring.HasFiniteQuotients.finite_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hL : LSeriesSummable
      (fun n ↦ ((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) : ℂ)) (σ : ℂ) :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg
      (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hlim))
      (fun _ ↦ Nat.cast_nonneg _) zero_le_one (by simpa using hσ)
  -- group the ideals by their norm: the fibre of `n` is finite, with `#{N𝔞 = n}` elements
  refine (summable_partition (fun _ ↦ by positivity) (s := fun n : ℕ ↦ {I | Ideal.absNorm I = n})
    fun I ↦ ⟨Ideal.absNorm I, rfl, fun _ h ↦ h.symm⟩).2 ⟨fun n ↦ ?_, ?_⟩
  · have := (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).to_subtype
    exact Summable.of_finite
  · refine hL.norm.congr fun n ↦ ?_
    have hfib : ∀ I : {I : Ideal (𝓞 K) | Ideal.absNorm I = n},
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-σ) = (n : ℝ) ^ (-σ) := fun I ↦ by rw [I.prop]
    rw [tsum_congr hfib, tsum_const, LSeries.norm_term_eq, nsmul_eq_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
    · rw [ite_eq_right hn, Complex.norm_real, Real.norm_natCast, Complex.ofReal_re,
        Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv, Set.coe_ofPred]

open Classical in
/-- The summand `𝔞 ↦ χ(𝔞) N𝔞^{-s}` of `L(s, χ)`, extended by `0` to the integral ideals that are
zero or not prime to `𝔪_f`: a completely multiplicative function on the integral ideals of `K`.
(Not in NSW.) -/
-- blueprint: thm:hecke-l-convergence
def RayClassCharacter.LSeries.term {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) (s : ℂ) :
    Ideal (𝓞 K) →*₀ ℂ where
  toFun I := if I ≠ ⊥ ∧ IsCoprime I 𝔪.finite then
    (χ (RayClassGroup.ofIdeal 𝔪 I) : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s) else 0
  map_zero' := by simp
  map_one' := by
    have h : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) 𝔪.finite :=
      ⟨top_ne_bot, by rw [← Ideal.one_eq_top]; exact isCoprime_one_left⟩
    rw [Ideal.one_eq_top, ite_eq_left h, RayClassGroup.ofIdeal_top, map_one, Units.val_one,
      Ideal.absNorm_top, Nat.cast_one, Complex.one_cpow, one_mul]
  map_mul' I J := by
    -- `I J` is nonzero and prime to `𝔪_f` iff both `I` and `J` are
    have hp : (I * J ≠ ⊥ ∧ IsCoprime (I * J) 𝔪.finite) ↔
        (I ≠ ⊥ ∧ IsCoprime I 𝔪.finite) ∧ (J ≠ ⊥ ∧ IsCoprime J 𝔪.finite) := by
      rw [Ne, Ideal.mul_eq_bot, not_or, IsCoprime.mul_left_iff, and_and_and_comm]
    by_cases hI : I ≠ ⊥ ∧ IsCoprime I 𝔪.finite
    · by_cases hJ : J ≠ ⊥ ∧ IsCoprime J 𝔪.finite
      · rw [ite_eq_left (hp.2 ⟨hI, hJ⟩), ite_eq_left hI, ite_eq_left hJ,
          RayClassGroup.ofIdeal_mul 𝔪 hI hJ, map_mul, Units.val_mul, map_mul, Nat.cast_mul,
          Complex.natCast_mul_cpow]
        ring
      · rw [ite_eq_right (fun h ↦ hJ (hp.1 h).2), ite_eq_right hJ, mul_zero]
    · rw [ite_eq_right (fun h ↦ hI (hp.1 h).1), ite_eq_right hI, zero_mul]

/-- On a nonzero integral ideal prime to `𝔪_f`, `RayClassCharacter.LSeries.term χ s` is the
summand `χ(𝔞) N𝔞^{-s}` of `L(s, χ)`. (Not in NSW.) -/
-- blueprint: thm:hecke-l-convergence
theorem RayClassCharacter.LSeries.term_eq {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) (s : ℂ)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I 𝔪.finite) :
    LSeries.term χ s I = (χ (RayClassGroup.ofIdeal 𝔪 I) : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s) :=
  ite_eq_left hI

/-- `RayClassCharacter.LSeries.term χ s` vanishes on the integral ideals that are zero or not prime
to `𝔪_f`. (Not in NSW.) -/
-- blueprint: thm:hecke-l-convergence
theorem RayClassCharacter.LSeries.term_eq_zero {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) (s : ℂ)
    {I : Ideal (𝓞 K)} (hI : ¬(I ≠ ⊥ ∧ IsCoprime I 𝔪.finite)) : LSeries.term χ s I = 0 :=
  ite_eq_right hI

/-- `|χ(𝔞) N𝔞^{-s}| ≤ N𝔞^{-Re s}`: the `L`-series of `χ` is dominated by the Dedekind zeta series.
(Not in NSW.) -/
-- blueprint: thm:hecke-l-convergence
theorem RayClassCharacter.LSeries.norm_term_le {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) (s : ℂ)
    (I : Ideal (𝓞 K)) : ‖LSeries.term χ s I‖ ≤ (Ideal.absNorm I : ℝ) ^ (-s.re) := by
  by_cases hI : I ≠ ⊥ ∧ IsCoprime I 𝔪.finite
  · have hN : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI.1)
    rw [term_eq χ s hI, norm_mul, norm_apply, one_mul, Complex.norm_natCast_cpow_of_pos hN,
      Complex.neg_re]
  · rw [term_eq_zero χ s hI, norm_zero]
    positivity

/-- For `Re s > 1` the extended summand of `L(s, χ)` is absolutely summable over all integral
ideals, by domination by the Dedekind zeta series (`summable_absNorm_rpow_neg`). (Not in NSW.) -/
-- blueprint: thm:hecke-l-convergence
theorem RayClassCharacter.LSeries.summable_norm_term {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    {s : ℂ} (hs : 1 < s.re) : Summable (fun I : Ideal (𝓞 K) ↦ ‖LSeries.term χ s I‖) :=
  (summable_absNorm_rpow_neg hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_term_le χ s)

/-- `L(s, χ)` converges absolutely for `Re s > 1`. (Not in NSW, which has no chapter on
`L`-series.) -/
-- blueprint: thm:hecke-l-convergence
theorem RayClassCharacter.LSeries_hasSum_of_one_lt_re {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    (s : ℂ) (hs : 1 < s.re) :
    Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I 𝔪.finite} =>
        ‖(χ (RayClassGroup.ofIdeal 𝔪 I.val) : ℂ) * (Ideal.absNorm I.val : ℂ) ^ (-s)‖) ∧
      HasSum (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I 𝔪.finite} =>
        (χ (RayClassGroup.ofIdeal 𝔪 I.val) : ℂ) * (Ideal.absNorm I.val : ℂ) ^ (-s))
        (χ.LSeries s) := by
  -- the summand is the extended summand `LSeries.term χ s`, absolutely summable over all ideals
  have hsum : Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I 𝔪.finite} =>
      ‖(χ (RayClassGroup.ofIdeal 𝔪 I.val) : ℂ) * (Ideal.absNorm I.val : ℂ) ^ (-s)‖) :=
    ((LSeries.summable_norm_term χ hs).comp_injective Subtype.val_injective).congr fun I ↦ by
      rw [Function.comp_apply, LSeries.term_eq χ s I.property]
  exact ⟨hsum, hsum.of_norm.hasSum⟩

end NumberField

/-! ### Euler products over the ideals of a Dedekind domain -/

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The nonzero ideals of `R` all of whose height-one prime factors lie in the finite set `s` (the
ideal analogue of `Nat.factoredNumbers`). (Not in NSW.) -/
-- blueprint: thm:hecke-l-convergence
def factoredIdeals (s : Finset (HeightOneSpectrum R)) : Set (Ideal R) :=
  {I | I ≠ ⊥ ∧ ∀ v : HeightOneSpectrum R, v.asIdeal ∣ I → v ∈ s}

/-- The only nonzero ideal with no prime factor is `R` itself. (Not in NSW.) -/
-- blueprint: thm:hecke-l-convergence
theorem factoredIdeals_empty : factoredIdeals (∅ : Finset (HeightOneSpectrum R)) = {⊤} := by
  ext I
  simp only [factoredIdeals, Set.mem_ofPred_eq, Finset.notMem_empty, imp_false,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hI, h⟩ ↦ ?_, ?_⟩
  · by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal I hne
    exact h ⟨M, hM.isPrime, fun h0 ↦ hI (le_bot_iff.mp (h0 ▸ hle))⟩ (Ideal.dvd_iff_le.mpr hle)
  · rintro rfl
    exact ⟨top_ne_bot, fun v hv ↦ v.isPrime.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp hv))⟩

/-- For `P ∉ s` and `I` factored over `s`, `P ^ n I` is factored over `s ∪ {P}`. (Not in NSW.) -/
-- blueprint: thm:hecke-l-convergence
theorem pow_mul_mem_factoredIdeals {s : Finset (HeightOneSpectrum R)} {P : HeightOneSpectrum R}
    (hP : P ∉ s) (n : ℕ) {I : Ideal R} (hI : I ∈ factoredIdeals s) :
    P.asIdeal ^ n * I ∈ factoredIdeals (s.cons P hP) := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · have hI0 : I ≠ 0 := by rw [Submodule.zero_eq_bot]; exact hI.1
    rw [← Submodule.zero_eq_bot]
    exact mul_ne_zero (pow_ne_zero _ (by simpa using P.ne_bot)) hI0
  · rcases (Ideal.prime_of_isPrime v.ne_bot v.isPrime).dvd_or_dvd hv with h | h
    · have hvP := (Ideal.prime_of_isPrime v.ne_bot v.isPrime).dvd_of_dvd_pow h
      exact Finset.mem_cons.mpr (Or.inl (HeightOneSpectrum.ext
        (P.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.dvd_iff_le.mp hvP)).symm))
    · exact Finset.mem_cons.mpr (Or.inr (hI.2 v h))

/-- **Unique factorisation, one prime at a time.** For `P ∉ s`, `(n, I) ↦ P ^ n I` is a bijection
from `ℕ × factoredIdeals s` onto `factoredIdeals (s ∪ {P})`: every ideal factored over `s ∪ {P}` is
`P ^ n I` with `n` the multiplicity of `P` and `I` prime to `P`, and `n`, `I` are unique by
cancellation in the monoid of ideals. (Not in NSW.) -/
-- blueprint: thm:hecke-l-convergence
theorem bijective_pow_mul_factoredIdeals {s : Finset (HeightOneSpectrum R)}
    {P : HeightOneSpectrum R} (hP : P ∉ s) :
    Function.Bijective (fun x : ℕ × factoredIdeals s ↦
      (⟨P.asIdeal ^ x.1 * x.2, pow_mul_mem_factoredIdeals hP x.1 x.2.property⟩ :
        factoredIdeals (s.cons P hP))) := by
  have hP0 : P.asIdeal ≠ 0 := by simpa using P.ne_bot
  have hPu : ¬IsUnit P.asIdeal := by rw [Ideal.isUnit_iff]; exact P.isPrime.ne_top
  -- `P` divides no ideal factored over `s`
  have hnd : ∀ I : factoredIdeals s, ¬P.asIdeal ∣ I := fun I h ↦ hP (I.property.2 P h)
  -- cancelling powers of `P`
  have key : ∀ (m k : ℕ) (I J : factoredIdeals s),
      P.asIdeal ^ m * I = P.asIdeal ^ (m + k) * J → k = 0 ∧ I = J := by
    intro m k I J h
    rw [pow_add, mul_assoc] at h
    have h' := mul_left_cancel₀ (pow_ne_zero m hP0) h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨rfl, Subtype.ext (by simpa using h')⟩
    · exact absurd (h' ▸ dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _) (hnd I)
  refine ⟨fun ⟨m, I⟩ ⟨n, J⟩ h ↦ ?_, fun J ↦ ?_⟩
  · have h : P.asIdeal ^ m * I = P.asIdeal ^ n * J := congrArg Subtype.val h
    rcases le_total m n with hmn | hnm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      obtain ⟨rfl, rfl⟩ := key m k I J h
      rfl
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      obtain ⟨rfl, rfl⟩ := key n k J I h.symm
      rfl
  · have hJ0 : (J : Ideal R) ≠ 0 := by rw [Submodule.zero_eq_bot]; exact J.property.1
    obtain ⟨c, hc, hPc⟩ :=
      (FiniteMultiplicity.of_not_isUnit hPu hJ0).exists_eq_pow_mul_and_not_dvd
    have hc0 : c ≠ ⊥ := by
      rintro rfl
      exact hJ0 (by rw [hc, ← Submodule.zero_eq_bot, mul_zero])
    have hcs : c ∈ factoredIdeals s := by
      refine ⟨hc0, fun v hv ↦ ?_⟩
      have hvJ : v.asIdeal ∣ (J : Ideal R) := hc ▸ dvd_mul_of_dvd_right hv _
      rcases Finset.mem_cons.mp (J.property.2 v hvJ) with rfl | h
      · exact absurd hv hPc
      · exact h
    exact ⟨⟨multiplicity P.asIdeal J, ⟨c, hcs⟩⟩, Subtype.ext hc.symm⟩

variable {F : Type*} [NormedField F] [CompleteSpace F]

/-- **Finite Euler products.** Let `f` be a completely multiplicative function on the ideals of `R`
with `‖f P‖ < 1` at every height-one prime `P`. For a finite set `s` of primes, `f` is absolutely
summable over the ideals factored over `s`, with sum `∏_{P ∈ s} (1 - f P)⁻¹` (the ideal analogue of
`EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric`; induction on `s`,
through `bijective_pow_mul_factoredIdeals` and products of absolutely convergent series). (Not in
NSW.) -/
-- blueprint: thm:hecke-l-convergence
theorem summable_and_hasSum_factoredIdeals_prod_geometric (f : Ideal R →*₀ F)
    (h : ∀ P : HeightOneSpectrum R, ‖f P.asIdeal‖ < 1) (s : Finset (HeightOneSpectrum R)) :
    Summable (fun I : factoredIdeals s ↦ ‖f I‖) ∧
      HasSum (fun I : factoredIdeals s ↦ f I) (∏ P ∈ s, (1 - f P.asIdeal)⁻¹) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [factoredIdeals_empty, Finset.prod_empty]
    refine ⟨(Set.finite_singleton ⊤).summable (‖f ·‖), ?_⟩
    have h1 : f ⊤ = 1 := by rw [← Ideal.one_eq_top, map_one]
    exact h1 ▸ hasSum_singleton ⊤ f
  | cons P s hP ih =>
    let e : ℕ × factoredIdeals s ≃ factoredIdeals (s.cons P hP) :=
      Equiv.ofBijective _ (bijective_pow_mul_factoredIdeals hP)
    have hfe : ∀ x, f (e x) = f P.asIdeal ^ x.1 * f x.2 := fun x ↦ by
      simp [e, map_mul, map_pow]
    have hgeom : Summable (fun n : ℕ ↦ ‖f P.asIdeal ^ n‖) := by
      simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (h P)
    constructor
    · rw [← e.summable_iff]
      simp only [Function.comp_def, hfe, norm_mul]
      apply Summable.mul_of_nonneg hgeom ih.1 <;> exact fun _ ↦ norm_nonneg _
    · rw [Finset.prod_cons, ← e.hasSum_iff]
      simp only [Function.comp_def, hfe]
      have hmul : Summable (fun x : ℕ × factoredIdeals s ↦ f P.asIdeal ^ x.1 * f x.2) :=
        summable_mul_of_summable_norm (f := fun n : ℕ ↦ f P.asIdeal ^ n)
          (g := fun I : factoredIdeals s ↦ f I) hgeom ih.1
      exact HasSum.mul (f := fun n : ℕ ↦ f P.asIdeal ^ n) (g := fun I : factoredIdeals s ↦ f I)
        (hasSum_geometric_of_norm_lt_one (h P)) ih.2 hmul

/-- **The Euler product over the primes of a Dedekind domain.** If `f` is a completely
multiplicative function on the ideals of `R` (so `f 0 = 0`) and `∑_𝔞 ‖f 𝔞‖ < ∞`, then
`∏_P (1 - f P)⁻¹` converges unconditionally to `∑_𝔞 f 𝔞`, the product over the height-one primes `P`
(the ideal analogue of `EulerProduct.eulerProduct_completely_multiplicative_hasProd`): a finite
product over a set `s ⊇ s₀` of primes is the sum over the ideals factored over `s`
(`summable_and_hasSum_factoredIdeals_prod_geometric`), which differs from the full sum by the sum
over a set of ideals avoiding any prescribed finite set of nonzero ideals once `s₀` contains their
prime factors. (Not in NSW.) -/
-- blueprint: thm:hecke-l-convergence
theorem eulerProduct_completely_multiplicative_hasProd (f : Ideal R →*₀ F)
    (hsum : Summable (‖f ·‖)) :
    HasProd (fun P : HeightOneSpectrum R ↦ (1 - f P.asIdeal)⁻¹) (∑' I, f I) := by
  classical
  -- `‖f P‖ < 1`: the powers of `P` are pairwise distinct, so `∑ ‖f P‖ ^ n < ∞`
  have hlt (P : HeightOneSpectrum R) : ‖f P.asIdeal‖ < 1 := by
    refine summable_geometric_iff_norm_lt_one.mp (Summable.of_norm ?_)
    have hinj := pow_injective_of_not_isUnit (q := P.asIdeal)
      (by rw [Ideal.isUnit_iff]; exact P.isPrime.ne_top) (by simpa using P.ne_bot)
    simpa only [Function.comp_def, map_pow, norm_pow] using hsum.comp_injective hinj
  simp only [HasProd, SummationFilter.unconditional_filter]
  refine (Metric.tendsto_atTop (β := Finset (HeightOneSpectrum R))).2 fun ε hε ↦ ?_
  -- a finite set `T` of ideals off which every partial sum of `f` is `ε`-small
  obtain ⟨T, hT⟩ := hsum.of_norm.tsum_vanishing (Metric.ball_mem_nhds 0 hε)
  -- the primes dividing a nonzero ideal of `T`
  have hfin : {v : HeightOneSpectrum R | ∃ I ∈ T, I ≠ ⊥ ∧ v.asIdeal ∣ I}.Finite := by
    refine (Set.Finite.biUnion (s := {I | I ∈ T ∧ I ≠ ⊥}) (T.finite_toSet.subset fun I hI ↦ hI.1)
      fun I hI ↦ Ideal.finite_factors (by simpa using hI.2)).subset ?_
    rintro v ⟨I, hIT, hI, hv⟩
    exact Set.mem_biUnion ⟨hIT, hI⟩ hv
  refine ⟨hfin.toFinset, fun s hs ↦ ?_⟩
  -- the finite product over `s` is the sum over the ideals factored over `s`; the rest of the sum
  -- runs over nonzero ideals outside `T`
  have hsplit := hsum.of_norm.tsum_subtype_add_tsum_subtype_compl (factoredIdeals s)
  rw [dist_eq_norm, (summable_and_hasSum_factoredIdeals_prod_geometric f hlt s).2.tsum_eq.symm,
    ← hsplit, sub_add_cancel_left, norm_neg, tsum_eq_tsum_sdiff_singleton _ (map_zero f),
    ← mem_ball_zero_iff]
  refine hT _ (Set.disjoint_left.mpr fun I hI hIT ↦ hI.1 ⟨?_, fun v hv ↦ hs ?_⟩)
  · simpa using hI.2
  · exact hfin.mem_toFinset.mpr ⟨I, hIT, by simpa using hI.2, hv⟩

end IsDedekindDomain

namespace NumberField

variable {K : Type} [Field K] [NumberField K]

/-- The Euler product
`L(s, χ) = ∏_{𝔭 ∤ 𝔪} (1 - χ(𝔭) N𝔭^{-s})^{-1}` for `Re s > 1`. (Not in NSW, which has no chapter on
`L`-series.) -/
-- blueprint: thm:hecke-l-convergence
theorem RayClassCharacter.LSeries_eulerProduct {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) (s : ℂ)
    (hs : 1 < s.re) :
    HasProd (fun P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite} =>
        (1 - (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
          (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-s))⁻¹)
      (χ.LSeries s) := by
  -- a height-one prime is prime to `𝔪_f` iff it does not divide `𝔪_f`
  have hcop (P : HeightOneSpectrum (𝓞 K)) :
      (P.asIdeal ≠ ⊥ ∧ IsCoprime P.asIdeal 𝔪.finite) ↔ ¬P.asIdeal ∣ 𝔪.finite := by
    rw [and_iff_right P.ne_bot, isCoprime_iff_forall_not_dvd 𝔪.finite_ne_bot]
    exact ⟨fun h hP ↦ h P hP dvd_rfl, fun h v hv hvP ↦
      h ((P.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.dvd_iff_le.mp hvP)) ▸ hv)⟩
  -- the sum of the extended summand over all ideals is `L(s, χ)`
  have hL : ∑' I, LSeries.term χ s I = χ.LSeries s := by
    rw [RayClassCharacter.LSeries, ← tsum_subtype_eq_of_support_subset
      (s := {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ IsCoprime I 𝔪.finite}) fun I hI ↦ ?_]
    · exact tsum_congr fun I ↦ LSeries.term_eq χ s I.property
    · by_contra h
      exact hI (LSeries.term_eq_zero χ s h)
  -- the Euler product over all primes; its factors at the primes dividing `𝔪_f` are `1`
  have h := IsDedekindDomain.eulerProduct_completely_multiplicative_hasProd (LSeries.term χ s)
    (LSeries.summable_norm_term χ hs)
  rw [hL, ← hasProd_subtype_iff_of_mulSupport_subset
    (s := {P : HeightOneSpectrum (𝓞 K) | ¬P.asIdeal ∣ 𝔪.finite}) fun P hP ↦ ?_] at h
  · have heq : (fun P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite} =>
          (1 - (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
            (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-s))⁻¹) =
        (fun P : HeightOneSpectrum (𝓞 K) ↦ (1 - LSeries.term χ s P.asIdeal)⁻¹) ∘ Subtype.val := by
      funext P
      rw [Function.comp_apply, LSeries.term_eq χ s ((hcop P.val).2 P.property)]
    rw [heq]
    exact h
  · by_contra h'
    refine hP ?_
    simp only [LSeries.term_eq_zero χ s (fun h ↦ h' ((hcop P).1 h)), sub_zero, inv_one]

end NumberField
