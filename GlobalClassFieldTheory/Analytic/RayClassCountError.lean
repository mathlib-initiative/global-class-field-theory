/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.RayClassCount
public import GlobalClassFieldTheory.Analytic.FundamentalConeCountError

/-!
# Ideals of bounded norm in a ray class: the error term

For a modulus `𝔪` of a number field `K` of degree `n` and a ray class `c ∈ Cl_𝔪`, the number of
nonzero integral ideals prime to `𝔪_f` in `c`, of norm `≤ x`, is
`κ_K φ(𝔪_f) x / (N 𝔪_f · #Cl_𝔪) + O(x ^ (1 - 1 / n))`, where `κ_K = res_{s=1} ζ_K` and
`φ(𝔪_f) = #(𝓞 K / 𝔪_f)ˣ`. The main term does not depend on `c`: this is what makes the `L`-series of
a nontrivial ray class character continue past `Re s = 1`.

## Main statements

* `NumberField.RayClassGroup.isBigO_card_ofIdeal_sub`: the count of the ideals of a ray class with
  error term.
* `NumberField.Modulus.isBigO_card_integerSet_residueSign_mem_sub`: lattice-point counting by
  residue-sign data in the fundamental cone, with error term.
* `tendsto_div_atTop_of_isBigO_sub_mul`: an error term `O(x ^ r)`, `r < 1`, gives the density.

## Implementation notes

This file formalises the node `thm:ray-class-ideal-count-error` of blueprint chapter
`chap:analytic` (sequenced last: no node of chapters 8–10 depends on it). It follows the proof of
`NumberField.RayClassGroup.tendsto_card_ofIdeal_eq_div` step by step, replacing each limit by an
error term: the count of a ray class is, up to the order of the torsion, a sum over the
residue-sign data of the units of counts of points of translates of the lattice of `J 𝔪_f` in the
orthants of the fundamental cone, each with error `O(x ^ (1 - 1 / n))`
(`NumberField.mixedEmbedding.isBigO_card_le_sub_vadd_realOrthant`). The main term is identified
with `κ_K φ(𝔪_f) x / (N 𝔪_f · #Cl_𝔪)` by the limit already proved.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.2), (9.1.3)
  (statements only; the analytic theory is not in NSW)

## Tags

ray class group, lattice points, ideal counting, error term
-/

@[expose] public noncomputable section

open scoped Topology
open Filter MeasureTheory Asymptotics

/-- **An error term gives the density.** If `f x - L x = O(x ^ r)` with `r < 1`, then
`f x / x → L`. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count-error
theorem tendsto_div_atTop_of_isBigO_sub_mul {f : ℝ → ℝ} {L r : ℝ} (hr : r < 1)
    (h : (fun x ↦ f x - L * x) =O[atTop] fun x ↦ x ^ r) :
    Tendsto (fun x ↦ f x / x) atTop (𝓝 L) := by
  have h1 : (fun x ↦ (f x - L * x) * x⁻¹) =O[atTop] fun x ↦ x ^ r * x⁻¹ :=
    h.mul (isBigO_refl _ _)
  have h2 : Tendsto (fun x : ℝ ↦ x ^ r * x⁻¹) atTop (𝓝 0) := by
    refine (tendsto_rpow_neg_atTop (sub_pos.mpr hr)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
    ring_nf
  have h3 := (h1.trans_tendsto h2).const_add L
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  field_simp
  ring

namespace NumberField

open mixedEmbedding fundamentalCone NumberField.Units InfinitePlace
open scoped nonZeroDivisors Pointwise

variable {K : Type} [Field K] [NumberField K]

open scoped Classical in
/-- **Counting by residue-sign data: the error term.** For `J` prime to `𝔪_f` and a finite set `W`
of residues mod `𝔪_f` with signs at `𝔪_∞`, the number of elements of `integerSet K` in `J`, of norm
`≤ T` and with residue-sign data in `W`, is
`T ∑_{t ∈ W} vol(normLeOne ∩ orthant t) / covolume (J 𝔪_f) + O(T ^ (1 - 1 / n))`: each class is a
translate of the lattice of `J 𝔪_f` in the orthant of its signs. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count-error
theorem Modulus.isBigO_card_integerSet_residueSign_mem_sub (𝔪 : Modulus K) {J : Ideal (𝓞 K)}
    (hJ : IsCoprime J 𝔪.finite) (hJ𝔫 : J * 𝔪.finite ∈ (Ideal (𝓞 K))⁰)
    (W : Finset ((𝓞 K ⧸ 𝔪.finite) × (𝔪.infinite → Bool))) :
    (fun T : ℝ ↦ (Nat.card {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ J ∧
      𝔪.residueSign (preimageOfMemIntegerSet a) ∈ W ∧
      mixedEmbedding.norm (a : mixedSpace K) ≤ T} : ℝ) -
      (∑ t ∈ W, volume.real (normLeOne K ∩ realOrthant 𝔪.infinite t.2)) /
        ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K ⟨J * 𝔪.finite, hJ𝔫⟩)) * T)
      =O[atTop] fun T ↦ T ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  -- a point `β_t ∈ J` in the residue class of every `t`
  have hβ (t : (𝓞 K ⧸ 𝔪.finite) × (𝔪.infinite → Bool)) :
      ∃ β r : 𝓞 K, β ∈ J ∧ β - r ∈ 𝔪.finite ∧ Ideal.Quotient.mk _ r = t.1 := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective t.1
    obtain ⟨j, hj, m, hm, hjm⟩ := Ideal.isCoprime_iff_exists.mp hJ
    refine ⟨r * j, r, J.mul_mem_left r hj, ?_, hr⟩
    rw [show r * j - r = -(r * m) by linear_combination r * hjm]
    exact 𝔪.finite.neg_mem (𝔪.finite.mul_mem_left r hm)
  choose β r hβJ hβr hr using hβ
  have hterm := fun (t : (𝓞 K ⧸ 𝔪.finite) × (𝔪.infinite → Bool)) (_ : t ∈ W) ↦
    isBigO_card_le_sub_vadd_realOrthant
      (idealLattice K (FractionalIdeal.mk0 K ⟨J * 𝔪.finite, hJ𝔫⟩)) (mixedEmbedding K (β t)) t.2
  have hsum := IsBigO.fun_sum hterm
  refine hsum.congr' (Eventually.of_forall fun T ↦ ?_) EventuallyEq.rfl
  simp only
  rw [𝔪.card_integerSet_residueSign_mem J W, Nat.cast_sum, Finset.sum_div, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← 𝔪.card_integerSet_residueSign_eq hJ hJ𝔫 (hβJ t) (hβr t) t.2 T, hr t]

open scoped Classical in
/-- **From counts to densities: the error term.** If `f x · w_K` counts the elements of
`integerSet K` in `J`, of norm `≤ x N J`, with residue-sign data in `W` (for `J ≠ 0` prime to
`𝔪_f`), then `f x` is `x ∑_{t ∈ W} vol(normLeOne ∩ orthant t) / (w_K N 𝔪_f 2^{-r₂} √|d_K|)` plus
`O(x ^ (1 - 1 / n))`, the main term being independent of `J`. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count-error
theorem Modulus.isBigO_sub_of_card_mul_torsionOrder (𝔪 : Modulus K) {J : Ideal (𝓞 K)}
    (hJ0 : J ≠ ⊥) (hJ : IsCoprime J 𝔪.finite)
    (W : Finset ((𝓞 K ⧸ 𝔪.finite) × (𝔪.infinite → Bool))) (f : ℝ → ℕ)
    (hf : ∀ x, f x * torsionOrder K = Nat.card {a : integerSet K //
      (preimageOfMemIntegerSet a : 𝓞 K) ∈ J ∧ 𝔪.residueSign (preimageOfMemIntegerSet a) ∈ W ∧
      mixedEmbedding.norm (a : mixedSpace K) ≤ x * Ideal.absNorm J}) :
    (fun x ↦ (f x : ℝ) - (∑ t ∈ W, volume.real (normLeOne K ∩ realOrthant 𝔪.infinite t.2)) /
        (torsionOrder K * Ideal.absNorm 𝔪.finite *
          ((2⁻¹ : ℝ) ^ nrComplexPlaces K * √|discr K|)) * x) =O[atTop]
      fun x ↦ x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  have hJ𝔫 : J * 𝔪.finite ∈ (Ideal (𝓞 K))⁰ := by
    refine mem_nonZeroDivisors_of_ne_zero ?_
    rw [Ne, Ideal.zero_eq_bot, Ideal.mul_eq_bot, not_or]
    exact ⟨hJ0, 𝔪.finite_ne_bot⟩
  have hJN : (0 : ℝ) < Ideal.absNorm J :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors ⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩)
  have hw : (0 : ℝ) < torsionOrder K := Nat.cast_pos.mpr (torsionOrder_pos K)
  have hcov : ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K ⟨J * 𝔪.finite, hJ𝔫⟩)) =
      Ideal.absNorm J * Ideal.absNorm 𝔪.finite * ((2⁻¹ : ℝ) ^ nrComplexPlaces K * √|discr K|) := by
    rw [covolume_idealLattice, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, map_mul]
    push_cast
    ring
  set r : ℝ := 1 - (Module.finrank ℚ K : ℝ)⁻¹ with hr
  -- the count at `x N J`, divided by `w_K`
  have h1 := ((𝔪.isBigO_card_integerSet_residueSign_mem_sub hJ hJ𝔫 W).comp_tendsto
    (tendsto_id.atTop_mul_const' hJN)).const_mul_left (torsionOrder K : ℝ)⁻¹
  have h2 : ((fun T ↦ T ^ r) ∘ fun x ↦ id x * (Ideal.absNorm J : ℝ)) =O[atTop]
      fun x ↦ x ^ r := by
    refine IsBigO.of_bound ((Ideal.absNorm J : ℝ) ^ r) ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    simp only [Function.comp_apply, id, Real.norm_eq_abs]
    rw [Real.mul_rpow hx hJN.le, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hJN r), mul_comm]
  refine (h1.trans h2).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  simp only [Function.comp_apply, id]
  rw [← hf x, hcov]
  have hn : (Ideal.absNorm 𝔪.finite : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨𝔪.finite, mem_nonZeroDivisors_of_ne_zero 𝔪.finite_ne_bot⟩).ne'
  have hc₀ : (2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(discr K : ℝ)| ≠ 0 :=
    (mul_pos (by positivity) (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr
      (discr_ne_zero K))))).ne'
  push_cast
  field_simp

open scoped Classical in
/-- **Ideals of bounded norm in a ray class: the error term.** The number of nonzero integral
ideals prime to `𝔪_f` in a ray class `c`, of norm `≤ x`, is
`κ_K φ(𝔪_f) x / (N 𝔪_f · #Cl_𝔪) + O(x ^ (1 - 1 / n))`, `n = [K : ℚ]`, where `κ_K` is the residue
of the Dedekind zeta function: the main term does not depend on `c`. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count-error
theorem RayClassGroup.isBigO_card_ofIdeal_sub (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    (fun x : ℝ ↦ (Nat.card {I : (Ideal (𝓞 K))⁰ // IsCoprime (I : Ideal (𝓞 K)) 𝔪.finite ∧
      RayClassGroup.ofIdeal 𝔪 I = c ∧ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x} : ℝ) -
      dedekindZeta_residue K * Nat.card (𝓞 K ⧸ 𝔪.finite)ˣ /
        (Ideal.absNorm 𝔪.finite * Nat.card (RayClassGroup 𝔪)) * x) =O[atTop]
      fun x ↦ x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  obtain ⟨J, hJ0, hJ, hJc⟩ := RayClassGroup.exists_ofIdeal_eq 𝔪 c⁻¹
  have hO := 𝔪.isBigO_sub_of_card_mul_torsionOrder hJ0 hJ _ _
    (𝔪.card_ofIdeal_eq_mul_torsionOrder hJ0 hJ hJc)
  -- the main term is the density of the ray class
  have hr : 1 - (Module.finrank ℚ K : ℝ)⁻¹ < 1 :=
    sub_lt_self 1 (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
  have hL := tendsto_nhds_unique (tendsto_div_atTop_of_isBigO_sub_mul hr hO)
    (RayClassGroup.tendsto_card_ofIdeal_eq_div 𝔪 c)
  rwa [hL] at hO

end NumberField
