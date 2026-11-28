/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.EffectiveDivisors

import GlobalClassFieldTheory.FunctionField.ConstantFieldExtension

/-!
# The zeta function of a global function field near `s = 1`

For a global function field `K` with constant field `𝔽_q`, let `Z(t) = ∑_{E ≥ 0} t ^ deg E` be the
zeta function as a power series in `t = q^{-s}`. This file proves the Euler product in logarithmic
form, `∑_v -log (1 - t ^ deg v) = log Z(t)` for `0 ≤ t < 1/q`, and, from the count of effective
divisors of large degree (`GlobalClassFieldTheory.Analytic.EffectiveDivisors`), the simple pole of
`Z` at `t = 1/q`. Consequently `∑_v q_v^{-s}` converges for `s > 1` and
`∑_v q_v^{-s} = log (1 / (s - 1)) + O(1)` as `s → 1⁺`.

## Main definitions

* `IsGlobalField.divisorZeta`: the zeta function `Z(t) = ∑_n D_n tⁿ`.

## Main statements

* `IsGlobalField.hasSum_neg_log_one_sub`: the Euler product `∑_v -log (1 - t ^ deg v) = log Z(t)`.
* `IsGlobalField.exists_abs_log_divisorZeta_sub_le`: `log Z(t) = log (1 / (1 - q t)) + O(1)`.
* `IsGlobalField.summable_natCard_residueField_rpow_neg`: `∑_v q_v^{-s}` converges for `s > 1`.
* `IsGlobalField.exists_forall_abs_tsum_rpow_neg_sub_log_le`:
  `∑_v q_v^{-s} = log (1 / (s - 1)) + O(1)` as `s → 1⁺`.

## Implementation notes

This file formalises the node `thm:ff-zeta-pole` of blueprint chapter `chap:analytic`, an input of
the node `thm:ff-chebotarev` (optional, research-level, sequenced last): the last statement is the
analytic input of Dirichlet densities of sets of places of a function field. The Euler product is
not proved as an identity of infinite products: the two finite comparisons
`∏_{v ∈ S} (1 - t ^ deg v)⁻¹ ≤ Z(t)` and `∑_{n ≤ N} D_n tⁿ ≤ ∏_{deg v ≤ N} (1 - t ^ deg v)⁻¹`, both
from the expansion of a finite product of truncated geometric series (`Finset.prod_univ_sum`), give
the logarithmic identity in the limit. Only real `t` are needed here.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.2), (9.1.3)
  (the analytic theory of function fields is not in NSW)

## Tags

zeta function, Euler product, function field, Dirichlet density
-/

@[expose] public noncomputable section

open IsDedekindDomain

namespace IsGlobalField

variable {K : Type} [Field K]

/-- The effective divisor `∑_{v ∈ S} x_v v` of a function `x : S → ℕ` on a finite set of places. -/
-- blueprint: thm:ff-zeta-pole
def divisorOfFun (S : Finset (FinitePlace K)) (x : S → ℕ) : FinitePlace K →₀ ℤ :=
  ∑ i : S, Finsupp.single (i : FinitePlace K) (x i : ℤ)

/-- The coefficient of `∑_{v ∈ S} x_v v` at `v ∈ S` is `x_v`. -/
-- blueprint: thm:ff-zeta-pole
theorem divisorOfFun_apply_of_mem {S : Finset (FinitePlace K)} (x : S → ℕ) {v : FinitePlace K}
    (hv : v ∈ S) : divisorOfFun S x v = x ⟨v, hv⟩ := by
  classical
  rw [divisorOfFun, Finsupp.finsetSum_apply, Finset.sum_eq_single ⟨v, hv⟩]
  · simp
  · intro i _ hi
    rw [Finsupp.single_eq_of_ne fun h ↦ hi (Subtype.ext h.symm)]
  · simp

/-- The coefficient of `∑_{v ∈ S} x_v v` at `v ∉ S` is `0`. -/
-- blueprint: thm:ff-zeta-pole
theorem divisorOfFun_apply_of_notMem {S : Finset (FinitePlace K)} (x : S → ℕ) {v : FinitePlace K}
    (hv : v ∉ S) : divisorOfFun S x v = 0 := by
  rw [divisorOfFun, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne fun h ↦ hv (h ▸ i.property)

/-- `∑_{v ∈ S} x_v v` is effective. -/
-- blueprint: thm:ff-zeta-pole
theorem divisorOfFun_nonneg (S : Finset (FinitePlace K)) (x : S → ℕ) : 0 ≤ divisorOfFun S x :=
  fun v ↦ by
    by_cases hv : v ∈ S
    · rw [Finsupp.coe_zero, Pi.zero_apply, divisorOfFun_apply_of_mem x hv]; positivity
    · rw [divisorOfFun_apply_of_notMem x hv]; rfl

/-- `x ↦ ∑_{v ∈ S} x_v v` is injective. -/
-- blueprint: thm:ff-zeta-pole
theorem divisorOfFun_injective (S : Finset (FinitePlace K)) :
    Function.Injective (divisorOfFun (K := K) S) := fun x y h ↦ funext fun i ↦ by
  have := congrArg (fun D ↦ D (i : FinitePlace K)) h
  simp only [divisorOfFun_apply_of_mem _ i.property] at this
  exact_mod_cast this

/-- `deg ∑_{v ∈ S} x_v v = ∑_{v ∈ S} x_v deg v`. -/
-- blueprint: thm:ff-zeta-pole
theorem divisorDegree_divisorOfFun (S : Finset (FinitePlace K)) (x : S → ℕ) :
    divisorDegree (divisorOfFun S x) = ∑ i : S, (x i : ℤ) * (i : FinitePlace K).degree := by
  simp [divisorOfFun, map_sum, divisorDegree_single]

/-- **The finite Euler product**: `∏_{v ∈ S} ∑_{k ≤ M} (t ^ deg v) ^ k` is the sum of
`t ^ deg E` over the effective divisors `E = ∑_{v ∈ S} x_v v` with `x_v ≤ M`
(`Finset.prod_univ_sum`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-zeta-pole
theorem prod_sum_range_pow_eq [DecidableEq (FinitePlace K)] (S : Finset (FinitePlace K)) (M : ℕ)
    (t : ℝ) :
    ∏ v ∈ S, ∑ k ∈ Finset.range (M + 1), (t ^ v.degree) ^ k =
      ∑ x ∈ Fintype.piFinset fun _ : S ↦ Finset.range (M + 1),
        t ^ (divisorDegree (divisorOfFun S x)).toNat := by
  rw [← Finset.prod_coe_sort, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [divisorDegree_divisorOfFun]
  have : (∑ i : S, (x i : ℤ) * ((i : FinitePlace K).degree : ℤ)).toNat =
      ∑ i : S, x i * (i : FinitePlace K).degree := by
    rw [← Int.toNat_natCast (∑ i : S, x i * (i : FinitePlace K).degree)]
    push_cast; rfl
  rw [this, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]


/-- `deg ∑_{v ∈ S} x_v v ≥ 0`. -/
-- blueprint: thm:ff-zeta-pole
theorem divisorDegree_divisorOfFun_nonneg (S : Finset (FinitePlace K)) (x : S → ℕ) :
    0 ≤ divisorDegree (divisorOfFun S x) := by
  rw [divisorDegree_divisorOfFun]
  exact Finset.sum_nonneg fun i _ ↦ by positivity

variable [IsGlobalField K]

/-- A finite Euler product is bounded by `Z(t) = ∑_n D_n tⁿ`, `D_n` the number of effective divisors
of degree `n`: the divisors `∑_{v ∈ S} x_v v` of degree `n` are among those `D_n`. (Not in NSW;
standard.) -/
-- blueprint: thm:ff-zeta-pole
theorem sum_piFinset_le_tsum (p : ℕ) [Fact p.Prime] [CharP K p] [DecidableEq (FinitePlace K)]
    (S : Finset (FinitePlace K)) (M : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hsum : Summable fun n : ℕ ↦
      (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℝ) * t ^ n) :
    ∑ x ∈ Fintype.piFinset (fun _ : S ↦ Finset.range (M + 1)),
        t ^ (divisorDegree (divisorOfFun S x)).toNat ≤
      ∑' n : ℕ, (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℝ) *
        t ^ n := by
  classical
  set P := Fintype.piFinset (fun _ : S ↦ Finset.range (M + 1))
  set g : (S → ℕ) → ℕ := fun x ↦ (divisorDegree (divisorOfFun S x)).toNat
  rw [Finset.sum_comp (fun n ↦ t ^ n) g]
  refine le_trans (Finset.sum_le_sum fun n _ ↦ ?_) (Summable.sum_le_tsum _
    (fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht n)) hsum)
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht n)
  have hfin := finite_setOf_nonneg_divisorDegree_eq (K := K) p n
  rw [show Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} = hfin.toFinset.card
    from Nat.card_eq_card_finite_toFinset hfin]
  refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (divisorOfFun S) (fun x hx ↦ ?_)
    (divisorOfFun_injective S).injOn)
  rw [Finset.coe_filter, Set.mem_ofPred_eq] at hx
  rw [Finset.mem_coe, Set.Finite.mem_toFinset]
  refine ⟨divisorOfFun_nonneg S x, ?_⟩
  rw [← hx.2, Int.toNat_of_nonneg (divisorDegree_divisorOfFun_nonneg S x)]


omit [IsGlobalField K] in
/-- `E_v deg v ≤ deg E` for an effective divisor `E`. -/
-- blueprint: thm:ff-zeta-pole
theorem mul_degree_le_divisorDegree {E : FinitePlace K →₀ ℤ} (hE : 0 ≤ E) (v : FinitePlace K) :
    E v * (v.degree : ℤ) ≤ divisorDegree E := by
  by_cases hv : v ∈ E.support
  · rw [divisorDegree_eq_sum]
    exact Finset.single_le_sum (fun w _ ↦ mul_nonneg (hE w) (Nat.cast_nonneg _)) hv
  · rw [Finsupp.notMem_support_iff.1 hv, zero_mul, divisorDegree_eq_sum]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (hE w) (Nat.cast_nonneg _)

/-- The truncation `∑_{n ≤ N} D_n tⁿ` is bounded by the finite Euler product over the places of
degree `≤ N`: an effective divisor of degree `≤ N` is `∑_{deg v ≤ N} x_v v` with `x_v ≤ N`. (Not in
NSW; standard.) -/
-- blueprint: thm:ff-zeta-pole
theorem sum_range_le_sum_piFinset (p : ℕ) [Fact p.Prime] [CharP K p] [DecidableEq (FinitePlace K)]
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ n ∈ Finset.range (N + 1),
        (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℝ) * t ^ n ≤
      ∑ x ∈ Fintype.piFinset (fun _ : (finite_setOf_degree_le (K := K) p N).toFinset ↦
          Finset.range (N + 1)),
        t ^ (divisorDegree
          (divisorOfFun (finite_setOf_degree_le (K := K) p N).toFinset x)).toNat := by
  classical
  set S := (finite_setOf_degree_le (K := K) p N).toFinset
  set P := Fintype.piFinset (fun _ : S ↦ Finset.range (N + 1))
  have hdeg := FinitePlace.degree_pos K p
  set T : ℕ → Finset (FinitePlace K →₀ ℤ) :=
    fun n ↦ (finite_setOf_nonneg_divisorDegree_eq (K := K) p n).toFinset
  have hT (n : ℕ) : (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℝ) *
      t ^ n = ∑ E ∈ T n, t ^ (divisorDegree E).toNat := by
    have hc : ∀ E ∈ T n, t ^ (divisorDegree E).toNat = t ^ n := fun E hE ↦ by
      rw [Set.Finite.mem_toFinset] at hE
      rw [hE.2, Int.toNat_natCast]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
      show Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} = (T n).card from
        Nat.card_eq_card_finite_toFinset (finite_setOf_nonneg_divisorDegree_eq (K := K) p n)]
  rw [Finset.sum_congr rfl fun n _ ↦ hT n, ← Finset.sum_biUnion fun n _ m _ hnm ↦ by
    refine Finset.disjoint_left.2 fun E hn hm ↦ hnm ?_
    rw [Set.Finite.mem_toFinset] at hn hm
    exact_mod_cast hn.2.symm.trans hm.2]
  -- every effective divisor of degree `≤ N` is `∑_{v ∈ S} x_v v` for some `x ∈ P`
  have hsub : (Finset.range (N + 1)).biUnion T ⊆ P.image (divisorOfFun S) := by
    intro E hE
    obtain ⟨n, hn, hE⟩ := Finset.mem_biUnion.1 hE
    rw [Set.Finite.mem_toFinset] at hE
    rw [Finset.mem_range] at hn
    have hle (v : FinitePlace K) (hv : v ∈ E.support) : v ∈ S ∧ E v ≤ N := by
      have h1 := mul_degree_le_divisorDegree hE.1 v
      have h2 : (1 : ℤ) ≤ E v := by
        have h0 : (0 : ℤ) ≤ E v := hE.1 v
        have := Finsupp.mem_support_iff.1 hv
        omega
      have h3 : (1 : ℤ) ≤ (v.degree : ℤ) := by exact_mod_cast hdeg v
      rw [hE.2] at h1
      refine ⟨?_, ?_⟩
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        have : (v.degree : ℤ) ≤ n := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h2) h1
        omega
      · have : E v ≤ n := le_trans (le_mul_of_one_le_right (hE.1 v) h3) h1
        omega
    refine Finset.mem_image.2 ⟨fun i ↦ (E i).toNat, Fintype.mem_piFinset.2 fun i ↦ ?_, ?_⟩
    · rw [Finset.mem_range]
      by_cases hi : (i : FinitePlace K) ∈ E.support
      · have := (hle _ hi).2
        omega
      · rw [Finsupp.notMem_support_iff.1 hi]
        omega
    · ext v
      by_cases hv : v ∈ S
      · rw [divisorOfFun_apply_of_mem _ hv, Int.toNat_of_nonneg (hE.1 v)]
      · rw [divisorOfFun_apply_of_notMem _ hv]
        by_contra h
        exact hv (hle v (Finsupp.mem_support_iff.2 (Ne.symm h))).1
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg ht _).trans ?_
  rw [Finset.sum_image (divisorOfFun_injective S).injOn]


/-- `L(0)` contains `0` and `1`: `q₀ = #L(0) ≥ 2`. -/
-- blueprint: thm:ff-zeta-pole
theorem one_lt_natCard_riemannRochSpace_zero (p : ℕ) [Fact p.Prime] [CharP K p] :
    1 < Nat.card (riemannRochSpace (0 : FinitePlace K →₀ ℤ)) := by
  have := finite_riemannRochSpace (K := K) p 0
  have h1 : (1 : K) ∈ riemannRochSpace (0 : FinitePlace K →₀ ℤ) :=
    mem_riemannRochSpace.2 fun v ↦ by simp
  have : Nontrivial (riemannRochSpace (0 : FinitePlace K →₀ ℤ)) :=
    ⟨⟨0, ⟨1, h1⟩, fun h ↦ one_ne_zero (congrArg Subtype.val h).symm⟩⟩
  exact Finite.one_lt_card

/-- The class number is positive. -/
-- blueprint: thm:ff-zeta-pole
theorem one_le_natCard_degreeZeroClasses (p : ℕ) [Fact p.Prime] [CharP K p] :
    1 ≤ Nat.card (degreeZeroClasses (K := K)) := by
  have := finite_degreeZeroClasses (K := K) p
  exact Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'

/-- `D_n ≤ C qⁿ` for all `n` (`exists_forall_natCard_nonneg_divisorDegree_eq` for `n` large). -/
-- blueprint: thm:ff-zeta-pole
theorem exists_natCard_nonneg_divisorDegree_le (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℝ) ≤
        C * (constantFieldCard K : ℝ) ^ n := by
  obtain ⟨n₁, hn₁⟩ := exists_forall_natCard_nonneg_divisorDegree_eq (K := K) p
  set q₀ : ℝ := (Nat.card (riemannRochSpace (0 : FinitePlace K →₀ ℤ)) : ℝ)
  set c₀ : ℝ := q₀ / (((algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔
    AdeleRing.divisorSubgroup 0).index : ℝ)
  set h : ℝ := (Nat.card (degreeZeroClasses (K := K)) : ℝ)
  have hq₀ : (2 : ℝ) ≤ q₀ := by
    simp only [q₀]
    exact_mod_cast one_lt_natCard_riemannRochSpace_zero (K := K) p
  have hc₀ : 0 < c₀ := natCard_riemannRochSpace_zero_div_index_pos p
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hq : (1 : ℝ) ≤ constantFieldCard K := by
    exact_mod_cast (one_lt_constantFieldCard (K := K) p).le
  set C₂ : ℝ := ∑ n ∈ Finset.range n₁.toNat,
    (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℝ)
  refine ⟨h * c₀ + C₂, add_nonneg (mul_nonneg hh hc₀.le)
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _), fun n ↦ ?_⟩
  have hqn : (1 : ℝ) ≤ (constantFieldCard K : ℝ) ^ n := one_le_pow₀ hq
  by_cases hn : n₁ ≤ n
  · have e := hn₁ n hn
    rw [zpow_natCast] at e
    have : (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℝ) ≤
        h * c₀ * (constantFieldCard K : ℝ) ^ n := by
      have h0 : (0 : ℝ) ≤ Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} :=
        Nat.cast_nonneg _
      nlinarith [mul_nonneg h0 (sub_nonneg.2 hq₀)]
    have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    nlinarith
  · have hmem : n ∈ Finset.range n₁.toNat := Finset.mem_range.2 (by omega)
    have h1 := Finset.single_le_sum (f := fun n : ℕ ↦
      (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) hmem
    have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    nlinarith [mul_nonneg (mul_nonneg hh hc₀.le) (le_trans zero_le_one hqn)]


omit [IsGlobalField K] in
/-- The **zeta function** `Z(t) = ∑_{E ≥ 0} t ^ deg E = ∑_n D_n tⁿ` of a function field, as a power
series in `t = q^{-s}` (`ζ_K(s) = Z(q^{-s})`), `D_n` the number of effective divisors of degree `n`.
(Not in NSW; standard.) -/
-- blueprint: thm:ff-zeta-pole
def divisorZeta (K : Type) [Field K] (t : ℝ) : ℝ :=
  ∑' n : ℕ, (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℝ) * t ^ n

/-- `Z(t)` converges for `0 ≤ t < 1/q` (`D_n ≤ C qⁿ`). -/
-- blueprint: thm:ff-zeta-pole
theorem summable_divisorZeta (p : ℕ) [Fact p.Prime] [CharP K p] {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t * constantFieldCard K < 1) :
    Summable fun n : ℕ ↦
      (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℝ) * t ^ n := by
  obtain ⟨C, hC0, hC⟩ := exists_natCard_nonneg_divisorDegree_le (K := K) p
  have hq : (0 : ℝ) ≤ constantFieldCard K := Nat.cast_nonneg _
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 n))
    (fun n ↦ ?_) ((summable_geometric_of_lt_one (mul_nonneg ht0 hq) ht).mul_left C)
  calc _ ≤ C * (constantFieldCard K : ℝ) ^ n * t ^ n :=
        mul_le_mul_of_nonneg_right (hC n) (pow_nonneg ht0 n)
    _ = C * (t * constantFieldCard K) ^ n := by rw [mul_pow, mul_comm (t ^ n)]; ring

/-- `t ^ deg v < 1` for `0 ≤ t < 1/q`. -/
-- blueprint: thm:ff-zeta-pole
theorem pow_degree_lt_one_of_mul_lt_one (p : ℕ) [Fact p.Prime] [CharP K p] {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t * constantFieldCard K < 1) (v : FinitePlace K) : t ^ v.degree < 1 := by
  have hq : (1 : ℝ) ≤ constantFieldCard K := by
    exact_mod_cast (one_lt_constantFieldCard (K := K) p).le
  have ht1 : t < 1 := lt_of_le_of_lt (le_mul_of_one_le_right ht0 hq) ht
  exact pow_lt_one₀ ht0 ht1 (FinitePlace.degree_pos K p v).ne'

/-- `∏_{v ∈ S} (1 - t ^ deg v)⁻¹ ≤ Z(t)` for a finite set of places (`sum_piFinset_le_tsum`, in
the limit `M → ∞`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-zeta-pole
theorem prod_inv_one_sub_le_divisorZeta (p : ℕ) [Fact p.Prime] [CharP K p]
    (S : Finset (FinitePlace K)) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t * constantFieldCard K < 1) :
    ∏ v ∈ S, (1 - t ^ v.degree)⁻¹ ≤ divisorZeta K t := by
  classical
  have hlim : Filter.Tendsto (fun M : ℕ ↦ ∏ v ∈ S, ∑ k ∈ Finset.range (M + 1), (t ^ v.degree) ^ k)
      Filter.atTop (nhds (∏ v ∈ S, (1 - t ^ v.degree)⁻¹)) :=
    tendsto_finsetProd S fun v _ ↦ ((hasSum_geometric_of_lt_one (pow_nonneg ht0 _)
      (pow_degree_lt_one_of_mul_lt_one p ht0 ht v)).tendsto_sum_nat).comp
        (Filter.tendsto_add_atTop_nat 1)
  refine le_of_tendsto' hlim fun M ↦ ?_
  rw [prod_sum_range_pow_eq]
  exact sum_piFinset_le_tsum p S M ht0 (summable_divisorZeta p ht0 ht)

/-- `∑_{n ≤ N} D_n tⁿ ≤ ∏_{deg v ≤ N} (1 - t ^ deg v)⁻¹` (`sum_range_le_sum_piFinset`). (Not in
NSW; standard.) -/
-- blueprint: thm:ff-zeta-pole
theorem sum_range_le_prod_inv_one_sub (p : ℕ) [Fact p.Prime] [CharP K p] (N : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t * constantFieldCard K < 1) :
    ∑ n ∈ Finset.range (N + 1),
        (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℝ) * t ^ n ≤
      ∏ v ∈ (finite_setOf_degree_le (K := K) p N).toFinset, (1 - t ^ v.degree)⁻¹ := by
  classical
  refine (sum_range_le_sum_piFinset p N ht0).trans ?_
  rw [← prod_sum_range_pow_eq]
  refine Finset.prod_le_prod₀
    (fun v _ ↦ Finset.sum_nonneg fun k _ ↦ pow_nonneg (pow_nonneg ht0 _) k) fun v _ ↦ ?_
  exact Summable.sum_le_tsum _ (fun k _ ↦ pow_nonneg (pow_nonneg ht0 _) k)
    (summable_geometric_of_lt_one (pow_nonneg ht0 _)
      (pow_degree_lt_one_of_mul_lt_one p ht0 ht v)) |>.trans_eq
    (tsum_geometric_of_lt_one (pow_nonneg ht0 _) (pow_degree_lt_one_of_mul_lt_one p ht0 ht v))


/-- `Z(t) ≥ D_0 = 1`. -/
-- blueprint: thm:ff-zeta-pole
theorem one_le_divisorZeta (p : ℕ) [Fact p.Prime] [CharP K p] {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t * constantFieldCard K < 1) : 1 ≤ divisorZeta K t := by
  have hs := summable_divisorZeta p ht0 ht
  refine le_trans ?_ (hs.le_tsum 0 fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 n))
  have := (finite_setOf_nonneg_divisorDegree_eq (K := K) p 0).to_subtype
  have : Nonempty {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = ((0 : ℕ) : ℤ)} :=
    ⟨⟨0, le_rfl, by simp⟩⟩
  simp only [pow_zero, mul_one, Nat.one_le_cast]
  exact Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'

/-- **The Euler product**, logarithmic form: `∑_v -log (1 - t ^ deg v) = log Z(t)` for
`0 ≤ t < 1/q`, from the two finite comparisons `prod_inv_one_sub_le_divisorZeta` and
`sum_range_le_prod_inv_one_sub`. (Not in NSW; standard.) -/
-- blueprint: thm:ff-zeta-pole
theorem hasSum_neg_log_one_sub (p : ℕ) [Fact p.Prime] [CharP K p] {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t * constantFieldCard K < 1) :
    HasSum (fun v : FinitePlace K ↦ -Real.log (1 - t ^ v.degree)) (Real.log (divisorZeta K t)) := by
  classical
  have hlt := pow_degree_lt_one_of_mul_lt_one p ht0 ht
  have hpos (v : FinitePlace K) : 0 < 1 - t ^ v.degree := sub_pos.2 (hlt v)
  have hnn (v : FinitePlace K) : 0 ≤ -Real.log (1 - t ^ v.degree) :=
    neg_nonneg.2 (Real.log_nonpos (hpos v).le (by linarith [pow_nonneg ht0 v.degree]))
  have hZ := one_le_divisorZeta p ht0 ht
  -- `∑_{v ∈ S} -log (1 - t ^ deg v) = log ∏_{v ∈ S} (1 - t ^ deg v)⁻¹`
  have hlog (S : Finset (FinitePlace K)) : ∑ v ∈ S, -Real.log (1 - t ^ v.degree) =
      Real.log (∏ v ∈ S, (1 - t ^ v.degree)⁻¹) := by
    rw [Real.log_prod fun v _ ↦ (inv_pos.2 (hpos v)).ne']
    exact Finset.sum_congr rfl fun v _ ↦ by rw [Real.log_inv]
  have hle (S : Finset (FinitePlace K)) :
      ∑ v ∈ S, -Real.log (1 - t ^ v.degree) ≤ Real.log (divisorZeta K t) := by
    rw [hlog]
    exact Real.log_le_log (Finset.prod_pos fun v _ ↦ inv_pos.2 (hpos v))
      (prod_inv_one_sub_le_divisorZeta p S ht0 ht)
  have hs : Summable fun v : FinitePlace K ↦ -Real.log (1 - t ^ v.degree) :=
    summable_of_sum_le hnn hle
  refine (hs.hasSum_iff).2 (le_antisymm (hs.tsum_le_of_sum_le hle) ?_)
  -- `log Z(t) = lim log (∑_{n ≤ N} D_n tⁿ) ≤ ∑' v, -log (1 - t ^ deg v)`
  have hZs := summable_divisorZeta p ht0 ht
  have hlim : Filter.Tendsto (fun N : ℕ ↦ Real.log (∑ n ∈ Finset.range (N + 1),
      (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℝ) * t ^ n))
      Filter.atTop (nhds (Real.log (divisorZeta K t))) :=
    ((Real.continuousAt_log (by linarith)).tendsto).comp
      (hZs.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
  refine le_of_tendsto' hlim fun N ↦ ?_
  have h0 : 0 < ∑ n ∈ Finset.range (N + 1),
      (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℝ) * t ^ n := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun n : ℕ ↦
      (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℝ) * t ^ n)
      (fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 n)) (Finset.mem_range.2 N.succ_pos))
    have := (finite_setOf_nonneg_divisorDegree_eq (K := K) p 0).to_subtype
    have : Nonempty {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = ((0 : ℕ) : ℤ)} :=
      ⟨⟨0, le_rfl, by simp⟩⟩
    simp only [pow_zero, mul_one, Nat.cast_pos]
    exact Nat.card_pos
  calc _ ≤ Real.log (∏ v ∈ (finite_setOf_degree_le (K := K) p N).toFinset,
        (1 - t ^ v.degree)⁻¹) := Real.log_le_log h0 (sum_range_le_prod_inv_one_sub p N ht0 ht)
    _ = _ := (hlog _).symm
    _ ≤ _ := hs.sum_le_tsum _ fun v _ ↦ hnn v


/-- `Z` is monotone on `[0, 1/q)`. -/
-- blueprint: thm:ff-zeta-pole
theorem divisorZeta_mono (p : ℕ) [Fact p.Prime] [CharP K p] {t t' : ℝ} (ht0 : 0 ≤ t) (htt' : t ≤ t')
    (ht' : t' * constantFieldCard K < 1) : divisorZeta K t ≤ divisorZeta K t' :=
  (summable_divisorZeta p ht0 (lt_of_le_of_lt (mul_le_mul_of_nonneg_right htt'
    (Nat.cast_nonneg _)) ht')).tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht0 htt' n) (Nat.cast_nonneg _))
    (summable_divisorZeta p (ht0.trans htt') ht')

/-- **`∑_v t ^ deg v = log Z(t) + O(1)`** on `[0, 1/q)`: `x ≤ -log (1 - x) ≤ x + 2 x²` for
`0 ≤ x ≤ 1/2`, and `∑_v t ^ {2 deg v} ≤ log Z(t²) ≤ log Z(q⁻²)` (`hasSum_neg_log_one_sub`). (Not in
NSW; standard.) -/
-- blueprint: thm:ff-zeta-pole
theorem summable_and_abs_tsum_sub_log_divisorZeta_le (p : ℕ) [Fact p.Prime] [CharP K p] {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t * constantFieldCard K < 1) :
    Summable (fun v : FinitePlace K ↦ t ^ v.degree) ∧
      |∑' v : FinitePlace K, t ^ v.degree - Real.log (divisorZeta K t)| ≤
        2 * Real.log (divisorZeta K ((constantFieldCard K : ℝ)⁻¹ ^ 2)) := by
  have hq : (2 : ℝ) ≤ constantFieldCard K := by exact_mod_cast one_lt_constantFieldCard (K := K) p
  have hqpos : (0 : ℝ) < constantFieldCard K := by linarith
  have hlt := pow_degree_lt_one_of_mul_lt_one p ht0 ht
  have ht1 : t ≤ 1 / 2 := by
    rw [le_div_iff₀ two_pos]
    nlinarith
  have hx (v : FinitePlace K) : t ^ v.degree ≤ 1 / 2 :=
    (pow_le_of_le_one ht0 (by linarith) (FinitePlace.degree_pos K p v).ne').trans ht1
  -- `x ≤ -log (1 - x) ≤ x + 2 x²` for `0 ≤ x ≤ 1/2`
  have h₁ (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) : x ≤ -Real.log (1 - x) := by
    have := Real.log_le_sub_one_of_pos (sub_pos.2 hx1)
    linarith
  have h₂ (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
    have hpos : 0 < 1 - x := by linarith
    have := Real.one_sub_inv_le_log_of_pos hpos
    have e : (1 - x)⁻¹ - 1 ≤ x + 2 * x ^ 2 := by
      rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
      nlinarith
    linarith
  have hF := hasSum_neg_log_one_sub p ht0 ht
  have htq : t ≤ (constantFieldCard K : ℝ)⁻¹ := by
    rw [← one_div, le_div_iff₀ hqpos]
    linarith
  have hq2 : (constantFieldCard K : ℝ)⁻¹ ^ 2 * constantFieldCard K < 1 := by
    rw [sq, mul_assoc, inv_mul_cancel₀ hqpos.ne', mul_one, inv_lt_one₀ hqpos]
    linarith
  have ht2 : t ^ 2 * constantFieldCard K < 1 := by
    have : t ^ 2 ≤ t := by nlinarith
    nlinarith
  have hF2 := hasSum_neg_log_one_sub p (sq_nonneg t) ht2
  have hs : Summable fun v : FinitePlace K ↦ t ^ v.degree :=
    Summable.of_nonneg_of_le (fun v ↦ pow_nonneg ht0 _) (fun v ↦ h₁ _ (pow_nonneg ht0 _) (hlt v))
      hF.summable
  have hs2 : Summable fun v : FinitePlace K ↦ (t ^ 2) ^ v.degree :=
    Summable.of_nonneg_of_le (fun v ↦ pow_nonneg (sq_nonneg t) _)
      (fun v ↦ h₁ _ (pow_nonneg (sq_nonneg t) _)
        (pow_degree_lt_one_of_mul_lt_one p (sq_nonneg t) ht2 v))
      hF2.summable
  refine ⟨hs, abs_le.2 ⟨?_, ?_⟩⟩
  · -- `log Z(t) ≤ ∑ x + 2 ∑ x² ≤ ∑ x + 2 log Z(q⁻²)`
    have e1 : Real.log (divisorZeta K t) ≤ ∑' v : FinitePlace K, t ^ v.degree +
        2 * ∑' v : FinitePlace K, (t ^ 2) ^ v.degree := by
      rw [← hF.tsum_eq, ← tsum_mul_left, ← hs.tsum_add (hs2.mul_left 2)]
      refine hF.summable.tsum_le_tsum (fun v ↦ ?_) (hs.add (hs2.mul_left 2))
      refine (h₂ _ (pow_nonneg ht0 _) (hx v)).trans_eq ?_
      rw [← pow_mul, ← pow_mul, mul_comm v.degree 2]
    have e2 : ∑' v : FinitePlace K, (t ^ 2) ^ v.degree ≤
        Real.log (divisorZeta K ((constantFieldCard K : ℝ)⁻¹ ^ 2)) := by
      refine le_trans (hs2.tsum_le_tsum (fun v ↦ h₁ _ (pow_nonneg (sq_nonneg t) _)
        (pow_degree_lt_one_of_mul_lt_one p (sq_nonneg t) ht2 v)) hF2.summable) ?_
      rw [hF2.tsum_eq]
      refine Real.log_le_log (by linarith [one_le_divisorZeta p (sq_nonneg t) ht2])
        (divisorZeta_mono p (sq_nonneg t) (pow_le_pow_left₀ ht0 htq 2) hq2)
    linarith
  · -- `∑ x ≤ ∑ -log (1 - x) = log Z(t)`
    rw [← hF.tsum_eq]
    have := hs.tsum_le_tsum (fun v ↦ h₁ _ (pow_nonneg ht0 _) (hlt v)) hF.summable
    have h0 : 0 ≤ Real.log (divisorZeta K ((constantFieldCard K : ℝ)⁻¹ ^ 2)) :=
      Real.log_nonneg (one_le_divisorZeta p (by positivity) hq2)
    linarith


/-- **The simple pole of `Z` at `t = 1/q`**: `log Z(t) = log (1 / (1 - q t)) + O(1)` on
`[1/(2q), 1/q)`, from `D_n ≤ C qⁿ` and `D_n ≥ A qⁿ` for `n` large
(`exists_forall_natCard_nonneg_divisorDegree_eq`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-zeta-pole
theorem exists_abs_log_divisorZeta_sub_le (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ 2 * (t * constantFieldCard K) → t * constantFieldCard K < 1 →
      |Real.log (divisorZeta K t) - Real.log (1 / (1 - t * constantFieldCard K))| ≤ C := by
  set q : ℝ := (constantFieldCard K : ℝ)
  have hq : (2 : ℝ) ≤ q := by
    simp only [q]
    exact_mod_cast one_lt_constantFieldCard (K := K) p
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_natCard_nonneg_divisorDegree_le (K := K) p
  obtain ⟨n₁, hn₁⟩ := exists_forall_natCard_nonneg_divisorDegree_eq (K := K) p
  set q₀ : ℝ := (Nat.card (riemannRochSpace (0 : FinitePlace K →₀ ℤ)) : ℝ)
  set c₀ : ℝ := q₀ / (((algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔
    AdeleRing.divisorSubgroup 0).index : ℝ)
  set h : ℝ := (Nat.card (degreeZeroClasses (K := K)) : ℝ)
  have hq₀ : (2 : ℝ) ≤ q₀ := by
    simp only [q₀]
    exact_mod_cast one_lt_natCard_riemannRochSpace_zero (K := K) p
  have hc₀ : 0 < c₀ := natCard_riemannRochSpace_zero_div_index_pos p
  have hh : (1 : ℝ) ≤ h := by
    simp only [h]
    exact_mod_cast one_le_natCard_degreeZeroClasses (K := K) p
  obtain ⟨n₂, hn₂⟩ := pow_unbounded_of_one_lt (max (2 / c₀) 1) (by linarith : (1 : ℝ) < q)
  set m : ℕ := max n₂ n₁.toNat
  have hm (k : ℕ) : (h * c₀ / (2 * (q₀ - 1))) * q ^ (k + m) ≤
      (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = ((k + m : ℕ) : ℤ)} : ℝ) := by
    have e := hn₁ ((k + m : ℕ) : ℤ) (by omega)
    rw [zpow_natCast] at e
    have hqk : 2 / c₀ ≤ q ^ (k + m) := by
      refine (le_max_left _ _).trans (hn₂.le.trans (pow_le_pow_right₀ (by linarith) (by omega)))
    have hc : 1 ≤ c₀ * q ^ (k + m) / 2 := by
      rw [div_le_iff₀ hc₀] at hqk
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  set A : ℝ := h * c₀ / (2 * (q₀ - 1))
  have hA : 0 < A := div_pos (mul_pos (by linarith) hc₀) (by linarith)
  refine ⟨max |Real.log (A * (1 / 2) ^ m)| |Real.log C₁|, fun t ht₁ ht ↦ ?_⟩
  have hqpos : 0 < q := by linarith
  have ht0 : 0 ≤ t := by
    by_contra h0
    have : t * q < 0 := mul_neg_of_neg_of_pos (not_le.1 h0) hqpos
    linarith
  set x := t * q
  have hx0 : 0 ≤ x := mul_nonneg ht0 hqpos.le
  have hx1 : 0 < 1 - x := sub_pos.2 ht
  have hsum := summable_divisorZeta p ht0 ht
  have hgeom := summable_geometric_of_lt_one hx0 ht
  -- `Z(t) ≤ C₁ / (1 - x)`
  have hup : divisorZeta K t ≤ C₁ / (1 - x) := by
    rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one hx0 ht, ← tsum_mul_left]
    refine hsum.tsum_le_tsum (fun n ↦ ?_) (hgeom.mul_left C₁)
    calc _ ≤ C₁ * q ^ n * t ^ n := mul_le_mul_of_nonneg_right (hC₁ n) (pow_nonneg ht0 n)
      _ = C₁ * x ^ n := by rw [mul_assoc, ← mul_pow, mul_comm q t]
  -- `Z(t) ≥ A xᵐ / (1 - x) ≥ A (1/2)ᵐ / (1 - x)`
  have hlow : A * (1 / 2) ^ m / (1 - x) ≤ divisorZeta K t := by
    have hsplit := (Summable.sum_add_tsum_nat_add m hsum).symm
    have hfin : 0 ≤ ∑ i ∈ Finset.range m,
        (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = i} : ℝ) * t ^ i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 i)
    have htail : A * x ^ m / (1 - x) ≤ ∑' k : ℕ,
        (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = ((k + m : ℕ) : ℤ)} : ℝ) *
          t ^ (k + m) := by
      rw [div_eq_mul_inv, ← tsum_geometric_of_lt_one hx0 ht, ← tsum_mul_left]
      refine (hgeom.mul_left (A * x ^ m)).tsum_le_tsum (fun k ↦ ?_)
        ((summable_nat_add_iff m).2 hsum)
      calc A * x ^ m * x ^ k = A * q ^ (k + m) * t ^ (k + m) := by
            rw [mul_assoc, ← pow_add, add_comm m k, mul_assoc, ← mul_pow, mul_comm q t]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hm k) (pow_nonneg ht0 _)
    have hxm : (1 / 2 : ℝ) ^ m ≤ x ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
    rw [divisorZeta, hsplit]
    calc A * (1 / 2) ^ m / (1 - x) ≤ A * x ^ m / (1 - x) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxm hA.le) hx1.le
      _ ≤ _ := htail
      _ ≤ _ := le_add_of_nonneg_left hfin
  have hZ := one_le_divisorZeta p ht0 ht
  have hc₁ : 0 < A * (1 / 2) ^ m := mul_pos hA (by positivity)
  have hC₁ : 0 < C₁ := by
    by_contra h0
    have : C₁ / (1 - x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) hx1.le
    linarith
  -- take logarithms
  have e : Real.log (divisorZeta K t) - Real.log (1 / (1 - x)) =
      Real.log (divisorZeta K t * (1 - x)) := by
    rw [Real.log_mul (by linarith) hx1.ne', one_div, Real.log_inv, sub_neg_eq_add]
  rw [e, abs_le]
  constructor
  · refine le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le _) ?_)
    refine Real.log_le_log hc₁ ?_
    rwa [div_le_iff₀ hx1] at hlow
  · refine le_trans ?_ ((le_abs_self _).trans (le_max_right _ _))
    refine Real.log_le_log (mul_pos (by linarith) hx1) ?_
    rwa [le_div_iff₀ hx1] at hup


/-- `q_v^{-s} = (q^{-s}) ^ deg v` (`FinitePlace.natCard_residueField_eq_pow_degree`). -/
-- blueprint: thm:ff-zeta-pole
theorem natCard_residueField_rpow_neg (p : ℕ) [Fact p.Prime] [CharP K p] (v : FinitePlace K)
    (s : ℝ) : (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) =
      ((constantFieldCard K : ℝ) ^ (-s)) ^ v.degree := by
  have hq : (0 : ℝ) ≤ constantFieldCard K := Nat.cast_nonneg _
  rw [FinitePlace.natCard_residueField_eq_pow_degree K p, Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hq, mul_comm, Real.rpow_mul hq, Real.rpow_natCast]

/-- **`∑_v q_v^{-s}` converges for `s > 1`** for a global function field (NSW (9.1.2), tacitly). -/
-- blueprint: thm:ff-zeta-pole
theorem summable_natCard_residueField_rpow_neg (p : ℕ) [Fact p.Prime] [CharP K p] {s : ℝ}
    (hs : 1 < s) :
    Summable fun v : FinitePlace K ↦ (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) := by
  have hq : (1 : ℝ) < constantFieldCard K := by exact_mod_cast one_lt_constantFieldCard (K := K) p
  have ht : (constantFieldCard K : ℝ) ^ (-s) * constantFieldCard K < 1 := by
    rw [← Real.rpow_add_one (by linarith)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  simp_rw [natCard_residueField_rpow_neg p]
  exact (summable_and_abs_tsum_sub_log_divisorZeta_le p (by positivity) ht).1

/-- **`∑_v q_v^{-s} = log (1 / (s - 1)) + O(1)` as `s → 1⁺`** for a global function field: with
`t = q^{-s}`, `summable_and_abs_tsum_sub_log_divisorZeta_le`, the simple pole
`exists_abs_log_divisorZeta_sub_le` and `u/2 ≤ 1 - e^{-u} ≤ u` for `u = (s - 1) log q ≤ log 2`. This
is the analytic input of Dirichlet densities over function fields (NSW (9.1.2): the denominator of
the Dirichlet density tends to `∞` like `log (1 / (s - 1))`). -/
-- blueprint: thm:ff-zeta-pole
theorem exists_forall_abs_tsum_rpow_neg_sub_log_le (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ C : ℝ, ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1),
      |∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) -
        Real.log (1 / (s - 1))| ≤ C := by
  set q : ℝ := (constantFieldCard K : ℝ)
  have hq : (2 : ℝ) ≤ q := by
    simp only [q]
    exact_mod_cast one_lt_constantFieldCard (K := K) p
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  obtain ⟨C, hC⟩ := exists_abs_log_divisorZeta_sub_le (K := K) p
  refine ⟨2 * Real.log (divisorZeta K (q⁻¹ ^ 2)) + C + (|Real.log (Real.log q)| + Real.log 2), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + Real.log 2 / Real.log q from
    lt_add_of_pos_right _ (div_pos (Real.log_pos one_lt_two) hlogq))] with s ⟨hs1, hs2⟩
  set t : ℝ := q ^ (-s)
  set u : ℝ := (s - 1) * Real.log q
  have hu0 : 0 < u := mul_pos (by linarith) hlogq
  have hu2 : u ≤ Real.log 2 :=
    ((lt_div_iff₀ hlogq).1 (by linarith : s - 1 < Real.log 2 / Real.log q)).le
  have htq : t * q = Real.exp (-u) := by
    rw [← Real.rpow_add_one (by linarith), Real.rpow_def_of_pos (by linarith)]
    congr 1
    ring
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have hexp1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hexp2 : 1 / 2 ≤ Real.exp (-u) := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log two_pos, one_div]]
    exact Real.exp_le_exp.2 (by linarith)
  have hP := summable_and_abs_tsum_sub_log_divisorZeta_le p ht0 (htq ▸ hexp1)
  have hZ := hC t (by rw [htq]; linarith) (htq ▸ hexp1)
  have e : ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) =
      ∑' v : FinitePlace K, t ^ v.degree :=
    tsum_congr fun v ↦ natCard_residueField_rpow_neg p v s
  -- `log (1 / (1 - e^{-u})) = log (1 / (s - 1)) + O(1)`: `u / 2 ≤ 1 - e^{-u} ≤ u`
  set w : ℝ := 1 - Real.exp (-u)
  have hw0 : 0 < w := by simp only [w]; linarith
  have hwu : w ≤ u := by
    have := Real.add_one_le_exp (-u)
    simp only [w]
    linarith
  have hwu2 : u / 2 ≤ w := by
    have h1 := Real.add_one_le_exp u
    have h2 : w = Real.exp (-u) * (Real.exp u - 1) := by
      simp only [w]
      rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [h2]
    nlinarith
  have hlast : |Real.log (1 / w) - Real.log (1 / (s - 1))| ≤
      |Real.log (Real.log q)| + Real.log 2 := by
    have hs0 : 0 < s - 1 := by linarith
    have e2 : Real.log (1 / w) - Real.log (1 / (s - 1)) = Real.log ((s - 1) / w) := by
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_div hs0.ne' hw0.ne']
      ring
    have hlo : Real.log (1 / Real.log q) ≤ Real.log ((s - 1) / w) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ hlogq hw0, one_mul]
      simpa [u, mul_comm] using hwu
    have hhi : Real.log ((s - 1) / w) ≤ Real.log (2 / Real.log q) := by
      refine Real.log_le_log (div_pos hs0 hw0) ?_
      rw [div_le_div_iff₀ hw0 hlogq]
      simp only [u] at hwu2
      linarith
    rw [one_div, Real.log_inv] at hlo
    rw [Real.log_div two_ne_zero hlogq.ne'] at hhi
    rw [e2, abs_le]
    constructor
    · linarith [le_abs_self (Real.log (Real.log q)), Real.log_nonneg one_le_two]
    · linarith [neg_le_abs (Real.log (Real.log q))]
  rw [e]
  have hw : 1 - t * constantFieldCard K = w := by simp only [w]; rw [← htq]
  rw [hw] at hZ
  calc |∑' v : FinitePlace K, t ^ v.degree - Real.log (1 / (s - 1))|
      ≤ |∑' v : FinitePlace K, t ^ v.degree - Real.log (divisorZeta K t)| +
        |Real.log (divisorZeta K t) - Real.log (1 / w)| +
        |Real.log (1 / w) - Real.log (1 / (s - 1))| := by
          have := abs_sub_le (∑' v : FinitePlace K, t ^ v.degree) (Real.log (divisorZeta K t))
            (Real.log (1 / (s - 1)))
          have := abs_sub_le (Real.log (divisorZeta K t)) (Real.log (1 / w))
            (Real.log (1 / (s - 1)))
          linarith
    _ ≤ _ := by linarith [hP.2]

end IsGlobalField
