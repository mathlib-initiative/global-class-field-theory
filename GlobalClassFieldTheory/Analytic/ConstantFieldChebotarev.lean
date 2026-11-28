/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.PlaceFibres
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Čebotarev's theorem for constant-field extensions

For a global function field `K` with constant field `𝔽_q`, the places of degree `≡ a (mod m)`
have Dirichlet density `1 / m`: in the Galois group `ℤ / m` of the constant-field extension
`K 𝔽_{q^m} / K`, where the Frobenius of a place `v` is `deg v (mod m)`, every element is a
Frobenius for a set of places of density `1 / m`. This is the first step of the twisting proof
of Čebotarev's theorem for function fields
(`FunctionField.hasDirichletDensity_frobenius_mem_conjClass`).

## Main definitions

* `IsGlobalField.complexDivisorZeta`: the zeta function `Z(z) = ∑_n D_n zⁿ` as a function of a
  complex variable.
* `IsGlobalField.eulerLogSum`: the logarithm of its Euler product, `∑_v -log (1 - z ^ deg v)`.

## Main statements

* `IsGlobalField.cexp_eulerLogSum`: `exp (∑_v -log (1 - z ^ deg v)) = Z(z)` for `|z| < 1/q`.
* `IsGlobalField.exists_complexDivisorZeta_eq`:
  `Z(z) = P(z) + A (qz)^N / (1 - qz) - B z^N / (1 - z)` for a polynomial `P`.
* `IsGlobalField.exists_tendsto_eulerLogSum`: for `ζ ≠ 1` an `m`-th root of unity,
  `∑_v -log (1 - (ζ q^{-s}) ^ deg v)` has a limit as `s → 1⁺` (`Z(ζ / q) ≠ 0`).
* `IsGlobalField.FinitePlace.isBigO_mul_tsum_degree_modEq_sub`:
  `m ∑_{deg v ≡ a (m)} q_v^{-s} - ∑_v q_v^{-s} = O(1)` as `s → 1⁺`.
* `IsGlobalField.FinitePlace.hasDirichletDensity_degree_modEq`: the places of degree
  `≡ a (mod m)` have Dirichlet density `1 / m`.

## Implementation notes

This file formalises the node `thm:ff-constant-field-chebotarev` of blueprint chapter
`chap:analytic`, step (C) of the proof of `thm:ff-chebotarev` (optional, research-level, sequenced
last). The proof is the classical one with `L`-functions of the characters `v ↦ ζ ^ deg v` of the
degree: `L(s, ζ^{deg}) = Z(ζ q^{-s})`.

* *The Euler product for complex `z`.* Both sides of `exp (∑_v -log (1 - z ^ deg v)) = Z(z)` are
  holomorphic on the disc `|z| < 1/q` (locally uniform limits,
  `Complex.differentiableOn_tsum_of_summable_norm`), and they agree on `[0, 1/q)` (the real Euler
  product `IsGlobalField.hasSum_neg_log_one_sub`), so they agree on the disc by the identity
  theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`).
* *Rationality.* `D_n = A qⁿ - B` for `n ≫ 0`
  (`IsGlobalField.exists_forall_natCard_nonneg_divisorDegree_eq`), so `Z` is a polynomial plus two
  geometric series, and `Z(ζ t)` has a limit as `t → 1/q⁻` for `|ζ| = 1`, `ζ ≠ 1`.
* *Nonvanishing.* For the `m`-th roots of unity `ζ`, `∑_ζ -log (1 - (ζ t) ^ d)` is the series
  `∑_n (t^{dn}/n) ∑_ζ ζ^{dn}`, with nonnegative real terms, so
  `∑_ζ Re log Z(ζ t) ≥ m ∑_{m ∣ deg v} t ^ deg v ≥ log (1 / (1 - q t)) - O(1)` by the splitting of
  the places in `K 𝔽_{q^m}` (`FunctionField.exists_forall_log_sub_le_mul_tsum_dvd_degree`). The
  term `ζ = 1` is `log (1 / (1 - qt)) + O(1)` and the others are bounded above, so each is bounded
  below: `Z(ζ / q) ≠ 0`. A continuous logarithm of a function with a nonzero limit has a limit
  (`Complex.exists_tendsto_nhdsGT_of_tendsto_exp`), so `∑_v (ζ q^{-s}) ^ deg v` stays bounded, and
  the orthogonality of the characters of `ℤ / m` gives the density.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.2), (9.1.3)
  (the analytic theory of function fields is not in NSW)

## Tags

Čebotarev density theorem, constant field extension, function field, zeta function,
Dirichlet density
-/

@[expose] public noncomputable section

open IsDedekindDomain Filter Topology

/-- **Orthogonality of the characters of `ℤ / m`**: for a primitive `m`-th root of unity `ζ` and
`n ∈ ℕ`, `∑_{j < m} (ζ ^ j) ^ n` is `m` if `m ∣ n` and `0` otherwise (a geometric sum). (Not in
NSW; standard.) -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem IsPrimitiveRoot.sum_range_pow_pow_eq_ite {R : Type*} [CommRing R] [IsDomain R] {ζ : R}
    {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (n : ℕ) :
    ∑ j ∈ Finset.range m, (ζ ^ j) ^ n = if m ∣ n then (m : R) else 0 := by
  simp_rw [← pow_mul, mul_comm _ n, pow_mul]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd n).2 h]
    simp
  · have h1 : ζ ^ n ≠ 1 := fun h' ↦ h ((hζ.pow_eq_one_iff_dvd n).1 h')
    have h2 : (ζ ^ n) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have := geom_sum_mul (ζ ^ n) m
    rw [h2, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)

/-- `m ∣ d + (m - 1) a ↔ d ≡ a [MOD m]` for `m ≥ 1`: `d + (m - 1) a = m a - (a - d)`. (Not in NSW;
bookkeeping for the orthogonality relations of `ℤ / m`.) -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem Nat.dvd_add_sub_one_mul_iff_modEq {m d a : ℕ} (hm : 0 < m) :
    m ∣ d + (m - 1) * a ↔ d ≡ a [MOD m] := by
  rw [Nat.modEq_iff_dvd, ← Int.natCast_dvd_natCast]
  have e : ((d + (m - 1) * a : ℕ) : ℤ) = (m : ℤ) * a - ((a : ℤ) - d) := by
    push_cast [Nat.cast_sub hm]
    ring
  rw [e, dvd_sub_right (dvd_mul_right _ _)]

namespace Complex

/-- `‖log (1 - w)‖ ≤ (3/2) ‖w‖` for `‖w‖ ≤ 1/2` (`norm_log_one_add_half_le_self`). -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem norm_neg_log_one_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖-log (1 - w)‖ ≤ 3 / 2 * ‖w‖ := by
  rw [norm_neg, sub_eq_add_neg, ← norm_neg w]
  exact norm_log_one_add_half_le_self (by rwa [norm_neg])

/-- `‖-log (1 - w) - w‖ ≤ ‖w‖ ^ 2` for `‖w‖ ≤ 1/2` (`norm_log_one_add_sub_self_le`). -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem norm_neg_log_one_sub_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖-log (1 - w) - w‖ ≤ ‖w‖ ^ 2 := by
  have h := norm_log_one_add_sub_self_le (z := -w) (by rw [norm_neg]; linarith)
  rw [norm_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
  rw [← norm_neg, neg_sub, sub_neg_eq_add, add_comm]
  refine h.trans ?_
  have h1 : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  nlinarith [sq_nonneg ‖w‖]

/-- `1 - w` lies in the slit plane for `‖w‖ < 1` (`mem_slitPlane_of_norm_lt_one`). -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem one_sub_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ slitPlane := by
  rw [sub_eq_add_neg]
  exact mem_slitPlane_of_norm_lt_one (by rwa [norm_neg])

end Complex

namespace IsGlobalField

variable {K : Type} [Field K]

/-- The **zeta function of a complex variable** `Z(z) = ∑_n D_n zⁿ` of a function field, `D_n` the
number of effective divisors of degree `n` (`IsGlobalField.divisorZeta` for real `z`). (Not in
NSW; standard.) -/
-- blueprint: thm:ff-constant-field-chebotarev
def complexDivisorZeta (K : Type) [Field K] (z : ℂ) : ℂ :=
  ∑' n : ℕ, (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℂ) * z ^ n

/-- The **logarithm of the Euler product** `∑_v -log (1 - z ^ deg v)` of the zeta function of a
function field. (Not in NSW; standard.) -/
-- blueprint: thm:ff-constant-field-chebotarev
def eulerLogSum (K : Type) [Field K] (z : ℂ) : ℂ :=
  ∑' v : FinitePlace K, -Complex.log (1 - z ^ v.degree)

variable [IsGlobalField K]

/-- `1 / q ≤ 1 / 2`, `q = #κ ≥ 2`. -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem inv_constantFieldCard_le (p : ℕ) [Fact p.Prime] [CharP K p] :
    (constantFieldCard K : ℝ)⁻¹ ≤ 1 / 2 := by
  have hq : (2 : ℝ) ≤ constantFieldCard K := by
    exact_mod_cast one_lt_constantFieldCard (K := K) p
  rw [one_div]
  exact inv_anti₀ two_pos hq

/-- For `0 ≤ r < 1/q`, `r q < 1`. -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem mul_constantFieldCard_lt_one (p : ℕ) [Fact p.Prime] [CharP K p] {r : ℝ}
    (hr : r < (constantFieldCard K : ℝ)⁻¹) : r * constantFieldCard K < 1 := by
  have hq : (0 : ℝ) < constantFieldCard K := by
    exact_mod_cast (zero_lt_one.trans (one_lt_constantFieldCard (K := K) p))
  calc r * constantFieldCard K < (constantFieldCard K : ℝ)⁻¹ * constantFieldCard K :=
        mul_lt_mul_of_pos_right hr hq
    _ = 1 := inv_mul_cancel₀ hq.ne'

/-- **The logarithm of the Euler product is holomorphic** on the disc `|z| < 1/q`: on every smaller
disc `|z| < r` its terms are holomorphic and bounded by `(3/2) r ^ deg v`, a summable series
(`Complex.differentiableOn_tsum_of_summable_norm`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem differentiableOn_eulerLogSum (p : ℕ) [Fact p.Prime] [CharP K p] :
    DifferentiableOn ℂ (eulerLogSum K) (Metric.ball 0 (constantFieldCard K : ℝ)⁻¹) := by
  have hq2 := inv_constantFieldCard_le (K := K) p
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  set r : ℝ := (‖z‖ + (constantFieldCard K : ℝ)⁻¹) / 2
  have hr0 : 0 ≤ r := by positivity
  have hzr : ‖z‖ < r := by simp only [r]; linarith
  have hrq : r < (constantFieldCard K : ℝ)⁻¹ := by simp only [r]; linarith
  have hsum := (summable_and_abs_tsum_sub_log_divisorZeta_le p hr0
    (mul_constantFieldCard_lt_one p hrq)).1
  have hdiff : DifferentiableOn ℂ (eulerLogSum K) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (hsum.mul_left (3 / 2))
      (fun v w hw ↦ ?_) Metric.isOpen_ball (fun v w hw ↦ ?_)
    · rw [Metric.mem_ball, dist_zero_right] at hw
      have hw1 : ‖w ^ v.degree‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) (by linarith) (FinitePlace.degree_pos K p v).ne'
      have hd : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w ^ v.degree) w :=
        (differentiableAt_const _).sub (differentiableAt_pow _)
      exact (hd.clog (Complex.one_sub_mem_slitPlane hw1)).neg.differentiableWithinAt
    · rw [Metric.mem_ball, dist_zero_right] at hw
      have hwd : ‖w ^ v.degree‖ ≤ r ^ v.degree := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hw.le _
      have hr1 : r ^ v.degree ≤ 1 / 2 := (pow_le_of_le_one hr0 (by linarith)
        (FinitePlace.degree_pos K p v).ne').trans (by linarith)
      exact (Complex.norm_neg_log_one_sub_le (hwd.trans hr1)).trans
        (mul_le_mul_of_nonneg_left hwd (by norm_num))
  exact (hdiff.differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simpa using hzr))).differentiableWithinAt

/-- **`Z` is holomorphic** on the disc `|z| < 1/q`: `|D_n zⁿ| ≤ D_n rⁿ` on `|z| < r < 1/q`, a
summable series (`IsGlobalField.summable_divisorZeta`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem differentiableOn_complexDivisorZeta (p : ℕ) [Fact p.Prime] [CharP K p] :
    DifferentiableOn ℂ (complexDivisorZeta K) (Metric.ball 0 (constantFieldCard K : ℝ)⁻¹) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  set r : ℝ := (‖z‖ + (constantFieldCard K : ℝ)⁻¹) / 2
  have hr0 : 0 ≤ r := by positivity
  have hzr : ‖z‖ < r := by simp only [r]; linarith
  have hrq : r < (constantFieldCard K : ℝ)⁻¹ := by simp only [r]; linarith
  have hsum := summable_divisorZeta (K := K) p hr0 (mul_constantFieldCard_lt_one p hrq)
  have hdiff : DifferentiableOn ℂ (complexDivisorZeta K) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum
      (fun n ↦ ((differentiable_const _).mul (differentiable_pow n)).differentiableOn)
      Metric.isOpen_ball (fun n w hw ↦ ?_)
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw.le _) (Nat.cast_nonneg _)
  exact (hdiff.differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simpa using hzr))).differentiableWithinAt

/-- On the real segment `[0, 1/q)`, `∑_v -log (1 - t ^ deg v) = log Z(t)`
(`IsGlobalField.hasSum_neg_log_one_sub`, through `ℝ → ℂ`). -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem eulerLogSum_ofReal (p : ℕ) [Fact p.Prime] [CharP K p] {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t * constantFieldCard K < 1) :
    eulerLogSum K t = (Real.log (divisorZeta K t) : ℂ) := by
  have h := (hasSum_neg_log_one_sub p ht0 ht).mapL Complex.ofRealCLM
  refine (h.congr_fun fun v ↦ ?_).tsum_eq
  have h1 : 0 ≤ 1 - t ^ v.degree := sub_nonneg.2 (pow_degree_lt_one_of_mul_lt_one p ht0 ht v).le
  rw [Complex.ofRealCLM_apply, Complex.ofReal_neg, Complex.ofReal_log h1, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_pow]

omit [IsGlobalField K] in
/-- On the real segment, `Z(t)` is the real zeta function. -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem complexDivisorZeta_ofReal (t : ℝ) : complexDivisorZeta K t = (divisorZeta K t : ℂ) := by
  rw [complexDivisorZeta, divisorZeta, Complex.ofReal_tsum]
  push_cast
  rfl

/-- **The Euler product for complex `z`**: `exp (∑_v -log (1 - z ^ deg v)) = Z(z)` for `|z| < 1/q`.
Both sides are holomorphic on the disc (`differentiableOn_eulerLogSum`,
`differentiableOn_complexDivisorZeta`) and agree on `[0, 1/q)` (`eulerLogSum_ofReal`), which
accumulates at `0`; so they agree on the disc (the identity theorem). (Not in NSW; standard.) -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem cexp_eulerLogSum (p : ℕ) [Fact p.Prime] [CharP K p] {z : ℂ}
    (hz : z ∈ Metric.ball 0 (constantFieldCard K : ℝ)⁻¹) :
    Complex.exp (eulerLogSum K z) = complexDivisorZeta K z := by
  have hq0 : (0 : ℝ) < (constantFieldCard K : ℝ)⁻¹ := by
    have : (0 : ℝ) < constantFieldCard K := by
      exact_mod_cast (zero_lt_one.trans (one_lt_constantFieldCard (K := K) p))
    positivity
  have hf : AnalyticOnNhd ℂ (fun z ↦ Complex.exp (eulerLogSum K z))
      (Metric.ball 0 (constantFieldCard K : ℝ)⁻¹) :=
    (differentiableOn_eulerLogSum p).cexp.analyticOnNhd Metric.isOpen_ball
  have hg : AnalyticOnNhd ℂ (complexDivisorZeta K) (Metric.ball 0 (constantFieldCard K : ℝ)⁻¹) :=
    (differentiableOn_complexDivisorZeta p).analyticOnNhd Metric.isOpen_ball
  refine hf.eqOn_of_preconnected_of_frequently_eq hg (convex_ball 0 _).isPreconnected
    (Metric.mem_ball_self hq0) ?_ hz
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
  set t : ℝ := min ε (constantFieldCard K : ℝ)⁻¹ / 2
  have ht0 : 0 < t := by positivity
  have htε : t < ε := by
    have := min_le_left ε (constantFieldCard K : ℝ)⁻¹
    simp only [t]
    linarith
  have htq : t < (constantFieldCard K : ℝ)⁻¹ := by
    have := min_le_right ε (constantFieldCard K : ℝ)⁻¹
    simp only [t]
    linarith
  refine ⟨t, hεU ⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact htε
  · simpa using ht0.ne'
  · rw [eulerLogSum_ofReal p ht0.le (mul_constantFieldCard_lt_one p htq),
      complexDivisorZeta_ofReal, ← Complex.ofReal_exp,
      Real.exp_log (lt_of_lt_of_le one_pos
        (one_le_divisorZeta p ht0.le (mul_constantFieldCard_lt_one p htq)))]

/-- **The zeta function is rational**: there are `N` and `A, B` with
`Z(z) = ∑_{n < N} D_n zⁿ + A (qz)^N / (1 - qz) - B z^N / (1 - z)` for `|z| < 1/q`. For `n ≥ N`,
`D_n (q₀ - 1) = h (c₀ qⁿ - 1)` (`IsGlobalField.exists_forall_natCard_nonneg_divisorDegree_eq`), i.e.
`D_n = A qⁿ - B`, and the tail of `Z` is the difference of two geometric series. (Not in NSW;
standard.) -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem exists_complexDivisorZeta_eq (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ (N : ℕ) (A B : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) (constantFieldCard K : ℝ)⁻¹,
      complexDivisorZeta K z =
        ∑ n ∈ Finset.range N,
            (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℂ) * z ^ n +
          A * ((constantFieldCard K : ℂ) * z) ^ N / (1 - (constantFieldCard K : ℂ) * z) -
          B * z ^ N / (1 - z) := by
  obtain ⟨n₁, hn₁⟩ := exists_forall_natCard_nonneg_divisorDegree_eq (K := K) p
  set q₀ : ℝ := (Nat.card (riemannRochSpace (0 : FinitePlace K →₀ ℤ)) : ℝ)
  set I : ℝ := (((algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔
    AdeleRing.divisorSubgroup 0).index : ℝ)
  set h : ℝ := (Nat.card (degreeZeroClasses (K := K)) : ℝ)
  have hq₀ : (2 : ℝ) ≤ q₀ := by
    simp only [q₀]
    exact_mod_cast one_lt_natCard_riemannRochSpace_zero (K := K) p
  set D : ℕ → ℝ := fun n ↦
    (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℝ) with hDdef
  set q : ℝ := (constantFieldCard K : ℝ)
  have hq : (2 : ℝ) ≤ q := by
    simp only [q]
    exact_mod_cast one_lt_constantFieldCard (K := K) p
  set N := n₁.toNat
  set A : ℝ := h * (q₀ / I) / (q₀ - 1)
  set B : ℝ := h / (q₀ - 1)
  refine ⟨N, A, B, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hz
  -- `D_n = A qⁿ - B` for `n ≥ N`
  have hD (k : ℕ) : D (k + N) = A * q ^ (k + N) - B := by
    have e := hn₁ ((k + N : ℕ) : ℤ) (by omega)
    rw [zpow_natCast] at e
    have h1 : q₀ - 1 ≠ 0 := by linarith
    simp only [D, A, B]
    field_simp
    linear_combination e
  have hqz : ‖(q : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc q * ‖z‖ < q * q⁻¹ := mul_lt_mul_of_pos_left hz (by linarith)
      _ = 1 := mul_inv_cancel₀ (by linarith)
  have hz1 : ‖z‖ < 1 := by
    have : q⁻¹ ≤ 1 / 2 := inv_constantFieldCard_le (K := K) p
    linarith
  -- the series of `Z(z)` converges absolutely
  have hs : Summable fun n : ℕ ↦ (D n : ℂ) * z ^ n := by
    refine Summable.of_norm_bounded (summable_divisorZeta (K := K) p (norm_nonneg z)
      (mul_constantFieldCard_lt_one p hz)) fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  -- its tail is `A (qz)^N / (1 - qz) - B z^N / (1 - z)`
  have htail : HasSum (fun k : ℕ ↦ (D (k + N) : ℂ) * z ^ (k + N))
      (A * ((q : ℂ) * z) ^ N / (1 - (q : ℂ) * z) - B * z ^ N / (1 - z)) := by
    have h1 := (hasSum_geometric_of_norm_lt_one hqz).mul_left (A * ((q : ℂ) * z) ^ N)
    have h2 := (hasSum_geometric_of_norm_lt_one hz1).mul_left (B * z ^ N)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine (h1.sub h2).congr_fun fun k ↦ ?_
    rw [hD k]
    push_cast
    ring
  have e := hs.sum_add_tsum_nat_add N
  rw [htail.tsum_eq] at e
  simp only [D, q, Complex.ofReal_natCast] at e
  rw [complexDivisorZeta, ← e]
  ring

/-- **`Z(ζ q^{-s})` has a limit as `s → 1⁺`** for `|ζ| = 1`, `ζ ≠ 1`: the rational expression of
`exists_complexDivisorZeta_eq` is continuous at `ζ / q` (its denominators are `1 - ζ ≠ 0` and
`1 - ζ / q ≠ 0`), and `ζ q^{-s} → ζ / q` inside the disc `|z| < 1/q`. (Not in NSW; standard.) -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem exists_tendsto_complexDivisorZeta (p : ℕ) [Fact p.Prime] [CharP K p] {η : ℂ}
    (hη : ‖η‖ = 1) (hη1 : η ≠ 1) :
    ∃ ℓ : ℂ, Tendsto (fun s : ℝ ↦
      complexDivisorZeta K (η * (((constantFieldCard K : ℝ) ^ (-s) : ℝ) : ℂ))) (𝓝[>] 1) (𝓝 ℓ) := by
  obtain ⟨N, A, B, hZ⟩ := exists_complexDivisorZeta_eq (K := K) p
  set q : ℝ := (constantFieldCard K : ℝ)
  have hq : (2 : ℝ) ≤ q := by
    simp only [q]
    exact_mod_cast one_lt_constantFieldCard (K := K) p
  set R : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.range N,
      (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℂ) * z ^ n +
    A * ((q : ℂ) * z) ^ N / (1 - (q : ℂ) * z) - B * z ^ N / (1 - z)
  set z₀ : ℂ := η * ((q⁻¹ : ℝ) : ℂ)
  -- `ζ q^{-s} → ζ / q`
  have hzs : Tendsto (fun s : ℝ ↦ η * (((q ^ (-s) : ℝ)) : ℂ)) (𝓝[>] 1) (𝓝 z₀) := by
    have h1 : ContinuousAt (fun s : ℝ ↦ q ^ (-s)) 1 :=
      (Real.continuousAt_const_rpow (by linarith)).comp continuousAt_neg
    have h2 : Tendsto (fun s : ℝ ↦ q ^ (-s)) (𝓝[>] 1) (𝓝 q⁻¹) := by
      have := h1.tendsto
      rw [Real.rpow_neg_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp h2)
  -- `R` is continuous at `ζ / q`
  have hqz₀ : (q : ℂ) * z₀ = η := by
    simp only [z₀]
    rw [mul_left_comm, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith), Complex.ofReal_one,
      mul_one]
  have hz₀ : ‖z₀‖ = q⁻¹ := by
    simp only [z₀]
    rw [norm_mul, hη, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hden₁ : 1 - (q : ℂ) * z₀ ≠ 0 := by
    rw [hqz₀]
    exact sub_ne_zero.2 hη1.symm
  have hden₂ : 1 - z₀ ≠ 0 := by
    refine sub_ne_zero.2 fun h ↦ ?_
    have : ‖z₀‖ = 1 := by rw [← h, norm_one]
    rw [hz₀] at this
    have : q⁻¹ ≤ 1 / 2 := inv_constantFieldCard_le (K := K) p
    linarith
  have hR : ContinuousAt R z₀ := by
    have h₁ : ContinuousAt (fun z : ℂ ↦ ∑ n ∈ Finset.range N,
        (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℂ) * z ^ n) z₀ :=
      (continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_pow n)).continuousAt
    have h₂ : ContinuousAt (fun z : ℂ ↦ A * ((q : ℂ) * z) ^ N / (1 - (q : ℂ) * z)) z₀ :=
      ContinuousAt.div
        (continuous_const.mul ((continuous_const.mul continuous_id).pow N)).continuousAt
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt hden₁
    have h₃ : ContinuousAt (fun z : ℂ ↦ B * z ^ N / (1 - z)) z₀ :=
      ContinuousAt.div (continuous_const.mul (continuous_pow N)).continuousAt
        (continuous_const.sub continuous_id).continuousAt hden₂
    exact (h₁.add h₂).sub h₃
  refine ⟨R z₀, (hR.tendsto.comp hzs).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  refine (hZ _ ?_).symm
  rw [Metric.mem_ball, dist_zero_right, norm_mul, hη, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← Real.rpow_neg_one]
  exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)

/-- **The logarithm of the Euler product converges absolutely** for `|z| < 1/q`: its terms are
bounded by `(3/2) |z| ^ deg v` (`Complex.norm_neg_log_one_sub_le`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem summable_neg_log_one_sub (p : ℕ) [Fact p.Prime] [CharP K p] {z : ℂ}
    (hz : ‖z‖ < (constantFieldCard K : ℝ)⁻¹) :
    Summable fun v : FinitePlace K ↦ -Complex.log (1 - z ^ v.degree) := by
  have hq2 := inv_constantFieldCard_le (K := K) p
  have hsum := (summable_and_abs_tsum_sub_log_divisorZeta_le p (norm_nonneg z)
    (mul_constantFieldCard_lt_one p hz)).1
  refine Summable.of_norm_bounded (hsum.mul_left (3 / 2)) fun v ↦ ?_
  have hzd : ‖z ^ v.degree‖ ≤ 1 / 2 := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (by linarith) (FinitePlace.degree_pos K p v).ne').trans
      (by linarith)
  exact (Complex.norm_neg_log_one_sub_le hzd).trans_eq (by rw [norm_pow])

/-- **The logarithm of the Euler product is `∑_v z ^ deg v + O(1)`**:
`‖∑_v -log (1 - z ^ deg v) - ∑_v z ^ deg v‖ ≤ ∑_v (q⁻²) ^ deg v` for `|z| < 1/q`
(`Complex.norm_neg_log_one_sub_sub_le`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem norm_eulerLogSum_sub_tsum_le (p : ℕ) [Fact p.Prime] [CharP K p] {z : ℂ}
    (hz : ‖z‖ < (constantFieldCard K : ℝ)⁻¹) :
    ‖eulerLogSum K z - ∑' v : FinitePlace K, z ^ v.degree‖ ≤
      ∑' v : FinitePlace K, ((constantFieldCard K : ℝ)⁻¹ ^ 2) ^ v.degree := by
  have hq2 := inv_constantFieldCard_le (K := K) p
  have hqpos : (0 : ℝ) < (constantFieldCard K : ℝ)⁻¹ := lt_of_le_of_lt (norm_nonneg z) hz
  have hsum := (summable_and_abs_tsum_sub_log_divisorZeta_le p (norm_nonneg z)
    (mul_constantFieldCard_lt_one p hz)).1
  have hz' : Summable fun v : FinitePlace K ↦ z ^ v.degree :=
    Summable.of_norm_bounded hsum fun v ↦ by rw [norm_pow]
  have hq2' : (constantFieldCard K : ℝ)⁻¹ ^ 2 < (constantFieldCard K : ℝ)⁻¹ := by
    rw [sq]
    exact mul_lt_of_lt_one_left hqpos (by linarith)
  have hsum2 := (summable_and_abs_tsum_sub_log_divisorZeta_le p (sq_nonneg _)
    (mul_constantFieldCard_lt_one p hq2')).1
  have hbound (v : FinitePlace K) :
      ‖-Complex.log (1 - z ^ v.degree) - z ^ v.degree‖ ≤
        ((constantFieldCard K : ℝ)⁻¹ ^ 2) ^ v.degree := by
    have hzd : ‖z ^ v.degree‖ ≤ 1 / 2 := by
      rw [norm_pow]
      exact (pow_le_of_le_one (norm_nonneg _) (by linarith)
        (FinitePlace.degree_pos K p v).ne').trans (by linarith)
    refine (Complex.norm_neg_log_one_sub_sub_le hzd).trans ?_
    rw [norm_pow, ← pow_mul, ← pow_mul, mul_comm]
    exact pow_le_pow_left₀ (norm_nonneg _) hz.le _
  have hns : Summable fun v : FinitePlace K ↦
      ‖-Complex.log (1 - z ^ v.degree) - z ^ v.degree‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsum2
  rw [eulerLogSum, ← (summable_neg_log_one_sub p hz).tsum_sub hz']
  exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hbound hsum2)

/-- `‖exp (∑_v -log (1 - z ^ deg v))‖ = exp (Re ∑_v -log (1 - z ^ deg v))`, so the real part of the
logarithm of the Euler product is `log ‖Z(z)‖` for `|z| < 1/q` (`cexp_eulerLogSum`). -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem re_eulerLogSum_eq_log_norm (p : ℕ) [Fact p.Prime] [CharP K p] {z : ℂ}
    (hz : z ∈ Metric.ball 0 (constantFieldCard K : ℝ)⁻¹) :
    (eulerLogSum K z).re = Real.log ‖complexDivisorZeta K z‖ := by
  rw [← cexp_eulerLogSum p hz, Complex.norm_exp, Real.log_exp]

/-- **The places of one Euler factor, summed over the `m`-th roots of unity**: for `0 ≤ t < 1` and a
primitive `m`-th root of unity `ζ`, `Re ∑_{j < m} -log (1 - (ζ ^ j t) ^ d) ≥ m t ^ d [m ∣ d]`. The
sum is the series `∑_n (t^{dn} / n) ∑_j ζ^{jdn}` (`Complex.hasSum_taylorSeries_neg_log`), whose
terms are the nonnegative reals `m t^{dn} / n [m ∣ dn]`
(`IsPrimitiveRoot.sum_range_pow_pow_eq_ite`); keep the term `n = 1`. (Not in NSW; standard.) -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem le_re_sum_neg_log_one_sub {ζ : ℂ} {m : ℕ} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {d : ℕ} (hd : 0 < d) :
    (if m ∣ d then (m : ℝ) * t ^ d else 0) ≤
      (∑ j ∈ Finset.range m, -Complex.log (1 - (ζ ^ j * t) ^ d)).re := by
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hnorm (j : ℕ) : ‖(ζ ^ j * (t : ℂ)) ^ d‖ = t ^ d := by
    rw [norm_pow, norm_mul, norm_pow, hζ1, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg ht0]
  have htd : t ^ d < 1 := pow_lt_one₀ ht0 ht1 hd.ne'
  -- the series of the sum over `j`
  have hs := hasSum_sum (s := Finset.range m) fun j _ ↦
    Complex.hasSum_taylorSeries_neg_log (z := (ζ ^ j * (t : ℂ)) ^ d) (by rw [hnorm]; exact htd)
  set g : ℕ → ℝ := fun n ↦ t ^ (d * n) / n * (if m ∣ d * n then (m : ℝ) else 0)
  have hg (n : ℕ) : ∑ j ∈ Finset.range m, ((ζ ^ j * (t : ℂ)) ^ d) ^ n / n = (g n : ℂ) := by
    have e1 : ∀ j ∈ Finset.range m, ((ζ ^ j * (t : ℂ)) ^ d) ^ n / n =
        (ζ ^ j) ^ (d * n) * ((t : ℂ) ^ (d * n) / n) := by
      intro j _
      rw [← pow_mul, mul_pow]
      ring
    rw [Finset.sum_congr rfl e1, ← Finset.sum_mul, hζ.sum_range_pow_pow_eq_ite]
    simp only [g]
    split_ifs <;> push_cast <;> ring
  have hre := Complex.hasSum_re (hs.congr_fun fun n ↦ (hg n).symm)
  simp only [Complex.ofReal_re] at hre
  refine le_trans (le_of_eq ?_) (le_hasSum hre 1 fun n _ ↦ ?_)
  · simp only [g, mul_one, Nat.cast_one, div_one]
    split_ifs <;> ring
  · simp only [g]
    split_ifs <;> positivity

/-- **The Euler products at the `m`-th roots of unity**: for `0 ≤ t < 1/q` and a primitive `m`-th
root of unity `ζ`, `m ∑_{m ∣ deg v} t ^ deg v ≤ ∑_{j < m} Re log Z(ζ ^ j t)`, summing
`le_re_sum_neg_log_one_sub` over the places. (Not in NSW; standard.) -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem mul_tsum_dvd_degree_le_sum_re_eulerLogSum (p : ℕ) [Fact p.Prime] [CharP K p] {ζ : ℂ}
    {m : ℕ} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < (constantFieldCard K : ℝ)⁻¹) :
    (m : ℝ) * ∑' v : {v : FinitePlace K | m ∣ v.degree}, t ^ v.val.degree ≤
      ∑ j ∈ Finset.range m, (eulerLogSum K (ζ ^ j * t)).re := by
  have hq2 := inv_constantFieldCard_le (K := K) p
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hnz (j : ℕ) : ‖ζ ^ j * (t : ℂ)‖ < (constantFieldCard K : ℝ)⁻¹ := by
    rwa [norm_mul, norm_pow, hζ1, one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
  have hsj (j : ℕ) := summable_neg_log_one_sub (K := K) p (hnz j)
  have hsum := (summable_and_abs_tsum_sub_log_divisorZeta_le p ht0
    (mul_constantFieldCard_lt_one p ht)).1
  -- `∑_j Re ∑'_v = ∑'_v Re ∑_j`
  have e : ∑ j ∈ Finset.range m, (eulerLogSum K (ζ ^ j * t)).re =
      ∑' v : FinitePlace K,
        (∑ j ∈ Finset.range m, -Complex.log (1 - (ζ ^ j * t) ^ v.degree)).re := by
    simp only [eulerLogSum]
    rw [Finset.sum_congr rfl fun j _ ↦ Complex.re_tsum (hsj j),
      ← Summable.tsum_finsetSum fun j _ ↦ (Complex.hasSum_re (hsj j).hasSum).summable]
    exact tsum_congr fun v ↦ by rw [Complex.re_sum]
  rw [e, ← tsum_mul_left, tsum_subtype {v : FinitePlace K | m ∣ v.degree}
    (fun v ↦ (m : ℝ) * t ^ v.degree)]
  have hind : Summable fun v : FinitePlace K ↦
      ({v : FinitePlace K | m ∣ v.degree} : Set _).indicator (fun v ↦ (m : ℝ) * t ^ v.degree) v :=
    (hsum.mul_left (m : ℝ)).indicator _
  have hre : Summable fun v : FinitePlace K ↦
      (∑ j ∈ Finset.range m, -Complex.log (1 - (ζ ^ j * t) ^ v.degree)).re := by
    simp_rw [Complex.re_sum]
    exact summable_sum fun j _ ↦ (Complex.hasSum_re (hsj j).hasSum).summable
  refine Summable.tsum_le_tsum (fun v ↦ ?_) hind hre
  have := le_re_sum_neg_log_one_sub hm hζ ht0 (lt_of_lt_of_le ht (by linarith))
    (FinitePlace.degree_pos K p v)
  simp only [Set.indicator, Set.mem_ofPred_eq]
  split_ifs with h
  · simpa [h] using this
  · simpa [h] using this

/-- **The places of degree divisible by `m`, in terms of the Euler products**:
`log (1 / (s - 1)) - C ≤ ∑_{j < m} Re log Z(ζ ^ j q^{-s})` as `s → 1⁺`
(`mul_tsum_dvd_degree_le_sum_re_eulerLogSum` and
`FunctionField.exists_forall_log_sub_le_mul_tsum_dvd_degree`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem exists_forall_log_sub_le_sum_re_eulerLogSum (p : ℕ) [Fact p.Prime] [CharP K p] {ζ : ℂ}
    {m : ℕ} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] 1, Real.log (1 / (s - 1)) - C ≤
      ∑ j ∈ Finset.range m,
        (eulerLogSum K (ζ ^ j * (((constantFieldCard K : ℝ) ^ (-s) : ℝ) : ℂ))).re := by
  obtain ⟨C, hC⟩ := FunctionField.exists_forall_log_sub_le_mul_tsum_dvd_degree (K := K) p hm
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
  have hq : (1 : ℝ) < constantFieldCard K := by
    exact_mod_cast one_lt_constantFieldCard (K := K) p
  have ht : (constantFieldCard K : ℝ) ^ (-s) < (constantFieldCard K : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)
  refine hs.trans (le_trans (le_of_eq ?_)
    (mul_tsum_dvd_degree_le_sum_re_eulerLogSum p hm hζ (by positivity) ht))
  congr 1
  exact tsum_congr fun v ↦ natCard_residueField_rpow_neg p v.val s

/-- **The pole of the Euler product at `t = 1/q`**:
`Re log Z(q^{-s}) ≤ log (1 / (s - 1)) + C` as `s → 1⁺` (`eulerLogSum_ofReal`,
`IsGlobalField.summable_and_abs_tsum_sub_log_divisorZeta_le`,
`IsGlobalField.exists_forall_abs_tsum_rpow_neg_sub_log_le`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem exists_forall_re_eulerLogSum_le (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] 1,
      (eulerLogSum K (((constantFieldCard K : ℝ) ^ (-s) : ℝ) : ℂ)).re ≤
        Real.log (1 / (s - 1)) + C := by
  obtain ⟨C, hC⟩ := exists_forall_abs_tsum_rpow_neg_sub_log_le (K := K) p
  refine ⟨C + 2 * Real.log (divisorZeta K ((constantFieldCard K : ℝ)⁻¹ ^ 2)), ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
  have hq : (1 : ℝ) < constantFieldCard K := by
    exact_mod_cast one_lt_constantFieldCard (K := K) p
  set t : ℝ := (constantFieldCard K : ℝ) ^ (-s)
  have ht0 : 0 ≤ t := by positivity
  have ht : t < (constantFieldCard K : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)
  have htq := mul_constantFieldCard_lt_one p ht
  rw [eulerLogSum_ofReal p ht0 htq, Complex.ofReal_re]
  have h1 := (summable_and_abs_tsum_sub_log_divisorZeta_le p ht0 htq).2
  have e : ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) =
      ∑' v : FinitePlace K, t ^ v.degree :=
    tsum_congr fun v ↦ natCard_residueField_rpow_neg p v s
  rw [e] at hs
  have := (abs_le.1 hs).2
  have := (abs_le.1 h1).1
  linarith

/-- **`Z(ζ / q) ≠ 0`, and the logarithm of the Euler product has a limit**: for a primitive
`m`-th root of unity `ζ` and `0 < j < m`, `∑_v -log (1 - (ζ ^ j q^{-s}) ^ deg v)` has a limit as
`s → 1⁺`. Each `Z(ζ ^ i q^{-s})`, `0 < i < m`, has a limit `ℓ_i`
(`exists_tendsto_complexDivisorZeta`), so `Re log Z(ζ ^ i q^{-s}) = log ‖Z(ζ ^ i q^{-s})‖` is
eventually bounded above; with `∑_{i < m} Re log Z(ζ ^ i q^{-s}) ≥ log (1 / (s - 1)) - C`
(`exists_forall_log_sub_le_sum_re_eulerLogSum`) and `Re log Z(q^{-s}) ≤ log (1 / (s - 1)) + C'`
(`exists_forall_re_eulerLogSum_le`), the term `i = j` is bounded below, so `‖ℓ_j‖ > 0`. A continuous
logarithm of a function with a nonzero limit has a limit
(`Complex.exists_tendsto_nhdsGT_of_tendsto_exp`, with `cexp_eulerLogSum`). (Not in NSW; the
function-field analogue of `L(1, χ) ≠ 0`.) -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem exists_tendsto_eulerLogSum (p : ℕ) [Fact p.Prime] [CharP K p] {ζ : ℂ} {m : ℕ}
    (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {j : ℕ} (hj0 : j ≠ 0) (hjm : j < m) :
    ∃ c : ℂ, Tendsto (fun s : ℝ ↦
      eulerLogSum K (ζ ^ j * (((constantFieldCard K : ℝ) ^ (-s) : ℝ) : ℂ))) (𝓝[>] 1) (𝓝 c) := by
  set q : ℝ := (constantFieldCard K : ℝ)
  set z : ℕ → ℝ → ℂ := fun i s ↦ ζ ^ i * ((q ^ (-s) : ℝ) : ℂ) with hz
  have hq : (1 : ℝ) < q := by
    simp only [q]
    exact_mod_cast one_lt_constantFieldCard (K := K) p
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hball (i : ℕ) {s : ℝ} (hs : 1 < s) : z i s ∈ Metric.ball 0 q⁻¹ := by
    rw [Metric.mem_ball, dist_zero_right, hz, norm_mul, norm_pow, hζ1, one_pow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)
  have hpos (i : ℕ) {s : ℝ} (hs : 1 < s) : 0 < ‖complexDivisorZeta K (z i s)‖ := by
    rw [← cexp_eulerLogSum p (hball i hs)]
    exact norm_pos_iff.2 (Complex.exp_ne_zero _)
  -- the limits `ℓ_i` of `Z(ζ ^ i q^{-s})`, `0 < i < m`
  have hlim : ∀ i ∈ (Finset.range m).erase 0, ∃ ℓ : ℂ,
      Tendsto (fun s ↦ complexDivisorZeta K (z i s)) (𝓝[>] 1) (𝓝 ℓ) := fun i hi ↦ by
    obtain ⟨hi0, hi⟩ := Finset.mem_erase.1 hi
    exact exists_tendsto_complexDivisorZeta p (by rw [norm_pow, hζ1, one_pow])
      (hζ.pow_ne_one_of_pos_of_lt hi0 (Finset.mem_range.1 hi))
  choose! ℓ hℓ using hlim
  have hj : j ∈ (Finset.range m).erase 0 := Finset.mem_erase.2 ⟨hj0, Finset.mem_range.2 hjm⟩
  -- `Re log Z(ζ ^ i q^{-s}) ≤ log (‖ℓ_i‖ + 1)` eventually
  have hup : ∀ᶠ s in 𝓝[>] 1, ∀ i ∈ (Finset.range m).erase 0,
      (eulerLogSum K (z i s)).re ≤ Real.log (‖ℓ i‖ + 1) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    filter_upwards [(hℓ i hi).norm.eventually (gt_mem_nhds (lt_add_one ‖ℓ i‖)),
      self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
    rw [re_eulerLogSum_eq_log_norm p (hball i hs1)]
    exact Real.log_le_log (hpos i hs1) hs.le
  obtain ⟨C₁, hC₁⟩ := exists_forall_log_sub_le_sum_re_eulerLogSum (K := K) p hm hζ
  obtain ⟨C₂, hC₂⟩ := exists_forall_re_eulerLogSum_le (K := K) p
  set M : ℝ := ∑ i ∈ ((Finset.range m).erase 0).erase j, Real.log (‖ℓ i‖ + 1)
  -- the term `i = j` is bounded below
  have hlow : ∀ᶠ s in 𝓝[>] 1, -(C₁ + C₂ + M) ≤ (eulerLogSum K (z j s)).re := by
    filter_upwards [hC₁, hC₂, hup] with s h1 h2 h3
    have e1 := (Finset.add_sum_erase (Finset.range m) (fun i ↦ (eulerLogSum K (z i s)).re)
      (Finset.mem_range.2 hm)).symm
    have e2 := (Finset.add_sum_erase ((Finset.range m).erase 0)
      (fun i ↦ (eulerLogSum K (z i s)).re) hj).symm
    have e3 : ∑ i ∈ ((Finset.range m).erase 0).erase j, (eulerLogSum K (z i s)).re ≤ M :=
      Finset.sum_le_sum fun i hi ↦ h3 i (Finset.mem_of_mem_erase hi)
    have e0 : z 0 s = ((q ^ (-s) : ℝ) : ℂ) := by simp only [z, pow_zero, one_mul]
    have h1' : Real.log (1 / (s - 1)) - C₁ ≤ ∑ i ∈ Finset.range m, (eulerLogSum K (z i s)).re :=
      h1
    rw [e1, e2, e0] at h1'
    linarith
  -- so `‖ℓ_j‖ ≥ exp (-(C₁ + C₂ + M)) > 0`
  have hℓj : ℓ j ≠ 0 := by
    have hge : ∀ᶠ s in 𝓝[>] 1, Real.exp (-(C₁ + C₂ + M)) ≤ ‖complexDivisorZeta K (z j s)‖ := by
      filter_upwards [hlow, self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
      rw [← cexp_eulerLogSum p (hball j hs1), Complex.norm_exp]
      exact Real.exp_le_exp.2 hs
    have := ge_of_tendsto (hℓ j hj).norm hge
    intro h0
    rw [h0, norm_zero] at this
    exact (Real.exp_pos _).not_ge this
  -- a continuous logarithm of `Z(ζ ^ j q^{-s})`, which tends to `ℓ_j ≠ 0`
  have hcont : ContinuousOn (fun s : ℝ ↦ eulerLogSum K (z j s)) (Set.Ioi 1) := by
    have hzc : Continuous (fun s : ℝ ↦ z j s) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        ((Real.continuous_const_rpow (by linarith)).comp continuous_neg))
    exact (differentiableOn_eulerLogSum p).continuousOn.comp hzc.continuousOn
      fun s hs ↦ hball j hs
  have hexp : Tendsto (fun s ↦ Complex.exp (eulerLogSum K (z j s))) (𝓝[>] 1) (𝓝 (ℓ j)) := by
    refine (hℓ j hj).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    exact (cexp_eulerLogSum p (hball j hs)).symm
  exact Complex.exists_tendsto_nhdsGT_of_tendsto_exp hℓj hcont hexp

/-- **The twisted Dirichlet series are bounded**: for a primitive `m`-th root of unity `ζ` and
`0 < j < m`, `∑_v (ζ ^ j q^{-s}) ^ deg v` is bounded as `s → 1⁺` (`exists_tendsto_eulerLogSum` and
`norm_eulerLogSum_sub_tsum_le`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem exists_forall_norm_tsum_pow_degree_le (p : ℕ) [Fact p.Prime] [CharP K p] {ζ : ℂ}
    {m : ℕ} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {j : ℕ} (hj0 : j ≠ 0) (hjm : j < m) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, ‖∑' v : FinitePlace K,
      (ζ ^ j * (((constantFieldCard K : ℝ) ^ (-s) : ℝ) : ℂ)) ^ v.degree‖ ≤ C := by
  obtain ⟨c, hc⟩ := exists_tendsto_eulerLogSum (K := K) p hm hζ hj0 hjm
  have hq : (1 : ℝ) < constantFieldCard K := by
    exact_mod_cast one_lt_constantFieldCard (K := K) p
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  refine ⟨‖c‖ + 1 + ∑' v : FinitePlace K, ((constantFieldCard K : ℝ)⁻¹ ^ 2) ^ v.degree, ?_⟩
  filter_upwards [hc.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖)), self_mem_nhdsWithin]
    with s hs (hs1 : 1 < s)
  set w : ℂ := ζ ^ j * (((constantFieldCard K : ℝ) ^ (-s) : ℝ) : ℂ)
  have hw : ‖w‖ < (constantFieldCard K : ℝ)⁻¹ := by
    simp only [w]
    rw [norm_mul, norm_pow, hζ1, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)
  have h := norm_eulerLogSum_sub_tsum_le (K := K) p hw
  calc ‖∑' v : FinitePlace K, w ^ v.degree‖
      = ‖eulerLogSum K w - (eulerLogSum K w - ∑' v : FinitePlace K, w ^ v.degree)‖ := by
        rw [sub_sub_cancel]
    _ ≤ ‖eulerLogSum K w‖ + ‖eulerLogSum K w - ∑' v : FinitePlace K, w ^ v.degree‖ :=
        norm_sub_le _ _
    _ ≤ _ := by linarith

namespace FinitePlace

/-- **Čebotarev for constant-field extensions**, `O(1)` form: for a global function field `K`,
`m ≥ 1` and `a ∈ ℕ`, `m ∑_{deg v ≡ a (m)} q_v^{-s} - ∑_v q_v^{-s}` is bounded as `s → 1⁺`. With
`t = q^{-s}`, `q_v^{-s} = t ^ deg v` (`IsGlobalField.natCard_residueField_rpow_neg`) and the
orthogonality relations (`IsPrimitiveRoot.sum_range_pow_pow_eq_ite`) for a primitive `m`-th root of
unity `ζ`, the difference is `∑_{0 < j < m} ζ^{j (m - 1) a} ∑_v (ζ ^ j t) ^ deg v`, a sum of bounded
terms (`exists_forall_norm_tsum_pow_degree_le`). (Step (C) of the proof of NSW (9.1.3) for function
fields, which NSW does not prove: the Frobenius of `v` in the constant-field extension of degree `m`
is the `deg v`-th power of the `q`-Frobenius, `FunctionField.frobenius_eq_pow_degree`.) -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem isBigO_mul_tsum_degree_modEq_sub (p : ℕ) [Fact p.Prime] [CharP K p] {m : ℕ}
    (hm : 0 < m) (a : ℕ) :
    (fun s : ℝ ↦ (m : ℝ) * ∑' v : {v : FinitePlace K | v.degree ≡ a [MOD m]},
        (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) -
      ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)) =O[𝓝[>] 1]
      (fun _ ↦ (1 : ℝ)) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  set q : ℝ := (constantFieldCard K : ℝ)
  have hq : (1 : ℝ) < q := by
    simp only [q]
    exact_mod_cast one_lt_constantFieldCard (K := K) p
  set P : ℕ → ℝ → ℂ := fun j s ↦
    ∑' v : FinitePlace K, (ζ ^ j * ((q ^ (-s) : ℝ) : ℂ)) ^ v.degree
  -- the twisted Dirichlet series are bounded
  have hb : ∀ j ∈ (Finset.range m).erase 0, ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, ‖P j s‖ ≤ C :=
    fun j hj ↦ exists_forall_norm_tsum_pow_degree_le p hm hζ (Finset.mem_erase.1 hj).1
      (Finset.mem_range.1 (Finset.mem_erase.1 hj).2)
  choose! C hC using hb
  have hall : ∀ᶠ s : ℝ in 𝓝[>] 1, ∀ j ∈ (Finset.range m).erase 0, ‖P j s‖ ≤ C j :=
    (Filter.eventually_all_finset _).2 hC
  refine Asymptotics.IsBigO.of_bound (∑ j ∈ (Finset.range m).erase 0, C j) ?_
  filter_upwards [hall, self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
  set t : ℝ := q ^ (-s)
  have ht0 : 0 ≤ t := by positivity
  have ht : t < q⁻¹ := by
    simp only [t]
    rw [← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)
  have hsum : Summable fun v : FinitePlace K ↦ t ^ v.degree :=
    (summable_and_abs_tsum_sub_log_divisorZeta_le p ht0 (mul_constantFieldCard_lt_one p ht)).1
  have hsumc (j : ℕ) : Summable fun v : FinitePlace K ↦ (ζ ^ j * (t : ℂ)) ^ v.degree :=
    Summable.of_norm_bounded hsum fun v ↦ by
      rw [norm_pow, norm_mul, norm_pow, hζ1, one_pow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0]
  -- the Dirichlet sums in terms of `t`
  have e1 : ∑' v : {v : FinitePlace K | v.degree ≡ a [MOD m]},
      (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) =
      ∑' v : FinitePlace K, if v.degree ≡ a [MOD m] then t ^ v.degree else 0 := by
    rw [tsum_subtype {v : FinitePlace K | v.degree ≡ a [MOD m]}
      (fun v ↦ (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s))]
    refine tsum_congr fun v ↦ ?_
    simp only [Set.indicator, Set.mem_ofPred_eq]
    split_ifs
    · exact natCard_residueField_rpow_neg p v s
    · rfl
  have e2 : ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) =
      ∑' v : FinitePlace K, t ^ v.degree :=
    tsum_congr fun v ↦ natCard_residueField_rpow_neg p v s
  -- the orthogonality relations
  set b := (m - 1) * a
  have hv (v : FinitePlace K) :
      (m : ℂ) * ((if v.degree ≡ a [MOD m] then t ^ v.degree else 0 : ℝ) : ℂ) =
        ∑ j ∈ Finset.range m, (ζ ^ j) ^ b * (ζ ^ j * (t : ℂ)) ^ v.degree := by
    have e : ∀ j ∈ Finset.range m, (ζ ^ j) ^ b * (ζ ^ j * (t : ℂ)) ^ v.degree =
        (ζ ^ j) ^ (v.degree + b) * (t : ℂ) ^ v.degree := fun j _ ↦ by
      rw [mul_pow, pow_add]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, hζ.sum_range_pow_pow_eq_ite]
    by_cases h : v.degree ≡ a [MOD m]
    · rw [ite_eq_left h, ite_eq_left ((Nat.dvd_add_sub_one_mul_iff_modEq hm).2 h)]
      push_cast
      ring
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ((Nat.dvd_add_sub_one_mul_iff_modEq hm).1 h')]
      push_cast
      ring
  have h1 : (((m : ℝ) * ∑' v : FinitePlace K,
      (if v.degree ≡ a [MOD m] then t ^ v.degree else 0) : ℝ) : ℂ) =
      ∑ j ∈ Finset.range m, (ζ ^ j) ^ b * P j s := by
    rw [Complex.ofReal_mul, Complex.ofReal_tsum, Complex.ofReal_natCast, ← tsum_mul_left,
      tsum_congr hv, Summable.tsum_finsetSum fun j _ ↦ (hsumc j).mul_left _]
    exact Finset.sum_congr rfl fun j _ ↦ tsum_mul_left
  have h0 : P 0 s = ((∑' v : FinitePlace K, t ^ v.degree : ℝ) : ℂ) := by
    simp only [P, pow_zero, one_mul]
    rw [Complex.ofReal_tsum]
    push_cast
    rfl
  have key : (((m : ℝ) * ∑' v : FinitePlace K,
      (if v.degree ≡ a [MOD m] then t ^ v.degree else 0) -
        ∑' v : FinitePlace K, t ^ v.degree : ℝ) : ℂ) =
      ∑ j ∈ (Finset.range m).erase 0, (ζ ^ j) ^ b * P j s := by
    rw [Complex.ofReal_sub, h1, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hm), pow_zero,
      one_pow, one_mul, h0]
    ring
  rw [norm_one, mul_one, e1, e2, ← Complex.norm_real, key]
  calc ‖∑ j ∈ (Finset.range m).erase 0, (ζ ^ j) ^ b * P j s‖
      ≤ ∑ j ∈ (Finset.range m).erase 0, ‖(ζ ^ j) ^ b * P j s‖ := norm_sum_le _ _
    _ = ∑ j ∈ (Finset.range m).erase 0, ‖P j s‖ := Finset.sum_congr rfl fun j _ ↦ by
        rw [norm_mul, norm_pow, norm_pow, hζ1, one_pow, one_pow, one_mul]
    _ ≤ _ := Finset.sum_le_sum hs

/-- **Čebotarev for constant-field extensions**: for a global function field `K` and `m ≥ 1`, the
places of degree `≡ a (mod m)` have Dirichlet density `1 / m` (`isBigO_mul_tsum_degree_modEq_sub`,
`hasDirichletDensity_of_isBigO`). The Frobenius of `v` in the constant-field extension `K 𝔽_{q^m}`
is `τ ^ deg v` for the `q`-Frobenius `τ` (`FunctionField.frobenius_eq_pow_degree`), so this is
Čebotarev's theorem for `K 𝔽_{q^m} / K`. (Step (C) of the proof of NSW (9.1.3) for function
fields, which NSW does not prove.) -/
-- blueprint: thm:ff-constant-field-chebotarev
theorem hasDirichletDensity_degree_modEq (p : ℕ) [Fact p.Prime] [CharP K p] {m : ℕ} (hm : 0 < m)
    (a : ℕ) : HasDirichletDensity {v : FinitePlace K | v.degree ≡ a [MOD m]} (1 / m) :=
  hasDirichletDensity_of_isBigO p (Nat.cast_ne_zero.2 hm.ne')
    (isBigO_mul_tsum_degree_modEq_sub p hm a)

end FinitePlace

end IsGlobalField
