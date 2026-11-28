/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.Density
public import GlobalClassFieldTheory.Analytic.FunctionFieldChebotarev
public import GlobalClassFieldTheory.Galois.DecompositionGroup

/-!
# Čebotarev's density theorem

For a finite Galois extension `L / K` of number fields and a conjugacy class `C ⊆ Gal(L/K)`, the
primes of `K` unramified in `L` whose Frobenius class is `C` have Dirichlet density
`#C / [L : K]` (Čebotarev). Consequently a finite Galois extension of `K` is determined by its set
of completely split primes up to a set of density zero (Bauer). The function-field analogue holds
for the Dirichlet density of sets of places.

## Main definitions

None: this file only states theorems.

## Main statements

* `NumberField.hasDirichletDensity_arithFrobAt_mem_conjClass`: **Čebotarev's density theorem**.
* `NumberField.eq_of_splitsCompletely_eq`: Bauer's theorem.
* `FunctionField.hasDirichletDensity_frobenius_mem_conjClass`: Čebotarev for function fields
  (proved: Čebotarev's twisting argument with constant-field extensions,
  `GlobalClassFieldTheory.Analytic.FunctionFieldChebotarev`).

## Implementation notes

This file formalises the nodes `thm:chebotarev` (RESEARCH-LEVEL), `thm:bauer` and
`thm:ff-chebotarev` (optional, RESEARCH-LEVEL) of blueprint chapter `chap:analytic`, sequenced
last: no node of chapters 8–10 depends on it. The Frobenius of a prime `𝔓` of `𝓞 L` is Mathlib's
`arithFrobAt (𝓞 K) Gal(L/K) 𝔓`; at an unramified prime its conjugacy class depends only on the
prime `𝔭` of `K` below `𝔓` (`isConj_arithFrobAt`), so "some prime above `𝔭`" may equivalently be
read as "every prime above `𝔭`". For function fields the Frobenius is the intrinsic
`IsGlobalField.FinitePlace.frobenius` of a place of `L`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.3)
  (statement only; NSW refers to other texts for the proof)

## Tags

Čebotarev density theorem, Frobenius, Dirichlet density, Bauer's theorem
-/

@[expose] public noncomputable section

open NumberField IsDedekindDomain

namespace NumberField

variable {K : Type} [Field K] [NumberField K]

/-- **Čebotarev's density theorem.** For `L / K` a finite Galois extension of number fields and
`C` a conjugacy class of `Gal(L/K)`, the primes `𝔭` of `K` unramified in `L` whose Frobenius
`Frob_𝔓` (for a prime `𝔓 ∣ 𝔭` of `𝓞 L`) lies in `C` have Dirichlet density `#C / [L : K]`.
(NSW (9.1.3); proof not in NSW: Deuring's reduction to the cyclic case and
`NumberField.hasDirichletDensity_rayClass`.) -/
-- blueprint: thm:chebotarev
theorem hasDirichletDensity_arithFrobAt_mem_conjClass (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (C : ConjClasses Gal(L/K)) :
    NumberField.Set.HasDirichletDensity
      {𝔭 : HeightOneSpectrum (𝓞 K) | ∃ P : HeightOneSpectrum (𝓞 L),
        P.asIdeal.LiesOver 𝔭.asIdeal ∧ Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal ∧
          arithFrobAt (𝓞 K) Gal(L/K) P.asIdeal ∈ C.carrier}
      (Nat.card C.carrier / Module.finrank K L) :=
  sorry

/-- **Bauer's theorem.** Two finite Galois extensions `L, L'` of `K` inside `Kˢᵉᵖ` whose sets of
completely split primes differ by a set of Dirichlet density zero are equal. (NSW XII §2 uses it
in the proof of (12.2.1); a consequence of `NumberField.hasDirichletDensity_splitsCompletely`.) -/
-- blueprint: thm:bauer
theorem eq_of_splitsCompletely_eq (L L' : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L] [FiniteDimensional K L'] [IsGalois K L] [IsGalois K L']
    (h : NumberField.Set.HasDirichletDensity
      (symmDiff (splitsCompletelySet K L) (splitsCompletelySet K L')) 0) :
    L = L' :=
  sorry

end NumberField

namespace FunctionField

/-- **Čebotarev's density theorem for function fields.** For a global function field `K` (of
characteristic `p`), a finite Galois extension `L / K` and a conjugacy class `C` of `Gal(L/K)`,
the finite places `v` of `K` unramified in `L` with `Frob_w ∈ C` (for a place `w ∣ v` of `L`) have
Dirichlet density `#C / [L : K]`. (NSW (9.1.3), which covers function fields and refers to other
texts for the proof. Optional; not needed by any deliverable.)

Čebotarev's twisting argument, with constant-field extensions in place of cyclotomic ones: for every
`J ≥ 1`, the constant-field extension `F = L 𝔽_{q_L ^ [L : K] ^ J}` gives
`|∑_{Frob_v ∈ C} q_v^{-s} - (#C / [L : K]) ∑_v q_v^{-s}| ≤ ε_J ∑_v q_v^{-s} + O(1)` with
`ε_J = #{ℓ ∣ [L : K]} k / 2 ^ J`, `q_K = p ^ k`
(`FunctionField.exists_forall_abs_tsum_frobenius_mem_conjClass_sub_le`); as `∑_v q_v^{-s} → ∞`
(`IsGlobalField.FinitePlace.tendsto_tsum_rpow_neg_atTop`) and `ε_J → 0`, the ratio tends to
`#C / [L : K]`. -/
-- blueprint: thm:ff-chebotarev
theorem hasDirichletDensity_frobenius_mem_conjClass (K : Type) [Field K] [IsGlobalField K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (L : Type) [Field L] [IsGlobalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (C : ConjClasses Gal(L/K)) :
    IsGlobalField.FinitePlace.HasDirichletDensity
      {v : IsGlobalField.FinitePlace K | v.IsUnramifiedIn L ∧
        ∃ w : IsGlobalField.FinitePlace L, w.comap K = v ∧ w.frobenius K ∈ C.carrier}
      (Nat.card C.carrier / Module.finrank K L) := by
  obtain ⟨k, hk0, hk⟩ := IsGlobalField.exists_constantFieldCard_eq_pow K p
  have hP := IsGlobalField.FinitePlace.tendsto_tsum_rpow_neg_atTop (K := K) p
  set n : ℝ := ((Module.finrank K L).primeFactors.card * k : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  rw [IsGlobalField.FinitePlace.HasDirichletDensity, Metric.tendsto_nhds]
  intro ε hε
  -- choose `J` with `n / 2 ^ J < ε / 2`
  obtain ⟨J₀, hJ₀⟩ := pow_unbounded_of_one_lt (2 * n / ε) (one_lt_two : (1 : ℝ) < 2)
  have hJ : 0 < J₀ + 1 := Nat.succ_pos _
  have hnJ : n / 2 ^ (J₀ + 1) < ε / 2 := by
    have h2 : (2 : ℝ) ^ J₀ ≤ 2 ^ (J₀ + 1) := pow_le_pow_right₀ one_le_two (Nat.le_succ _)
    rw [div_lt_iff₀ hε] at hJ₀
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨C₁, hC₁⟩ :=
    FunctionField.exists_forall_abs_tsum_frobenius_mem_conjClass_sub_le p L C hk hk0 hJ
  filter_upwards [hC₁, hP.eventually_gt_atTop (max (2 * |C₁| / ε) 0)] with s h1 h2
  set P := ∑' v : IsGlobalField.FinitePlace K,
    (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)
  set Y := ∑' v : {v : IsGlobalField.FinitePlace K | v.IsUnramifiedIn L ∧
      ∃ w : IsGlobalField.FinitePlace L, w.comap K = v ∧ w.frobenius K ∈ C.carrier},
    (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s)
  set γ : ℝ := (Nat.card C.carrier / Module.finrank K L : ℝ)
  have hP0 : 0 < P := lt_of_le_of_lt (le_max_right _ _) h2
  have hP1 : 2 * |C₁| / ε < P := lt_of_le_of_lt (le_max_left _ _) h2
  have hC₁P : C₁ < ε / 2 * P := by
    rw [div_lt_iff₀ hε] at hP1
    have := le_abs_self C₁
    nlinarith
  rw [Real.dist_eq, show Y / P - γ = (Y - γ * P) / P by field_simp, abs_div, abs_of_pos hP0,
    div_lt_iff₀ hP0]
  calc |Y - γ * P| ≤ n / 2 ^ (J₀ + 1) * P + C₁ := h1
    _ < ε / 2 * P + ε / 2 * P := add_lt_add (mul_lt_mul_of_pos_right hnJ hP0) hC₁P
    _ = ε * P := by ring

end FunctionField
