/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.RayClassCount

/-!
# Partial zeta functions and the continuation of ray class `L`-series

For a modulus `𝔪` of a number field `K` and a ray class `c ∈ Cl_𝔪`, the partial zeta function
`ζ(s, c) = ∑_{𝔞 ∈ c} N𝔞^{-s}` (over the nonzero integral ideals prime to `𝔪_f` in the class `c`)
has a simple pole at `s = 1` whose residue does not depend on `c`. Consequently, for a nontrivial
ray class character `χ`, `L(s, χ) = ∑_c χ(c) ζ(s, c)` extends holomorphically to a neighbourhood
of the closed half-plane `Re s ≥ 1`.

## Main definitions

* `NumberField.partialZeta`: the partial zeta function `ζ(s, c)` of a ray class.

## Main statements

* `NumberField.partialZeta_residue`: `(s - 1) ζ(s, c) → κ_K φ(𝔪_f) / (N𝔪_f · #Cl_𝔪)` as
  `s → 1⁺`, where `κ_K` is the residue of the Dedekind zeta function.
* `NumberField.RayClassCharacter.LSeries_differentiableAt_of_ne_one`: for `χ ≠ 1`, `L(s, χ)`
  extends holomorphically to a neighbourhood of `Re s ≥ 1`.

## Implementation notes

This file formalises the node `thm:hecke-l-continuation` of blueprint chapter `chap:analytic`
(RESEARCH-LEVEL, sequenced last: no node of chapters 8–10 depends on it). The residue is that of
`ζ_K(s) ∏_{𝔭 ∣ 𝔪_f} (1 - N𝔭^{-s}) = ∑_c ζ(s, c)`, namely `κ_K φ(𝔪_f) / N𝔪_f`, shared equally by
the `#Cl_𝔪` classes (lattice-point counting in each ray class, as for Mathlib's
`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`). Deviation from the blueprint's first
formulation: the factor `φ(𝔪_f) / N𝔪_f` (the Euler factors at the primes dividing `𝔪_f`, which
`ζ(s, c)` omits) is part of the residue; for `K = ℚ`, `𝔪 = m∞` the residue is `1/m`, not
`1/φ(m)`. Holomorphy near the boundary line is stated as differentiability on a neighbourhood
of every point `s` with `Re s ≥ 1`, for a function agreeing with `L(s, χ)` on `Re s > 1`.

`partialZeta_residue` is proved as Mathlib proves the residue of `ζ_K`: the number of ideals of
norm `≤ x` in the ray class `c` is asymptotic to `κ_K φ(𝔪_f) x / (N𝔪_f · #Cl_𝔪)`
(`NumberField.RayClassGroup.tendsto_card_ofIdeal_eq_div`, by lattice-point counting), so the
`L`-series `∑_n #{𝔞 ∈ c : N𝔞 = n} n^{-s}`, which is `ζ(s, c)` for `s > 1` (grouping the ideals by
their norm), has this residue (`LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.2), (9.1.3)
  (statements only; the analytic theory is not in NSW)

## Tags

partial zeta function, ray class, `L`-series, analytic continuation, residue
-/

@[expose] public noncomputable section

open Filter NumberField IsDedekindDomain
open scoped Topology nonZeroDivisors

namespace NumberField

variable {K : Type} [Field K] [NumberField K]

/-- The **partial zeta function** `ζ(s, c) = ∑_{𝔞 ∈ c} N𝔞^{-s}` of a ray class `c ∈ Cl_𝔪`: the sum
over the nonzero integral ideals `𝔞` prime to `𝔪_f` whose ray class is `c` (a junk value `0`
where the series does not converge). -/
-- blueprint: thm:hecke-l-continuation
def partialZeta (𝔪 : Modulus K) (c : RayClassGroup 𝔪) (s : ℂ) : ℂ :=
  ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 I = c},
    (Ideal.absNorm I.val : ℂ) ^ (-s)

/-- **Residues of partial zeta functions.** `ζ(s, c)` has a simple pole at `s = 1` with residue
`κ_K · φ(𝔪_f) / (N𝔪_f · #Cl_𝔪)`, independent of the class `c`: here `κ_K` is the residue of the
Dedekind zeta function (`NumberField.dedekindZeta_residue`, the class number formula) and
`φ(𝔪_f) = #(𝓞 K / 𝔪_f)ˣ`. (Not in NSW; used for NSW (9.1.2), (9.1.3).) -/
-- blueprint: thm:hecke-l-continuation
theorem partialZeta_residue (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    Tendsto (fun s : ℝ ↦ (s - 1) * partialZeta 𝔪 c s) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K * Nat.card (𝓞 K ⧸ 𝔪.finite)ˣ /
        (Ideal.absNorm 𝔪.finite * Nat.card (RayClassGroup 𝔪)))) := by
  let S := {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 I = c}
  -- the number of ideals of norm `n` in the ray class `c`
  let f : ℕ → ℝ := fun n ↦ Nat.card {I : S // Ideal.absNorm I.val = n}
  have hN (I : S) : Ideal.absNorm I.val ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr I.prop.1
  have hfin (n : ℕ) : Finite {I : S // Ideal.absNorm I.val = n} := by
    have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq n).to_subtype
    exact Finite.of_injective (β := {I : Ideal (𝓞 K) // Ideal.absNorm I = n})
      (fun I ↦ ⟨I.val.val, I.prop⟩) fun I J h ↦ by
        have h' := congrArg Subtype.val h
        simp only at h'
        exact Subtype.ext (Subtype.ext h')
  -- the partial sums of `f` count the ideals of norm `≤ n` in `c`
  have hsum (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, f k =
      Nat.card {I : (Ideal (𝓞 K))⁰ // IsCoprime (I : Ideal (𝓞 K)) 𝔪.finite ∧
        RayClassGroup.ofIdeal 𝔪 I = c ∧ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ (n : ℝ)} := by
    simp only [f]
    rw [← Nat.cast_sum, ← Nat.card_le_eq_sum_Icc_card_eq (fun I : S ↦ Ideal.absNorm I.val) hN hfin]
    congr 1
    refine Nat.card_congr
      { toFun := fun I ↦ ⟨⟨I.val.val, mem_nonZeroDivisors_of_ne_zero I.val.prop.1⟩,
          I.val.prop.2.1, I.val.prop.2.2, Nat.cast_le.mpr I.prop⟩
        invFun := fun I ↦ ⟨⟨I.val.val, nonZeroDivisors.coe_ne_zero I.val, I.prop.1, I.prop.2.1⟩,
          Nat.cast_le.mp I.prop.2.2⟩
        left_inv := fun I ↦ rfl
        right_inv := fun I ↦ rfl }
  have hlim : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, f k) / n) atTop
      (𝓝 (dedekindZeta_residue K * Nat.card (𝓞 K ⧸ 𝔪.finite)ˣ /
        (Ideal.absNorm 𝔪.finite * Nat.card (RayClassGroup 𝔪)))) := by
    simp only [hsum]
    exact (RayClassGroup.tendsto_card_ofIdeal_eq_div 𝔪 c).comp tendsto_natCast_atTop_atTop
  have h := LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg f hlim
    fun _ ↦ Nat.cast_nonneg _
  push_cast at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun s (hs : 1 < s) ↦ ?_)
  congr 1
  -- `ζ(s, c)` converges absolutely, being dominated by the Dedekind zeta series
  have hsumm : Summable (fun I : S ↦ (Ideal.absNorm I.val : ℂ) ^ (-(s : ℂ))) := by
    refine Summable.of_norm (((summable_absNorm_rpow_neg hs).comp_injective
      Subtype.val_injective).congr fun I ↦ ?_)
    rw [Function.comp_apply, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (hN I)),
      Complex.neg_re, Complex.ofReal_re]
  -- `ζ(s, c) = ∑_n f n n^{-s}` for `s > 1`: group the ideals by their norm
  have hfib := hsumm.hasSum.tsum_fiberwise (fun I : S ↦ Ideal.absNorm I.val)
  have hP : partialZeta 𝔪 c s = ∑' I : S, (Ideal.absNorm I.val : ℂ) ^ (-(s : ℂ)) := rfl
  rw [hP, ← hfib.tsum_eq, LSeries]
  refine tsum_congr fun n ↦ ?_
  -- the fibre over `n` contributes `f n · n^{-s}`
  have hconst : ∑' I : ((fun I : S ↦ Ideal.absNorm I.val) ⁻¹' {n}),
      (Ideal.absNorm I.val.val : ℂ) ^ (-(s : ℂ)) =
      Nat.card {I : S // Ideal.absNorm I.val = n} • (n : ℂ) ^ (-(s : ℂ)) := by
    rw [tsum_congr fun I ↦ by rw [show Ideal.absNorm I.val.val = n from I.prop], tsum_const]
    rfl
  rw [hconst, LSeries.term_def]
  split_ifs with hn
  · subst hn
    have : IsEmpty {I : S // Ideal.absNorm I.val = 0} := ⟨fun I ↦ hN I.val I.prop⟩
    rw [Nat.card_of_isEmpty, zero_smul]
  · rw [nsmul_eq_mul, Complex.cpow_neg, div_eq_mul_inv]
    simp [f]

/-- **Continuation of `L(s, χ)`.** For a nontrivial ray class character `χ`, the `L`-series
`L(s, χ)` extends holomorphically to a neighbourhood of the closed half-plane `Re s ≥ 1`: some
`F : ℂ → ℂ` agreeing with `L(s, χ)` on `Re s > 1` is complex-differentiable on a neighbourhood of
every point `s` with `Re s ≥ 1` (`L(s, χ) = ∑_c χ(c) ζ(s, c)`, and the poles of the `ζ(s, c)` cancel
since `∑_c χ(c) = 0`). (Not in NSW; used for NSW (9.1.2), (9.1.3).) -/
-- blueprint: thm:hecke-l-continuation
theorem RayClassCharacter.LSeries_differentiableAt_of_ne_one {𝔪 : Modulus K}
    (χ : RayClassCharacter 𝔪) (hχ : χ ≠ 1) :
    ∃ F : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → ∀ᶠ z in 𝓝 s, DifferentiableAt ℂ F z) ∧
      ∀ s : ℂ, 1 < s.re → F s = χ.LSeries s :=
  sorry

end NumberField
