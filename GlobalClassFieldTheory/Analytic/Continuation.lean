/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.RayClassCount
public import GlobalClassFieldTheory.Analytic.RayClassCountError
public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.LSeries.Linearity

/-!
# Partial zeta functions and the continuation of ray class `L`-series

For a modulus `𝔪` of a number field `K` and a ray class `c ∈ Cl_𝔪`, the partial zeta function
`ζ(s, c) = ∑_{𝔞 ∈ c} N𝔞^{-s}` (over the nonzero integral ideals prime to `𝔪_f` in the class `c`)
has a simple pole at `s = 1` whose residue does not depend on `c`. Consequently, for a nontrivial
ray class character `χ`, `L(s, χ) = ∑_c χ(c) ζ(s, c)` extends holomorphically to a neighbourhood
of the closed half-plane `Re s ≥ 1`.

## Main definitions

* `NumberField.partialZeta`: the partial zeta function `ζ(s, c)` of a ray class.
* `NumberField.partialZetaCoeff`: the number of ideals of norm `n` in a ray class, the
  coefficients of `ζ(s, c)` as a Dirichlet series.

## Main statements

* `NumberField.partialZeta_residue`: `(s - 1) ζ(s, c) → κ_K φ(𝔪_f) / (N𝔪_f · #Cl_𝔪)` as
  `s → 1⁺`, where `κ_K` is the residue of the Dedekind zeta function.
* `NumberField.RayClassCharacter.LSeries_eq_sum_partialZeta`: `L(s, χ) = ∑_c χ(c) ζ(s, c)` for
  `Re s > 1`.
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

`LSeries_differentiableAt_of_ne_one` needs an error term: by the Lipschitz principle for the
fundamental cone, the number of ideals of norm `≤ x` in `c` is `ρ x + O(x ^ (1 - 1 / [K : ℚ]))`
with `ρ = κ_K φ(𝔪_f) / (N𝔪_f · #Cl_𝔪)` independent of `c`
(`NumberField.RayClassGroup.isBigO_card_ofIdeal_sub`). For `χ ≠ 1`, `∑_c χ(c) = 0`, so the
partial sums of the coefficients `a_n = ∑_c χ(c) #{𝔞 ∈ c : N𝔞 = n}` of `L(s, χ)` are
`O(x ^ r)`, `r = 1 - 1 / [K : ℚ] < 1`. Abel summation (`LSeries_eq_mul_integral`) writes
`L(s, χ) = s ∫_1^∞ (∑_{n ≤ t} a_n) t^{-s-1} dt` for `Re s > 1`, and the right side is `s` times
the Mellin transform of `t ↦ ∑_{n ≤ t} a_n` at `-s`, holomorphic on `Re s > r`
(`mellin_differentiableAt_of_isBigO_rpow`).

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

/-- The number of nonzero integral ideals prime to `𝔪_f` of norm `n` in the ray class `c`: the
`n`-th coefficient of the partial zeta function `ζ(s, c)` as a Dirichlet series. (Not in NSW.) -/
-- blueprint: thm:hecke-l-continuation
def partialZetaCoeff (𝔪 : Modulus K) (c : RayClassGroup 𝔪) (n : ℕ) : ℕ :=
  Nat.card {I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 I = c} //
    Ideal.absNorm I.val = n}

/-- For `Re s > 1`, `ζ(s, c)` is the sum of the Dirichlet series of the counts
`partialZetaCoeff 𝔪 c n`: the series of `ζ(s, c)` converges absolutely, being dominated by the
Dedekind zeta series, and grouping its terms by the norm gives `∑_n #{𝔞 ∈ c : N𝔞 = n} n^{-s}`.
(Not in NSW.) -/
-- blueprint: thm:hecke-l-continuation
theorem partialZeta_LSeriesHasSum (𝔪 : Modulus K) (c : RayClassGroup 𝔪) {s : ℂ}
    (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ (partialZetaCoeff 𝔪 c n : ℂ)) s (partialZeta 𝔪 c s) := by
  let S := {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 I = c}
  have hN (I : S) : Ideal.absNorm I.val ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr I.prop.1
  -- `ζ(s, c)` converges absolutely, being dominated by the Dedekind zeta series
  have hsumm : Summable (fun I : S ↦ (Ideal.absNorm I.val : ℂ) ^ (-s)) := by
    refine Summable.of_norm (((summable_absNorm_rpow_neg hs).comp_injective
      Subtype.val_injective).congr fun I ↦ ?_)
    rw [Function.comp_apply, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (hN I)),
      Complex.neg_re]
  -- group the ideals by their norm
  have hfib := hsumm.hasSum.tsum_fiberwise (fun I : S ↦ Ideal.absNorm I.val)
  have hconst (n : ℕ) : ∑' I : ((fun I : S ↦ Ideal.absNorm I.val) ⁻¹' {n}),
      (Ideal.absNorm I.val.val : ℂ) ^ (-s) =
      Nat.card {I : S // Ideal.absNorm I.val = n} • (n : ℂ) ^ (-s) := by
    rw [tsum_congr fun I ↦ by rw [show Ideal.absNorm I.val.val = n from I.prop], tsum_const]
    rfl
  have hP : partialZeta 𝔪 c s = ∑' I : S, (Ideal.absNorm I.val : ℂ) ^ (-s) := rfl
  -- the fibre over `n` contributes the `n`-th term
  have hterm : LSeries.term (fun n ↦ (partialZetaCoeff 𝔪 c n : ℂ)) s = fun n ↦
      ∑' I : ((fun I : S ↦ Ideal.absNorm I.val) ⁻¹' {n}), (Ideal.absNorm I.val.val : ℂ) ^ (-s) := by
    funext n
    rw [hconst n, LSeries.term_def]
    split_ifs with hn
    · subst hn
      have : IsEmpty {I : S // Ideal.absNorm I.val = 0} := ⟨fun I ↦ hN I.val I.prop⟩
      rw [Nat.card_of_isEmpty, zero_smul]
    · rw [nsmul_eq_mul, Complex.cpow_neg, div_eq_mul_inv]
      rfl
  rw [LSeriesHasSum, hterm, hP]
  exact hfib

/-- The partial sums of `partialZetaCoeff 𝔪 c` count the nonzero integral ideals prime to `𝔪_f`
in the ray class `c` of norm `≤ x`. (Not in NSW.) -/
-- blueprint: thm:hecke-l-continuation
theorem sum_Icc_partialZetaCoeff (𝔪 : Modulus K) (c : RayClassGroup 𝔪) {x : ℝ} (hx : 0 ≤ x) :
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (partialZetaCoeff 𝔪 c k : ℝ) =
      Nat.card {I : (Ideal (𝓞 K))⁰ // IsCoprime (I : Ideal (𝓞 K)) 𝔪.finite ∧
        RayClassGroup.ofIdeal 𝔪 I = c ∧ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x} := by
  let S := {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 I = c}
  have hN (I : S) : Ideal.absNorm I.val ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr I.prop.1
  have hfin (n : ℕ) : Finite {I : S // Ideal.absNorm I.val = n} := by
    have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq n).to_subtype
    exact Finite.of_injective (β := {I : Ideal (𝓞 K) // Ideal.absNorm I = n})
      (fun I ↦ ⟨I.val.val, I.prop⟩) fun I J h ↦ by
        have h' := congrArg Subtype.val h
        simp only at h'
        exact Subtype.ext (Subtype.ext h')
  simp only [partialZetaCoeff]
  rw [← Nat.cast_sum, ← Nat.card_le_eq_sum_Icc_card_eq (fun I : S ↦ Ideal.absNorm I.val) hN hfin]
  congr 1
  exact Nat.card_congr
    { toFun := fun I ↦ ⟨⟨I.val.val, mem_nonZeroDivisors_of_ne_zero I.val.prop.1⟩,
        I.val.prop.2.1, I.val.prop.2.2, (Nat.le_floor_iff hx).mp I.prop⟩
      invFun := fun I ↦ ⟨⟨I.val.val, nonZeroDivisors.coe_ne_zero I.val, I.prop.1, I.prop.2.1⟩,
        (Nat.le_floor_iff hx).mpr I.prop.2.2⟩
      left_inv := fun I ↦ rfl
      right_inv := fun I ↦ rfl }

/-- **`L(s, χ)` is a combination of partial zeta functions.** For `Re s > 1`,
`L(s, χ) = ∑_c χ(c) ζ(s, c)`: group the absolutely convergent series of `L(s, χ)` by the ray
class. (Not in NSW.) -/
-- blueprint: thm:hecke-l-continuation
theorem RayClassCharacter.LSeries_eq_sum_partialZeta {𝔪 : Modulus K} [Fintype (RayClassGroup 𝔪)]
    (χ : RayClassCharacter 𝔪) {s : ℂ} (hs : 1 < s.re) :
    χ.LSeries s = ∑ c : RayClassGroup 𝔪, (χ c : ℂ) * partialZeta 𝔪 c s := by
  let C := {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I 𝔪.finite}
  have hfib := (χ.LSeries_hasSum_of_one_lt_re s hs).2.tsum_fiberwise
    (fun I : C ↦ RayClassGroup.ofIdeal 𝔪 I.val)
  rw [← hfib.tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  -- on the fibre of `c`, `χ(𝔞) = χ(c)`
  rw [tsum_congr fun I ↦ by rw [show RayClassGroup.ofIdeal 𝔪 I.val.val = c from I.prop],
    tsum_mul_left]
  congr 1
  let e : ((fun I : C ↦ RayClassGroup.ofIdeal 𝔪 I.val) ⁻¹' {c}) ≃
      {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 I = c} :=
    { toFun := fun I ↦ ⟨I.val.val, I.val.prop.1, I.val.prop.2, I.prop⟩
      invFun := fun I ↦ ⟨⟨I.val, I.prop.1, I.prop.2.1⟩, I.prop.2.2⟩
      left_inv := fun I ↦ rfl
      right_inv := fun I ↦ rfl }
  exact e.tsum_eq (fun I ↦ (Ideal.absNorm I.val : ℂ) ^ (-s))

/-- The coefficients `a_n = ∑_c χ(c) #{𝔞 ∈ c : N𝔞 = n}` of `L(s, χ)` as a Dirichlet series:
for `Re s > 1`, `L(s, χ) = ∑_n a_n n^{-s}`. (Not in NSW.) -/
-- blueprint: thm:hecke-l-continuation
theorem RayClassCharacter.LSeriesHasSum_sum_partialZetaCoeff {𝔪 : Modulus K}
    [Fintype (RayClassGroup 𝔪)] (χ : RayClassCharacter 𝔪) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ ∑ c : RayClassGroup 𝔪, (χ c : ℂ) * partialZetaCoeff 𝔪 c n) s
      (χ.LSeries s) := by
  rw [χ.LSeries_eq_sum_partialZeta hs]
  have h := LSeriesHasSum.sum (S := Finset.univ) fun c _ ↦
    (partialZeta_LSeriesHasSum 𝔪 c hs).smul (χ c : ℂ)
  have hfun : (fun n ↦ ∑ c : RayClassGroup 𝔪, (χ c : ℂ) * partialZetaCoeff 𝔪 c n) =
      ∑ c : RayClassGroup 𝔪, (χ c : ℂ) • fun n ↦ (partialZetaCoeff 𝔪 c n : ℂ) := by
    funext n
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  simpa only [smul_eq_mul] using h

/-- **The partial sums of the coefficients of `L(s, χ)`.** For `χ ≠ 1`,
`∑_{n ≤ x} a_n = ∑_c χ(c) #{𝔞 ∈ c : N𝔞 ≤ x} = O(x ^ (1 - 1 / [K : ℚ]))`: each count is
`ρ x + O(x ^ (1 - 1 / [K : ℚ]))` with `ρ` independent of `c`
(`RayClassGroup.isBigO_card_ofIdeal_sub`), and `∑_c χ(c) = 0`. (Not in NSW.) -/
-- blueprint: thm:hecke-l-continuation
theorem RayClassCharacter.isBigO_sum_partialZetaCoeff {𝔪 : Modulus K} [Fintype (RayClassGroup 𝔪)]
    (χ : RayClassCharacter 𝔪) (hχ : χ ≠ 1) :
    (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ∑ c : RayClassGroup 𝔪,
      (χ c : ℂ) * partialZetaCoeff 𝔪 c k) =O[atTop]
      fun x ↦ x ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  set ρ : ℝ := dedekindZeta_residue K * Nat.card (𝓞 K ⧸ 𝔪.finite)ˣ /
    (Ideal.absNorm 𝔪.finite * Nat.card (RayClassGroup 𝔪)) with hρ
  -- `∑_c χ(c) = 0`
  have hχ0 : ∑ c : RayClassGroup 𝔪, (χ c : ℂ) = 0 := by
    refine sum_hom_units_eq_zero ((Units.coeHom ℂ).comp χ) fun h ↦ hχ ?_
    ext g
    simpa using DFunLike.congr_fun h g
  have hterm := fun (c : RayClassGroup 𝔪) (_ : c ∈ Finset.univ) ↦
    (Complex.isBigO_ofReal_left.mpr (RayClassGroup.isBigO_card_ofIdeal_sub 𝔪 c)).const_mul_left
      (χ c : ℂ)
  refine (Asymptotics.IsBigO.fun_sum hterm).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hcount (c : RayClassGroup 𝔪) : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (partialZetaCoeff 𝔪 c k : ℂ) =
      ((Nat.card {I : (Ideal (𝓞 K))⁰ // IsCoprime (I : Ideal (𝓞 K)) 𝔪.finite ∧
        RayClassGroup.ofIdeal 𝔪 I = c ∧ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x} : ℝ) : ℂ) := by
    rw [← sum_Icc_partialZetaCoeff 𝔪 c hx]
    push_cast
    rfl
  simp_rw [hcount]
  push_cast
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hχ0, zero_mul, sub_zero]

/-- **Continuation of `L(s, χ)`.** For a nontrivial ray class character `χ`, the `L`-series
`L(s, χ)` extends holomorphically to a neighbourhood of the closed half-plane `Re s ≥ 1`: some
`F : ℂ → ℂ` agreeing with `L(s, χ)` on `Re s > 1` is complex-differentiable on a neighbourhood of
every point `s` with `Re s ≥ 1` (`L(s, χ) = ∑_c χ(c) ζ(s, c)`, and the poles of the `ζ(s, c)` cancel
since `∑_c χ(c) = 0`). (Not in NSW; used for NSW (9.1.2), (9.1.3).) -/
-- blueprint: thm:hecke-l-continuation
theorem RayClassCharacter.LSeries_differentiableAt_of_ne_one {𝔪 : Modulus K}
    (χ : RayClassCharacter 𝔪) (hχ : χ ≠ 1) :
    ∃ F : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → ∀ᶠ z in 𝓝 s, DifferentiableAt ℂ F z) ∧
      ∀ s : ℂ, 1 < s.re → F s = χ.LSeries s := by
  have := RayClassGroup.finite 𝔪
  have := Fintype.ofFinite (RayClassGroup 𝔪)
  set r : ℝ := 1 - (Module.finrank ℚ K : ℝ)⁻¹ with hr
  have hn : (1 : ℝ) ≤ Module.finrank ℚ K := Nat.one_le_cast.mpr Module.finrank_pos
  have hr0 : 0 ≤ r := sub_nonneg.mpr (inv_le_one_of_one_le₀ hn)
  have hr1 : r < 1 := sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans_le hn))
  -- the coefficients of `L(s, χ)` and their partial sums
  set a : ℕ → ℂ := fun n ↦ ∑ c : RayClassGroup 𝔪, (χ c : ℂ) * partialZetaCoeff 𝔪 c n with ha
  set g : ℝ → ℂ := fun t ↦ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k with hg
  have hgO : g =O[atTop] fun t ↦ t ^ r := χ.isBigO_sum_partialZetaCoeff hχ
  -- `g` vanishes on `(0, 1)`
  have hg0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t = 0 := fun t ht ↦ by
    simp only [hg, Nat.floor_eq_zero.mpr ht.2, Finset.Icc_eq_empty_of_lt zero_lt_one,
      Finset.sum_empty]
  -- the Mellin transform of `g` is holomorphic on `Re z < -r`
  have hdiff (z : ℂ) (hz : r < z.re) : DifferentiableAt ℂ (mellin g) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -r) (b := (-z).re - 1) ?_ ?_ ?_ ?_ ?_
    · have h := locallyIntegrableOn_mul_sum_Icc a (m := 1) le_rfl
        (MeasureTheory.locallyIntegrableOn_const (1 : ℂ) (s := Set.Ici 0))
      simp only [one_mul] at h
      exact h.mono_set Set.Ioi_subset_Ici_self
    · simpa only [neg_neg] using hgO
    · rw [Complex.neg_re]
      linarith
    · refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact (hg0 t ht).symm
    · linarith
  refine ⟨fun s ↦ s * mellin g (-s), fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show r < s.re by linarith)] with z hz
    exact differentiableAt_id.mul ((hdiff z hz).comp z differentiableAt_id.neg)
  · beta_reduce
    have hL := χ.LSeriesHasSum_sum_partialZetaCoeff hs
    have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k) =O[atTop] fun n ↦ (n : ℝ) ^ r := by
      refine (hgO.comp_tendsto tendsto_natCast_atTop_atTop).congr' ?_ EventuallyEq.rfl
      exact Eventually.of_forall fun n ↦ by simp [hg, Nat.floor_natCast]
    rw [← hL.LSeries_eq, LSeries_eq_mul_integral a hr0 (by linarith) hL.LSeriesSummable hO]
    congr 1
    -- `∫_{(1, ∞)} g(t) t^{-s-1} dt` is the Mellin transform of `g` at `-s`
    unfold mellin
    rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Set.Ici_subset_Ioi.mpr zero_lt_one) fun t ht ↦ ?_,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [smul_eq_mul, mul_comm]
      congr 2
      ring
    · rw [hg0 t ⟨ht.1, not_le.mp ht.2⟩, smul_zero]

end NumberField
