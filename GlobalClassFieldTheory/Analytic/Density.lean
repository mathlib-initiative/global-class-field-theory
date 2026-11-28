/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.Nonvanishing
public import Mathlib.NumberTheory.NumberField.DirichletDensity

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
-- for unfolding `NumberField.Set.HasDirichletDensity`, whose body Mathlib does not expose
import all Mathlib.NumberTheory.NumberField.DirichletDensity

/-!
# Dirichlet densities of primes in ray classes and of completely split primes

For a modulus `𝔪` of a number field `K`, the primes in a fixed ray class have Dirichlet density
`1 / #Cl_𝔪` (from `L(1, χ) ≠ 0` for the nontrivial ray class characters `χ`), and for a finite
Galois extension `L / K` the primes of `K` splitting completely in `L` have Dirichlet density
`1 / [L : K]`. For global fields in general, the Dirichlet density of a set of finite places is
defined with the residue field cardinalities `q_v`.

## Main definitions

* `NumberField.splitsCompletelySet`: the primes of `K` splitting completely in `L`.
* `IsGlobalField.FinitePlace.HasDirichletDensity`: Dirichlet density of a set of finite places
  of a global field.

## Main statements

* `NumberField.hasDirichletDensity_rayClass`: primes in a ray class have density `1 / #Cl_𝔪`.
  On the way:
  * `NumberField.RayClassCharacter.exp_tsum_primes_log_eq_LSeries`,
    `NumberField.RayClassCharacter.norm_tsum_neg_log_one_sub_sub_tsum_le`,
    `NumberField.RayClassCharacter.continuousOn_tsum_neg_log_one_sub`: the logarithm
    `∑_{𝔭 ∤ 𝔪} -log (1 - χ(𝔭) N𝔭^{-s})` of the Euler product of `L(s, χ)` (`Re s > 1`), its
    distance at most `∑_𝔭 N𝔭^{-2}` to the prime sum `∑_{𝔭 ∤ 𝔪} χ(𝔭) N𝔭^{-s}`, its continuity in
    real `s > 1`;
  * `NumberField.RayClassCharacter.isBigO_tsum_primes_nhdsGT_one`: for `χ ≠ 1` the prime sum is
    bounded as `s → 1⁺`;
  * `NumberField.Modulus.tendsto_primeIdealZetaSum_atTop`,
    `NumberField.Set.tendsto_primeIdealZetaSum_univ_atTop`: `∑_{𝔭 ∤ 𝔪} N𝔭^{-s} → ∞` and
    `∑_𝔭 N𝔭^{-s} → ∞` as `s → 1⁺`;
  * `NumberField.RayClassCharacter.sum_apply_inv_mul_tsum_primes`: orthogonality,
    `∑_χ χ(c⁻¹) ∑_{𝔭 ∤ 𝔪} χ(𝔭) N𝔭^{-s} = #Cl_𝔪 ∑_{𝔭 ∈ c} N𝔭^{-s}`;
  * `CommGroup.sum_apply_eq_ite` (orthogonality of the characters of a finite abelian group),
    `IsPreconnected.eq_of_cexp_eq_one`, `Complex.exists_tendsto_nhdsGT_of_tendsto_exp` (a
    continuous logarithm of a function with a nonzero limit has a limit).
* `NumberField.hasDirichletDensity_splitsCompletely`: completely split primes have density
  `1 / [L : K]`.

## Implementation notes

This file formalises the nodes `thm:density-ray-classes`, `thm:density-split-primes` and
`def:global-dirichlet-density` (optional) of blueprint chapter `chap:analytic`, sequenced last:
no node of chapters 8–10 depends on it. Densities of sets of primes of a number field are
Mathlib's `NumberField.Set.HasDirichletDensity` (over `HeightOneSpectrum (𝓞 K)`). A prime splits
completely if every prime above it has ramification index and inertia degree `1` (Mathlib's
ideal-theoretic `Ideal.ramificationIdx`, `Ideal.inertiaDeg`, `rem:lean-conventions` item 9).

The density of the primes in a ray class `c ∈ Cl_𝔪` is the classical argument with logarithms of
Euler products. For `Re s > 1`, `G_χ(s) = ∑_{𝔭 ∤ 𝔪} -log (1 - χ(𝔭) N𝔭^{-s})` satisfies
`exp G_χ(s) = L(s, χ)` (the Euler product `RayClassCharacter.LSeries_eulerProduct` and
`HasSum.cexp`), and `G_χ(s) = P_χ(s) + O(1)` for the prime sum `P_χ(s) = ∑_{𝔭 ∤ 𝔪} χ(𝔭) N𝔭^{-s}`,
since `‖-log (1 - x) - x‖ ≤ ‖x‖ ^ 2` for `‖x‖ ≤ 1 / 2` and `∑_𝔭 N𝔭^{-2} < ∞`. For `χ ≠ 1`, `L(s, χ)`
tends to `L(1, χ) ≠ 0` as `s → 1⁺` (`RayClassCharacter.LSeries_one_ne_zero`); `G_χ` is continuous
on `(1, ∞)` (locally uniform convergence, `continuousOn_tsum`), so near `s = 1` it differs from a
continuous branch of `log L(s, χ)` by a continuous function with values in `2πiℤ`, a constant (the
intermediate value theorem); hence `G_χ`, and with it `P_χ`, is bounded as `s → 1⁺`. For `χ = 1`,
`Re G_1(s) = log |L(s, 1)| → ∞` (the pole of `L(s, 1)`,
`RayClassCharacter.tendsto_sub_one_mul_LSeries_one_nhdsGT`), so `∑_{𝔭 ∤ 𝔪} N𝔭^{-s} → ∞`. By
orthogonality, `#Cl_𝔪 ∑_{𝔭 ∈ c} N𝔭^{-s} = ∑_χ χ(c⁻¹) P_χ(s) = ∑_𝔭 N𝔭^{-s} + O(1)` (the finitely many
`𝔭 ∣ 𝔪_f` contribute at most their number), and dividing by `∑_𝔭 N𝔭^{-s} → ∞` gives the density.
This takes `log L(s, χ) = ∑_𝔭 χ(𝔭) N𝔭^{-s} + O(1)` in place of the logarithmic derivative used by
Mathlib for Dirichlet's theorem (`Mathlib.NumberTheory.LSeries.PrimesInAP`), which would need the
derivative of `L(s, χ)` at `s = 1`; only the limit of `L(s, χ)` as `s → 1⁺` is used.

Mathlib's `NumberField.Set.HasDirichletDensity` is declared in a `public section` without
`@[expose]`, so its body is invisible to importing modules, and Mathlib proves no statement of the
form `HasDirichletDensity S δ` beyond `hasDirichletDensity_empty`: no downstream module can
establish a density without seeing the definition. This file therefore imports
`Mathlib.NumberTheory.NumberField.DirichletDensity` a second time with `import all` (the Lean
module system's mechanism, also used by Mathlib) and unfolds `Set.HasDirichletDensity` once, at
the end of the proof of `hasDirichletDensity_rayClass`; the partial sums are handled through
Mathlib's public `Set.primeIdealZetaSum_def` only.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.2), (9.1.3)
  (statements only; the analytic theory is not in NSW)

## Tags

Dirichlet density, ray class, completely split primes, Dirichlet's theorem
-/

@[expose] public noncomputable section

open Filter NumberField IsDedekindDomain
open scoped Topology

namespace NumberField

variable (K : Type) [Field K] [NumberField K]

/-- The primes of `K` that *split completely* in an extension `L`: every prime of `𝓞 L` above
them has ramification index `1` and inertia degree `1`. -/
-- blueprint: thm:density-split-primes
def splitsCompletelySet (L : Type) [Field L] [Algebra K L] : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | ∀ P : HeightOneSpectrum (𝓞 L), P.asIdeal.LiesOver 𝔭.asIdeal →
    P.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ P.asIdeal.inertiaDeg (𝓞 K) = 1}

variable {K}

/-- **A continuous function with values in the kernel of `exp` on a preconnected set is
constant.** If `H` is continuous on a preconnected set `S` and `exp (H t) = 1` for `t ∈ S`, then
`H` is constant on `S`: the values lie in `2πiℤ`, so `‖H t - H x‖ ∈ 2πℕ`, and by the intermediate
value theorem a value `‖H y - H x‖ ≥ 2π` would force the value `π`. (Not in NSW.) -/
-- blueprint: thm:density-ray-classes
theorem _root_.IsPreconnected.eq_of_cexp_eq_one {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {H : X → ℂ} (hH : ContinuousOn H S)
    (h1 : ∀ t ∈ S, Complex.exp (H t) = 1) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : H x = H y := by
  -- `‖H t - H x‖ ∈ 2πℕ` for `t ∈ S`
  have hnorm (t : X) (ht : t ∈ S) : ∃ n : ℤ, ‖H t - H x‖ = |(n : ℝ)| * (2 * Real.pi) := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1
      (by rw [Complex.exp_sub, h1 t ht, h1 x hx, div_one] : Complex.exp (H t - H x) = 1)
    refine ⟨n, ?_⟩
    rw [hn, norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, mul_one]
  by_contra hne
  obtain ⟨n, hn⟩ := hnorm y hy
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, abs_zero, zero_mul, norm_eq_zero, sub_eq_zero] at hn
    exact hne hn.symm
  -- by the intermediate value theorem `‖H t - H x‖ = π` for some `t ∈ S`
  have hπ : Real.pi ∈ Set.Icc ‖H x - H x‖ ‖H y - H x‖ := by
    refine ⟨by rw [sub_self, norm_zero]; exact Real.pi_pos.le, ?_⟩
    have h1n : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn0
    rw [hn]
    nlinarith [Real.pi_pos]
  obtain ⟨t, ht, hπt⟩ := hS.intermediate_value hx hy ((hH.sub continuousOn_const).norm) hπ
  obtain ⟨m, hm⟩ := hnorm t ht
  have hπt' : ‖H t - H x‖ = Real.pi := hπt
  rw [hπt'] at hm
  -- so `2 |m| = 1`, impossible
  have h2 : ((|m| * 2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_abs, Int.cast_ofNat, Int.cast_one]
    exact mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
  have h3 := Int.cast_inj.mp h2
  omega

/-- **A continuous logarithm of a function with a nonzero limit has a limit.** If `f` is
continuous on `(a, ∞)` and `exp ∘ f` tends to `ℓ ≠ 0` as `x → a⁺`, then `f` has a limit as
`x → a⁺`: on some `(a, u)`, `w = exp f / ℓ` lies in the disc `‖w - 1‖ < 1`, where the principal
logarithm is continuous, and `f - log w - log ℓ` is continuous with values in `2πiℤ`, hence
constant (`IsPreconnected.eq_of_cexp_eq_one`); and `log w → log 1 = 0`. (Not in NSW.) -/
-- blueprint: thm:density-ray-classes
theorem _root_.Complex.exists_tendsto_nhdsGT_of_tendsto_exp {f : ℝ → ℂ} {a : ℝ} {ℓ : ℂ}
    (hℓ : ℓ ≠ 0) (hf : ContinuousOn f (Set.Ioi a))
    (h : Tendsto (fun x ↦ Complex.exp (f x)) (𝓝[>] a) (𝓝 ℓ)) :
    ∃ c : ℂ, Tendsto f (𝓝[>] a) (𝓝 c) := by
  -- `w x = exp (f x) / ℓ → 1`
  set w : ℝ → ℂ := fun x ↦ Complex.exp (f x) / ℓ with hw_def
  have hw : Tendsto w (𝓝[>] a) (𝓝 1) := by
    simpa only [div_self hℓ] using h.div_const ℓ
  -- on some `(a, u)`, `‖w x - 1‖ < 1`, so `w x` lies in the slit plane
  obtain ⟨u, hau, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hw.eventually (Metric.ball_mem_nhds (1 : ℂ) one_pos))
  have hslit (x : ℝ) (hx : x ∈ Set.Ioo a u) : w x ∈ Complex.slitPlane := by
    have hx' : w x ∈ Metric.ball (1 : ℂ) 1 := hu hx
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    simpa using Complex.mem_slitPlane_of_norm_lt_one hx'
  -- `H = f - log w - log ℓ` has values in `2πiℤ` and is continuous on `(a, u)`, hence constant
  set H : ℝ → ℂ := fun x ↦ f x - Complex.log (w x) - Complex.log ℓ with hH_def
  have hHc : ContinuousOn H (Set.Ioo a u) := by
    have hfc : ContinuousOn f (Set.Ioo a u) := hf.mono Set.Ioo_subset_Ioi_self
    exact (hfc.sub (ContinuousOn.clog (hfc.cexp.div_const ℓ) hslit)).sub continuousOn_const
  have hH1 (x : ℝ) (_ : x ∈ Set.Ioo a u) : Complex.exp (H x) = 1 := by
    have hw0 : w x ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) hℓ
    rw [hH_def, Complex.exp_sub, Complex.exp_sub, Complex.exp_log hw0, Complex.exp_log hℓ, hw_def,
      div_div_cancel₀ (Complex.exp_ne_zero _), div_self hℓ]
  have hx₀ : (a + u) / 2 ∈ Set.Ioo a u := ⟨by linarith [Set.mem_Ioi.mp hau],
    by linarith [Set.mem_Ioi.mp hau]⟩
  refine ⟨H ((a + u) / 2) + Complex.log ℓ, ?_⟩
  -- `f = H x₀ + log ℓ + log w` on `(a, u)`, and `log w → log 1 = 0`
  have hlog : Tendsto (fun x ↦ Complex.log (w x)) (𝓝[>] a) (𝓝 0) := by
    rw [← Complex.log_one]
    exact (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp hw
  have hlim := (tendsto_const_nhds (x := H ((a + u) / 2) + Complex.log ℓ)).add hlog
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (Set.mem_Ioi.mp hau)] with x hx
  rw [isPreconnected_Ioo.eq_of_cexp_eq_one hHc hH1 hx₀ hx, hH_def]
  ring

/-- **Orthogonality of characters.** For a finite commutative group `A` and a domain `M` with
enough roots of unity, `∑_{ψ : A →* Mˣ} ψ(a)` is `#A` if `a = 1` and `0` otherwise: for `a ≠ 1`
some `φ` has `φ(a) ≠ 1` (`CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity`), and
`ψ ↦ φ ψ` permutes the characters; there are `#A` of them
(`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`). (Not in NSW; the analogue of
`AddChar.sum_apply_eq_ite` and `DirichletCharacter.sum_characters_eq`.) -/
-- blueprint: thm:density-ray-classes
theorem _root_.CommGroup.sum_apply_eq_ite {A M : Type*} [CommGroup A] [Finite A] [CommRing M]
    [IsDomain M] [HasEnoughRootsOfUnity M (Monoid.exponent A)] [Fintype (A →* Mˣ)]
    [DecidableEq A] (a : A) :
    ∑ ψ : A →* Mˣ, (ψ a : M) = if a = 1 then (Nat.card A : M) else 0 := by
  split_ifs with ha
  · rw [ha]
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  · obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A M ha
    refine eq_zero_of_mul_eq_self_left (b := (φ a : M)) (by rwa [Ne, Units.val_eq_one]) ?_
    rw [Finset.mul_sum]
    exact Fintype.sum_bijective (φ * ·) (Group.mulLeft_bijective φ) _ _ fun ψ ↦ by
      rw [MonoidHom.mul_apply, Units.val_mul]

/-- `N𝔭 ≥ 2` for a height-one prime `𝔭` of `𝓞 K`, so `N𝔭^{-σ} ≤ 1 / 2` for `σ ≥ 1`. (Not in
NSW.) -/
-- blueprint: thm:density-ray-classes
theorem absNorm_rpow_neg_le_half (P : HeightOneSpectrum (𝓞 K)) {σ : ℝ} (hσ : 1 ≤ σ) :
    (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) ≤ 1 / 2 := by
  have hN : 1 < Ideal.absNorm P.asIdeal :=
    Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot,
      Ideal.absNorm_eq_one_iff.not.mpr P.isPrime.ne_top⟩
  have hN2 : (2 : ℝ) ≤ Ideal.absNorm P.asIdeal := by exact_mod_cast hN
  calc (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) ≤ (Ideal.absNorm P.asIdeal : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hN2

/-- `∑_𝔭 N𝔭^{-σ} < ∞` for real `σ > 1`, the sum over the height-one primes of `𝓞 K`: a subseries
of the Dedekind zeta series (`summable_absNorm_rpow_neg`). (Not in NSW.) -/
-- blueprint: thm:density-ray-classes
theorem summable_absNorm_heightOneSpectrum_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun P : HeightOneSpectrum (𝓞 K) ↦ (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ)) :=
  (summable_absNorm_rpow_neg hσ).comp_injective fun _ _ h ↦ HeightOneSpectrum.ext h

/-- `‖χ(𝔭) N𝔭^{-s}‖ = N𝔭^{-Re s}`, the values of `χ` having norm `1`. (Not in NSW.) -/
-- blueprint: thm:density-ray-classes
theorem RayClassCharacter.norm_apply_mul_absNorm_cpow_neg {𝔪 : Modulus K}
    (χ : RayClassCharacter 𝔪) (s : ℂ) (P : HeightOneSpectrum (𝓞 K)) :
    ‖(χ (RayClassGroup.ofIdeal 𝔪 P.asIdeal) : ℂ) * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ =
      (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) := by
  have hpos : 0 < Ideal.absNorm P.asIdeal :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot)
  rw [norm_mul, norm_apply, one_mul, Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]

/-- For `Re s > 1` the terms `-log (1 - χ(𝔭) N𝔭^{-s})`, `𝔭 ∤ 𝔪_f`, are summable:
`‖log (1 + z)‖ ≤ 3 ‖z‖ / 2` for `‖z‖ ≤ 1 / 2` (`Complex.norm_log_one_add_half_le_self`). (Not in
NSW.) -/
-- blueprint: thm:density-ray-classes
theorem RayClassCharacter.summable_neg_log_one_sub {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite} ↦
      -Complex.log (1 - (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
        (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-s))) := by
  refine Summable.of_norm_bounded
    ((((summable_absNorm_heightOneSpectrum_rpow_neg hs).subtype _).mul_left (3 / 2))) fun P ↦ ?_
  have hx := χ.norm_apply_mul_absNorm_cpow_neg s P.val
  rw [norm_neg, sub_eq_add_neg]
  refine (Complex.norm_log_one_add_half_le_self ?_).trans ?_
  · rw [norm_neg, hx]
    exact absNorm_rpow_neg_le_half P.val hs.le
  · rw [norm_neg, hx]
    exact le_rfl

/-- **The logarithm of the Euler product of `L(s, χ)`.** For `Re s > 1`,
`exp (∑_{𝔭 ∤ 𝔪} -log (1 - χ(𝔭) N𝔭^{-s})) = L(s, χ)`: the exponential of the sum is the product of
the factors `(1 - χ(𝔭) N𝔭^{-s})⁻¹` (`HasSum.cexp`), which is `L(s, χ)`
(`RayClassCharacter.LSeries_eulerProduct`). (Not in NSW; the analogue of Mathlib's
`EulerProduct.exp_tsum_primes_log_eq_tsum`.) -/
-- blueprint: thm:density-ray-classes
theorem RayClassCharacter.exp_tsum_primes_log_eq_LSeries {𝔪 : Modulus K}
    (χ : RayClassCharacter 𝔪) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (∑' P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite},
      -Complex.log (1 - (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
        (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-s))) = χ.LSeries s := by
  have h1 (P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite}) :
      1 - (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
        (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-s) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have h2 := congrArg norm h
    rw [norm_one, χ.norm_apply_mul_absNorm_cpow_neg] at h2
    linarith [absNorm_rpow_neg_le_half P.val hs.le]
  have hprod := (χ.summable_neg_log_one_sub hs).hasSum.cexp
  have hfun : (Complex.exp ∘ fun P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite} ↦
      -Complex.log (1 - (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
        (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-s))) = fun P ↦
      (1 - (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
        (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-s))⁻¹ :=
    funext fun P ↦ by rw [Function.comp_apply, Complex.exp_neg, Complex.exp_log (h1 P)]
  rw [hfun] at hprod
  exact hprod.unique (χ.LSeries_eulerProduct s hs)

/-- **`log L(s, χ) = ∑_𝔭 χ(𝔭) N𝔭^{-s} + O(1)`.** For `Re s > 1` the logarithm of the Euler
product differs from the prime sum `∑_{𝔭 ∤ 𝔪} χ(𝔭) N𝔭^{-s}` by at most `∑_𝔭 N𝔭^{-2}`: termwise
`‖-log (1 - x) - x‖ ≤ ‖x‖ ^ 2 / (2 (1 - ‖x‖)) ≤ ‖x‖ ^ 2 ≤ N𝔭^{-2}` for `x = χ(𝔭) N𝔭^{-s}`, as
`‖x‖ ≤ N𝔭^{-1} ≤ 1 / 2` (`Complex.norm_log_one_add_sub_self_le`). (Not in NSW.) -/
-- blueprint: thm:density-ray-classes
theorem RayClassCharacter.norm_tsum_neg_log_one_sub_sub_tsum_le {𝔪 : Modulus K}
    (χ : RayClassCharacter 𝔪) {s : ℂ} (hs : 1 < s.re) :
    ‖(∑' P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite},
      -Complex.log (1 - (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
        (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-s))) -
      ∑' P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite},
        (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
          (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-s)‖ ≤
      ∑' P : HeightOneSpectrum (𝓞 K), (Ideal.absNorm P.asIdeal : ℝ) ^ (-2 : ℝ) := by
  have h2 := summable_absNorm_heightOneSpectrum_rpow_neg (K := K) (σ := 2) one_lt_two
  have hx : Summable (fun P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite} ↦
      (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
        (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-s)) :=
    Summable.of_norm_bounded ((summable_absNorm_heightOneSpectrum_rpow_neg hs).subtype _)
      fun P ↦ (χ.norm_apply_mul_absNorm_cpow_neg s P.val).le
  -- termwise, `‖-log (1 - x) - x‖ ≤ ‖x‖ ^ 2 ≤ N𝔭^{-2}`
  have hterm (P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite}) :
      ‖-Complex.log (1 - (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
        (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-s)) -
        (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
          (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-s)‖ ≤
        (Ideal.absNorm P.val.asIdeal : ℝ) ^ (-2 : ℝ) := by
    set x := (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
      (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-s)
    have hxn : ‖x‖ = (Ideal.absNorm P.val.asIdeal : ℝ) ^ (-s.re) :=
      χ.norm_apply_mul_absNorm_cpow_neg s P.val
    have hx2 : ‖x‖ ≤ 1 / 2 := hxn ▸ absNorm_rpow_neg_le_half P.val hs.le
    have hN1 : (1 : ℝ) ≤ Ideal.absNorm P.val.asIdeal := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr P.val.ne_bot)
    have hxN : ‖x‖ ≤ (Ideal.absNorm P.val.asIdeal : ℝ) ^ (-1 : ℝ) :=
      hxn ▸ Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hlog := Complex.norm_log_one_add_sub_self_le (z := -x) (by rw [norm_neg]; linarith)
    rw [norm_neg, ← sub_eq_add_neg, sub_neg_eq_add] at hlog
    rw [← norm_neg, neg_sub, sub_neg_eq_add, add_comm]
    have hinv : (1 - ‖x‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    calc ‖Complex.log (1 - x) + x‖ ≤ ‖x‖ ^ 2 * (1 - ‖x‖)⁻¹ / 2 := hlog
      _ ≤ ‖x‖ ^ 2 * 2 / 2 := by gcongr
      _ = ‖x‖ ^ 2 := by ring
      _ ≤ ((Ideal.absNorm P.val.asIdeal : ℝ) ^ (-1 : ℝ)) ^ 2 := by gcongr
      _ = (Ideal.absNorm P.val.asIdeal : ℝ) ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
  have hnorm := (h2.subtype _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [← (χ.summable_neg_log_one_sub hs).tsum_sub hx]
  exact (norm_tsum_le_tsum_norm hnorm).trans (Summable.tsum_le_tsum_of_inj Subtype.val
    Subtype.val_injective (fun _ _ ↦ by positivity) hterm hnorm h2)

/-- **Continuity of the logarithm of the Euler product.** The function
`s ↦ ∑_{𝔭 ∤ 𝔪} -log (1 - χ(𝔭) N𝔭^{-s})` of real `s` is continuous on `(1, ∞)`: on `[σ, ∞)`, `σ > 1`,
each term is continuous (`1 - χ(𝔭) N𝔭^{-s}` stays in the disc `‖z - 1‖ ≤ 1 / 2`, where the
principal logarithm is continuous) and bounded by `3 N𝔭^{-σ} / 2`, a summable bound
(`continuousOn_tsum`). (Not in NSW.) -/
-- blueprint: thm:density-ray-classes
theorem RayClassCharacter.continuousOn_tsum_neg_log_one_sub {𝔪 : Modulus K}
    (χ : RayClassCharacter 𝔪) :
    ContinuousOn (fun s : ℝ ↦ ∑' P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite},
      -Complex.log (1 - (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
        (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-(s : ℂ)))) (Set.Ioi 1) := by
  intro t ht
  have ht' : 1 < t := ht
  have ha : 1 < (1 + t) / 2 := by linarith
  refine ContinuousAt.continuousWithinAt (ContinuousOn.continuousAt ?_
    (Ici_mem_nhds (by linarith : (1 + t) / 2 < t)))
  refine continuousOn_tsum
    (u := fun P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite} ↦
      3 / 2 * (Ideal.absNorm P.val.asIdeal : ℝ) ^ (-((1 + t) / 2)))
    (fun P ↦ ?_) (((summable_absNorm_heightOneSpectrum_rpow_neg ha).subtype _).mul_left _)
    (fun P s hs ↦ ?_)
  · -- each term is continuous at each `s ≥ (1 + t) / 2`
    intro s hs
    have hs' : (1 + t) / 2 ≤ s := hs
    have hN0 : (Ideal.absNorm P.val.asIdeal : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr P.val.ne_bot)
    have hx := χ.norm_apply_mul_absNorm_cpow_neg (s : ℂ) P.val
    rw [Complex.ofReal_re] at hx
    have hc : Continuous (fun s : ℝ ↦ (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-(s : ℂ))) :=
      Complex.continuous_ofReal.neg.const_cpow (Or.inl hN0)
    have hslit : 1 - (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
        (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-(s : ℂ)) ∈ Complex.slitPlane := by
      rw [sub_eq_add_neg]
      refine Complex.mem_slitPlane_of_norm_lt_one ?_
      rw [norm_neg, hx]
      linarith [absNorm_rpow_neg_le_half P.val (by linarith : (1 : ℝ) ≤ s)]
    exact ((continuousAt_const.sub (continuousAt_const.mul hc.continuousAt)).clog
      hslit).neg.continuousWithinAt
  · -- `‖-log (1 - x)‖ ≤ 3 / 2 ‖x‖ ≤ 3 / 2 N𝔭^{-(1 + t) / 2}`
    have hs' : (1 + t) / 2 ≤ s := hs
    have hx := χ.norm_apply_mul_absNorm_cpow_neg (s : ℂ) P.val
    rw [Complex.ofReal_re] at hx
    have hN1 : (1 : ℝ) ≤ Ideal.absNorm P.val.asIdeal := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr P.val.ne_bot)
    rw [norm_neg, sub_eq_add_neg]
    refine (Complex.norm_log_one_add_half_le_self ?_).trans ?_
    · rw [norm_neg, hx]
      exact absNorm_rpow_neg_le_half P.val (by linarith)
    · rw [norm_neg, hx]
      gcongr

/-- **The prime sum of a nontrivial character is bounded at `s = 1`.** For `χ ≠ 1`,
`∑_{𝔭 ∤ 𝔪} χ(𝔭) N𝔭^{-s} = O(1)` as `s → 1⁺`: `L(s, χ)` tends to `L(1, χ) ≠ 0`
(`RayClassCharacter.LSeries_one_ne_zero`), so its continuous logarithm
`∑_{𝔭 ∤ 𝔪} -log (1 - χ(𝔭) N𝔭^{-s})` (`RayClassCharacter.exp_tsum_primes_log_eq_LSeries`,
`RayClassCharacter.continuousOn_tsum_neg_log_one_sub`) has a limit
(`Complex.exists_tendsto_nhdsGT_of_tendsto_exp`), and it is the prime sum up to `O(1)`
(`RayClassCharacter.norm_tsum_neg_log_one_sub_sub_tsum_le`). (Not in NSW.) -/
-- blueprint: thm:density-ray-classes
theorem RayClassCharacter.isBigO_tsum_primes_nhdsGT_one {𝔪 : Modulus K}
    (χ : RayClassCharacter 𝔪) (hχ : χ ≠ 1) :
    (fun s : ℝ ↦ ∑' P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite},
      (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
        (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-(s : ℂ))) =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨ℓ, hℓ, hlim⟩ := χ.LSeries_one_ne_zero hχ
  -- the logarithm of the Euler product has a limit as `s → 1⁺`
  have hexp : Tendsto (fun s : ℝ ↦ Complex.exp (∑' P : {P : HeightOneSpectrum (𝓞 K) //
      ¬ P.asIdeal ∣ 𝔪.finite}, -Complex.log (1 - (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
        (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-(s : ℂ))))) (𝓝[>] 1) (𝓝 ℓ) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    exact (χ.exp_tsum_primes_log_eq_LSeries (by rwa [Complex.ofReal_re])).symm
  obtain ⟨c, hc⟩ := Complex.exists_tendsto_nhdsGT_of_tendsto_exp hℓ
    χ.continuousOn_tsum_neg_log_one_sub hexp
  -- and it differs from the prime sum by at most `∑_𝔭 N𝔭^{-2}`
  refine ((Asymptotics.IsBigO.of_bound (∑' P : HeightOneSpectrum (𝓞 K),
    (Ideal.absNorm P.asIdeal : ℝ) ^ (-2 : ℝ)) ?_).add (hc.isBigO_one ℝ)).congr_left
      fun s ↦ sub_add_cancel _ _
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  rw [norm_one, mul_one, norm_sub_rev]
  exact χ.norm_tsum_neg_log_one_sub_sub_tsum_le (by rwa [Complex.ofReal_re])

/-- The prime sum `∑_{𝔭 ∤ 𝔪} 1(𝔭) N𝔭^{-s}` of the trivial ray class character is the prime zeta
sum `∑_{𝔭 ∤ 𝔪} N𝔭^{-s}` of the primes not dividing `𝔪_f` (Mathlib's `Set.primeIdealZetaSum`).
(Not in NSW.) -/
-- blueprint: thm:density-ray-classes
theorem RayClassCharacter.tsum_primes_one_eq_primeIdealZetaSum (𝔪 : Modulus K) (s : ℝ) :
    ∑' P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite},
      ((1 : RayClassCharacter 𝔪) (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
        (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-(s : ℂ)) =
      (({P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite}.primeIdealZetaSum s : ℝ) : ℂ) := by
  rw [Set.primeIdealZetaSum_def, Complex.ofReal_tsum]
  refine tsum_congr fun P ↦ ?_
  rw [MonoidHom.one_apply, Units.val_one, one_mul, Complex.ofReal_cpow (Nat.cast_nonneg _),
    Complex.ofReal_neg, Complex.ofReal_natCast]

/-- **The primes not dividing `𝔪_f` have a divergent prime zeta sum at `s = 1`.**
`∑_{𝔭 ∤ 𝔪} N𝔭^{-s} → ∞` as `s → 1⁺`: up to `∑_𝔭 N𝔭^{-2}` it is the real part of the logarithm
`∑_{𝔭 ∤ 𝔪} -log (1 - N𝔭^{-s})` of the Euler product of `L(s, 1)`, i.e. `log ‖L(s, 1)‖`
(`Complex.norm_exp`), and `‖L(s, 1)‖ → ∞` by the pole of `L(s, 1)` at `s = 1`
(`RayClassCharacter.tendsto_sub_one_mul_LSeries_one_nhdsGT`). (Not in NSW.) -/
-- blueprint: thm:density-ray-classes
theorem Modulus.tendsto_primeIdealZetaSum_atTop (𝔪 : Modulus K) :
    Tendsto (fun s ↦ {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite}.primeIdealZetaSum s)
      (𝓝[>] 1) atTop := by
  -- `‖L(s, 1)‖ → ∞`
  have hres := RayClassCharacter.tendsto_sub_one_mul_LSeries_one_nhdsGT 𝔪
  have hr : (dedekindZeta_residue K : ℂ) * (Nat.card (𝓞 K ⧸ 𝔪.finite)ˣ : ℂ) /
      (Ideal.absNorm 𝔪.finite : ℂ) ≠ 0 := by
    have hfin := Ring.HasFiniteQuotients.finiteQuotient 𝔪.finite_ne_bot
    refine div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (Nat.cast_ne_zero.mpr ?_)
    exact Ideal.absNorm_eq_zero_iff.not.mpr 𝔪.finite_ne_bot
  have hsub : Tendsto (fun s : ℝ ↦ (s - 1)⁻¹) (𝓝[>] 1) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ ?_ ?_)
    · have h := ((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 1))
      rwa [sub_self] at h
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      exact sub_pos.mpr hs
  have hnorm : Tendsto (fun s : ℝ ↦ ‖(1 : RayClassCharacter 𝔪).LSeries s‖) (𝓝[>] 1) atTop := by
    refine (hres.norm.pos_mul_atTop (norm_pos_iff.mpr hr) hsub).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have hs1 : (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, hs1, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hs).le,
      mul_comm (s - 1), mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hs).ne', mul_one]
  -- `Re log L(s, 1) = log ‖L(s, 1)‖ → ∞`
  have hre : Tendsto (fun s : ℝ ↦ (∑' P : {P : HeightOneSpectrum (𝓞 K) //
      ¬ P.asIdeal ∣ 𝔪.finite}, -Complex.log
        (1 - ((1 : RayClassCharacter 𝔪) (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
          (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-(s : ℂ)))).re) (𝓝[>] 1) atTop := by
    refine (Real.tendsto_log_atTop.comp hnorm).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    rw [Function.comp_apply, ← RayClassCharacter.exp_tsum_primes_log_eq_LSeries 1
      (by rwa [Complex.ofReal_re]), Complex.norm_exp, Real.log_exp]
  -- and it differs from the prime zeta sum by at most `∑_𝔭 N𝔭^{-2}`
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _
    (-∑' P : HeightOneSpectrum (𝓞 K), (Ideal.absNorm P.asIdeal : ℝ) ^ (-2 : ℝ)) hre)
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hb := RayClassCharacter.norm_tsum_neg_log_one_sub_sub_tsum_le (1 : RayClassCharacter 𝔪)
    (s := s) (by rwa [Complex.ofReal_re])
  rw [RayClassCharacter.tsum_primes_one_eq_primeIdealZetaSum] at hb
  have hre_le := Complex.re_le_norm ((∑' P : {P : HeightOneSpectrum (𝓞 K) //
      ¬ P.asIdeal ∣ 𝔪.finite}, -Complex.log
        (1 - ((1 : RayClassCharacter 𝔪) (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
          (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-(s : ℂ)))) -
      (({P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite}.primeIdealZetaSum s : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at hre_le
  linarith

/-- **The prime zeta sum of `K` diverges at `s = 1`.** `∑_𝔭 N𝔭^{-s} → ∞` as `s → 1⁺`, the sum over
all height-one primes of `𝓞 K`: it dominates the sum over the primes not dividing the trivial
modulus (`Modulus.tendsto_primeIdealZetaSum_atTop`). (Not in NSW.) -/
-- blueprint: thm:density-ray-classes
theorem Set.tendsto_primeIdealZetaSum_univ_atTop :
    Tendsto (fun s ↦ (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s)
      (𝓝[>] 1) atTop := by
  let 𝔪 : Modulus K := ⟨⊤, top_ne_bot, ∅⟩
  refine tendsto_atTop_mono' _ ?_ 𝔪.tendsto_primeIdealZetaSum_atTop
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  rw [Set.primeIdealZetaSum_def, Set.primeIdealZetaSum_def,
    tsum_univ (fun P : HeightOneSpectrum (𝓞 K) ↦ (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))]
  exact (summable_absNorm_heightOneSpectrum_rpow_neg hs).tsum_subtype_le _ _
    (fun _ ↦ by positivity)

/-- **Orthogonality for the prime sums.** For `s > 1` and `c ∈ Cl_𝔪`,
`∑_χ χ(c⁻¹) ∑_{𝔭 ∤ 𝔪} χ(𝔭) N𝔭^{-s} = #Cl_𝔪 · ∑_{𝔭 ∤ 𝔪, [𝔭] = c} N𝔭^{-s}`, the sum over the
characters of `Cl_𝔪`: the absolutely convergent prime sums may be summed termwise, and
`∑_χ χ(c⁻¹ [𝔭])` is `#Cl_𝔪` if `[𝔭] = c` and `0` otherwise (`CommGroup.sum_apply_eq_ite`).
(Not in NSW.) -/
-- blueprint: thm:density-ray-classes
theorem RayClassCharacter.sum_apply_inv_mul_tsum_primes {𝔪 : Modulus K}
    [Fintype (RayClassCharacter 𝔪)] (c : RayClassGroup 𝔪) {s : ℝ} (hs : 1 < s) :
    ∑ χ : RayClassCharacter 𝔪, (χ c⁻¹ : ℂ) *
      ∑' P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite},
        (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
          (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-(s : ℂ)) =
      Nat.card (RayClassGroup 𝔪) * (({P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite ∧
        RayClassGroup.ofIdeal 𝔪 P.asIdeal = c}.primeIdealZetaSum s : ℝ) : ℂ) := by
  classical
  have := RayClassGroup.finite 𝔪
  have : NeZero (Monoid.exponent (RayClassGroup 𝔪)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  -- the terms of the right side, extended by zero to all primes
  set F : HeightOneSpectrum (𝓞 K) → ℂ := fun P ↦
    if ¬ P.asIdeal ∣ 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 P.asIdeal = c then
      (Nat.card (RayClassGroup 𝔪) : ℂ) * (Ideal.absNorm P.asIdeal : ℂ) ^ (-(s : ℂ)) else 0
    with hF
  have hsum (χ : RayClassCharacter 𝔪) : Summable
      (fun P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite} ↦ (χ c⁻¹ : ℂ) *
        ((χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
          (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-(s : ℂ)))) := by
    refine Summable.mul_left _ (Summable.of_norm_bounded
      ((summable_absNorm_heightOneSpectrum_rpow_neg hs).subtype _) fun P ↦ ?_)
    rw [χ.norm_apply_mul_absNorm_cpow_neg, Complex.ofReal_re]
    exact le_rfl
  calc ∑ χ : RayClassCharacter 𝔪, (χ c⁻¹ : ℂ) *
        ∑' P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite},
          (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
            (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-(s : ℂ))
      = ∑' P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite},
          ∑ χ : RayClassCharacter 𝔪, (χ c⁻¹ : ℂ) *
            ((χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
              (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-(s : ℂ))) := by
        rw [Summable.tsum_finsetSum fun χ _ ↦ hsum χ]
        exact Finset.sum_congr rfl fun χ _ ↦ tsum_mul_left.symm
    _ = ∑' P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite}, F P := by
        refine tsum_congr fun P ↦ ?_
        -- `∑_χ χ(c⁻¹ [𝔭]) = #Cl_𝔪 [[𝔭] = c]`
        have horth := CommGroup.sum_apply_eq_ite (M := ℂ)
          (c⁻¹ * RayClassGroup.ofIdeal 𝔪 P.val.asIdeal)
        simp only [map_mul, Units.val_mul, inv_mul_eq_one] at horth
        rw [hF]
        simp only [← mul_assoc, ← Finset.sum_mul, horth, P.property, not_false_eq_true, true_and]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · rw [zero_mul]
    _ = ∑' P : HeightOneSpectrum (𝓞 K), F P :=
        tsum_subtype_eq_of_support_subset (f := F) (s := {P | ¬ P.asIdeal ∣ 𝔪.finite})
          fun P hP ↦ by
            by_contra h
            exact hP (ite_eq_right fun h' ↦ h h'.1)
    _ = ∑' P : {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite ∧
          RayClassGroup.ofIdeal 𝔪 P.asIdeal = c}, F P :=
        (tsum_subtype_eq_of_support_subset (f := F) fun P hP ↦ by
          by_contra h
          exact hP (ite_eq_right h)).symm
    _ = _ := by
        rw [Set.primeIdealZetaSum_def, Complex.ofReal_tsum, ← tsum_mul_left]
        refine tsum_congr fun P ↦ ?_
        have hP : ¬ P.val.asIdeal ∣ 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 P.val.asIdeal = c :=
          P.property
        rw [hF]
        beta_reduce
        rw [ite_eq_left hP, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg,
          Complex.ofReal_natCast]

/-- **Primes in ray classes.** The primes `𝔭 ∤ 𝔪_f` of `K` whose ray class is a given `c ∈ Cl_𝔪`
have Dirichlet density `1 / #Cl_𝔪` (generalised Dirichlet theorem). (Not in NSW; used for NSW
(9.1.2), (9.1.3).)

By orthogonality (`RayClassCharacter.sum_apply_inv_mul_tsum_primes`),
`#Cl_𝔪 ∑_{𝔭 ∈ c} N𝔭^{-s} = ∑_χ χ(c⁻¹) ∑_{𝔭 ∤ 𝔪} χ(𝔭) N𝔭^{-s}` for `s > 1`. The term of `χ = 1` is
`∑_𝔭 N𝔭^{-s}` minus the finitely many terms of the `𝔭 ∣ 𝔪_f`, each at most `1`; the others are
bounded as `s → 1⁺` (`RayClassCharacter.isBigO_tsum_primes_nhdsGT_one`, from `L(1, χ) ≠ 0`). So
`#Cl_𝔪 ∑_{𝔭 ∈ c} N𝔭^{-s} = ∑_𝔭 N𝔭^{-s} + O(1)`, and `∑_𝔭 N𝔭^{-s} → ∞`
(`Set.tendsto_primeIdealZetaSum_univ_atTop`, from the pole of `L(s, 1)`). -/
-- blueprint: thm:density-ray-classes
theorem hasDirichletDensity_rayClass (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    NumberField.Set.HasDirichletDensity
      {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 P.asIdeal = c}
      (1 / Nat.card (RayClassGroup 𝔪)) := by
  classical
  have := RayClassGroup.finite 𝔪
  let := Fintype.ofFinite (RayClassCharacter 𝔪)
  have hh : (Nat.card (RayClassGroup 𝔪) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  -- the finitely many primes dividing `𝔪_f`
  have hfin : {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite}ᶜ.Finite :=
    (Ideal.finite_factors (I := 𝔪.finite) (by rw [Ideal.zero_eq_bot]; exact 𝔪.finite_ne_bot)
      ).subset fun P hP ↦ not_not.mp hP
  -- `∑_𝔭 N𝔭^{-s} → ∞` as `s → 1⁺`
  have hP := Set.tendsto_primeIdealZetaSum_univ_atTop (K := K)
  -- `∑_χ (χ(c⁻¹) ∑_{𝔭 ∤ 𝔪} χ(𝔭) N𝔭^{-s} - [χ = 1] ∑_𝔭 N𝔭^{-s})` is bounded as `s → 1⁺`: the term
  -- of `χ = 1` is `-∑_{𝔭 ∣ 𝔪} N𝔭^{-s}`, the others are bounded
  have hC : (fun s : ℝ ↦ ∑ χ : RayClassCharacter 𝔪, ((χ c⁻¹ : ℂ) *
      ∑' P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite},
        (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
          (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-(s : ℂ)) -
      if χ = 1 then (((Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s : ℝ) : ℂ)
        else 0)) =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ)) := by
    refine (Asymptotics.IsBigO.sum (s := Finset.univ)
      (A := fun (χ : RayClassCharacter 𝔪) (s : ℝ) ↦ (χ c⁻¹ : ℂ) *
        ∑' P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite},
          (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
            (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-(s : ℂ)) -
        if χ = 1 then (((Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s : ℝ) : ℂ)
          else 0) fun χ _ ↦ ?_).congr_left fun s ↦ Finset.sum_apply s _ _
    by_cases hχ : χ = 1
    · subst hχ
      refine Asymptotics.IsBigO.of_bound
        ({P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite}ᶜ.ncard : ℝ) ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      have hsplit := (summable_absNorm_heightOneSpectrum_rpow_neg hs
        ).tsum_subtype_add_tsum_subtype_compl {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite}
      have hle := Set.primeIdealZetaSum_le_card_of_finite hfin (by linarith : (0 : ℝ) ≤ s)
      have h0 := Set.primeIdealZetaSum_nonneg
        {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite}ᶜ s
      rw [Set.primeIdealZetaSum_def] at hle h0
      rw [ite_eq_left rfl, MonoidHom.one_apply, Units.val_one, one_mul,
        RayClassCharacter.tsum_primes_one_eq_primeIdealZetaSum, Set.primeIdealZetaSum_def,
        Set.primeIdealZetaSum_def,
        tsum_univ (fun P : HeightOneSpectrum (𝓞 K) ↦ (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)),
        ← hsplit, norm_one, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        sub_add_cancel_left, abs_neg, abs_of_nonneg h0]
      exact hle
    · simp only [hχ, ite_false, sub_zero]
      exact (χ.isBigO_tsum_primes_nhdsGT_one hχ).const_mul_left _
  -- so `D(s) = #Cl_𝔪 ∑_{𝔭 ∈ c} N𝔭^{-s} - ∑_𝔭 N𝔭^{-s}` is bounded as `s → 1⁺` (orthogonality)
  have hD : (fun s ↦ (Nat.card (RayClassGroup 𝔪) : ℝ) *
      {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite ∧
        RayClassGroup.ofIdeal 𝔪 P.asIdeal = c}.primeIdealZetaSum s -
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) =O[𝓝[>] 1]
        (fun _ ↦ (1 : ℝ)) := by
    refine Asymptotics.isBigO_norm_left.mp ((Asymptotics.isBigO_norm_left.mpr hC).congr' ?_
      EventuallyEq.rfl)
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    rw [Finset.sum_sub_distrib, RayClassCharacter.sum_apply_inv_mul_tsum_primes c hs,
      Fintype.sum_ite_eq', ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real]
  -- `∑_{𝔭 ∈ c} N𝔭^{-s} / ∑_𝔭 N𝔭^{-s} = (1 + D(s) / ∑_𝔭 N𝔭^{-s}) / #Cl_𝔪 → 1 / #Cl_𝔪`
  have hDP := (tendsto_inv_atTop_zero.comp hP).zero_mul_isBoundedUnder_le
    ((Asymptotics.isBigO_one_iff ℝ).mp hD)
  have hlim := (hDP.const_add 1).div_const (Nat.card (RayClassGroup 𝔪) : ℝ)
  rw [add_zero] at hlim
  rw [Set.HasDirichletDensity]
  refine hlim.congr' ?_
  filter_upwards [hP.eventually_gt_atTop 0] with s hs
  simp only [Function.comp_apply]
  field_simp
  ring

/-- **Completely split primes.** For `L / K` finite Galois, the primes of `K` splitting completely
in `L` have Dirichlet density `1 / [L : K]`. (NSW (9.1.2), remark:
`δ_Ω(S) = δ_k(S ∩ cs(Ω|k)) [Ω : k]`.) -/
-- blueprint: thm:density-split-primes
theorem hasDirichletDensity_splitsCompletely (L : Type) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    NumberField.Set.HasDirichletDensity (splitsCompletelySet K L) (1 / Module.finrank K L) :=
  sorry

end NumberField

namespace IsGlobalField.FinitePlace

variable {K : Type*} [Field K]

/-- A set `S` of finite places of a global field has **Dirichlet density** `δ` if
`∑_{v ∈ S} q_v^{-s} / ∑_v q_v^{-s} → δ` as `s → 1⁺`, where `q_v` is the cardinality of the residue
field of `v` and the denominator runs over all finite places. (NSW (9.1.2).) -/
-- blueprint: def:global-dirichlet-density
def HasDirichletDensity (S : Set (FinitePlace K)) (δ : ℝ) : Prop :=
  Tendsto (fun s : ℝ ↦
      (∑' v : S, (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s)) /
        ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s))
    (𝓝[>] 1) (𝓝 δ)

end IsGlobalField.FinitePlace
