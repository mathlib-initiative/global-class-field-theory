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
  * `NumberField.isBigO_natCard_mul_primeIdealZetaSum_rayClass_sub`: the error term,
    `#Cl_𝔪 ∑_{𝔭 ∈ c} N𝔭^{-s} - ∑_𝔭 N𝔭^{-s} = O(1)` as `s → 1⁺`;
  * `CommGroup.sum_apply_eq_ite` (orthogonality of the characters of a finite abelian group),
    `IsPreconnected.eq_of_cexp_eq_one`, `Complex.exists_tendsto_nhdsGT_of_tendsto_exp` (a
    continuous logarithm of a function with a nonzero limit has a limit).
* `NumberField.hasDirichletDensity_splitsCompletely`: completely split primes have density
  `1 / [L : K]`. On the way:
  * `NumberField.Modulus.isBigO_primeIdealZetaSum_add_log`,
    `NumberField.Set.isBigO_primeIdealZetaSum_univ_add_log`: `∑_{𝔭 ∤ 𝔪} N𝔭^{-s}` and
    `∑_𝔭 N𝔭^{-s}` are `log (1 / (s - 1)) + O(1)` as `s → 1⁺`;
  * `NumberField.Set.hasDirichletDensity_of_isBigO`: if `c ∑_{𝔭 ∈ S} N𝔭^{-s} - ∑_𝔭 N𝔭^{-s}` is
    bounded as `s → 1⁺`, then `S` has density `1 / c`; and
    `NumberField.Set.hasDirichletDensity_iff`, the definition of a density, for the modules that
    use one (Bauer's theorem);
  * `NumberField.natCard_under_mul_ramificationIdxIn_mul_inertiaDegIn`,
    `NumberField.tsum_under_absNorm_rpow_neg`, `NumberField.mem_splitsCompletelySet_iff`,
    `NumberField.finite_setOf_ramificationIdxIn_ne_one`: the `g` primes over `𝔭` in a Galois
    extension (`g e f = [L : K]`, all of norm `N𝔭 ^ f`; `𝔭` splits completely iff `e = f = 1`;
    `e = 1` for almost all `𝔭`), with `IsDedekindDomain.HeightOneSpectrum.exists_under_eq`;
  * `NumberField.isBigO_finrank_mul_primeIdealZetaSum_splitsCompletelySet_sub`:
    `[L : K] ∑_{𝔭 ∈ cs(L/K)} N𝔭^{-s} = ∑_𝔓 N𝔓^{-s} + O(1)`, the second sum over the primes of
    `𝓞 L`.

## Implementation notes

This file formalises the nodes `thm:density-ray-classes`, `thm:density-split-primes` and
`def:global-dirichlet-density` (optional) of blueprint chapter `chap:analytic`, sequenced last:
no node of chapters 8–10 depends on it; it also holds `Set.hasDirichletDensity_iff` of
`thm:bauer`, which needs this file's `import all` (below). Densities of sets of primes of a number
field are Mathlib's `NumberField.Set.HasDirichletDensity` (over `HeightOneSpectrum (𝓞 K)`). A
prime splits completely if every prime above it has ramification index and inertia degree `1`
(Mathlib's ideal-theoretic `Ideal.ramificationIdx`, `Ideal.inertiaDeg`, `rem:lean-conventions`
item 9).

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

The density of the completely split primes is NSW's relation `δ_Ω(S) = δ_k(S ∩ cs(Ω|k)) [Ω : k]`
(printed after (9.1.3), without proof) for the set `S` of all primes of `K`, proved directly for
every finite Galois `L / K`; the abelian case is not singled out, so Artin reciprocity does not
enter, and the analytic input is the pole of `L(s, 1)` for the trivial modulus (that is, of the
Dedekind zeta function) of `K` and of `L`. Grouping the primes `𝔓` of `𝓞 L` over the primes `𝔭`
of `𝓞 K` below (`HasSum.tsum_fiberwise`), the `g` primes over `𝔭` all have norm `N𝔭 ^ f`, where
`g e f = [L : K]` (Mathlib's `Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`,
`Ideal.absNorm_pow_inertiaDeg`): a completely split `𝔭` (`e = f = 1`) contributes
`[L : K] N𝔭^{-s}`, a `𝔭` with `f ≥ 2` at most `[L : K] N𝔭^{-2}`, and each of the finitely many `𝔭`
with `e ≠ 1` at most `[L : K]`; so `[L : K] ∑_{𝔭 ∈ cs(L/K)} N𝔭^{-s} = ∑_𝔓 N𝔓^{-s} + O(1)`. The
prime zeta sums of `L` and of `K` are both `log (1 / (s - 1)) + O(1)`: the real part of the
logarithm of the Euler product of `L(s, 1)` for the trivial modulus, as above, and
`log ‖(s - 1) L(s, 1)‖` has a limit. So `[L : K] ∑_{𝔭 ∈ cs(L/K)} N𝔭^{-s} - ∑_𝔭 N𝔭^{-s} = O(1)`, and
dividing by `∑_𝔭 N𝔭^{-s} → ∞` gives the density `1 / [L : K]`.

Mathlib's `NumberField.Set.HasDirichletDensity` is declared in a `public section` without
`@[expose]`, so its body is invisible to importing modules, and Mathlib proves no statement of the
form `HasDirichletDensity S δ` beyond `hasDirichletDensity_empty`: no downstream module can
establish a density without seeing the definition. This file therefore imports
`Mathlib.NumberTheory.NumberField.DirichletDensity` a second time with `import all` (the Lean
module system's mechanism, also used by Mathlib) and unfolds `Set.HasDirichletDensity` three
times: at the end of the proof of `hasDirichletDensity_rayClass`, in the introduction lemma
`Set.hasDirichletDensity_of_isBigO` behind `hasDirichletDensity_splitsCompletely`, and in the
elimination lemma `Set.hasDirichletDensity_iff` (`Iff.rfl`), through which the importing modules
that have to use a density hypothesis read it (`Set.HasDirichletDensity.le_add_of_subset_union`
for Bauer's theorem in `Analytic/Chebotarev.lean`); the partial sums are handled through Mathlib's
public `Set.primeIdealZetaSum_def` only.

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

/-- **Primes in ray classes, with an error term.** For a modulus `𝔪` and `c ∈ Cl_𝔪`,
`#Cl_𝔪 ∑_{𝔭 ∈ c} N𝔭^{-s} - ∑_𝔭 N𝔭^{-s}` is bounded as `s → 1⁺`, the first sum over the primes
`𝔭 ∤ 𝔪_f` in the class `c`. By orthogonality (`RayClassCharacter.sum_apply_inv_mul_tsum_primes`),
`#Cl_𝔪 ∑_{𝔭 ∈ c} N𝔭^{-s} = ∑_χ χ(c⁻¹) ∑_{𝔭 ∤ 𝔪} χ(𝔭) N𝔭^{-s}` for `s > 1`. The term of `χ = 1` is
`∑_𝔭 N𝔭^{-s}` minus the finitely many terms of the `𝔭 ∣ 𝔪_f`, each at most `1`; the others are
bounded as `s → 1⁺` (`RayClassCharacter.isBigO_tsum_primes_nhdsGT_one`, from `L(1, χ) ≠ 0`). (Not in
NSW; the estimate behind `hasDirichletDensity_rayClass`, used for NSW (9.1.3).) -/
-- blueprint: thm:density-ray-classes
theorem isBigO_natCard_mul_primeIdealZetaSum_rayClass_sub (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    (fun s ↦ (Nat.card (RayClassGroup 𝔪) : ℝ) *
      {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite ∧
        RayClassGroup.ofIdeal 𝔪 P.asIdeal = c}.primeIdealZetaSum s -
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) =O[𝓝[>] 1]
        (fun _ ↦ (1 : ℝ)) := by
  classical
  have := RayClassGroup.finite 𝔪
  let := Fintype.ofFinite (RayClassCharacter 𝔪)
  -- the finitely many primes dividing `𝔪_f`
  have hfin : {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite}ᶜ.Finite :=
    (Ideal.finite_factors (I := 𝔪.finite) (by rw [Ideal.zero_eq_bot]; exact 𝔪.finite_ne_bot)
      ).subset fun P hP ↦ not_not.mp hP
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
  -- so `#Cl_𝔪 ∑_{𝔭 ∈ c} N𝔭^{-s} - ∑_𝔭 N𝔭^{-s}` is bounded as `s → 1⁺` (orthogonality)
  refine Asymptotics.isBigO_norm_left.mp ((Asymptotics.isBigO_norm_left.mpr hC).congr' ?_
    EventuallyEq.rfl)
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  rw [Finset.sum_sub_distrib, RayClassCharacter.sum_apply_inv_mul_tsum_primes c hs,
    Fintype.sum_ite_eq', ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real]

/-- **Primes in ray classes.** The primes `𝔭 ∤ 𝔪_f` of `K` whose ray class is a given `c ∈ Cl_𝔪`
have Dirichlet density `1 / #Cl_𝔪` (generalised Dirichlet theorem). (Not in NSW; used for NSW
(9.1.2), (9.1.3).)

By orthogonality, `D(s) = #Cl_𝔪 ∑_{𝔭 ∈ c} N𝔭^{-s} - ∑_𝔭 N𝔭^{-s}` is bounded as `s → 1⁺`
(`isBigO_natCard_mul_primeIdealZetaSum_rayClass_sub`, from `L(1, χ) ≠ 0` for `χ ≠ 1`), and
`∑_𝔭 N𝔭^{-s} → ∞` (`Set.tendsto_primeIdealZetaSum_univ_atTop`, from the pole of `L(s, 1)`). -/
-- blueprint: thm:density-ray-classes
theorem hasDirichletDensity_rayClass (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    NumberField.Set.HasDirichletDensity
      {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 P.asIdeal = c}
      (1 / Nat.card (RayClassGroup 𝔪)) := by
  have := RayClassGroup.finite 𝔪
  have hh : (Nat.card (RayClassGroup 𝔪) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  -- `∑_𝔭 N𝔭^{-s} → ∞` as `s → 1⁺`
  have hP := Set.tendsto_primeIdealZetaSum_univ_atTop (K := K)
  -- `D(s) = #Cl_𝔪 ∑_{𝔭 ∈ c} N𝔭^{-s} - ∑_𝔭 N𝔭^{-s}` is bounded as `s → 1⁺`
  have hD := isBigO_natCard_mul_primeIdealZetaSum_rayClass_sub 𝔪 c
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

/-- **The prime zeta sum is `log (1 / (s - 1)) + O(1)`.** For a modulus `𝔪`,
`∑_{𝔭 ∤ 𝔪} N𝔭^{-s} + log (s - 1)` is bounded as `s → 1⁺`: up to `∑_𝔭 N𝔭^{-2}` the sum is the real
part of the logarithm `∑_{𝔭 ∤ 𝔪} -log (1 - N𝔭^{-s})` of the Euler product of `L(s, 1)`
(`RayClassCharacter.norm_tsum_neg_log_one_sub_sub_tsum_le`), i.e. `log ‖L(s, 1)‖`
(`RayClassCharacter.exp_tsum_primes_log_eq_LSeries`, `Complex.norm_exp`), and
`log ‖L(s, 1)‖ + log (s - 1) = log ‖(s - 1) L(s, 1)‖` tends to the logarithm of the norm of the
nonzero residue `κ_K φ(𝔪_f) / N𝔪_f` (`RayClassCharacter.tendsto_sub_one_mul_LSeries_one_nhdsGT`).
(Not in NSW.) -/
-- blueprint: thm:density-split-primes
theorem Modulus.isBigO_primeIdealZetaSum_add_log (𝔪 : Modulus K) :
    (fun s : ℝ ↦ {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite}.primeIdealZetaSum s +
      Real.log (s - 1)) =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ)) := by
  -- `(s - 1) L(s, 1)` tends to `r ≠ 0`, so `log ‖(s - 1) L(s, 1)‖` is bounded
  have hres := RayClassCharacter.tendsto_sub_one_mul_LSeries_one_nhdsGT 𝔪
  have hr : (dedekindZeta_residue K : ℂ) * (Nat.card (𝓞 K ⧸ 𝔪.finite)ˣ : ℂ) /
      (Ideal.absNorm 𝔪.finite : ℂ) ≠ 0 := by
    have hfin := Ring.HasFiniteQuotients.finiteQuotient 𝔪.finite_ne_bot
    refine div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) (Nat.cast_ne_zero.mpr ?_)
    exact Ideal.absNorm_eq_zero_iff.not.mpr 𝔪.finite_ne_bot
  have hlog := (hres.norm.log (norm_ne_zero_iff.mpr hr)).isBigO_one ℝ
  -- the prime zeta sum is the real part of the logarithm of the Euler product of `L(s, 1)`, up to
  -- `∑_𝔭 N𝔭^{-2}`
  have hb : (fun s : ℝ ↦
      {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite}.primeIdealZetaSum s -
      (∑' P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite}, -Complex.log
        (1 - ((1 : RayClassCharacter 𝔪) (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
          (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-(s : ℂ)))).re) =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound
      (∑' P : HeightOneSpectrum (𝓞 K), (Ideal.absNorm P.asIdeal : ℝ) ^ (-2 : ℝ)) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have hbd := RayClassCharacter.norm_tsum_neg_log_one_sub_sub_tsum_le (1 : RayClassCharacter 𝔪)
      (s := s) (by rwa [Complex.ofReal_re])
    rw [RayClassCharacter.tsum_primes_one_eq_primeIdealZetaSum, norm_sub_rev] at hbd
    have hre := Complex.abs_re_le_norm ((({P : HeightOneSpectrum (𝓞 K) |
      ¬ P.asIdeal ∣ 𝔪.finite}.primeIdealZetaSum s : ℝ) : ℂ) - ∑' P : {P : HeightOneSpectrum (𝓞 K) //
        ¬ P.asIdeal ∣ 𝔪.finite}, -Complex.log
          (1 - ((1 : RayClassCharacter 𝔪) (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
            (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-(s : ℂ))))
    rw [Complex.sub_re, Complex.ofReal_re] at hre
    rw [norm_one, mul_one, Real.norm_eq_abs]
    exact hre.trans hbd
  refine (hb.add hlog).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  -- `log ‖(s - 1) L(s, 1)‖ = log (s - 1) + Re log L(s, 1)`
  have hs1 : (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) := by push_cast; ring
  have hL := RayClassCharacter.exp_tsum_primes_log_eq_LSeries (1 : RayClassCharacter 𝔪)
    (s := s) (by rwa [Complex.ofReal_re])
  rw [norm_mul, hs1, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hs).le,
    Real.log_mul (sub_pos.mpr hs).ne' (by rw [← hL]; exact (norm_pos_iff.mpr
      (Complex.exp_ne_zero _)).ne'), ← hL, Complex.norm_exp, Real.log_exp]
  ring

/-- **The prime zeta sum of `K` is `log (1 / (s - 1)) + O(1)`.** `∑_𝔭 N𝔭^{-s} + log (s - 1)` is
bounded as `s → 1⁺`, the sum over all height-one primes of `𝓞 K`: no prime divides the trivial
modulus `⟨⊤, ∅⟩` (`Modulus.isBigO_primeIdealZetaSum_add_log`). So the prime zeta sums of two
number fields differ by `O(1)` near `s = 1`. (Not in NSW.) -/
-- blueprint: thm:density-split-primes
theorem Set.isBigO_primeIdealZetaSum_univ_add_log :
    (fun s : ℝ ↦ (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s +
      Real.log (s - 1)) =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ)) := by
  let 𝔪 : Modulus K := ⟨⊤, top_ne_bot, ∅⟩
  have h : {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite} = Set.univ :=
    Set.eq_univ_of_forall fun P hP ↦ P.isPrime.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp hP))
  rw [← h]
  exact 𝔪.isBigO_primeIdealZetaSum_add_log

/-- **A density from a comparison of prime zeta sums.** If `c ≠ 0` and
`c ∑_{𝔭 ∈ S} N𝔭^{-s} - ∑_𝔭 N𝔭^{-s}` is bounded as `s → 1⁺`, then `S` has Dirichlet density
`1 / c`: divide by `∑_𝔭 N𝔭^{-s} → ∞` (`Set.tendsto_primeIdealZetaSum_univ_atTop`). (Not in NSW; an
introduction lemma for Mathlib's `NumberField.Set.HasDirichletDensity`, the density of NSW
(9.1.2).) -/
-- blueprint: thm:density-split-primes
theorem Set.hasDirichletDensity_of_isBigO {S : Set (HeightOneSpectrum (𝓞 K))} {c : ℝ}
    (hc : c ≠ 0)
    (h : (fun s ↦ c * S.primeIdealZetaSum s -
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) =O[𝓝[>] 1]
        (fun _ ↦ (1 : ℝ))) :
    S.HasDirichletDensity (1 / c) := by
  -- `∑_𝔭 N𝔭^{-s} → ∞` as `s → 1⁺`
  have hP := Set.tendsto_primeIdealZetaSum_univ_atTop (K := K)
  -- `∑_{𝔭 ∈ S} N𝔭^{-s} / ∑_𝔭 N𝔭^{-s} = (1 + D(s) / ∑_𝔭 N𝔭^{-s}) / c → 1 / c` for the bounded
  -- `D(s) = c ∑_{𝔭 ∈ S} N𝔭^{-s} - ∑_𝔭 N𝔭^{-s}`
  have hDP := (tendsto_inv_atTop_zero.comp hP).zero_mul_isBoundedUnder_le
    ((Asymptotics.isBigO_one_iff ℝ).mp h)
  have hlim := (hDP.const_add 1).div_const c
  rw [add_zero] at hlim
  rw [Set.HasDirichletDensity]
  refine hlim.congr' ?_
  filter_upwards [hP.eventually_gt_atTop 0] with s hs
  simp only [Function.comp_apply]
  field_simp
  ring

/-- **Unfolding a Dirichlet density.** `S` has Dirichlet density `δ` iff
`∑_{𝔭 ∈ S} N𝔭^{-s} / ∑_𝔭 N𝔭^{-s} → δ` as `s → 1⁺`: the definition of Mathlib's
`NumberField.Set.HasDirichletDensity` (NSW (9.1.2)), which Mathlib does not expose. The
elimination counterpart of the introduction lemma `Set.hasDirichletDensity_of_isBigO`: a module
that has to USE a density hypothesis (Bauer's theorem, `Analytic/Chebotarev.lean`) reads it through
this lemma. (Not in NSW.) -/
-- blueprint: thm:bauer
theorem Set.hasDirichletDensity_iff {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} :
    S.HasDirichletDensity δ ↔ Tendsto (fun s : ℝ ↦ S.primeIdealZetaSum s /
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) (𝓝[>] 1) (𝓝 δ) :=
  Iff.rfl

/-- Every height-one prime `P` of `A` lies under a height-one prime of `B`, for a domain `B`
integral over `A` with `A → B` injective: a prime of `B` over `P` exists
(`Ideal.nonempty_primesOver`) and is nonzero, as `P` is (`Ideal.ne_bot_of_mem_primesOver`). (Not
in NSW; standard.) -/
-- blueprint: thm:density-split-primes
theorem _root_.IsDedekindDomain.HeightOneSpectrum.exists_under_eq {A B : Type*} [CommRing A]
    [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B]
    [FaithfulSMul A B] (P : HeightOneSpectrum A) : ∃ Q : HeightOneSpectrum B, Q.under A = P := by
  obtain ⟨⟨q, hq⟩⟩ := Ideal.nonempty_primesOver (S := B) P.asIdeal
  exact ⟨⟨q, hq.1, Ideal.ne_bot_of_mem_primesOver P.ne_bot hq⟩,
    HeightOneSpectrum.ext hq.2.over.symm⟩

/-- **The fundamental identity in a Galois extension.** For `L / K` finite Galois and a prime `𝔭`
of `𝓞 K`, `g e f = [L : K]`, where `g` is the number of primes of `𝓞 L` over `𝔭` and `e`, `f` are
their common ramification index and inertia degree (Mathlib's `Ideal.ramificationIdxIn`,
`Ideal.inertiaDegIn`): the height-one primes over `𝔭` are Mathlib's primes over `𝔭`
(`Ideal.primesOver`), and `Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`,
`#Gal(L/K) = [L : K]`. (NSW VIII §1, recalled from algebraic number theory:
`∑_{𝔓 ∣ 𝔭} e(𝔓|𝔭) f(𝔓|𝔭) = [K : k]`.) -/
-- blueprint: thm:density-split-primes
theorem natCard_under_mul_ramificationIdxIn_mul_inertiaDegIn (L : Type) [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (P : HeightOneSpectrum (𝓞 K)) :
    Nat.card {Q : HeightOneSpectrum (𝓞 L) // Q.under (𝓞 K) = P} *
      (P.asIdeal.ramificationIdxIn (𝓞 L) * P.asIdeal.inertiaDegIn (𝓞 L)) =
        Module.finrank K L := by
  have := P.isMaximal
  -- the height-one primes of `𝓞 L` over `P` are the primes of `𝓞 L` over `P`
  let e : {Q : HeightOneSpectrum (𝓞 L) // Q.under (𝓞 K) = P} ≃ P.asIdeal.primesOver (𝓞 L) :=
    { toFun Q := ⟨Q.val.asIdeal, Q.val.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal Q.prop).symm⟩⟩
      invFun q := ⟨⟨q.val, q.prop.1, Ideal.ne_bot_of_mem_primesOver P.ne_bot q.prop⟩,
        HeightOneSpectrum.ext q.prop.2.over.symm⟩
      left_inv Q := rfl
      right_inv q := rfl }
  rw [Nat.card_congr e, Nat.card_coe_set_eq,
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P.asIdeal (𝓞 L) Gal(L/K),
    IsGalois.card_aut_eq_finrank]

/-- **The terms of the prime zeta sum of `L` above `𝔭`.** For `L / K` finite Galois, a prime `𝔭` of
`𝓞 K` and real `s`, `∑_{𝔓 ∣ 𝔭} N𝔓^{-s} = g (N𝔭 ^ f)^{-s}`, `g` the number of primes `𝔓` of `𝓞 L`
over `𝔭` and `f` their common inertia degree: `N𝔓 = N𝔭 ^ f(𝔓|𝔭)` (Mathlib's
`Ideal.absNorm_pow_inertiaDeg`) and `f(𝔓|𝔭) = f` (`Ideal.inertiaDegIn_eq_inertiaDeg`). (Not in
NSW; standard.) -/
-- blueprint: thm:density-split-primes
theorem tsum_under_absNorm_rpow_neg (L : Type) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (P : HeightOneSpectrum (𝓞 K)) (s : ℝ) :
    ∑' Q : (fun Q : HeightOneSpectrum (𝓞 L) ↦ Q.under (𝓞 K)) ⁻¹' {P},
        (Ideal.absNorm Q.val.asIdeal : ℝ) ^ (-s) =
      Nat.card {Q : HeightOneSpectrum (𝓞 L) // Q.under (𝓞 K) = P} *
        ((Ideal.absNorm P.asIdeal : ℝ) ^ P.asIdeal.inertiaDegIn (𝓞 L)) ^ (-s) := by
  have hQ (Q : (fun Q : HeightOneSpectrum (𝓞 L) ↦ Q.under (𝓞 K)) ⁻¹' {P}) :
      (Ideal.absNorm Q.val.asIdeal : ℝ) ^ (-s) =
        ((Ideal.absNorm P.asIdeal : ℝ) ^ P.asIdeal.inertiaDegIn (𝓞 L)) ^ (-s) := by
    have hQP : Q.val.under (𝓞 K) = P := Q.prop
    have : Q.val.asIdeal.LiesOver P.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hQP).symm⟩
    rw [Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal Q.val.asIdeal Gal(L/K), ← Nat.cast_pow,
      Ideal.absNorm_pow_inertiaDeg P.asIdeal Q.val.asIdeal]
  rw [tsum_congr hQ, tsum_const, nsmul_eq_mul]
  rfl

/-- **Completely split primes in a Galois extension.** For `L / K` finite Galois, a prime `𝔭` of
`𝓞 K` splits completely in `L` iff its common ramification index and inertia degree are `1`: the
primes of `𝓞 L` over `𝔭` are conjugate (Mathlib's `Ideal.ramificationIdx_eq_of_isGaloisGroup`,
`Ideal.inertiaDeg_eq_of_isGaloisGroup`), and there is one (`HeightOneSpectrum.exists_under_eq`).
(NSW VIII §1, recalled from algebraic number theory.) -/
-- blueprint: thm:density-split-primes
theorem mem_splitsCompletelySet_iff (L : Type) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (P : HeightOneSpectrum (𝓞 K)) :
    P ∈ splitsCompletelySet K L ↔
      P.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ P.asIdeal.inertiaDegIn (𝓞 L) = 1 := by
  obtain ⟨Q, hQ⟩ := HeightOneSpectrum.exists_under_eq (B := 𝓞 L) P
  have : Q.asIdeal.LiesOver P.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hQ).symm⟩
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx P.asIdeal Q.asIdeal Gal(L/K),
    Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal Q.asIdeal Gal(L/K)]
  refine ⟨fun h ↦ h Q this, fun h Q' hQ' ↦ ?_⟩
  rw [← Ideal.ramificationIdx_eq_of_isGaloisGroup P.asIdeal Q.asIdeal Q'.asIdeal Gal(L/K),
    ← Ideal.inertiaDeg_eq_of_isGaloisGroup P.asIdeal Q.asIdeal Q'.asIdeal Gal(L/K)]
  exact h

/-- **Almost all primes are unramified in a Galois extension.** For `L / K` finite Galois, only
finitely many primes `𝔭` of `𝓞 K` have common ramification index `e ≠ 1` in `L`: a prime of `𝓞 L`
over such a `𝔭` is ramified (`Ideal.ramificationIdx_eq_one`), and only finitely many primes of
`𝓞 L` are (`HeightOneSpectrum.finite_setOf_not_isUnramifiedAt`). (NSW VIII §1, implicit;
standard.) -/
-- blueprint: thm:density-split-primes
theorem finite_setOf_ramificationIdxIn_ne_one (L : Type) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    {P : HeightOneSpectrum (𝓞 K) | P.asIdeal.ramificationIdxIn (𝓞 L) ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.finite_setOf_not_isUnramifiedAt (A := 𝓞 K) (B := 𝓞 L) K L).image
    (fun Q ↦ Q.under (𝓞 K))).subset fun P hP ↦ ?_
  obtain ⟨Q, hQ⟩ := HeightOneSpectrum.exists_under_eq (B := 𝓞 L) P
  have : Q.asIdeal.LiesOver P.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hQ).symm⟩
  refine ⟨Q, fun h ↦ hP ?_, hQ⟩
  have : Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal := h
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx P.asIdeal Q.asIdeal Gal(L/K)]
  exact Ideal.ramificationIdx_eq_one Q.asIdeal (𝓞 K)

/-- **The prime zeta sum of `L` against the completely split primes.** For `L / K` finite Galois,
`[L : K] ∑_{𝔭 ∈ cs(L/K)} N𝔭^{-s} - ∑_𝔓 N𝔓^{-s}` is bounded as `s → 1⁺`, the second sum over the
height-one primes of `𝓞 L`. Grouping the `𝔓` over the primes `𝔭` below (`HasSum.tsum_fiberwise`),
`∑_{𝔓 ∣ 𝔭} N𝔓^{-s} = g (N𝔭 ^ f)^{-s}` with `g e f = [L : K]` (`tsum_under_absNorm_rpow_neg`,
`natCard_under_mul_ramificationIdxIn_mul_inertiaDegIn`): for `𝔭 ∈ cs(L/K)` it is
`[L : K] N𝔭^{-s}` (`mem_splitsCompletelySet_iff`); otherwise either `f ≥ 2` and it is at most
`[L : K] N𝔭^{-2}`, or `f = 1`, so `e ≠ 1`, and it is at most `[L : K]`, for finitely many `𝔭`
(`finite_setOf_ramificationIdxIn_ne_one`). So for `s > 1` the difference lies between `0` and
`[L : K] (∑_𝔭 N𝔭^{-2} + #{𝔭 : e ≠ 1})`. (NSW, the relation `δ_Ω(S) = δ_k(S ∩ cs(Ω|k)) [Ω : k]`
printed after (9.1.3), for the set `S` of all primes and before dividing by the prime zeta
sums.) -/
-- blueprint: thm:density-split-primes
theorem isBigO_finrank_mul_primeIdealZetaSum_splitsCompletelySet_sub (L : Type) [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    (fun s : ℝ ↦ (Module.finrank K L : ℝ) * (splitsCompletelySet K L).primeIdealZetaSum s -
      (Set.univ : Set (HeightOneSpectrum (𝓞 L))).primeIdealZetaSum s) =O[𝓝[>] 1]
        (fun _ ↦ (1 : ℝ)) := by
  classical
  have hR := finite_setOf_ramificationIdxIn_ne_one (K := K) L
  -- the number `g` of primes over `P` is at most `[L : K]`: `g e f = [L : K]`
  have hg (P : HeightOneSpectrum (𝓞 K)) :
      Nat.card {Q : HeightOneSpectrum (𝓞 L) // Q.under (𝓞 K) = P} ≤ Module.finrank K L := by
    have h := natCard_under_mul_ramificationIdxIn_mul_inertiaDegIn L P
    have he := Ideal.ramificationIdxIn_ne_zero (p := P.asIdeal) (B := 𝓞 L) Gal(L/K)
    have hf := Ideal.inertiaDegIn_ne_zero (p := P.asIdeal) (B := 𝓞 L) Gal(L/K)
    rw [← h]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (mul_ne_zero he hf))
  -- the bound `c(P) = [L : K] N𝔭^{-2} + [L : K] [e(P) ≠ 1]`, summable
  set c : HeightOneSpectrum (𝓞 K) → ℝ := fun P ↦
    Module.finrank K L * (Ideal.absNorm P.asIdeal : ℝ) ^ (-2 : ℝ) +
      {P : HeightOneSpectrum (𝓞 K) | P.asIdeal.ramificationIdxIn (𝓞 L) ≠ 1}.indicator
        (fun _ ↦ (Module.finrank K L : ℝ)) P with hc
  have hcs : Summable c := by
    refine ((summable_absNorm_heightOneSpectrum_rpow_neg one_lt_two).mul_left _).add
      (summable_of_ne_finset_zero (s := hR.toFinset) fun P hP ↦ ?_)
    rw [Set.Finite.mem_toFinset] at hP
    exact Set.indicator_of_notMem hP _
  refine Asymptotics.IsBigO.of_bound (∑' P, c P) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  -- `∑_Q NQ^{-s} = ∑_P g(P) (NP ^ f(P))^{-s}`, grouping over the primes `P` below
  set a : HeightOneSpectrum (𝓞 K) → ℝ := fun P ↦
    Nat.card {Q : HeightOneSpectrum (𝓞 L) // Q.under (𝓞 K) = P} *
      ((Ideal.absNorm P.asIdeal : ℝ) ^ P.asIdeal.inertiaDegIn (𝓞 L)) ^ (-s) with ha
  have hA : HasSum a ((Set.univ : Set (HeightOneSpectrum (𝓞 L))).primeIdealZetaSum s) := by
    have h := (summable_absNorm_heightOneSpectrum_rpow_neg (K := L) hs).hasSum.tsum_fiberwise
      (fun Q ↦ Q.under (𝓞 K))
    rw [Set.primeIdealZetaSum_def, tsum_univ (fun Q : HeightOneSpectrum (𝓞 L) ↦
      (Ideal.absNorm Q.asIdeal : ℝ) ^ (-s))]
    exact h.congr_fun fun P ↦ (tsum_under_absNorm_rpow_neg L P s).symm
  -- `[L : K] ∑_{P ∈ cs(L/K)} NP^{-s}`
  set b : HeightOneSpectrum (𝓞 K) → ℝ := fun P ↦ Module.finrank K L *
    (splitsCompletelySet K L).indicator (fun P ↦ (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) P with hb
  have hB : HasSum b (Module.finrank K L * (splitsCompletelySet K L).primeIdealZetaSum s) := by
    refine HasSum.mul_left _ (hasSum_subtype_iff_indicator.mp ?_)
    rw [Set.primeIdealZetaSum_def]
    exact ((summable_absNorm_heightOneSpectrum_rpow_neg hs).subtype _).hasSum
  -- termwise, `0 ≤ a P - b P ≤ c P`
  have hab (P : HeightOneSpectrum (𝓞 K)) : 0 ≤ a P - b P ∧ a P - b P ≤ c P := by
    have hN1 : (1 : ℝ) ≤ Ideal.absNorm P.asIdeal := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot)
    have hR0 : 0 ≤ {P : HeightOneSpectrum (𝓞 K) | P.asIdeal.ramificationIdxIn (𝓞 L) ≠ 1}.indicator
        (fun _ ↦ (Module.finrank K L : ℝ)) P :=
      Set.indicator_nonneg (fun _ _ ↦ by positivity) P
    have hc0 : 0 ≤ c P := add_nonneg (by positivity) hR0
    by_cases hP : P ∈ splitsCompletelySet K L
    · -- `e = f = 1`, so `g = [L : K]` and `a P = b P`
      obtain ⟨he, hf⟩ := (mem_splitsCompletelySet_iff L P).mp hP
      have hgn := natCard_under_mul_ramificationIdxIn_mul_inertiaDegIn L P
      rw [he, hf, mul_one, mul_one] at hgn
      have h0 : a P - b P = 0 := by
        rw [ha, hb]
        simp only [Set.indicator_of_mem hP, hf, pow_one, hgn, sub_self]
      rw [h0]
      exact ⟨le_rfl, hc0⟩
    · have hb0 : b P = 0 := by rw [hb]; simp only [Set.indicator_of_notMem hP, mul_zero]
      rw [hb0, sub_zero]
      have ha0 : 0 ≤ a P := by positivity
      refine ⟨ha0, ?_⟩
      have hgle : (Nat.card {Q : HeightOneSpectrum (𝓞 L) // Q.under (𝓞 K) = P} : ℝ) ≤
          Module.finrank K L := by
        exact_mod_cast hg P
      have hf0 := Ideal.inertiaDegIn_ne_zero (p := P.asIdeal) (B := 𝓞 L) Gal(L/K)
      by_cases hf : P.asIdeal.inertiaDegIn (𝓞 L) = 1
      · -- `f = 1`, so `e ≠ 1`: `P` is ramified, and `a P ≤ [L : K]`
        have hPR : P ∈ {P : HeightOneSpectrum (𝓞 K) | P.asIdeal.ramificationIdxIn (𝓞 L) ≠ 1} :=
          fun he ↦ hP ((mem_splitsCompletelySet_iff L P).mpr ⟨he, hf⟩)
        have h1 : ((Ideal.absNorm P.asIdeal : ℝ) ^ P.asIdeal.inertiaDegIn (𝓞 L)) ^ (-s) ≤ 1 := by
          rw [hf, pow_one]
          exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
        calc a P ≤ Module.finrank K L * 1 := by
              rw [ha]
              exact mul_le_mul hgle h1 (by positivity) (by positivity)
          _ ≤ c P := by
              rw [hc]
              simp only [Set.indicator_of_mem hPR, mul_one]
              have : 0 ≤ (Module.finrank K L : ℝ) * (Ideal.absNorm P.asIdeal : ℝ) ^ (-2 : ℝ) := by
                positivity
              linarith
      · -- `f ≥ 2`, so `(N𝔭 ^ f)^{-s} ≤ N𝔭^{-2}`
        have hf2 : (2 : ℝ) ≤ P.asIdeal.inertiaDegIn (𝓞 L) := by
          have : 2 ≤ P.asIdeal.inertiaDegIn (𝓞 L) := by omega
          exact_mod_cast this
        have h2 : ((Ideal.absNorm P.asIdeal : ℝ) ^ P.asIdeal.inertiaDegIn (𝓞 L)) ^ (-s) ≤
            (Ideal.absNorm P.asIdeal : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
        calc a P ≤ Module.finrank K L * (Ideal.absNorm P.asIdeal : ℝ) ^ (-2 : ℝ) := by
              rw [ha]
              exact mul_le_mul hgle h2 (by positivity) (by positivity)
          _ ≤ c P := by
              rw [hc]
              linarith
  -- so `0 ≤ ∑_Q NQ^{-s} - [L : K] ∑_{P ∈ cs(L/K)} NP^{-s} ≤ ∑_P c(P)`
  have hAB := hA.sub hB
  have h0 := hAB.nonneg fun P ↦ (hab P).1
  have h1 := hasSum_le (fun P ↦ (hab P).2) hAB hcs.hasSum
  rw [norm_one, mul_one, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg h0]
  exact h1

/-- **Completely split primes.** For `L / K` finite Galois, the primes of `K` splitting completely
in `L` have Dirichlet density `1 / [L : K]`. (NSW (9.1.2); the relation
`δ_Ω(S) = δ_k(S ∩ cs(Ω|k)) [Ω : k]` printed after (9.1.3), for `S` the set of all primes.)

`[L : K] ∑_{𝔭 ∈ cs(L/K)} N𝔭^{-s} = ∑_𝔓 N𝔓^{-s} + O(1)` as `s → 1⁺`, the sum over the primes of
`𝓞 L` (`isBigO_finrank_mul_primeIdealZetaSum_splitsCompletelySet_sub`), and the prime zeta sums of
`L` and of `K` are both `log (1 / (s - 1)) + O(1)` (`Set.isBigO_primeIdealZetaSum_univ_add_log`,
from the pole of `L(s, 1)` for the trivial modulus); so
`[L : K] ∑_{𝔭 ∈ cs(L/K)} N𝔭^{-s} - ∑_𝔭 N𝔭^{-s} = O(1)`, and `Set.hasDirichletDensity_of_isBigO`.
This treats every Galois `L / K` at once: no reduction to the abelian case through ray classes and
Artin reciprocity is needed. -/
-- blueprint: thm:density-split-primes
theorem hasDirichletDensity_splitsCompletely (L : Type) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    NumberField.Set.HasDirichletDensity (splitsCompletelySet K L) (1 / Module.finrank K L) := by
  refine Set.hasDirichletDensity_of_isBigO (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') ?_
  refine (((isBigO_finrank_mul_primeIdealZetaSum_splitsCompletelySet_sub (K := K) L).add
    (Set.isBigO_primeIdealZetaSum_univ_add_log (K := L))).sub
      (Set.isBigO_primeIdealZetaSum_univ_add_log (K := K))).congr_left fun s ↦ ?_
  ring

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
