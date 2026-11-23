/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.FunctionFieldGenus
public import GlobalClassFieldTheory.Foundations.LocalFieldAtPlace
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Strong approximation and the cocompactness of the adèles

For a Dedekind domain `R` with fraction field `K`, every finite adèle is the sum of an element of
`K` and an adèle integral at every place (strong approximation away from the infinite places):
`𝔸_K^f = K + ∏_v 𝒪_v`. For a number field `K`, together with the lattice `𝓞 K` in
`K_∞ = ∏_{w ∣ ∞} K_w` this gives the cocompactness of `K` in Mathlib's adèle ring
`NumberField.AdeleRing (𝓞 K) K`. These are the inputs of the cocompactness half of
`thm:adele-discrete-cocompact`; the function-field analogue, which needs the finiteness of the
places over `∞`, is `FunctionField.exists_isCompact_forall_exists_sub_mem` in
`GlobalClassFieldTheory.Foundations.AdeleRing`.

## Main definitions

None: this file only states theorems.

## Main statements

* `IsDedekindDomain.FiniteAdeleRing.exists_forall_sub_mem_adicCompletionIntegers`: strong
  approximation for the finite adèles of a Dedekind domain; on the way
  `IsDedekindDomain.HeightOneSpectrum.exists_valued_sub_algebraMap_lt` (`R` is dense in `𝒪_v`)
  and `IsDedekindDomain.FiniteAdeleRing.exists_nonZeroDivisor_mul_mem` (a common denominator).
* `IsDedekindDomain.FiniteAdeleRing.isCompact_setOf_forall_mem_adicCompletionIntegers`: the
  integral finite adèles form a compact set, if `R` has finite quotients.
* `NumberField.InfiniteAdeleRing.exists_isCompact_forall_exists_sub_mem`: `𝓞 K` is cocompact in
  `K_∞`.
* `NumberField.AdeleRing.exists_isCompact_forall_exists_sub_mem`: `𝔸_K = K + C` for a compact `C`.

## Implementation notes

This file formalises the node `thm:adele-discrete-cocompact` of blueprint chapter
`chap:foundations` in part; the theorem `IsGlobalField.AdeleRing.compactSpace_quotient` itself is
proved in `GlobalClassFieldTheory.Foundations.AdeleRing` by transporting the number-field result
above along `NumberField.AdeleRing.isGlobalFieldRingEquiv` (and the function-field one along
`FunctionField.adeleRingEquiv`). Deviation from the blueprint's first sketch (a reduction to `ℚ`
and `𝔽_p(t)` through `𝔸_K ≅ 𝔸_k ⊗_k K`): no base change of adèles is needed.

Strong approximation: a finite adèle `a` has a common denominator `d ∈ R` (`d • a` is integral,
from the local denominators at the finitely many places where `a` is not integral); `R` is dense
in each `𝒪_v` (`K` is dense in `K_v`, and `R` is dense in `R_v`, Mathlib's
`HeightOneSpectrum.exists_valuation_sub_lt_of_integer`), so the Chinese remainder theorem
(`IsDedekindDomain.exists_forall_sub_mem_ideal`) gives `t ∈ R` with `t ≡ d a_v` modulo `d 𝒪_v` at
the finitely many `v ∣ d`, and then `a - t / d` is integral everywhere.

At the infinite places of a number field, `K` is dense in `K_∞` (Mathlib's
`InfiniteAdeleRing.denseRange_algebraMap`), and every `y ∈ K` is `r + ∑ cᵢ bᵢ` with `r ∈ 𝓞 K` and
`0 ≤ cᵢ < 1` for an integral basis `bᵢ` (`NumberField.integralBasis`), which bounds `y - r` at
each infinite place; the closed balls of the completions are compact, each `K_w` embedding
isometrically onto a closed subset of `ℂ`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1
  (refers to standard texts; proofs not in NSW)

## Tags

strong approximation, adèle ring, compact, lattice, Minkowski
-/

@[expose] public section

open IsDedekindDomain NumberField
open scoped nonZeroDivisors

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

namespace HeightOneSpectrum

/-- An element of `R` lies in the integers `𝒪_v` of the completion `K_v`. (Not in NSW;
bookkeeping.) -/
-- blueprint: thm:adele-discrete-cocompact
theorem algebraMap_mem_adicCompletionIntegers (v : HeightOneSpectrum R) (r : R) :
    algebraMap R (v.adicCompletion K) r ∈ v.adicCompletionIntegers K := by
  rw [algebraMap_adicCompletion]
  exact coe_algebraMap_mem R K v r

/-- **`R` is dense in `𝒪_v`.** For `z ∈ 𝒪_v` and `y ∈ 𝒪_v` nonzero there is `r ∈ R` with
`v(z - r) < v(y)`: `K` is dense in `K_v`, so some `k ∈ K` has `v(z - k) < v(y) ≤ 1`, hence lies in
`R_v`, and `R` is dense in `R_v` (Mathlib's `HeightOneSpectrum.exists_valuation_sub_lt_of_integer`).
(Not in NSW; standard.) -/
-- blueprint: thm:adele-discrete-cocompact
theorem exists_valued_sub_algebraMap_lt (v : HeightOneSpectrum R) {z y : v.adicCompletion K}
    (hz : Valued.v z ≤ 1) (hy0 : y ≠ 0) (hy : Valued.v y ≤ 1) :
    ∃ r : R, Valued.v (z - algebraMap R (v.adicCompletion K) r) < Valued.v y := by
  have hy0' : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  -- the open neighbourhood `{u | v(z - u) < v(y)}` of `z` meets `K`
  have hopen : IsOpen {u : v.adicCompletion K | Valued.v (z - u) < Valued.v y} := by
    have h := (Valued.isOpen_ball (v.adicCompletion K) (Valued.v.restrict y)).preimage
      (continuous_sub_left z)
    simpa only [Set.preimage_ofPred_eq, Valuation.restrict_lt_iff] using h
  obtain ⟨k, hk⟩ := (denseRange_algebraMap K v).exists_mem_open hopen
    ⟨z, by simpa [sub_self, pos_iff_ne_zero] using hy0'⟩
  -- `k` is `v`-integral
  have hvk : v.valuation K k ≤ 1 := by
    have hk' : Valued.v (algebraMap K (v.adicCompletion K) k) ≤ 1 := by
      have h := Valuation.map_sub Valued.v z (z - algebraMap K (v.adicCompletion K) k)
      rw [sub_sub_cancel] at h
      exact h.trans (max_le hz (hk.le.trans hy))
    rwa [← valuedAdicCompletion_eq_valuation' v k]
  -- approximate `k` by an element of `R`
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer v hvk (Units.mk0 (Valued.v y) hy0')
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K a - k)) < Valued.v y :=
    (valuedAdicCompletion_eq_valuation' v _).trans_lt ha
  have h := Valuation.map_sub_lt Valued.v hk ha'
  rwa [map_sub (algebraMap K (v.adicCompletion K)), ← IsScalarTower.algebraMap_apply,
    sub_sub_sub_cancel_right] at h

end HeightOneSpectrum

namespace FiniteAdeleRing

/-- **A common denominator.** For a finite adèle `a` there is a nonzero `d ∈ R` with `a_v d ∈ 𝒪_v`
for every `v`: the product of the local denominators
(`HeightOneSpectrum.adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers`) at the finitely
many places where `a` is not integral. (Not in NSW; standard.) -/
-- blueprint: thm:adele-discrete-cocompact
theorem exists_nonZeroDivisor_mul_mem (a : FiniteAdeleRing R K) :
    ∃ d ∈ R⁰, ∀ v : HeightOneSpectrum R,
      a v * algebraMap R (v.adicCompletion K) d ∈ v.adicCompletionIntegers K := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset (HeightOneSpectrum R),
      ∀ v ∉ T, a v ∈ v.adicCompletionIntegers K :=
    ⟨(Filter.eventually_cofinite.1 a.cofinite_mem_adicCompletionIntegers).toFinset,
      fun v hv ↦ by simpa using hv⟩
  choose b hb hab using fun v ↦
    HeightOneSpectrum.adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers v (a v)
  refine ⟨∏ v ∈ T, b v, prod_mem fun v _ ↦ hb v, fun v ↦ ?_⟩
  rw [map_prod]
  by_cases hv : v ∈ T
  · rw [← Finset.mul_prod_erase T _ hv, ← mul_assoc]
    exact mul_mem (hab v) (prod_mem fun u _ ↦ v.algebraMap_mem_adicCompletionIntegers (b u))
  · exact mul_mem (hT v hv) (prod_mem fun u _ ↦ v.algebraMap_mem_adicCompletionIntegers (b u))

/-- **Strong approximation for the finite adèles.** For a Dedekind domain `R` with fraction field
`K`, every finite adèle is congruent modulo `∏_v 𝒪_v` to an element of `K`:
`𝔸_K^f = K + ∏_v 𝒪_v`. (Not in NSW, which refers to standard texts; standard.)

Let `d ∈ R` be a common denominator of `a` (`exists_nonZeroDivisor_mul_mem`). At each of the
finitely many height-one primes `v ∣ d`, `R` is dense in `𝒪_v`
(`HeightOneSpectrum.exists_valued_sub_algebraMap_lt`): `v(d a_v - r_v) < v(d)` for some `r_v ∈ R`.
The Chinese remainder theorem (`IsDedekindDomain.exists_forall_sub_mem_ideal`) gives `t ∈ R` with
`t ≡ r_v` modulo `v ^ ord_v(d)`, so `v(d a_v - t) ≤ v(d)` for all `v` (trivially when `v ∤ d`),
and `x = t / d` has `a_v - x ∈ 𝒪_v` for all `v`. -/
-- blueprint: thm:adele-discrete-cocompact
theorem exists_forall_sub_mem_adicCompletionIntegers (a : FiniteAdeleRing R K) :
    ∃ x : K, ∀ v : HeightOneSpectrum R,
      a v - algebraMap K (v.adicCompletion K) x ∈ v.adicCompletionIntegers K := by
  classical
  obtain ⟨d, hd, hda⟩ := exists_nonZeroDivisor_mul_mem a
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  -- `D = d` in `K_v`, nonzero and integral
  have hD0 (v : HeightOneSpectrum R) : algebraMap R (v.adicCompletion K) d ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R K (v.adicCompletion K), map_ne_zero_iff _
      (algebraMap K (v.adicCompletion K)).injective]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hd0
  have hval (v : HeightOneSpectrum R) (r : R) :
      Valued.v (algebraMap R (v.adicCompletion K) r) = v.intValuation r := by
    rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap]
  -- the finitely many height-one primes dividing `d`
  have hfin := Ideal.finite_factors (I := Ideal.span {d}) (by
    rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hd0)
  have hS (v : HeightOneSpectrum R) : v ∈ hfin.toFinset ↔ d ∈ v.asIdeal := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem]
  -- local approximations `r_v ∈ R` of `d a_v`, and a global one `t` by the Chinese remainders
  choose r hr using fun v : HeightOneSpectrum R ↦
    v.exists_valued_sub_algebraMap_lt (hda v) (hD0 v)
      ((Valued.v.mem_valuationSubring_iff _).1 (v.algebraMap_mem_adicCompletionIntegers d))
  obtain ⟨t, ht⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := hfin.toFinset)
    (fun v ↦ v.asIdeal) (fun v ↦ multiplicity v.asIdeal (Ideal.span {d})) (fun v _ ↦ v.prime)
    (fun v _ w _ hvw h ↦ hvw (HeightOneSpectrum.ext h)) (fun v ↦ r v)
  refine ⟨algebraMap R K t / algebraMap R K d, fun v ↦ ?_⟩
  -- `v(d a_v - t) ≤ v(d)` at every place
  have key : Valued.v (a v * algebraMap R (v.adicCompletion K) d -
      algebraMap R (v.adicCompletion K) t) ≤ Valued.v (algebraMap R (v.adicCompletion K) d) := by
    by_cases hv : v ∈ hfin.toFinset
    · have h1 := (hr v).le
      have h2 : Valued.v (algebraMap R (v.adicCompletion K) t -
          algebraMap R (v.adicCompletion K) (r v)) ≤
            Valued.v (algebraMap R (v.adicCompletion K) d) := by
        rw [← map_sub, hval, hval, v.intValuation_eq_exp_neg_multiplicity hd0,
          v.intValuation_le_pow_iff_mem]
        exact ht v hv
      have h := Valuation.map_sub Valued.v
        (a v * algebraMap R (v.adicCompletion K) d - algebraMap R (v.adicCompletion K) (r v))
        (algebraMap R (v.adicCompletion K) t - algebraMap R (v.adicCompletion K) (r v))
      rw [sub_sub_sub_cancel_right] at h
      exact h.trans (max_le h1 h2)
    · have h1 : Valued.v (algebraMap R (v.adicCompletion K) d) = 1 := by
        rw [hval]
        exact le_antisymm (v.intValuation_le_one d)
          (not_lt.1 fun h ↦ hv ((hS v).2 ((v.intValuation_lt_one_iff_mem d).1 h)))
      rw [h1]
      exact (Valued.v.mem_valuationSubring_iff _).1
        (sub_mem (hda v) (v.algebraMap_mem_adicCompletionIntegers t))
  rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    HeightOneSpectrum.mem_adicCompletionIntegers, sub_div' (hD0 v), map_div₀,
    div_le_one₀ ((Valuation.pos_iff _).2 (hD0 v))]
  exact key

/-- **The integral finite adèles form a compact set**, if `R` has finite quotients: it is the image
of the compact product `∏_v 𝒪_v` (each `𝒪_v` is compact,
`HeightOneSpectrum.instCompactSpaceAdicCompletionIntegers`) under the structure map of the
restricted product. (Not in NSW; standard.) -/
-- blueprint: thm:adele-discrete-cocompact
theorem isCompact_setOf_forall_mem_adicCompletionIntegers [Ring.HasFiniteQuotients R] :
    IsCompact {a : FiniteAdeleRing R K | ∀ v, a v ∈ v.adicCompletionIntegers K} := by
  have (v : HeightOneSpectrum R) :
      CompactSpace (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    HeightOneSpectrum.instCompactSpaceAdicCompletionIntegers K v
  have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : HeightOneSpectrum R ↦ v.adicCompletion K)
    (A := fun v ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    (𝓕 := Filter.cofinite)).continuous
  rw [RestrictedProduct.range_structureMap] at h
  exact h

end FiniteAdeleRing

end IsDedekindDomain

/-- The norm of the image of `x ∈ K` in the completion of `K` at an absolute value `v` is `v x`.
(Not in NSW; bookkeeping.) -/
-- blueprint: thm:adele-discrete-cocompact
theorem AbsoluteValue.Completion.norm_algebraMap {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (x : F) : ‖algebraMap F v.Completion x‖ = v x := by
  rw [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe]
  rfl

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- **`𝓞 K` is cocompact in `K_∞ = ∏_{w ∣ ∞} K_w`**: some compact `C ⊆ K_∞` has
`K_∞ = 𝓞 K + C`. (Not in NSW; standard: Minkowski's lattice `𝓞 K ⊆ ℝ^{r₁} × ℂ^{r₂}`.) `K` is dense
in `K_∞` (Mathlib's `InfiniteAdeleRing.denseRange_algebraMap`), so every `z ∈ K_∞` is within `1` of
some `y ∈ K` at every infinite place; writing `y = ∑ cᵢ bᵢ` in an integral basis
(`NumberField.integralBasis`), `r = ∑ ⌊cᵢ⌋ bᵢ ∈ 𝓞 K` has `w(y - r) ≤ ∑ᵢ w(bᵢ)`. So `C` is the
product of the closed balls of radius `1 + ∑ᵢ w(bᵢ)`, compact since each `K_w` embeds isometrically
onto a closed subset of `ℂ`. -/
-- blueprint: thm:adele-discrete-cocompact
theorem InfiniteAdeleRing.exists_isCompact_forall_exists_sub_mem :
    ∃ C : Set (InfiniteAdeleRing K), IsCompact C ∧ ∀ z : InfiniteAdeleRing K, ∃ r : 𝓞 K,
      z - algebraMap K (InfiniteAdeleRing K) (algebraMap (𝓞 K) K r) ∈ C := by
  classical
  set b := integralBasis K
  let M : InfinitePlace K → ℝ := fun w ↦ 1 + ∑ i, w.val (b i)
  refine ⟨Set.univ.pi fun w ↦ Metric.closedBall (0 : w.Completion) (M w),
    isCompact_univ_pi fun w ↦ ?_, fun z ↦ ?_⟩
  · -- a closed ball of `K_w` is compact: `K_w` embeds isometrically onto a closed subset of `ℂ`
    have hiso := InfinitePlace.Completion.isometry_extensionEmbedding w
    have h : Metric.closedBall (0 : w.Completion) (M w) =
        InfinitePlace.Completion.extensionEmbedding w ⁻¹' Metric.closedBall 0 (M w) := by
      ext x
      rw [Set.mem_preimage, Metric.mem_closedBall, Metric.mem_closedBall,
        ← map_zero (InfinitePlace.Completion.extensionEmbedding w), hiso.dist_eq]
    rw [h]
    exact hiso.isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 (M w))
  -- approximate `z` by `y ∈ K`, and `y` by `r ∈ 𝓞 K` up to the fractional parts of its coordinates
  obtain ⟨y, hy⟩ := (InfiniteAdeleRing.denseRange_algebraMap K).exists_mem_open
    (isOpen_set_pi Set.finite_univ fun w _ ↦ Metric.isOpen_ball (x := z w) (ε := 1))
    ⟨z, fun w _ ↦ Metric.mem_ball_self one_pos⟩
  set c := b.repr y
  set r : 𝓞 K := ∑ i, ⌊c i⌋ • RingOfIntegers.basis K i
  have hr : algebraMap (𝓞 K) K r = ∑ i, (⌊c i⌋ : ℚ) • b i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, ← integralBasis_apply, Int.cast_smul_eq_zsmul]
  have hyr : y - algebraMap (𝓞 K) K r = ∑ i, Int.fract (c i) • b i := by
    rw [hr]
    conv_lhs => rw [← b.sum_repr y]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, Int.self_sub_floor]
  refine ⟨r, fun w _ ↦ ?_⟩
  -- `w(y - r) ≤ ∑ᵢ w(bᵢ)`
  have hw : w.val (y - algebraMap (𝓞 K) K r) ≤ ∑ i, w.val (b i) := by
    rw [hyr]
    refine (AbsoluteValue.sum_le w.val _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hq : w.val ((Int.fract (c i) : ℚ) : K) = ‖Int.fract (c i)‖ :=
      InfinitePlace.map_ratCast w _
    have h0 : (0 : ℝ) ≤ (Int.fract (c i) : ℚ) := by exact_mod_cast Int.fract_nonneg (c i)
    have hq1 : ‖Int.fract (c i)‖ ≤ 1 := by
      rw [← Rat.norm_cast_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact_mod_cast (Int.fract_lt_one (c i)).le
    rw [Rat.smul_def, map_mul, hq]
    exact mul_le_of_le_one_left (w.val.nonneg _) hq1
  -- assemble: `‖z_w - r‖ ≤ ‖z_w - y‖ + w(y - r) < 1 + ∑ᵢ w(bᵢ)`
  have hyw : dist (algebraMap K w.Completion y) (z w) < 1 := hy w (Set.mem_univ w)
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖(z - algebraMap K (InfiniteAdeleRing K) (algebraMap (𝓞 K) K r)) w‖
      = ‖z w - algebraMap K w.Completion (algebraMap (𝓞 K) K r)‖ := rfl
    _ ≤ ‖z w - algebraMap K w.Completion y‖ +
          ‖algebraMap K w.Completion y - algebraMap K w.Completion (algebraMap (𝓞 K) K r)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 1 + ∑ i, w.val (b i) := by
        rw [← map_sub, AbsoluteValue.Completion.norm_algebraMap, norm_sub_rev, ← dist_eq_norm]
        exact add_le_add hyw.le hw

/-- **`𝔸_K / K` is compact for a number field**, in Mathlib's adèle ring
`NumberField.AdeleRing (𝓞 K) K = K_∞ × 𝔸_K^f`: some compact `C` has `𝔸_K = K + C`. (NSW VIII §1
refers to standard texts; proof not in NSW.) Strong approximation
(`IsDedekindDomain.FiniteAdeleRing.exists_forall_sub_mem_adicCompletionIntegers`) makes the finite
part integral, and then `𝓞 K` moves the infinite part into a compact set
(`InfiniteAdeleRing.exists_isCompact_forall_exists_sub_mem`) without spoiling the integrality;
`C` is that compact set times the compact integral finite adèles
(`IsDedekindDomain.FiniteAdeleRing.isCompact_setOf_forall_mem_adicCompletionIntegers`). -/
-- blueprint: thm:adele-discrete-cocompact
theorem AdeleRing.exists_isCompact_forall_exists_sub_mem :
    ∃ C : Set (AdeleRing (𝓞 K) K), IsCompact C ∧
      ∀ a : AdeleRing (𝓞 K) K, ∃ x : K, a - algebraMap K (AdeleRing (𝓞 K) K) x ∈ C := by
  obtain ⟨C, hC, hCz⟩ := InfiniteAdeleRing.exists_isCompact_forall_exists_sub_mem K
  refine ⟨C ×ˢ {b | ∀ v, b v ∈ v.adicCompletionIntegers K},
    hC.prod FiniteAdeleRing.isCompact_setOf_forall_mem_adicCompletionIntegers, fun a ↦ ?_⟩
  obtain ⟨y, hy⟩ := FiniteAdeleRing.exists_forall_sub_mem_adicCompletionIntegers a.2
  obtain ⟨r, hr⟩ := hCz (a.1 - algebraMap K (InfiniteAdeleRing K) y)
  refine ⟨y + algebraMap (𝓞 K) K r, ?_⟩
  rw [map_add, ← sub_sub]
  refine ⟨hr, fun v ↦ sub_mem (hy v) ?_⟩
  rw [← IsScalarTower.algebraMap_apply]
  exact v.algebraMap_mem_adicCompletionIntegers r

end NumberField
