/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume

import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval

/-!
# Lattice points of translated lattices

Mathlib counts the points of a lattice `L` in the dilates of a bounded set with null frontier
(`ZLattice.covolume.tendsto_card_div_pow`, `ZLattice.covolume.tendsto_card_le_div'`): their number
is asymptotic to the volume divided by the covolume of `L`. This file proves the same asymptotics
for the points of a translate `β + L` of the lattice.

## Main definitions

* `BoxIntegral.unitPartition.shiftedTag`, `BoxIntegral.unitPartition.shiftedPrepartition`: the
  partition of a box into the boxes of side `1 / n` of `BoxIntegral.unitPartition`, the box of index
  `ν` tagged at the point `(ν + θ) / n` of the translated grid instead of at its upper vertex.
* `ZLattice.covolume.vaddEquiv`: the points of a translate `β + L` in `t • S`, in the coordinates of
  a basis of `L`.

## Main statements

* `BoxIntegral.unitPartition.tendsto_card_shiftedTag_div_pow_atTop_volume`: for `s` bounded,
  measurable, with null frontier, and `θ ∈ (0, 1]^ι`, `#{ν : ι → ℤ | (ν + θ) / n ∈ s} / n ^ card ι`
  tends to `vol s`.
* `tendsto_card_vadd_div_pow_atTop_volume'`: the same for a real variable and any `θ`.
* `ZLattice.covolume.tendsto_card_le_div_vadd''`, `ZLattice.covolume.tendsto_card_le_div_vadd'`: for
  a cone `X` and `F` homogeneous of degree `dim E`, the number of points of `β + L` in
  `{x ∈ X | F x ≤ c}`, divided by `c`, tends to `vol {x ∈ X | F x ≤ 1} / covolume L`.

## Implementation notes

This file formalises the node `thm:lattice-translate-count` of blueprint chapter `chap:analytic`
(sequenced last: no node of chapters 8–10 depends on it). The proofs follow Mathlib's for `L`
itself (`Mathlib/Analysis/BoxIntegral/UnitPartition.lean`,
`Mathlib/Algebra/Module/ZLattice/Covolume.lean`): the number of points of `n⁻¹ • (θ + ℤ^ι)` in `s`
is a Riemann sum of the indicator of `s` over the partition into boxes of side `1 / n` tagged at the
points `(ν + θ) / n` (for `θ ∈ (0, 1]^ι` each box contains exactly one of them), and the indicator
of a bounded set with null frontier is Riemann integrable (`AEContinuous.hasBoxIntegral`, which
allows any tags in the closed boxes). The real variable is reached by monotonicity, the lattice and
its translate by the coordinates of a basis. This is Mathlib-shaped infrastructure for the counting
of the ideals of a ray class (`NumberField.RayClassGroup.tendsto_card_ofIdeal_eq_div`); it belongs
next to its untranslated versions in Mathlib (recorded in `dashboard/upstream-suggestions.md`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.2), (9.1.3)
  (statements only; the analytic theory, and this lattice-point count, are not in NSW)

## Tags

lattice points, covolume, Riemann sum, translate
-/

@[expose] public noncomputable section

open scoped Topology

namespace BoxIntegral.unitPartition

open Bornology MeasureTheory Fintype BoxIntegral

variable {ι : Type*} (n : ℕ)

/-- The point `(ν + θ) / n` of the translated grid `n⁻¹ • (θ + ℤ^ι)`: for `θ ∈ (0, 1]^ι`, the point
of the grid in the `unitPartition.box` of index `ν`. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
def shiftedTag (θ : ι → ℝ) (ν : ι → ℤ) : ι → ℝ := fun i ↦ (ν i + θ i) / n

/-- The coordinates of `shiftedTag`. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
@[simp]
theorem shiftedTag_apply (θ : ι → ℝ) (ν : ι → ℤ) (i : ι) :
    shiftedTag n θ ν i = (ν i + θ i) / n := rfl

variable [NeZero n] {θ : ι → ℝ}

/-- For `θ ∈ (0, 1]^ι`, the point `(ν + θ) / n` lies in the box of index `ν`. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
theorem shiftedTag_mem (hθ : ∀ i, 0 < θ i ∧ θ i ≤ 1) (ν : ι → ℤ) :
    shiftedTag n θ ν ∈ box n ν := by
  have h : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos_of_neZero
  refine mem_box_iff.mpr fun i ↦ ⟨?_, ?_⟩
  · rw [shiftedTag_apply]
    gcongr
    linarith [(hθ i).1]
  · rw [shiftedTag_apply]
    gcongr
    exact (hθ i).2

/-- For `θ ∈ (0, 1]^ι`, the index of the point `(ν + θ) / n` is `ν`. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
theorem index_shiftedTag (hθ : ∀ i, 0 < θ i ∧ θ i ≤ 1) (ν : ι → ℤ) :
    index n (shiftedTag n θ ν) = ν :=
  mem_box_iff_index.mp (shiftedTag_mem n hθ ν)

section fintype

variable [Fintype ι]

open scoped Classical in
/-- The `TaggedPrepartition` with the boxes of `unitPartition.prepartition n B`, the box of index
`ν` tagged at the point `(ν + θ) / n` of the translated grid (instead of its upper vertex). (Not in
NSW.) -/
-- blueprint: thm:lattice-translate-count
def shiftedPrepartition (hθ : ∀ i, 0 < θ i ∧ θ i ≤ 1) (B : Box ι) : TaggedPrepartition B where
  toPrepartition := (prepartition n B).toPrepartition
  tag I :=
    if hI : ∃ ν ∈ admissibleIndex n B, I = box n ν then shiftedTag n θ hI.choose
    else B.exists_mem.choose
  tag_mem_Icc I := by
    by_cases hI : ∃ ν ∈ admissibleIndex n B, I = box n ν
    · simp_rw [dite_eq_left hI]
      exact Box.coe_subset_Icc <|
        (mem_admissibleIndex_iff.mp hI.choose_spec.1) (shiftedTag_mem n hθ _)
    · simp_rw [dite_eq_right hI]
      exact Box.coe_subset_Icc B.exists_mem.choose_spec

/-- The tag of the box of index `ν` of `shiftedPrepartition` is `(ν + θ) / n`. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
theorem shiftedPrepartition_tag (hθ : ∀ i, 0 < θ i ∧ θ i ≤ 1) {ν : ι → ℤ} {B : Box ι}
    (hν : ν ∈ admissibleIndex n B) :
    (shiftedPrepartition n hθ B).tag (box n ν) = shiftedTag n θ ν := by
  dsimp only [shiftedPrepartition]
  have h : ∃ ν' ∈ admissibleIndex n B, box n ν = box n ν' := ⟨ν, hν, rfl⟩
  rw [dite_eq_left h, (box_injective n).eq_iff.mp h.choose_spec.2.symm]

/-- If `B` has integral vertices, `shiftedPrepartition n hθ B` is a partition of `B`. (Not in
NSW.) -/
-- blueprint: thm:lattice-translate-count
theorem shiftedPrepartition_isPartition (hθ : ∀ i, 0 < θ i ∧ θ i ≤ 1) {B : Box ι}
    (hB : hasIntegralVertices B) : (shiftedPrepartition n hθ B).IsPartition :=
  prepartition_isPartition n hB

/-- `shiftedPrepartition` is Henstock: every tag lies in the closure of its box. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
theorem shiftedPrepartition_isHenstock (hθ : ∀ i, 0 < θ i ∧ θ i ≤ 1) (B : Box ι) :
    (shiftedPrepartition n hθ B).IsHenstock := by
  intro _ hI
  obtain ⟨ν, hν, rfl⟩ := mem_prepartition_iff.mp hI
  rw [shiftedPrepartition_tag n hθ hν]
  exact Box.coe_subset_Icc (shiftedTag_mem n hθ _)

/-- `shiftedPrepartition` is subordinate to the constant function `r ≥ 1 / n`. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
theorem shiftedPrepartition_isSubordinate (hθ : ∀ i, 0 < θ i ∧ θ i ≤ 1) (B : Box ι) {r : ℝ}
    (hr : 0 < r) (hn : 1 / n ≤ r) :
    (shiftedPrepartition n hθ B).IsSubordinate (fun _ ↦ ⟨r, hr⟩) := by
  intro _ hI
  obtain ⟨ν, hν, rfl⟩ := mem_prepartition_iff.mp hI
  refine fun _ h ↦ le_trans (Metric.dist_le_diam_of_mem (Box.isBounded_Icc _) h ?_) ?_
  · rw [shiftedPrepartition_tag n hθ hν]
    exact Box.coe_subset_Icc (shiftedTag_mem n hθ _)
  · exact le_trans (diam_boxIcc n ν) hn

/-- The Riemann sum of the indicator of `s ⊆ B` over `shiftedPrepartition n hθ B` counts the points
of the translated grid `n⁻¹ • (θ + ℤ^ι)` in `s` (the version of `integralSum_eq_tsum_div` for the
translated grid). (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
theorem integralSum_shiftedPrepartition (hθ : ∀ i, 0 < θ i ∧ θ i ≤ 1) (s : Set (ι → ℝ))
    {B : Box ι} (hB : hasIntegralVertices B) (hs₀ : s ≤ B) :
    integralSum (Set.indicator s 1) (BoxAdditiveMap.toSMul (Measure.toBoxAdditive volume))
      (shiftedPrepartition n hθ B) =
        (Nat.card {ν : ι → ℤ // shiftedTag n θ ν ∈ s} : ℝ) / n ^ card ι := by
  classical
  unfold integralSum
  -- the boxes of the prepartition are the `box n ν`, `ν` admissible
  have hboxes : (shiftedPrepartition n hθ B).boxes =
      Finset.image (fun ν ↦ box n ν) (admissibleIndex n B) := rfl
  rw [hboxes, Finset.sum_image fun _ _ _ _ h ↦ box_injective n h]
  have hterm : ∀ ν ∈ admissibleIndex n B,
      (BoxAdditiveMap.toSMul (Measure.toBoxAdditive volume)) (box n ν)
        (Set.indicator s 1 ((shiftedPrepartition n hθ B).tag (box n ν))) =
        if shiftedTag n θ ν ∈ s then 1 / (n : ℝ) ^ card ι else 0 := by
    intro ν hν
    rw [shiftedPrepartition_tag n hθ hν, BoxAdditiveMap.toSMul_apply,
      Measure.toBoxAdditive_apply, smul_eq_mul, Set.indicator_apply]
    split_ifs
    · rw [Pi.one_apply, mul_one, measureReal_def, volume_box, ENNReal.toReal_div,
        ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_natCast]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one_div]
  congr 2
  -- the admissible `ν` with tag in `s` are all the `ν` with tag in `s`
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun ν ↦ ?_)
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro hν
  rw [← index_shiftedTag n hθ ν]
  exact mem_admissibleIndex_of_mem_box n hB (hs₀ hν)

open Filter in
/-- Let `s` be a bounded, measurable set of `ι → ℝ` whose frontier has zero volume, and
`θ ∈ (0, 1]^ι`. Then the number of `ν : ι → ℤ` with `(ν + θ) / n ∈ s`, divided by `n ^ card ι`,
tends to the volume of `s` (the version of `tendsto_card_div_pow_atTop_volume` for the translated
grid `n⁻¹ • (θ + ℤ^ι)`). (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
theorem tendsto_card_shiftedTag_div_pow_atTop_volume (hθ : ∀ i, 0 < θ i ∧ θ i ≤ 1)
    {s : Set (ι → ℝ)} (hs₁ : IsBounded s) (hs₂ : MeasurableSet s)
    (hs₃ : volume (frontier s) = 0) :
    Tendsto (fun n : ℕ ↦ (Nat.card {ν : ι → ℤ // shiftedTag n θ ν ∈ s} : ℝ) / n ^ card ι)
      atTop (𝓝 (volume.real s)) := by
  obtain ⟨B, hB, hs₀⟩ := le_hasIntegralVertices_of_isBounded hs₁
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have h₁ : ∃ C, ∀ x ∈ Box.Icc B, ‖Set.indicator s (1 : (ι → ℝ) → ℝ) x‖ ≤ C := by
    refine ⟨1, fun x _ ↦ ?_⟩
    rw [Set.indicator]
    split_ifs
    · simp
    · simp
  have h₂ : ∀ᵐ x, ContinuousAt (s.indicator (1 : (ι → ℝ) → ℝ)) x := by
    filter_upwards [compl_mem_ae_iff.mpr hs₃] with _ h
      using (continuous_const.continuousOn).continuousAt_indicator h
  obtain ⟨r, hr₁, hr₂⟩ := (hasIntegral_iff.mp <|
      AEContinuous.hasBoxIntegral (volume : Measure (ι → ℝ)) h₁ h₂
        IntegrationParams.Riemann) (ε / 2) (half_pos hε)
  refine ⟨⌈(r 0 0 : ℝ)⁻¹⌉₊, fun n hn ↦ lt_of_le_of_lt ?_ (half_lt_self_iff.mpr hε)⟩
  have : NeZero n :=
    ⟨Nat.ne_zero_iff_zero_lt.mpr <| (Nat.ceil_pos.mpr (inv_pos.mpr (r 0 0).prop)).trans_le hn⟩
  have hint : (∫ x in (B : Set (ι → ℝ)), s.indicator (1 : (ι → ℝ) → ℝ) x) = volume.real s := by
    rw [integral_indicator_one hs₂, measureReal_restrict_apply hs₂,
      Set.inter_eq_left.mpr hs₀]
  rw [← integralSum_shiftedPrepartition n hθ s hB hs₀, ← hint]
  refine hr₂ 0 _ ⟨?_, fun _ ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ (shiftedPrepartition_isPartition _ hθ hB)
  · rw [show r 0 = fun _ ↦ r 0 0 from funext_iff.mpr (hr₁ 0 rfl)]
    apply shiftedPrepartition_isSubordinate n hθ B
    rw [one_div, inv_le_comm₀ (mod_cast (Nat.pos_of_neZero n)) (r 0 0).prop]
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
  · exact shiftedPrepartition_isHenstock n hθ B
  · simp only [IntegrationParams.Riemann, Bool.false_eq_true] at h
  · simp only [IntegrationParams.Riemann, Bool.false_eq_true] at h

end fintype

section real

open Filter
open scoped Pointwise

variable {ι : Type*}

/-- For `x ≠ 0` and `s` bounded, finitely many `ν : ι → ℤ` have `(ν + θ) / x ∈ s`. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
theorem finite_setOf_vadd_div_mem [Finite ι] (θ : ι → ℝ) {x : ℝ} (hx : x ≠ 0)
    {s : Set (ι → ℝ)} (hs : IsBounded s) :
    {ν : ι → ℤ | (fun i ↦ (ν i + θ i) / x) ∈ s}.Finite := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  let M : ℤ := ⌈R * |x| + ‖θ‖⌉
  refine (Set.finite_Icc (fun _ ↦ -M) (fun _ ↦ M)).subset fun ν hν ↦ ?_
  have hν' := mem_closedBall_zero_iff.mp (hR hν)
  have hi : ∀ i, |(ν i : ℝ)| ≤ R * |x| + ‖θ‖ := fun i ↦ by
    have h1 : |(ν i : ℝ) + θ i| / |x| ≤ R := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (fun i ↦ (ν i + θ i) / x) i).trans hν'
    rw [div_le_iff₀ (abs_pos.mpr hx)] at h1
    have h2 : |θ i| ≤ ‖θ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm θ i
    calc |(ν i : ℝ)| = |(ν i + θ i) - θ i| := by ring_nf
      _ ≤ |ν i + θ i| + |θ i| := abs_sub _ _
      _ ≤ R * |x| + ‖θ‖ := by linarith
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have := (abs_le.mp (hi i)).1
    have h3 : (-M : ℝ) ≤ ν i := by
      have := Int.le_ceil (R * |x| + ‖θ‖)
      push_cast [M]
      linarith
    exact_mod_cast h3
  · have := (abs_le.mp (hi i)).2
    have h3 : (ν i : ℝ) ≤ M := le_trans this (Int.le_ceil _)
    exact_mod_cast h3

/-- The normalisation `θ ↦ θ - ⌈θ⌉ + 1 ∈ (0, 1]^ι` of a translation vector does not change the
translated grid `θ + ℤ^ι`. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
theorem card_vadd_div_mem_eq (θ : ι → ℝ) (x : ℝ) (s : Set (ι → ℝ)) :
    Nat.card {ν : ι → ℤ // (fun i ↦ (ν i + θ i) / x) ∈ s} =
      Nat.card {ν : ι → ℤ // (fun i ↦ (ν i + (θ i - ⌈θ i⌉ + 1)) / x) ∈ s} := by
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.addRight (fun i ↦ ⌈θ i⌉ - 1)) fun ν ↦
    Iff.of_eq (congrArg (· ∈ s) (funext fun i ↦ ?_)))
  simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add, Int.cast_sub, Int.cast_one]
  ring

/-- If `x • s ⊆ y • s` for `0 < x ≤ y`, the number of points of the translated grid
`x⁻¹ • (θ + ℤ^ι)` in `s` grows with `x`. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
theorem card_vadd_div_mem_mono [Finite ι] (θ : ι → ℝ) {s : Set (ι → ℝ)} (hs₁ : IsBounded s)
    (hs₄ : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → x • s ⊆ y • s) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    Nat.card {ν : ι → ℤ // (fun i ↦ (ν i + θ i) / x) ∈ s} ≤
      Nat.card {ν : ι → ℤ // (fun i ↦ (ν i + θ i) / y) ∈ s} := by
  have hy₀ : 0 < y := hx.trans_le hy
  -- `(ν + θ) / x ∈ s ↔ ν + θ ∈ x • s`
  have key : ∀ {z : ℝ} (hz : 0 < z) (ν : ι → ℤ),
      (fun i ↦ (ν i + θ i) / z) ∈ s ↔ (fun i ↦ (ν i : ℝ) + θ i) ∈ z • s := fun hz ν ↦ by
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hz.ne']
    simp only [Pi.smul_def, smul_eq_mul, div_eq_inv_mul]
  refine Nat.card_mono (s := {ν : ι → ℤ | (fun i ↦ (ν i + θ i) / x) ∈ s})
    (finite_setOf_vadd_div_mem θ hy₀.ne' hs₁) fun ν hν ↦ ?_
  simp only [Set.mem_ofPred_eq] at hν ⊢
  rw [key hy₀]
  exact hs₄ hx hy ((key hx ν).mp hν)

variable [Fintype ι]

/-- A version of `tendsto_card_shiftedTag_div_pow_atTop_volume` for a real variable and an
arbitrary translation vector `θ`, for a set `s` with `x • s ⊆ y • s` whenever `0 < x ≤ y`: the
number of `ν : ι → ℤ` with `(ν + θ) / x ∈ s`, divided by `x ^ card ι`, tends to the volume of `s`
(the version of `tendsto_card_div_pow_atTop_volume'` for a translated grid). (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
theorem _root_.tendsto_card_vadd_div_pow_atTop_volume' (θ : ι → ℝ) {s : Set (ι → ℝ)}
    (hs₁ : IsBounded s) (hs₂ : MeasurableSet s) (hs₃ : volume (frontier s) = 0)
    (hs₄ : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → x • s ⊆ y • s) :
    Tendsto (fun x : ℝ ↦ (Nat.card {ν : ι → ℤ // (fun i ↦ (ν i + θ i) / x) ∈ s} : ℝ) /
      x ^ card ι) atTop (𝓝 (volume.real s)) := by
  set cnt : ℝ → ℝ := fun x ↦ (Nat.card {ν : ι → ℤ // (fun i ↦ (ν i + θ i) / x) ∈ s} : ℝ)
    with hcnt
  -- the limit along the integers, for the normalised translation vector `θ - ⌈θ⌉ + 1`
  have hθ : ∀ i, 0 < θ i - ⌈θ i⌉ + 1 ∧ θ i - ⌈θ i⌉ + 1 ≤ 1 := fun i ↦
    ⟨by linarith [Int.ceil_lt_add_one (θ i)], by linarith [Int.le_ceil (θ i)]⟩
  have hnat : Tendsto (fun n : ℕ ↦ cnt n / n ^ card ι) atTop (𝓝 (volume.real s)) := by
    refine (tendsto_card_shiftedTag_div_pow_atTop_volume hθ hs₁ hs₂ hs₃).congr fun n ↦ ?_
    simp only [hcnt]
    rw [card_vadd_div_mem_eq θ n s]
    rfl
  have hmono : ∀ {x y : ℝ}, 0 < x → x ≤ y → cnt x ≤ cnt y := fun hx hy ↦
    Nat.cast_le.mpr (card_vadd_div_mem_mono θ hs₁ hs₄ hx hy)
  change Tendsto (fun x ↦ cnt x / x ^ card ι) atTop _
  rw [show volume.real s = volume.real s * 1 ^ card ι by ring]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun x ↦ cnt ⌊x⌋₊ / ⌊x⌋₊ ^ card ι * (⌊x⌋₊ / x) ^ card ι)
    (h := fun x ↦ cnt ⌈x⌉₊ / ⌈x⌉₊ ^ card ι * (⌈x⌉₊ / x) ^ card ι) ?_ ?_ ?_ ?_
  · exact (hnat.comp tendsto_nat_floor_atTop).mul (tendsto_nat_floor_div_atTop.pow _)
  · exact (hnat.comp tendsto_nat_ceil_atTop).mul (tendsto_nat_ceil_div_atTop.pow _)
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have h₀ : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
    rw [div_pow, mul_div, div_mul_cancel₀ _ (by positivity)]
    gcongr
    exact hmono (Nat.cast_pos.mpr h₀) (Nat.floor_le (zero_le_one.trans hx))
  · filter_upwards [eventually_ge_atTop 1] with x hx
    rw [div_pow, mul_div, div_mul_cancel₀ _ (by positivity)]
    gcongr
    exact hmono (zero_lt_one.trans_le hx) (Nat.le_ceil _)

end real

end BoxIntegral.unitPartition

namespace ZLattice.covolume

open Submodule MeasureTheory Module ZSpan Filter Fintype Pointwise Bornology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
variable {ι : Type*} [Fintype ι] (b : Basis ι ℤ L)

omit [FiniteDimensional ℝ E] in
/-- For a cone `X` and `F` homogeneous of degree `card ι`, `c • {x ∈ X | F x ≤ 1}` is
`{x ∈ X | F x ≤ c ^ card ι}` (Mathlib's private `tendsto_card_le_div''_aux`). (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
theorem smul_setOf_le_one {X : Set E} (hX : ∀ ⦃x⦄ ⦃r : ℝ⦄, x ∈ X → 0 < r → r • x ∈ X)
    {F : E → ℝ} (hF₁ : ∀ x ⦃r : ℝ⦄, 0 ≤ r → F (r • x) = r ^ card ι * (F x)) {c : ℝ} (hc : 0 < c) :
    c • {x ∈ X | F x ≤ 1} = {x ∈ X | F x ≤ c ^ card ι} := by
  ext x
  simp_rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', Set.mem_ofPred_eq, hF₁ _
    (inv_pos_of_pos hc).le, inv_pow, inv_mul_le_iff₀ (pow_pos hc _), mul_one, and_congr_left_iff]
  exact fun _ ↦ ⟨fun h ↦ (smul_inv_smul₀ hc.ne' x) ▸ hX h hc, fun h ↦ hX h (inv_pos_of_pos hc)⟩

omit [Fintype ι] in
/-- In the coordinates of a basis of `L`, a point `β + v` of a translate of `L` lies in `t • S` iff
the integral coordinates `ν` of `v` satisfy `(ν + θ) / t ∈ S'`, for `θ`, `S'` the coordinates of
`β`, `S`. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
theorem vadd_mem_smul_iff [Finite ι] (β : E) (S : Set E) {t : ℝ} (ht : 0 < t) (v : L) :
    β + (v : E) ∈ t • S ↔ (fun i ↦ (b.equivFun v i + (b.ofZLatticeBasis ℝ).equivFun β i) / t) ∈
      (b.ofZLatticeBasis ℝ).equivFun '' S := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne',
    ← (b.ofZLatticeBasis ℝ).equivFun.toEquiv.injective.mem_set_image]
  refine Iff.of_eq (congrArg (· ∈ _) (funext fun i ↦ ?_))
  simp only [LinearEquiv.coe_toEquiv, map_smul, map_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, Basis.equivFun_apply, Basis.ofZLatticeBasis_repr_apply]
  ring

/-- The points of `t • S` in a translate `β + L` of `L` correspond, through the coordinates of a
basis of `L`, to the `ν : ι → ℤ` with `(ν + θ) / t ∈ S'`, for `θ`, `S'` the coordinates of `β`,
`S`. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
def vaddEquiv (β : E) (S : Set E) {t : ℝ} (ht : 0 < t) :
    ((t • S) ∩ (β +ᵥ (L : Set E)) : Set E) ≃
      {ν : ι → ℤ // (fun i ↦ (ν i + (b.ofZLatticeBasis ℝ).equivFun β i) / t) ∈
        (b.ofZLatticeBasis ℝ).equivFun '' S} :=
  ({ toFun := fun x ↦ ⟨⟨x.val - β, by
        obtain ⟨y, hy, hyx⟩ := Set.mem_vadd_set.mp x.prop.2
        rw [← hyx, vadd_eq_add, add_sub_cancel_left]
        exact hy⟩, by simpa using x.prop.1⟩
     invFun := fun v ↦ ⟨β + v, v.prop, Set.mem_vadd_set.mpr ⟨v, v.val.prop, rfl⟩⟩
     left_inv := fun x ↦ by simp
     right_inv := fun v ↦ by simp } :
    ((t • S) ∩ (β +ᵥ (L : Set E)) : Set E) ≃ {v : L // β + (v : E) ∈ t • S}).trans
  (b.equivFun.toEquiv.subtypeEquiv fun v ↦ vadd_mem_smul_iff b β S ht v)

/-- A version of `ZLattice.covolume.tendsto_card_le_div''` for a translate `β + L` of the lattice:
for a cone `X` and a function `F` with `F (r • x) = r ^ card ι * F x`, the number of points of
`β + L` in `{x ∈ X | F x ≤ c}`, divided by `c`, tends to the volume of the coordinates of
`{x ∈ X | F x ≤ 1}`. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
theorem tendsto_card_le_div_vadd'' [MeasurableSpace E] [BorelSpace E] [Nonempty ι] (β : E)
    {X : Set E} (hX : ∀ ⦃x⦄ ⦃r : ℝ⦄, x ∈ X → 0 < r → r • x ∈ X)
    {F : E → ℝ} (h₁ : ∀ x ⦃r : ℝ⦄, 0 ≤ r → F (r • x) = r ^ card ι * (F x))
    (h₂ : IsBounded {x ∈ X | F x ≤ 1}) (h₃ : MeasurableSet {x ∈ X | F x ≤ 1})
    (h₄ : volume (frontier ((b.ofZLatticeBasis ℝ L).equivFun '' {x | x ∈ X ∧ F x ≤ 1})) = 0) :
    Tendsto (fun c : ℝ ↦
      Nat.card ({x ∈ X | F x ≤ c} ∩ (β +ᵥ (L : Set E)) : Set E) / (c : ℝ))
        atTop (𝓝 (volume.real ((b.ofZLatticeBasis ℝ).equivFun '' {x ∈ X | F x ≤ 1}))) := by
  refine Tendsto.congr' ?_ <| (tendsto_card_vadd_div_pow_atTop_volume'
      ((b.ofZLatticeBasis ℝ).equivFun β) ?_ ?_ h₄ fun x y hx hy ↦ ?_).comp
        (tendsto_rpow_atTop <| inv_pos.mpr
          (Nat.cast_pos.mpr card_pos) : Tendsto (fun x ↦ x ^ (card ι : ℝ)⁻¹) atTop atTop)
  · filter_upwards [eventually_gt_atTop 0] with c hc
    have aux₁ : (card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr card_ne_zero
    have aux₂ : 0 < c ^ (card ι : ℝ)⁻¹ := Real.rpow_pos_of_pos hc _
    rw [Function.comp_apply, ← Real.rpow_natCast, Real.rpow_inv_rpow hc.le aux₁, eq_comm]
    have hset : {x ∈ X | F x ≤ c} = c ^ (card ι : ℝ)⁻¹ • {x ∈ X | F x ≤ 1} := by
      rw [smul_setOf_le_one hX h₁ aux₂, ← Real.rpow_natCast, ← Real.rpow_mul hc.le,
        inv_mul_cancel₀ aux₁, Real.rpow_one]
    congr 2
    exact Nat.card_congr ((Equiv.subtypeEquivRight fun x ↦ by rw [hset]).trans
      (vaddEquiv b β _ aux₂))
  · rw [← NormedSpace.isVonNBounded_iff ℝ] at h₂ ⊢
    exact Bornology.IsVonNBounded.image h₂ ((b.ofZLatticeBasis ℝ).equivFunL : E →L[ℝ] ι → ℝ)
  · exact (b.ofZLatticeBasis ℝ).equivFunL.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr h₃
  · simp_rw [← image_smul_set]
    apply Set.image_mono
    rw [smul_setOf_le_one hX h₁ hx, smul_setOf_le_one hX h₁ (lt_of_lt_of_le hx hy)]
    exact fun a ⟨ha₁, ha₂⟩ ↦ ⟨ha₁, le_trans ha₂ <| pow_le_pow_left₀ (le_of_lt hx) hy _⟩

end General

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- **Lattice points of a translated lattice in a cone.** A version of
`ZLattice.covolume.tendsto_card_le_div'` for a translate `β + L` of the lattice: for a cone `X` and
a function `F` with `F (r • x) = r ^ finrank ℝ E * F x`, the number of points of `β + L` in
`{x ∈ X | F x ≤ c}`, divided by `c`, tends to `volume {x ∈ X | F x ≤ 1} / covolume L` when
`c → ∞`. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count
theorem tendsto_card_le_div_vadd' [Nontrivial E] (β : E) {X : Set E} {F : E → ℝ}
    (hX : ∀ ⦃x⦄ ⦃r : ℝ⦄, x ∈ X → 0 < r → r • x ∈ X)
    (h₁ : ∀ x ⦃r : ℝ⦄, 0 ≤ r → F (r • x) = r ^ finrank ℝ E * (F x))
    (h₂ : IsBounded {x ∈ X | F x ≤ 1}) (h₃ : MeasurableSet {x ∈ X | F x ≤ 1})
    (h₄ : volume (frontier {x ∈ X | F x ≤ 1}) = 0) :
    Tendsto (fun c : ℝ ↦
      Nat.card ({x ∈ X | F x ≤ c} ∩ (β +ᵥ (L : Set E)) : Set E) / (c : ℝ))
        atTop (𝓝 (volume.real {x ∈ X | F x ≤ 1} / covolume L)) := by
  let b := Module.Free.chooseBasis ℤ L
  -- the frontier commutes with the linear homeomorphism given by the coordinates
  have hfr : frontier ((b.ofZLatticeBasis ℝ L).equivFun '' {x ∈ X | F x ≤ 1}) =
      (b.ofZLatticeBasis ℝ L).equivFun '' frontier {x ∈ X | F x ≤ 1} := by
    rw [LinearEquiv.image_eq_preimage_symm, LinearEquiv.image_eq_preimage_symm]
    exact (Homeomorph.preimage_frontier
      (b.ofZLatticeBasis ℝ L).equivFunL.toHomeomorph.symm _).symm
  convert tendsto_card_le_div_vadd'' b β hX ?_ h₂ h₃ ?_
  · simp only [measureReal_def]
    rw [volume_image_eq_volume_div_covolume' L b h₃.nullMeasurableSet, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (covolume_pos L volume).le]
  · have : Nontrivial L := nontrivial_of_finrank_pos <| (ZLattice.rank ℝ L).symm ▸ finrank_pos
    infer_instance
  · rwa [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L]
  · rw [hfr, volume_image_eq_volume_div_covolume' L b (NullMeasurableSet.of_null h₄), h₄,
      ENNReal.zero_div]

end InnerProductSpace

end ZLattice.covolume
