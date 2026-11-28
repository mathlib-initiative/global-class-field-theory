/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.LatticeCount

import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval

/-!
# Lattice points of translated lattices: the error term

`GlobalClassFieldTheory.Analytic.LatticeCount` counts the points of a translate `β + L` of a lattice
in the dilates of a bounded set with null frontier: their number is asymptotic to the volume
divided by the covolume. This file bounds the error when the frontier is covered by finitely many
Lipschitz images of the frontier of the unit cube of `ℝ^d`, `d = dim E` (the *Lipschitz principle*):
for `X` a cone and `F` homogeneous of degree `d`, the number of points of `β + L` in
`{x ∈ X | F x ≤ c}` is `c · vol {x ∈ X | F x ≤ 1} / covolume L + O(c ^ (1 - 1 / d))`.

## Main statements

* `IsPreconnected.inter_frontier_nonempty`: a preconnected set meeting a set and its complement
  meets its frontier.
* `BoxIntegral.unitPartition.abs_card_shiftedTag_mem_sub_le`: the number of points of the grid
  `n⁻¹ • (θ + ℤ^ι)` in a bounded measurable set `s` differs from `n ^ card ι · vol s` by at most
  the number of boxes of side `1 / n` meeting the frontier of `s`.
* `BoxIntegral.unitPartition.exists_finset_index_mem_of_lipschitzOnWith`: the image of the unit
  cube of `ℝ^κ` by an `L`-Lipschitz map meets at most `n ^ card κ (2L + 2) ^ card ι` of these boxes.
* `isBigO_card_vadd_div_mem_sub`: for a set `s` with `x • s ⊆ y • s` (`0 < x ≤ y`) whose frontier
  is covered by finitely many Lipschitz images of the frontier of the unit cube of `ℝ^ι`, the
  number of `ν : ι → ℤ` with `(ν + θ) / x ∈ s` is `x ^ card ι · vol s + O(x ^ (card ι - 1))`.
* `ZLattice.covolume.isBigO_card_le_sub_vadd''`, `ZLattice.covolume.isBigO_card_le_sub_vadd'`: the
  error term for the points of a translated lattice in `{x ∈ X | F x ≤ c}`.

## Implementation notes

This file formalises the node `thm:lattice-translate-count-error` of blueprint chapter
`chap:analytic` (sequenced last: no node of chapters 8–10 depends on it). Split the space into the
boxes `∏ (ν i / n, (ν i + 1) / n]` of `BoxIntegral.unitPartition`, each containing exactly one
point `(ν + θ) / n` of the grid (`θ ∈ (0, 1]^ι`). The boxes contained in `s` and those meeting `s`
bound both the number of grid points in `s` and `n ^ card ι · vol s`, and a box meeting `s` without
being contained in it meets the frontier of `s` (boxes are connected). The unit cube of `ℝ^κ` is
the union of `n ^ card κ` subcubes of side `1 / n`, whose images by an `L`-Lipschitz map have
diameter `≤ L / n` and meet at most `(2L + 2) ^ card ι` boxes; a face of the unit cube of `ℝ^d` is
a unit cube of `ℝ^{d - 1}`. The real variable is reached by monotonicity, the lattice and its
translate by the coordinates of a basis. This is Mathlib-shaped infrastructure for the
continuation of ray class `L`-series
(`NumberField.RayClassCharacter.LSeries_differentiableAt_of_ne_one`), recorded in
`dashboard/upstream-suggestions.md`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.2), (9.1.3)
  (statements only; the analytic theory, and this lattice-point count, are not in NSW)

## Tags

lattice points, covolume, error term, Lipschitz principle
-/

@[expose] public noncomputable section

open scoped Topology NNReal Pointwise
open Filter

/-- **A preconnected set meeting a set and its complement meets its frontier.** Otherwise it
would lie in the union of the disjoint open sets `interior D` and `(closure D)ᶜ`, meeting both.
(Not in NSW.) -/
-- blueprint: thm:lattice-translate-count-error
theorem IsPreconnected.inter_frontier_nonempty {X : Type*} [TopologicalSpace X] {S D : Set X}
    (hS : IsPreconnected S) (h₁ : (S ∩ D).Nonempty) (h₂ : (S \ D).Nonempty) :
    (S ∩ frontier D).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hfr : ∀ x ∈ S, x ∉ frontier D := fun x hx hfx ↦
    (Set.eq_empty_iff_forall_notMem.mp h) x ⟨hx, hfx⟩
  have hsub : S ⊆ interior D ∪ (closure D)ᶜ := fun x hx ↦ by
    by_cases hc : x ∈ closure D
    · exact Or.inl (by_contra fun hi ↦ hfr x hx ⟨hc, hi⟩)
    · exact Or.inr hc
  obtain ⟨x, hxS, hxD⟩ := h₁
  obtain ⟨y, hyS, hyD⟩ := h₂
  have hx : x ∈ interior D := by_contra fun hi ↦ hfr x hxS ⟨subset_closure hxD, hi⟩
  have hy : y ∈ (closure D)ᶜ := fun hc ↦ hfr y hyS ⟨hc, fun hi ↦ hyD (interior_subset hi)⟩
  obtain ⟨z, -, hz1, hz2⟩ := hS _ _ isOpen_interior isClosed_closure.isOpen_compl hsub
    ⟨x, hxS, hx⟩ ⟨y, hyS, hy⟩
  exact hz2 (interior_subset_closure hz1)

namespace BoxIntegral.unitPartition

open Bornology MeasureTheory Fintype BoxIntegral

variable {ι : Type*} (n : ℕ)

/-- The boxes of `BoxIntegral.unitPartition` meeting a bounded set are finitely many. (Not in
NSW.) -/
-- blueprint: thm:lattice-translate-count-error
theorem finite_index_image [Finite ι] {s : Set (ι → ℝ)} (hs : IsBounded s) :
    (index n '' s).Finite := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  refine (Set.finite_Icc (fun _ ↦ ⌈-(n * R)⌉ - 1) (fun _ ↦ ⌈n * R⌉ - 1)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hxR : ∀ i, |x i| ≤ R := fun i ↦ by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.mp (hR hx))
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [index_apply]
    have : -(n * R) ≤ n * x i := by nlinarith [(abs_le.mp (hxR i)).1]
    have := Int.ceil_mono this
    omega
  · simp only [index_apply]
    have : n * x i ≤ n * R := by nlinarith [(abs_le.mp (hxR i)).2]
    have := Int.ceil_mono this
    omega

section fintype

variable [Fintype ι]

variable [NeZero n]

/-- The volume of a box of `BoxIntegral.unitPartition`, as a real number. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count-error
theorem volume_real_box (ν : ι → ℤ) :
    volume.real (box n ν : Set (ι → ℝ)) = 1 / n ^ card ι := by
  rw [measureReal_def, volume_box, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow,
    ENNReal.toReal_natCast]

/-- **The grid-point count against the volume.** For `θ ∈ (0, 1]^ι` and `s` bounded and
measurable, the number of points `(ν + θ) / n` in `s` and `n ^ card ι · vol s` both lie between the
number of boxes of side `1 / n` contained in `s` and the number of those meeting `s`; a box meeting
`s` and not contained in it meets the frontier of `s`. So their difference is at most the number of
boxes meeting the frontier of `s`, here of any finite set `F` of indices containing them. (Not in
NSW.) -/
-- blueprint: thm:lattice-translate-count-error
theorem abs_card_shiftedTag_mem_sub_le {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i ∧ θ i ≤ 1)
    {s : Set (ι → ℝ)} (hs₁ : IsBounded s) (hs₂ : MeasurableSet s) (F : Finset (ι → ℤ))
    (hF : ∀ x ∈ frontier s, index n x ∈ F) :
    |(Nat.card {ν : ι → ℤ // shiftedTag n θ ν ∈ s} : ℝ) - n ^ card ι * volume.real s| ≤
      F.card := by
  classical
  have hn : (0 : ℝ) < n ^ card ι := pow_pos (Nat.cast_pos.mpr n.pos_of_neZero) _
  -- the boxes contained in `s`, and those meeting `s`
  have hA : {ν : ι → ℤ | (box n ν : Set (ι → ℝ)) ⊆ s}.Finite :=
    setFinite_index n hs₂.nullMeasurableSet hs₁.measure_lt_top.ne
  have hB := finite_index_image n hs₁
  set A := hA.toFinset with hAdef
  set B := hB.toFinset with hBdef
  -- the grid points in `s`
  have hTB : {ν : ι → ℤ | shiftedTag n θ ν ∈ s} ⊆ index n '' s := fun ν hν ↦
    ⟨_, hν, index_shiftedTag n hθ ν⟩
  have hT := hB.subset hTB
  set T := hT.toFinset with hTdef
  have hcard : Nat.card {ν : ι → ℤ // shiftedTag n θ ν ∈ s} = T.card := by
    rw [← Nat.card_eq_finsetCard, hTdef]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun ν ↦ by simp)
  have hAT : A ⊆ T := fun ν hν ↦ by
    rw [hAdef, Set.Finite.mem_toFinset] at hν
    rw [hTdef, Set.Finite.mem_toFinset]
    exact hν (shiftedTag_mem n hθ ν)
  have hTB' : T ⊆ B := fun ν hν ↦ by
    rw [hTdef, Set.Finite.mem_toFinset] at hν
    rw [hBdef, Set.Finite.mem_toFinset]
    exact hTB hν
  have hBAF : B ⊆ A ∪ F := fun ν hν ↦ by
    rw [hBdef, Set.Finite.mem_toFinset] at hν
    obtain ⟨x, hxs, hxν⟩ := hν
    rw [Finset.mem_union, hAdef, Set.Finite.mem_toFinset]
    by_cases hsub : (box n ν : Set (ι → ℝ)) ⊆ s
    · exact Or.inl hsub
    · right
      obtain ⟨y, hyb, hys⟩ := Set.not_subset.mp hsub
      have hconn : IsPreconnected (box n ν : Set (ι → ℝ)) := by
        rw [Box.coe_eq_pi]
        exact (convex_pi fun i _ ↦ convex_Ioc _ _).isPreconnected
      obtain ⟨z, hzb, hzf⟩ := hconn.inter_frontier_nonempty
        ⟨x, mem_box_iff_index.mpr hxν, hxs⟩ ⟨y, hyb, hys⟩
      rw [← mem_box_iff_index.mp hzb]
      exact hF z hzf
  -- the volume of `s` between the boxes contained in it and those meeting it
  have hvolA : (A.card : ℝ) ≤ n ^ card ι * volume.real s := by
    have h1 : volume.real (⋃ ν ∈ A, (box n ν : Set (ι → ℝ))) = A.card * (1 / n ^ card ι) := by
      rw [measureReal_biUnion_finset (fun ν _ ν' _ h ↦ disjoint.mp h)
        (fun ν _ ↦ (box n ν).measurableSet_coe) (fun ν _ ↦ (box n ν).isBounded.measure_lt_top.ne)]
      simp [volume_real_box]
    have h2 : volume.real (⋃ ν ∈ A, (box n ν : Set (ι → ℝ))) ≤ volume.real s :=
      measureReal_mono (Set.iUnion₂_subset fun ν hν ↦ by
        rw [hAdef, Set.Finite.mem_toFinset] at hν
        exact hν) hs₁.measure_lt_top.ne
    rw [h1] at h2
    rw [← div_le_iff₀' hn]
    simpa [div_eq_mul_inv] using h2
  have hvolB : n ^ card ι * volume.real s ≤ B.card := by
    have h1 : volume.real s ≤ volume.real (⋃ ν ∈ B, (box n ν : Set (ι → ℝ))) := by
      refine measureReal_mono (fun x hx ↦ Set.mem_iUnion₂.mpr ⟨index n x, ?_, ?_⟩)
        (measure_biUnion_lt_top B.finite_toSet fun ν _ ↦ (box n ν).isBounded.measure_lt_top).ne
      · rw [hBdef, Set.Finite.mem_toFinset]
        exact ⟨x, hx, rfl⟩
      · exact mem_box_iff_index.mpr rfl
    have h2 := measureReal_biUnion_finset_le (μ := volume) B fun ν ↦ (box n ν : Set (ι → ℝ))
    simp only [volume_real_box, Finset.sum_const, nsmul_eq_mul] at h2
    rw [← le_div_iff₀' hn]
    calc volume.real s ≤ _ := h1.trans h2
      _ = B.card / n ^ card ι := by ring
  have hT1 : (A.card : ℝ) ≤ T.card := Nat.cast_le.mpr (Finset.card_le_card hAT)
  have hT2 : (T.card : ℝ) ≤ B.card := Nat.cast_le.mpr (Finset.card_le_card hTB')
  have hB2 : (B.card : ℝ) ≤ A.card + F.card := by
    exact_mod_cast (Finset.card_le_card hBAF).trans (Finset.card_union_le A F)
  rw [hcard, abs_sub_le_iff]
  constructor <;> linarith

/-- **Boxes meeting a Lipschitz image of the unit cube.** If `φ : (κ → ℝ) → ι → ℝ` is `L`-Lipschitz
on the unit cube, the image of the cube meets at most `n ^ card κ (2L + 2) ^ card ι` boxes of side
`1 / n`: the cube is the union of `n ^ card κ` subcubes of side `1 / n`, whose images lie within
`L / n` of the image of a corner. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count-error
theorem exists_finset_index_mem_of_lipschitzOnWith {κ : Type*} [Fintype κ]
    {φ : (κ → ℝ) → ι → ℝ} {L : ℝ≥0} (hφ : LipschitzOnWith L φ (Set.Icc 0 1)) :
    ∃ F : Finset (ι → ℤ), (∀ p ∈ Set.Icc (0 : κ → ℝ) 1, index n (φ p) ∈ F) ∧
      (F.card : ℝ) ≤ n ^ card κ * (2 * L + 2) ^ card ι := by
  classical
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr n.pos_of_neZero
  -- the lower corners of the subcubes of side `1 / n`, and the boxes near their images
  let c : (κ → Fin n) → κ → ℝ := fun μ k ↦ ((μ k : ℕ) : ℝ) / n
  let lo : (κ → Fin n) → ι → ℤ := fun μ i ↦ ⌈n * φ (c μ) i - L⌉ - 1
  let hi : (κ → Fin n) → ι → ℤ := fun μ i ↦ ⌈n * φ (c μ) i + L⌉ - 1
  refine ⟨Finset.univ.biUnion fun μ ↦ Finset.Icc (lo μ) (hi μ), fun p hp ↦ ?_, ?_⟩
  · -- the subcube containing `p`
    have hlt : ∀ k, min ⌊n * p k⌋₊ (n - 1) < n := fun k ↦
      (min_le_right _ _).trans_lt (Nat.sub_lt n.pos_of_neZero one_pos)
    let μ : κ → Fin n := fun k ↦ ⟨min ⌊n * p k⌋₊ (n - 1), hlt k⟩
    have hμ1 : ∀ k, ((μ k : ℕ) : ℝ) ≤ n * p k := fun k ↦
      (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg hn.le (hp.1 k)))
    have hμ2 : ∀ k, n * p k ≤ (μ k : ℕ) + 1 := fun k ↦ by
      have h1 : n * p k ≤ ⌊n * p k⌋₊ + 1 := (Nat.lt_floor_add_one _).le
      have h2 : n * p k ≤ ((n - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub n.pos_of_neZero, Nat.cast_one, sub_add_cancel]
        exact mul_le_of_le_one_right hn.le (hp.2 k)
      rcases le_total ⌊n * p k⌋₊ (n - 1) with h | h
      · simpa only [μ, min_eq_left h] using h1
      · simpa only [μ, min_eq_right h] using h2
    have hc : c μ ∈ Set.Icc (0 : κ → ℝ) 1 := ⟨fun k ↦ by positivity, fun k ↦ by
      simp only [c, Pi.one_apply]
      rw [div_le_one hn]
      exact_mod_cast (hlt k).le⟩
    have hd : dist p (c μ) ≤ 1 / n := by
      refine (dist_pi_le_iff (by positivity)).mpr fun k ↦ ?_
      rw [Real.dist_eq, abs_le]
      have e1 : ((μ k : ℕ) : ℝ) / n ≤ p k := by rw [div_le_iff₀ hn]; linarith [hμ1 k]
      have e2 : p k ≤ ((μ k : ℕ) : ℝ) / n + 1 / n := by
        rw [← add_div, le_div_iff₀ hn]; linarith [hμ2 k]
      simp only [c]
      constructor <;> linarith [one_div_pos.mpr hn]
    have hφd : ∀ i, |n * φ p i - n * φ (c μ) i| ≤ L := fun i ↦ by
      have h := (dist_le_pi_dist (φ p) (φ (c μ)) i).trans
        ((hφ.dist_le_mul p hp (c μ) hc).trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg))
      rw [Real.dist_eq] at h
      rw [← mul_sub, abs_mul, abs_of_pos hn]
      calc (n : ℝ) * |φ p i - φ (c μ) i| ≤ n * (L * (1 / n)) := mul_le_mul_of_nonneg_left h hn.le
        _ = L := by field_simp
    refine Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _,
      Finset.mem_Icc.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · have := Int.ceil_mono (show n * φ (c μ) i - L ≤ n * φ p i by linarith [(abs_le.mp (hφd i)).1])
      simp only [lo, index_apply]
      omega
    · have := Int.ceil_mono (show n * φ p i ≤ n * φ (c μ) i + L by linarith [(abs_le.mp (hφd i)).2])
      simp only [hi, index_apply]
      omega
  · calc ((Finset.univ.biUnion fun μ ↦ Finset.Icc (lo μ) (hi μ)).card : ℝ)
        ≤ ∑ μ : κ → Fin n, ((Finset.Icc (lo μ) (hi μ)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _μ : κ → Fin n, (2 * (L : ℝ) + 2) ^ card ι := by
          refine Finset.sum_le_sum fun μ _ ↦ ?_
          rw [Pi.card_Icc, Nat.cast_prod, ← Finset.card_univ (α := ι), ← Finset.prod_const]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
          rw [Int.card_Icc]
          have hle : ⌈n * φ (c μ) i - L⌉ ≤ ⌈n * φ (c μ) i + L⌉ :=
            Int.ceil_mono (by linarith [L.coe_nonneg])
          have h0 : 0 ≤ hi μ i + 1 - lo μ i := by simp only [hi, lo]; omega
          rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
          simp only [hi, lo]
          push_cast
          linarith [Int.ceil_lt_add_one (n * φ (c μ) i + L), Int.le_ceil (n * φ (c μ) i - L)]
      _ = n ^ card κ * (2 * L + 2) ^ card ι := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring

/-- The insertion of a value `a` at the coordinate `k` is `1`-Lipschitz. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count-error
theorem lipschitzWith_insertAt {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) (a : ℝ) :
    LipschitzWith 1 (fun (q : {j // j ≠ k} → ℝ) (j : κ) ↦ if h : j = k then a else q ⟨j, h⟩) := by
  refine LipschitzWith.of_dist_le_mul fun q q' ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro j
  by_cases h : j = k
  · simp [h]
  · simpa only [h, dite_false] using dist_le_pi_dist q q' ⟨j, h⟩

/-- **The faces of the unit cube.** A point of the frontier of the unit cube of `ℝ^κ` has a
coordinate `k` equal to `0` or `1`: it is the insertion of this value at `k` into a point of the
unit cube of `ℝ^{κ ∖ {k}}`. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count-error
theorem frontier_Icc_subset_iUnion_image {κ : Type*} [Finite κ] [DecidableEq κ] :
    frontier (Set.Icc (0 : κ → ℝ) 1) ⊆ ⋃ (k : κ) (a : Bool),
      (fun (q : {j // j ≠ k} → ℝ) (j : κ) ↦ if h : j = k then (if a then 1 else 0) else q ⟨j, h⟩) ''
        Set.Icc 0 1 := by
  intro p hp
  rw [frontier, isClosed_Icc.closure_eq, ← Set.pi_univ_Icc, interior_pi_set Set.finite_univ] at hp
  obtain ⟨hpI, hpi⟩ := hp
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Pi.zero_apply, Pi.one_apply, interior_Icc,
    not_forall, Set.mem_Icc, Set.mem_Ioo] at hpI hpi
  obtain ⟨k, hk⟩ := hpi
  have hk' : p k = 0 ∨ p k = 1 := by
    by_contra h
    rw [not_or] at h
    exact hk ⟨lt_of_le_of_ne (hpI k).1 (Ne.symm h.1), lt_of_le_of_ne (hpI k).2 h.2⟩
  refine Set.mem_iUnion₂.mpr ⟨k, decide (p k = 1), fun j ↦ p j, ⟨fun j ↦ (hpI j).1,
    fun j ↦ (hpI j).2⟩, funext fun j ↦ ?_⟩
  by_cases h : j = k
  · subst h
    rcases hk' with h0 | h1
    · simp [h0]
    · simp [h1]
  · simp [h]

/-- **Boxes meeting a Lipschitz image of the frontier of the unit cube.** If `φ : (κ → ℝ) → ι → ℝ`
is `L`-Lipschitz on the unit cube, the image of its frontier meets at most
`2 card κ · n ^ (card κ - 1) (2L + 2) ^ card ι` boxes of side `1 / n`: each of the `2 card κ` faces
is a unit cube of dimension `card κ - 1`. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count-error
theorem exists_finset_index_mem_frontier_of_lipschitzOnWith {κ : Type*} [Fintype κ]
    {φ : (κ → ℝ) → ι → ℝ} {L : ℝ≥0} (hφ : LipschitzOnWith L φ (Set.Icc 0 1)) :
    ∃ F : Finset (ι → ℤ), (∀ p ∈ frontier (Set.Icc (0 : κ → ℝ) 1), index n (φ p) ∈ F) ∧
      (F.card : ℝ) ≤ 2 * card κ * (n ^ (card κ - 1) * (2 * L + 2) ^ card ι) := by
  classical
  have hface (k : κ) (a : Bool) : ∃ F : Finset (ι → ℤ),
      (∀ q ∈ Set.Icc (0 : {j // j ≠ k} → ℝ) 1,
        index n (φ (fun j ↦ if h : j = k then (if a then 1 else 0) else q ⟨j, h⟩)) ∈ F) ∧
      (F.card : ℝ) ≤ n ^ (card κ - 1) * (2 * L + 2) ^ card ι := by
    have hmaps : Set.MapsTo
        (fun (q : {j // j ≠ k} → ℝ) (j : κ) ↦ if h : j = k then (if a then (1 : ℝ) else 0)
          else q ⟨j, h⟩) (Set.Icc 0 1) (Set.Icc 0 1) := fun q hq ↦ by
      have h01 (j : κ) : 0 ≤ (if h : j = k then (if a then (1 : ℝ) else 0) else q ⟨j, h⟩) ∧
          (if h : j = k then (if a then (1 : ℝ) else 0) else q ⟨j, h⟩) ≤ 1 := by
        split_ifs with h h'
        · norm_num
        · norm_num
        · exact ⟨hq.1 ⟨j, h⟩, hq.2 ⟨j, h⟩⟩
      exact ⟨fun j ↦ (h01 j).1, fun j ↦ (h01 j).2⟩
    have hlip := hφ.comp (lipschitzWith_insertAt k (if a then (1 : ℝ) else 0)).lipschitzOnWith
      hmaps
    rw [mul_one] at hlip
    obtain ⟨F, hF, hcard⟩ := exists_finset_index_mem_of_lipschitzOnWith n hlip
    have hk : card {j // j ≠ k} = card κ - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    exact ⟨F, hF, hk ▸ hcard⟩
  choose F hF hcard using hface
  refine ⟨Finset.univ.biUnion fun x : κ × Bool ↦ F x.1 x.2, fun p hp ↦ ?_, ?_⟩
  · obtain ⟨k, a, q, hq, rfl⟩ := Set.mem_iUnion₂.mp (frontier_Icc_subset_iUnion_image hp)
    exact Finset.mem_biUnion.mpr ⟨(k, a), Finset.mem_univ _, hF k a q hq⟩
  · calc ((Finset.univ.biUnion fun x : κ × Bool ↦ F x.1 x.2).card : ℝ)
        ≤ ∑ x : κ × Bool, ((F x.1 x.2).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _x : κ × Bool, (n ^ (card κ - 1) * (2 * (L : ℝ) + 2) ^ card ι) :=
          Finset.sum_le_sum fun x _ ↦ hcard x.1 x.2
      _ = 2 * card κ * (n ^ (card κ - 1) * (2 * L + 2) ^ card ι) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
            nsmul_eq_mul]
          push_cast
          ring

/-- **The Lipschitz principle on the grid.** If the frontier of a bounded measurable set `s` is
covered by the images of the frontier of the unit cube of `ℝ^κ` under finitely many `L`-Lipschitz
maps `φ j`, `j ∈ J`, the number of points `(ν + θ) / n` (`θ ∈ (0, 1]^ι`) in `s` differs from
`n ^ card ι · vol s` by at most `card J · 2 card κ · n ^ (card κ - 1) (2L + 2) ^ card ι`. (Not in
NSW.) -/
-- blueprint: thm:lattice-translate-count-error
theorem abs_card_shiftedTag_mem_sub_le_of_frontier_subset {θ : ι → ℝ}
    (hθ : ∀ i, 0 < θ i ∧ θ i ≤ 1) {s : Set (ι → ℝ)} (hs₁ : IsBounded s) (hs₂ : MeasurableSet s)
    {J κ : Type*} [Fintype J] [Fintype κ] {φ : J → (κ → ℝ) → ι → ℝ} {L : ℝ≥0}
    (hφ : ∀ j, LipschitzOnWith L (φ j) (Set.Icc 0 1))
    (hfr : frontier s ⊆ ⋃ j, φ j '' frontier (Set.Icc 0 1)) :
    |(Nat.card {ν : ι → ℤ // shiftedTag n θ ν ∈ s} : ℝ) - n ^ card ι * volume.real s| ≤
      card J * (2 * card κ * (n ^ (card κ - 1) * (2 * L + 2) ^ card ι)) := by
  classical
  choose F hF hcard using fun j ↦ exists_finset_index_mem_frontier_of_lipschitzOnWith n (hφ j)
  refine (abs_card_shiftedTag_mem_sub_le n hθ hs₁ hs₂ (Finset.univ.biUnion F)
    fun x hx ↦ ?_).trans ?_
  · obtain ⟨j, p, hp, rfl⟩ := Set.mem_iUnion.mp (hfr hx)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hF j p hp⟩
  · calc ((Finset.univ.biUnion F).card : ℝ) ≤ ∑ j, ((F j).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _j : J, 2 * card κ * (n ^ (card κ - 1) * (2 * (L : ℝ) + 2) ^ card ι) :=
          Finset.sum_le_sum fun j _ ↦ hcard j
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The Lipschitz principle, real variable.** Let `s` be bounded and measurable with
`x • s ⊆ y • s` for `0 < x ≤ y`, whose frontier is covered by the images of the frontier of the
unit cube of `ℝ^κ`, `card κ = card ι`, under finitely many Lipschitz maps. Then the number of
`ν : ι → ℤ` with `(ν + θ) / x ∈ s` is `x ^ card ι · vol s + O(x ^ (card ι - 1))` (the error-term
version of `tendsto_card_vadd_div_pow_atTop_volume'`): the integers by
`abs_card_shiftedTag_mem_sub_le_of_frontier_subset`, the real numbers by monotonicity. (Not in
NSW.) -/
-- blueprint: thm:lattice-translate-count-error
theorem _root_.isBigO_card_vadd_div_mem_sub (θ : ι → ℝ) {s : Set (ι → ℝ)} (hs₁ : IsBounded s)
    (hs₂ : MeasurableSet s) (hs₄ : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → x • s ⊆ y • s)
    {J κ : Type*} [Finite J] [Fintype κ] (hκ : card κ = card ι) {φ : J → (κ → ℝ) → ι → ℝ}
    {L : ℝ≥0} (hφ : ∀ j, LipschitzOnWith L (φ j) (Set.Icc 0 1))
    (hfr : frontier s ⊆ ⋃ j, φ j '' frontier (Set.Icc 0 1)) :
    (fun x : ℝ ↦ (Nat.card {ν : ι → ℤ // (fun i ↦ (ν i + θ i) / x) ∈ s} : ℝ) -
      x ^ card ι * volume.real s) =O[atTop] (fun x ↦ x ^ (card ι - 1)) := by
  have := Fintype.ofFinite J
  set cnt : ℝ → ℝ := fun x ↦ (Nat.card {ν : ι → ℤ // (fun i ↦ (ν i + θ i) / x) ∈ s} : ℝ)
    with hcnt
  set V := volume.real s with hV
  set C₀ : ℝ := card J * (2 * card κ * (2 * L + 2) ^ card ι) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hθ' : ∀ i, 0 < θ i - ⌈θ i⌉ + 1 ∧ θ i - ⌈θ i⌉ + 1 ≤ 1 := fun i ↦
    ⟨by linarith [Int.ceil_lt_add_one (θ i)], by linarith [Int.le_ceil (θ i)]⟩
  -- the error at the integers
  have hnat (m : ℕ) (hm : 0 < m) :
      |cnt m - (m : ℝ) ^ card ι * V| ≤ C₀ * (m : ℝ) ^ (card ι - 1) := by
    have : NeZero m := ⟨hm.ne'⟩
    have h := abs_card_shiftedTag_mem_sub_le_of_frontier_subset m hθ' hs₁ hs₂ hφ hfr
    have hc : cnt m =
        Nat.card {ν : ι → ℤ // shiftedTag m (fun i ↦ θ i - ⌈θ i⌉ + 1) ν ∈ s} := by
      simp only [hcnt]
      rw [card_vadd_div_mem_eq θ m s]
      rfl
    rw [hc]
    refine h.trans (le_of_eq ?_)
    rw [hC₀, hκ]
    ring
  have hmono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : cnt x ≤ cnt y :=
    Nat.cast_le.mpr (card_vadd_div_mem_mono θ hs₁ hs₄ hx hxy)
  refine Asymptotics.IsBigO.of_bound ((card ι * V + C₀) * 2 ^ (card ι - 1)) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  set m := ⌊x⌋₊ with hm
  have hm0 : 0 < m := Nat.floor_pos.mpr hx
  have hmx : (m : ℝ) ≤ x := Nat.floor_le hx0.le
  set y : ℝ := ((m + 1 : ℕ) : ℝ) with hy
  have hxy : x ≤ y := by rw [hy, Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one x).le
  have hy2 : y ≤ 2 * x := by rw [hy, Nat.cast_add, Nat.cast_one]; linarith
  have h1 := abs_sub_le_iff.mp (hnat m hm0)
  have h2 := abs_sub_le_iff.mp (hnat (m + 1) m.succ_pos)
  have hc1 : cnt m ≤ cnt x := hmono (Nat.cast_pos.mpr hm0) hmx
  have hc2 : cnt x ≤ cnt y := hmono hx0 hxy
  -- the differences of powers
  have hp1 : x ^ card ι - (m : ℝ) ^ card ι ≤ card ι * x ^ (card ι - 1) := by
    have h := abs_pow_sub_pow_le x (m : ℝ) (card ι)
    rw [abs_of_nonneg (sub_nonneg.mpr hmx), abs_of_pos hx0, Nat.abs_cast,
      max_eq_left hmx] at h
    have hxm : x - m ≤ 1 := by linarith [Nat.lt_floor_add_one x]
    calc x ^ card ι - (m : ℝ) ^ card ι ≤ |x ^ card ι - (m : ℝ) ^ card ι| := le_abs_self _
      _ ≤ (x - m) * card ι * x ^ (card ι - 1) := h
      _ = (x - m) * (card ι * x ^ (card ι - 1)) := by ring
      _ ≤ card ι * x ^ (card ι - 1) := mul_le_of_le_one_left (by positivity) hxm
  have hp2 : y ^ card ι - x ^ card ι ≤ card ι * y ^ (card ι - 1) := by
    have h := abs_pow_sub_pow_le y x (card ι)
    rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_pos (hx0.trans_le hxy), abs_of_pos hx0,
      max_eq_left hxy] at h
    have hyx : y - x ≤ 1 := by
      rw [hy, Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le hx0.le]
    calc y ^ card ι - x ^ card ι ≤ |y ^ card ι - x ^ card ι| := le_abs_self _
      _ ≤ (y - x) * card ι * y ^ (card ι - 1) := h
      _ = (y - x) * (card ι * y ^ (card ι - 1)) := by ring
      _ ≤ card ι * y ^ (card ι - 1) :=
          mul_le_of_le_one_left (by have := hx0.trans_le hxy; positivity) hyx
  have hp3 : y ^ (card ι - 1) ≤ 2 ^ (card ι - 1) * x ^ (card ι - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hx0.trans_le hxy).le hy2 _
  have hp4 : (m : ℝ) ^ (card ι - 1) ≤ x ^ (card ι - 1) := pow_le_pow_left₀ (Nat.cast_nonneg m) hmx _
  have hp5 : x ^ (card ι - 1) ≤ 2 ^ (card ι - 1) * x ^ (card ι - 1) :=
    le_mul_of_one_le_left (pow_nonneg hx0.le _) (one_le_pow₀ one_le_two)
  have hK : 0 ≤ card ι * V + C₀ := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0.le _), abs_sub_le_iff]
  constructor
  · calc cnt x - x ^ card ι * V
        ≤ (cnt y - y ^ card ι * V) + (y ^ card ι - x ^ card ι) * V := by nlinarith
      _ ≤ C₀ * y ^ (card ι - 1) + card ι * y ^ (card ι - 1) * V :=
          add_le_add h2.1 (mul_le_mul_of_nonneg_right hp2 hV0)
      _ = (card ι * V + C₀) * y ^ (card ι - 1) := by ring
      _ ≤ (card ι * V + C₀) * (2 ^ (card ι - 1) * x ^ (card ι - 1)) :=
          mul_le_mul_of_nonneg_left hp3 hK
      _ = (card ι * V + C₀) * 2 ^ (card ι - 1) * x ^ (card ι - 1) := by ring
  · calc x ^ card ι * V - cnt x
        ≤ (x ^ card ι - (m : ℝ) ^ card ι) * V + ((m : ℝ) ^ card ι * V - cnt m) := by
          nlinarith
      _ ≤ card ι * x ^ (card ι - 1) * V + C₀ * x ^ (card ι - 1) :=
          add_le_add (mul_le_mul_of_nonneg_right hp1 hV0) (h1.2.trans
            (mul_le_mul_of_nonneg_left hp4 hC₀0))
      _ = (card ι * V + C₀) * x ^ (card ι - 1) := by ring
      _ ≤ (card ι * V + C₀) * (2 ^ (card ι - 1) * x ^ (card ι - 1)) :=
          mul_le_mul_of_nonneg_left hp5 hK
      _ = (card ι * V + C₀) * 2 ^ (card ι - 1) * x ^ (card ι - 1) := by ring

end fintype

end BoxIntegral.unitPartition

namespace ZLattice.covolume

open Submodule MeasureTheory Module ZSpan Filter Fintype Pointwise Bornology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
variable {ι : Type*} [Fintype ι] (b : Basis ι ℤ L)

/-- **The error term for a translated lattice in a cone.** The version of
`ZLattice.covolume.tendsto_card_le_div_vadd''` with an error term: if moreover the frontier of
`{x ∈ X | F x ≤ 1}` is covered by the images of the frontier of the unit cube of `ℝ^κ`,
`card κ = card ι`, under finitely many Lipschitz maps, the number of points of `β + L` in
`{x ∈ X | F x ≤ c}` is `c` times the volume of the coordinates of `{x ∈ X | F x ≤ 1}` plus
`O(c ^ (1 - 1 / card ι))`. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count-error
theorem isBigO_card_le_sub_vadd'' [MeasurableSpace E] [BorelSpace E] [Nonempty ι] (β : E)
    {X : Set E} (hX : ∀ ⦃x⦄ ⦃r : ℝ⦄, x ∈ X → 0 < r → r • x ∈ X)
    {F : E → ℝ} (h₁ : ∀ x ⦃r : ℝ⦄, 0 ≤ r → F (r • x) = r ^ card ι * (F x))
    (h₂ : IsBounded {x ∈ X | F x ≤ 1}) (h₃ : MeasurableSet {x ∈ X | F x ≤ 1})
    {J κ : Type*} [Finite J] [Fintype κ] (hκ : card κ = card ι) {φ : J → (κ → ℝ) → E}
    {K : ℝ≥0} (hφ : ∀ j, LipschitzOnWith K (φ j) (Set.Icc 0 1))
    (h₄ : frontier {x ∈ X | F x ≤ 1} ⊆ ⋃ j, φ j '' frontier (Set.Icc 0 1)) :
    (fun c : ℝ ↦ (Nat.card ({x ∈ X | F x ≤ c} ∩ (β +ᵥ (L : Set E)) : Set E) : ℝ) -
      volume.real ((b.ofZLatticeBasis ℝ L).equivFun '' {x ∈ X | F x ≤ 1}) * c) =O[atTop]
        fun c ↦ c ^ (1 - (card ι : ℝ)⁻¹) := by
  set e := (b.ofZLatticeBasis ℝ L).equivFunL with he
  have hd : (0 : ℝ) < card ι := Nat.cast_pos.mpr card_pos
  have hd' : (card ι : ℝ) ≠ 0 := hd.ne'
  -- the frontier of the coordinates of `{x ∈ X | F x ≤ 1}`
  have hfr : frontier ((b.ofZLatticeBasis ℝ L).equivFun '' {x ∈ X | F x ≤ 1}) ⊆
      ⋃ j, (e ∘ φ j) '' frontier (Set.Icc 0 1) := by
    have : (b.ofZLatticeBasis ℝ L).equivFun '' {x ∈ X | F x ≤ 1} =
        e.toHomeomorph '' {x ∈ X | F x ≤ 1} := rfl
    rw [this, ← Homeomorph.image_frontier]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, p, hp, rfl⟩ := Set.mem_iUnion.mp (h₄ hx)
    exact Set.mem_iUnion.mpr ⟨j, p, hp, rfl⟩
  have hO := isBigO_card_vadd_div_mem_sub ((b.ofZLatticeBasis ℝ).equivFun β)
    (s := (b.ofZLatticeBasis ℝ L).equivFun '' {x ∈ X | F x ≤ 1}) ?_ ?_ (fun x y hx hy ↦ ?_) hκ
    (fun j ↦ (e.toContinuousLinearMap.lipschitzWith).comp_lipschitzOnWith (hφ j)) hfr
  · refine (hO.comp_tendsto (tendsto_rpow_atTop (inv_pos.mpr hd))).congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with c hc
      have aux : 0 < c ^ (card ι : ℝ)⁻¹ := Real.rpow_pos_of_pos hc _
      have hpow : (c ^ (card ι : ℝ)⁻¹) ^ card ι = c := by
        rw [← Real.rpow_natCast, Real.rpow_inv_rpow hc.le hd']
      have hset : {x ∈ X | F x ≤ c} = c ^ (card ι : ℝ)⁻¹ • {x ∈ X | F x ≤ 1} := by
        rw [smul_setOf_le_one hX h₁ aux, hpow]
      simp only [Function.comp_apply, hpow]
      rw [mul_comm c]
      congr 2
      exact (Nat.card_congr ((Equiv.subtypeEquivRight fun x ↦ by rw [hset]).trans
        (vaddEquiv b β _ aux))).symm
    · filter_upwards [eventually_gt_atTop 0] with c hc
      simp only [Function.comp_apply]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr
        card_ne_zero), Nat.cast_one, inv_mul_eq_div, sub_div, div_self hd', one_div]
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

/-- **The Lipschitz principle for translated lattices in a cone.** The version of
`ZLattice.covolume.tendsto_card_le_div_vadd'` with an error term: for a cone `X` and `F` homogeneous
of degree `d = finrank ℝ E` such that `{x ∈ X | F x ≤ 1}` is bounded, measurable, with frontier
covered by the images of the frontier of the unit cube of `ℝ^d` under finitely many Lipschitz
maps, the number of points of `β + L` in `{x ∈ X | F x ≤ c}` is
`c · volume {x ∈ X | F x ≤ 1} / covolume L + O(c ^ (1 - 1 / d))`. (Not in NSW.) -/
-- blueprint: thm:lattice-translate-count-error
theorem isBigO_card_le_sub_vadd' [Nontrivial E] (β : E) {X : Set E} {F : E → ℝ}
    (hX : ∀ ⦃x⦄ ⦃r : ℝ⦄, x ∈ X → 0 < r → r • x ∈ X)
    (h₁ : ∀ x ⦃r : ℝ⦄, 0 ≤ r → F (r • x) = r ^ finrank ℝ E * (F x))
    (h₂ : IsBounded {x ∈ X | F x ≤ 1}) (h₃ : MeasurableSet {x ∈ X | F x ≤ 1})
    {J κ : Type*} [Finite J] [Fintype κ] (hκ : card κ = finrank ℝ E) {φ : J → (κ → ℝ) → E}
    {K : ℝ≥0} (hφ : ∀ j, LipschitzOnWith K (φ j) (Set.Icc 0 1))
    (h₄ : frontier {x ∈ X | F x ≤ 1} ⊆ ⋃ j, φ j '' frontier (Set.Icc 0 1)) :
    (fun c : ℝ ↦ (Nat.card ({x ∈ X | F x ≤ c} ∩ (β +ᵥ (L : Set E)) : Set E) : ℝ) -
      volume.real {x ∈ X | F x ≤ 1} / covolume L * c) =O[atTop]
        fun c ↦ c ^ (1 - (finrank ℝ E : ℝ)⁻¹) := by
  let b := Module.Free.chooseBasis ℤ L
  have hrank : card (Module.Free.ChooseBasisIndex ℤ L) = finrank ℝ E := by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L]
  have : Nontrivial L := nontrivial_of_finrank_pos <| (ZLattice.rank ℝ L).symm ▸ finrank_pos
  have h := isBigO_card_le_sub_vadd'' b β hX (by rwa [hrank]) h₂ h₃ (hκ.trans hrank.symm) hφ h₄
  rw [hrank] at h
  have hvol : volume.real ((b.ofZLatticeBasis ℝ L).equivFun '' {x ∈ X | F x ≤ 1}) =
      volume.real {x ∈ X | F x ≤ 1} / covolume L := by
    simp only [measureReal_def]
    rw [volume_image_eq_volume_div_covolume' L b h₃.nullMeasurableSet, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (covolume_pos L volume).le]
  rwa [hvol] at h

end InnerProductSpace

end ZLattice.covolume
