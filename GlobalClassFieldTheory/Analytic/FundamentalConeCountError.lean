/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.FundamentalConeCount
public import GlobalClassFieldTheory.Analytic.LatticeCountError
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Translated lattices in the fundamental cone: the error term

The part `normLeOne K` of norm `≤ 1` of Mathlib's fundamental cone in the mixed space
`ℝ^{r₁} × ℂ^{r₂}` of a number field `K` has a Lipschitz parametrisable frontier: it is covered by
the images of the frontier of the unit cube of `ℝ^n`, `n = [K : ℚ]`, under finitely many smooth
maps. So the number of points of a translated lattice in an orthant of the fundamental cone, of norm
`≤ T`, is `T · vol(normLeOne K ∩ orthant) / covolume + O(T ^ (1 - 1 / n))`.

## Main definitions

* `NumberField.mixedEmbedding.fundamentalCone.normLeOneParam`: the map
  `x ↦ x w₀ • expMapBasis (x with x w₀ := 0)` of `realSpace K`, which maps the unit cube onto the
  norms `normAtAllPlaces '' normLeOne K` (up to the frontier).
* `NumberField.mixedEmbedding.fundamentalCone.mixedParam`: its lift to the mixed space, with
  prescribed signs at the real places and angles at the complex places.

## Main statements

* `NumberField.mixedEmbedding.fundamentalCone.frontier_normLeOne_subset`: the frontier of
  `normLeOne K` lies over the image of the frontier of the unit cube under `normLeOneParam`.
* `NumberField.mixedEmbedding.fundamentalCone.frontier_normLeOne_inter_realOrthant_subset`: the
  frontier of `normLeOne K ∩ realOrthant S ε` is covered by the images of the frontier of the unit
  cube of `ℝ^{InfinitePlace K ⊕ {w // IsComplex w}}` under the maps `mixedParam η`.
* `NumberField.mixedEmbedding.fundamentalCone.exists_lipschitzOnWith_mixedParam`: these maps are
  Lipschitz on the unit cube.
* `NumberField.mixedEmbedding.isBigO_card_le_sub_vadd_realOrthant`: the error term for the points
  of a translated lattice in an orthant of the fundamental cone.

## Implementation notes

This file formalises the node `thm:fundamental-cone-count-error` of blueprint chapter
`chap:analytic` (sequenced last: no node of chapters 8–10 depends on it). Mathlib proves that the
frontier of `normLeOne K` has volume zero by squeezing it between
`normAtAllPlaces ⁻¹' (expMapBasis '' interior (paramSet K))` (open) and
`normAtAllPlaces ⁻¹' (compactSet K)` (closed), with
`compactSet K = expMapBasis '' closure (paramSet K) ∪ {0}`. So the frontier lies over
`expMapBasis '' frontier (paramSet K) ∪ {0}`, which `normLeOneParam` covers by the image of the
frontier of the unit cube (reparametrise the coordinate `x w₀ ∈ (-∞, 0]` of
`paramSet K` by `exp (x w₀) ∈ (0, 1]`, using `expMapBasis_apply''`); the fibres of
`normAtAllPlaces` are parametrised by the signs at the real places and the angles at the complex
places. The orthants add nothing: the closure of `normLeOne K` meets a coordinate hyperplane
`x_w = 0` only at `0`. All maps are smooth, hence Lipschitz on the compact convex unit cube
(`ContDiffOn.exists_lipschitzOnWith`), and `ZLattice.covolume.isBigO_card_le_sub_vadd'` applies in
the Euclidean mixed space. This is Mathlib-shaped infrastructure for the continuation of ray class
`L`-series, recorded in `dashboard/upstream-suggestions.md`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.2), (9.1.3)
  (statements only; the analytic theory, and this lattice-point count, are not in NSW)

## Tags

fundamental cone, mixed space, lattice points, error term, Lipschitz principle
-/

@[expose] public noncomputable section

open scoped Topology NNReal
open Filter MeasureTheory Fintype

/-- **The frontier of the unit cube.** A point of `ℝ^κ` lies in the frontier of the unit cube iff
it lies in the cube and has a coordinate equal to `0` or `1`. (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count-error
theorem mem_frontier_Icc_zero_one_iff {κ : Type*} [Finite κ] {p : κ → ℝ} :
    p ∈ frontier (Set.Icc (0 : κ → ℝ) 1) ↔ p ∈ Set.Icc (0 : κ → ℝ) 1 ∧ ∃ k, p k = 0 ∨ p k = 1 := by
  rw [frontier, isClosed_Icc.closure_eq, ← Set.pi_univ_Icc, interior_pi_set Set.finite_univ,
    Set.mem_sdiff]
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Pi.zero_apply, Pi.one_apply, interior_Icc,
    not_forall, Set.mem_Icc, Set.mem_Ioo]
  refine and_congr_right fun hp ↦ exists_congr fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · by_contra h
    rw [not_or] at h
    exact hk ⟨lt_of_le_of_ne (hp k).1 (Ne.symm h.1), lt_of_le_of_ne (hp k).2 h.2⟩
  · rintro ⟨h0, h1⟩
    rcases hk with hk | hk <;> linarith

namespace NumberField.mixedEmbedding.fundamentalCone

open NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- The parametrisation `x ↦ x w₀ • expMapBasis (x with x w₀ := 0)` of
`normAtAllPlaces '' normLeOne K` by the unit cube of `realSpace K`: the coordinate `x w₀ ∈ (0, 1]`
replaces the coordinate `log (x w₀) ∈ (-∞, 0]` of `paramSet K` (`expMapBasis_apply''`). (Not in
NSW.) -/
-- blueprint: thm:fundamental-cone-count-error
def normLeOneParam (x : realSpace K) : realSpace K :=
  x w₀ • expMapBasis (Function.update x w₀ 0)

open scoped Classical in
/-- `normLeOneParam` is smooth. (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count-error
theorem contDiff_normLeOneParam {n : WithTop ℕ∞} :
    ContDiff ℝ n (normLeOneParam : realSpace K → realSpace K) := by
  have h1 : ContDiff ℝ n (fun x : realSpace K ↦ Function.update x w₀ (0 : ℝ)) := by
    refine contDiff_pi.mpr fun w ↦ ?_
    by_cases hw : w = w₀
    · subst hw
      simp only [Function.update_self]
      exact contDiff_const
    · simp only [Function.update_of_ne hw]
      exact contDiff_apply ℝ (fun _ ↦ ℝ) w
  have h2 : ContDiff ℝ n (fun x : realSpace K ↦ expMapBasis x) := by
    simp_rw [expMapBasis_apply]
    refine contDiff_pi.mpr fun w ↦ ?_
    simp_rw [expMap_apply]
    exact (contDiff_const.mul ((contDiff_apply ℝ (fun _ ↦ ℝ) w).comp
      (completeBasis K).equivFunL.symm.contDiff)).exp
  exact (contDiff_apply ℝ (fun _ ↦ ℝ) w₀).smul (h2.comp h1)

open scoped Classical in
/-- **The frontier of `normLeOne K`.** It lies over the image of the frontier of the unit cube of
`realSpace K` under `normLeOneParam`: by Mathlib's proof that it has volume zero, it lies over
`expMapBasis '' (closure (paramSet K) ∖ interior (paramSet K)) ∪ {0}`. (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count-error
theorem frontier_normLeOne_subset :
    frontier (normLeOne K) ⊆
      normAtAllPlaces ⁻¹' (normLeOneParam '' frontier (Set.Icc (0 : realSpace K) 1)) := by
  intro y hy
  have hcl := closure_normLeOne_subset K hy.1
  have hint : normAtAllPlaces y ∉ expMapBasis '' interior (paramSet K) := fun h ↦
    hy.2 (subset_interior_normLeOne K h)
  rw [Set.mem_preimage, compactSet_eq_union] at hcl
  rw [Set.mem_preimage]
  rcases hcl with ⟨x, hx, hxy⟩ | h0
  · -- `normAtAllPlaces y = expMapBasis x`, `x` in the closure, not the interior, of `paramSet K`
    have hxi : x ∉ interior (paramSet K) := fun h ↦ hint ⟨x, h, hxy⟩
    rw [closure_paramSet, Set.mem_univ_pi] at hx
    rw [interior_paramSet, Set.mem_univ_pi, not_forall] at hxi
    obtain ⟨w, hw⟩ := hxi
    have hx₀ : x w₀ ≤ 0 := by simpa using hx w₀
    have hxw (v : InfinitePlace K) (hv : v ≠ w₀) : x v ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [hv] using hx v
    refine ⟨Function.update x w₀ (Real.exp (x w₀)), mem_frontier_Icc_zero_one_iff.mpr
      ⟨⟨fun v ↦ ?_, fun v ↦ ?_⟩, w, ?_⟩, ?_⟩
    · by_cases hv : v = w₀
      · subst hv
        simpa using (Real.exp_pos _).le
      · simpa [hv] using (hxw v hv).1
    · by_cases hv : v = w₀
      · subst hv
        simpa using hx₀
      · simpa [hv] using (hxw v hv).2
    · by_cases hv : w = w₀
      · subst hv
        have : x w₀ = 0 := le_antisymm hx₀ (not_lt.mp (by simpa using hw))
        right
        simp [this]
      · have h := hxw w hv
        simp only [hv, ite_false, Set.mem_Ioo, not_and_or, not_lt] at hw
        simp only [Function.update_of_ne hv]
        rcases hw with hw | hw
        · exact Or.inl (le_antisymm hw h.1)
        · exact Or.inr (le_antisymm h.2 hw)
    · rw [← hxy, expMapBasis_apply'' x, normLeOneParam, Function.update_self,
        Function.update_idem]
      congr 2
      ext v
      by_cases hv : v = w₀
      · subst hv
        simp
      · simp [hv]
  · rw [Set.mem_singleton_iff] at h0
    refine ⟨0, mem_frontier_Icc_zero_one_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, w₀, Or.inl rfl⟩, ?_⟩
    rw [h0, normLeOneParam, Pi.zero_apply, zero_smul]

/-- The lift of `normLeOneParam` to the mixed space: the norms are given by `normLeOneParam` on the
coordinates of `realSpace K`, the signs at the real places by `η`, and the arguments at the complex
places by the remaining coordinates (`p ↦ e^{(2π p - π) i}`). (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count-error
def mixedParam (η : {w : InfinitePlace K // w.IsReal} → Bool)
    (p : InfinitePlace K ⊕ {w : InfinitePlace K // w.IsComplex} → ℝ) : mixedSpace K :=
  (fun w ↦ (if η w then 1 else -1) * normLeOneParam (fun v ↦ p (Sum.inl v)) w.val,
    fun w ↦ (normLeOneParam (fun v ↦ p (Sum.inl v)) w.val : ℂ) *
      Complex.exp ((2 * Real.pi * p (Sum.inr w) - Real.pi : ℝ) * Complex.I))

open scoped Classical in
/-- `mixedParam η` is smooth. (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count-error
theorem contDiff_mixedParam {n : WithTop ℕ∞} (η : {w : InfinitePlace K // w.IsReal} → Bool) :
    ContDiff ℝ n (mixedParam η) := by
  have hinl : ContDiff ℝ n (fun p : InfinitePlace K ⊕ {w : InfinitePlace K // w.IsComplex} → ℝ ↦
      normLeOneParam (fun v ↦ p (Sum.inl v))) :=
    contDiff_normLeOneParam.comp (contDiff_pi.mpr fun v ↦ contDiff_apply ℝ (fun _ ↦ ℝ) _)
  refine ContDiff.prodMk (contDiff_pi.mpr fun w ↦ ?_) (contDiff_pi.mpr fun w ↦ ?_)
  · exact contDiff_const.mul ((contDiff_apply ℝ (fun _ ↦ ℝ) w.val).comp hinl)
  · refine ContDiff.mul ?_ ?_
    · exact Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ (fun _ ↦ ℝ) w.val).comp hinl)
    · refine (Complex.contDiff_exp (𝕜 := ℝ)).comp ?_
      refine ContDiff.mul (Complex.ofRealCLM.contDiff.comp ?_) contDiff_const
      exact (contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℝ) _)).sub contDiff_const

open scoped Classical in
/-- The maps `mixedParam η` are Lipschitz on the unit cube, with a common constant: they are
smooth and the cube is compact and convex. (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count-error
theorem exists_lipschitzOnWith_mixedParam :
    ∃ L : ℝ≥0, ∀ η : {w : InfinitePlace K // w.IsReal} → Bool,
      LipschitzOnWith L (mixedParam η) (Set.Icc 0 1) := by
  choose L hL using fun η : {w : InfinitePlace K // w.IsReal} → Bool ↦
    ((contDiff_mixedParam (n := 1) η).contDiffOn).exists_lipschitzOnWith one_ne_zero
      (convex_Icc 0 1) isCompact_Icc
  exact ⟨∑ η, L η, fun η ↦ (hL η).weaken
    (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ η))⟩

/-- The points of the mixed space over the image of the frontier of the unit cube under
`normLeOneParam` are images of the frontier of the unit cube of
`ℝ^{InfinitePlace K ⊕ {w // IsComplex w}}` under the maps `mixedParam η`: take for `η` the signs at
the real places and for the extra coordinates the arguments at the complex places. (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count-error
theorem preimage_normLeOneParam_subset :
    normAtAllPlaces ⁻¹' (normLeOneParam '' frontier (Set.Icc (0 : realSpace K) 1)) ⊆
      ⋃ η, mixedParam η '' frontier (Set.Icc 0 1) := by
  rintro y ⟨x, hx, hxy⟩
  obtain ⟨⟨hx0, hx1⟩, k, hk⟩ := mem_frontier_Icc_zero_one_iff.mp hx
  have hpi : 0 < Real.pi := Real.pi_pos
  -- the angles at the complex places, in `(0, 1]`
  let θ : {w : InfinitePlace K // w.IsComplex} → ℝ := fun w ↦
    ((y.2 w).arg + Real.pi) / (2 * Real.pi)
  have hθ (w) : 0 ≤ θ w ∧ θ w ≤ 1 := by
    have h1 := Complex.neg_pi_lt_arg (y.2 w)
    have h2 := Complex.arg_le_pi (y.2 w)
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · rw [div_le_one (by positivity)]
      linarith
  refine Set.mem_iUnion.mpr ⟨fun w ↦ decide (0 ≤ y.1 w), Sum.elim x θ,
    mem_frontier_Icc_zero_one_iff.mpr ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, Sum.inl k, hk⟩, ?_⟩
  · cases j with
    | inl v => exact hx0 v
    | inr w => exact (hθ w).1
  · cases j with
    | inl v => exact hx1 v
    | inr w => exact (hθ w).2
  · have hnorm (v : InfinitePlace K) : normLeOneParam x v = normAtPlace v y := by
      rw [hxy, normAtAllPlaces_apply]
    ext w
    · simp only [mixedParam, Sum.elim_inl]
      rw [show (fun v ↦ x v) = x from rfl, hnorm, normAtPlace_apply_of_isReal w.prop,
        Real.norm_eq_abs]
      by_cases h : 0 ≤ y.1 w
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (not_le.mp h)]
    · simp only [mixedParam, Sum.elim_inl, Sum.elim_inr]
      rw [show (fun v ↦ x v) = x from rfl, hnorm, normAtPlace_apply_of_isComplex w.prop]
      have : (2 * Real.pi * θ w - Real.pi : ℝ) = (y.2 w).arg := by
        simp only [θ]
        field_simp
        ring
      rw [this, Complex.norm_mul_exp_arg_mul_I]

/-- The closure of `normLeOne K` meets the coordinate hyperplane `x_w = 0` of a real place only at
`0`: the norms at all places of a nonzero point of the closure are positive. (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count-error
theorem eq_zero_of_mem_closure_normLeOne {y : mixedSpace K} (hy : y ∈ closure (normLeOne K))
    {w : {w : InfinitePlace K // w.IsReal}} (hw : y.1 w = 0) : y = 0 := by
  have hcl := closure_normLeOne_subset K hy
  rw [Set.mem_preimage, compactSet_eq_union] at hcl
  rcases hcl with ⟨x, -, hxy⟩ | h0
  · have h := congrFun hxy w.val
    rw [normAtAllPlaces_apply, normAtPlace_apply_of_isReal w.prop, hw, norm_zero] at h
    exact absurd h (expMapBasis_pos x w.val).ne'
  · rw [Set.mem_singleton_iff] at h0
    exact forall_normAtPlace_eq_zero_iff.mp fun v ↦ congrFun h0 v

/-- **The frontier of `normLeOne K ∩ realOrthant S ε`** is covered by the images of the frontier of
the unit cube of `ℝ^{InfinitePlace K ⊕ {w // IsComplex w}}` under the maps `mixedParam η`: the
frontier of the orthant lies in the coordinate hyperplanes of the real places in `S`, which meet
the closure of `normLeOne K` only at `0 = normLeOneParam 0`. (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count-error
theorem frontier_normLeOne_inter_realOrthant_subset (S : Finset {w : InfinitePlace K // w.IsReal})
    (ε : S → Bool) :
    frontier (normLeOne K ∩ realOrthant S ε) ⊆ ⋃ η, mixedParam η '' frontier (Set.Icc 0 1) := by
  refine (frontier_inter_subset _ _).trans (Set.union_subset ?_ ?_)
  · exact Set.inter_subset_left.trans (frontier_normLeOne_subset.trans
      preimage_normLeOneParam_subset)
  · rintro y ⟨hy, hyo⟩
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (frontier_realOrthant_subset ε hyo)
    rw [eq_zero_of_mem_closure_normLeOne hy hw]
    refine preimage_normLeOneParam_subset ⟨0, mem_frontier_Icc_zero_one_iff.mpr
      ⟨⟨le_rfl, zero_le_one⟩, w₀, Or.inl rfl⟩, ?_⟩
    ext v
    simp [normLeOneParam]

end NumberField.mixedEmbedding.fundamentalCone

namespace NumberField.mixedEmbedding

open euclidean fundamentalCone NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K] {S : Finset {w : InfinitePlace K // w.IsReal}}

open scoped Classical Pointwise in
/-- **Translated lattices in an orthant of the fundamental cone: the error term.** The number of
points of a translate `β + Λ` of a lattice of the mixed space in the part of norm `≤ T` of the
fundamental cone cut out by an orthant is
`T · volume (normLeOne K ∩ realOrthant S ε) / covolume Λ + O(T ^ (1 - 1 / [K : ℚ]))` (the
error-term version of `tendsto_card_le_div_vadd_realOrthant`;
`ZLattice.covolume.isBigO_card_le_sub_vadd'` in the Euclidean mixed space, the frontier being
covered by the images of the frontier of the unit cube under the maps `mixedParam η`). (Not in
NSW.) -/
-- blueprint: thm:fundamental-cone-count-error
theorem isBigO_card_le_sub_vadd_realOrthant (Λ : Submodule ℤ (mixedSpace K))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (β : mixedSpace K) (ε : S → Bool) :
    (fun T : ℝ ↦ (Nat.card ({x ∈ fundamentalCone K ∩ realOrthant S ε |
      mixedEmbedding.norm x ≤ T} ∩ (β +ᵥ (Λ : Set (mixedSpace K))) : Set (mixedSpace K)) : ℝ) -
      volume.real (normLeOne K ∩ realOrthant S ε) / ZLattice.covolume Λ * T) =O[atTop]
      fun T ↦ T ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  let Λ' := ZLattice.comap ℝ Λ (toMixed K).toLinearMap
  have hset : {x | x ∈ toMixed K ⁻¹' (fundamentalCone K ∩ realOrthant S ε) ∧
      mixedEmbedding.norm (toMixed K x) ≤ 1} = toMixed K ⁻¹' (normLeOne K ∩ realOrthant S ε) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff]
    tauto
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_mixedParam (K := K)
  have hκ : card (InfinitePlace K ⊕ {w : InfinitePlace K // w.IsComplex}) =
      Module.finrank ℝ (euclidean.mixedSpace K) := by
    rw [card_sum, card_eq_nrRealPlaces_add_nrComplexPlaces, euclidean.finrank,
      ← card_add_two_mul_card_eq_rank]
    simp only [nrComplexPlaces]
    ring
  have := ZLattice.covolume.isBigO_card_le_sub_vadd' Λ' ((toMixed K).symm β)
    (X := toMixed K ⁻¹' (fundamentalCone K ∩ realOrthant S ε))
    (F := fun x ↦ mixedEmbedding.norm (toMixed K x)) (fun x r hx hr ↦ ?_) (fun x r hr ↦ ?_) ?_ ?_
    hκ (φ := fun η ↦ (toMixed K).symm ∘ mixedParam η)
    (fun η ↦ ((toMixed K).symm.toContinuousLinearMap.lipschitzWith).comp_lipschitzOnWith (hL η))
    ?_
  · rw [euclidean.finrank] at this
    convert this using 2 with T
    congr 2
    · refine Nat.card_congr ((toMixed K).toEquiv.subtypeEquiv fun x ↦ ?_).symm
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Λ', ZLattice.coe_comap,
        LinearEquiv.coe_toEquiv, ContinuousLinearEquiv.coe_toLinearEquiv,
        LinearEquiv.coe_toLinearMap, map_add, map_neg, ContinuousLinearEquiv.apply_symm_apply]
    · rw [hset, measureReal_def, measureReal_def, (volumePreserving_toMixed K).measure_preimage
        ((measurableSet_normLeOne K).inter (measurableSet_realOrthant ε)).nullMeasurableSet,
        ZLattice.covolume_comap _ _ _ (volumePreserving_toMixed K)]
  · rw [Set.mem_preimage, map_smul]
    exact ⟨smul_mem_of_mem hx.1 hr.ne', smul_mem_realOrthant hx.2 hr⟩
  · rw [map_smul, mixedEmbedding.norm_smul, euclidean.finrank, abs_of_nonneg hr]
  · rw [hset]
    exact (toMixed K).antilipschitzWith.isBounded_preimage
      ((isBounded_normLeOne K).subset Set.inter_subset_left)
  · rw [hset]
    exact (toMixed K).continuous.measurable
      ((measurableSet_normLeOne K).inter (measurableSet_realOrthant ε))
  · rw [hset, ← (toMixed K).coe_toHomeomorph, ← Homeomorph.preimage_frontier,
      (toMixed K).coe_toHomeomorph]
    intro x hx
    obtain ⟨η, p, hp, hpx⟩ := Set.mem_iUnion.mp (frontier_normLeOne_inter_realOrthant_subset S ε hx)
    refine Set.mem_iUnion.mpr ⟨η, p, hp, ?_⟩
    rw [Function.comp_apply, hpx, ContinuousLinearEquiv.symm_apply_apply]

end NumberField.mixedEmbedding
