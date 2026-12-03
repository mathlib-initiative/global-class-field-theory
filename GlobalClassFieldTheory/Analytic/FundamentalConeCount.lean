/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.LatticeCount
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne

/-!
# Translated lattices in the orthants of the fundamental cone

For a number field `K`, Mathlib counts the points of the lattice of an ideal in the part of norm
`≤ T` of the fundamental cone of the mixed space `ℝ^{r₁} × ℂ^{r₂}`
(`NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop`). This file counts the points of a
translate of a lattice in the part of the fundamental cone cut out by prescribed signs at some real
places, and the generators of principal ideals subject to a unit-invariant condition.

## Main definitions

* `NumberField.mixedEmbedding.realOrthant S ε`: the points of the mixed space whose real coordinates
  at the places `w ∈ S` have the signs `ε w`.

## Main statements

* `NumberField.mixedEmbedding.tendsto_card_le_div_vadd_realOrthant`: the number of points of a
  translate `β + Λ` of a lattice of the mixed space in the fundamental cone, in an orthant and of
  norm `≤ T`, is asymptotic to `vol(normLeOne ∩ orthant) T / covolume Λ`.
* `NumberField.mixedEmbedding.sum_volume_real_inter_realOrthant`: the orthants partition the mixed
  space.
* `NumberField.mixedEmbedding.fundamentalCone.card_isPrincipal_dvd_norm_le_and`: the version of
  `card_isPrincipal_dvd_norm_le` counting only the principal ideals with a generator satisfying a
  condition invariant under the units.

## Implementation notes

This file formalises the node `thm:fundamental-cone-count` of blueprint chapter `chap:analytic`
(sequenced last: no node of chapters 8–10 depends on it). The count of a translate is
`ZLattice.covolume.tendsto_card_le_div_vadd'`, applied, as Mathlib does for an ideal lattice, in
the Euclidean mixed space (`NumberField.mixedEmbedding.euclidean.toMixed`). An orthant is a cone,
and its frontier lies in finitely many coordinate hyperplanes, of volume zero; so
`normLeOne K ∩ realOrthant S ε` is bounded with null frontier (`volume_frontier_normLeOne`). The
count of generators restricts Mathlib's `integerSetEquiv` (the elements of `integerSet K` are the
generators of the nonzero principal ideals, up to the torsion) to a unit-invariant condition. This
is Mathlib-shaped infrastructure for the counting of the ideals of a ray class
(`NumberField.RayClassGroup.tendsto_card_ofIdeal_eq_div`), recorded in
`dashboard/upstream-suggestions.md`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.2), (9.1.3)
  (statements only; the analytic theory, and this lattice-point count, are not in NSW)

## Tags

fundamental cone, mixed space, orthant, lattice points, principal ideals
-/

@[expose] public noncomputable section

open scoped Topology
open Filter MeasureTheory

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K]

/-- The orthant of the mixed space cut out by prescribed signs `ε` of the real coordinates at the
real places in a finite set `S`: `x` lies in it iff, for `w ∈ S`, `x_w > 0 ↔ ε w`. (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count
def realOrthant (S : Finset {w : InfinitePlace K // w.IsReal}) (ε : S → Bool) :
    Set (mixedSpace K) :=
  {x | ∀ w : S, (0 < x.1 w.val ↔ ε w = true)}

variable {S : Finset {w : InfinitePlace K // w.IsReal}}

/-- Membership in `realOrthant`. (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count
theorem mem_realOrthant {ε : S → Bool} {x : mixedSpace K} :
    x ∈ realOrthant S ε ↔ ∀ w : S, (0 < x.1 w.val ↔ ε w = true) := Iff.rfl

/-- An orthant is a cone. (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count
theorem smul_mem_realOrthant {ε : S → Bool} {x : mixedSpace K} (hx : x ∈ realOrthant S ε) {r : ℝ}
    (hr : 0 < r) : r • x ∈ realOrthant S ε := fun w ↦ by
  rw [← hx w, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hr]

/-- An orthant is measurable. (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count
theorem measurableSet_realOrthant (ε : S → Bool) : MeasurableSet (realOrthant S ε) := by
  classical
  have : realOrthant S ε = ⋂ w : S, {x : mixedSpace K | 0 < x.1 w.val ↔ ε w = true} := by
    ext; simp [mem_realOrthant]
  rw [this]
  refine MeasurableSet.iInter fun w ↦ ?_
  have hm : MeasurableSet {x : mixedSpace K | 0 < x.1 w.val} :=
    measurableSet_lt measurable_const ((measurable_pi_apply _).comp measurable_fst)
  cases h : ε w
  · convert hm.compl using 1
    ext
    simp
  · simpa using hm

/-- Every point of the mixed space lies in exactly one orthant. (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count
theorem existsUnique_mem_realOrthant (x : mixedSpace K) :
    ∃! ε : S → Bool, x ∈ realOrthant S ε := by
  refine ⟨fun w ↦ decide (0 < x.1 w.val), fun w ↦ by simp, fun ε hε ↦ funext fun w ↦ ?_⟩
  have := hε w
  cases h : ε w <;> simp_all

/-- The frontier of an orthant lies in the union of the coordinate hyperplanes `x_w = 0`, `w ∈ S`:
it lies between a closed superset and an open subset of the orthant. (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count
theorem frontier_realOrthant_subset (ε : S → Bool) :
    frontier (realOrthant S ε) ⊆ ⋃ w : S, {x : mixedSpace K | x.1 w.val = 0} := by
  -- a closed superset and an open subset of the orthant
  let C : Set (mixedSpace K) := ⋂ w : S, {x | if ε w then 0 ≤ x.1 w.val else x.1 w.val ≤ 0}
  let O : Set (mixedSpace K) := ⋂ w : S, {x | if ε w then 0 < x.1 w.val else x.1 w.val < 0}
  have hcont : ∀ w : {w : InfinitePlace K // w.IsReal}, Continuous fun x : mixedSpace K ↦ x.1 w :=
    fun w ↦ (continuous_apply w).comp continuous_fst
  have hC : IsClosed C := isClosed_iInter fun w ↦ by
    split_ifs
    · exact isClosed_le continuous_const (hcont _)
    · exact isClosed_le (hcont _) continuous_const
  have hO : IsOpen O := isOpen_iInter_of_finite fun w ↦ by
    split_ifs
    · exact isOpen_lt continuous_const (hcont _)
    · exact isOpen_lt (hcont _) continuous_const
  have hCO : realOrthant S ε ⊆ C := fun x hx ↦ Set.mem_iInter.mpr fun w ↦ by
    have := hx w
    split_ifs with h
    · exact (this.mpr h).le
    · exact not_lt.mp fun h' ↦ h (this.mp h')
  have hOO : O ⊆ realOrthant S ε := fun x hx w ↦ by
    have := Set.mem_iInter.mp hx w
    split_ifs at this with h
    · exact ⟨fun _ ↦ h, fun _ ↦ this⟩
    · exact ⟨fun h' ↦ absurd h' (not_lt.mpr this.le), fun h' ↦ absurd h' h⟩
  intro x hx
  rw [frontier] at hx
  have hxC : x ∈ C := closure_minimal hCO hC hx.1
  have hxO : x ∉ O := fun h ↦ hx.2 (interior_maximal hOO hO h)
  simp only [O, Set.mem_iInter, not_forall] at hxO
  obtain ⟨w, hw⟩ := hxO
  refine Set.mem_iUnion.mpr ⟨w, ?_⟩
  have := Set.mem_iInter.mp hxC w
  simp only [Set.mem_ofPred_eq] at this hw ⊢
  split_ifs at this hw
  · exact (le_antisymm (not_lt.mp hw) this)
  · exact le_antisymm this (not_lt.mp hw)

variable [NumberField K]

open scoped Classical in
/-- The frontier of an orthant has volume zero: it lies in finitely many coordinate hyperplanes,
proper subspaces of the mixed space. (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count
theorem volume_frontier_realOrthant (ε : S → Bool) : volume (frontier (realOrthant S ε)) = 0 := by
  classical
  refine measure_mono_null (frontier_realOrthant_subset ε) (measure_iUnion_null fun w ↦ ?_)
  -- `{x | x_w = 0}` is a proper subspace of the mixed space
  let f : mixedSpace K →ₗ[ℝ] ℝ := (LinearMap.proj w.val).comp (LinearMap.fst ℝ _ _)
  have hf : {x : mixedSpace K | x.1 w.val = 0} = (LinearMap.ker f : Set (mixedSpace K)) := by
    ext; simp [f]
  rw [hf]
  refine Measure.addHaar_submodule _ _ fun h ↦ ?_
  have h1 := h ▸ Submodule.mem_top (x := ((Pi.single w.val 1, 0) : mixedSpace K))
  simp [f] at h1

open scoped Classical in
/-- The orthants partition the mixed space: the volume of a measurable set of finite volume is the
sum of the volumes of its parts in the orthants. (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count
theorem sum_volume_real_inter_realOrthant (S : Finset {w : InfinitePlace K // w.IsReal})
    {A : Set (mixedSpace K)} (hA : MeasurableSet A) (hA' : volume A ≠ ⊤) :
    ∑ ε : S → Bool, volume.real (A ∩ realOrthant S ε) = volume.real A := by
  rw [← measureReal_biUnion_finset (fun ε _ ε' _ h ↦ ?_)
    (fun ε _ ↦ hA.inter (measurableSet_realOrthant ε))
    (fun ε _ ↦ (measure_mono Set.inter_subset_left).trans_lt hA'.lt_top |>.ne)]
  · congr 1
    ext x
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx,
      fun hx ↦ ⟨_, hx, (existsUnique_mem_realOrthant x).exists.choose_spec⟩⟩
  · refine Set.disjoint_left.mpr fun x hx hx' ↦ h ?_
    exact (existsUnique_mem_realOrthant x).unique hx.2 hx'.2

open euclidean fundamentalCone in
open scoped Classical Pointwise in
/-- **Translated lattices in an orthant of the fundamental cone.** The number of points of a
translate `β + Λ` of a lattice of the mixed space in the part of norm `≤ T` of the fundamental cone
cut out by an orthant, divided by `T`, tends to
`volume (normLeOne K ∩ realOrthant S ε) / covolume Λ`
(`ZLattice.covolume.tendsto_card_le_div_vadd'` in the Euclidean mixed space, as in
`NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop`). (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count
theorem tendsto_card_le_div_vadd_realOrthant (Λ : Submodule ℤ (mixedSpace K))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (β : mixedSpace K) (ε : S → Bool) :
    Tendsto (fun T : ℝ ↦ (Nat.card ({x ∈ fundamentalCone K ∩ realOrthant S ε |
      mixedEmbedding.norm x ≤ T} ∩ (β +ᵥ (Λ : Set (mixedSpace K))) : Set (mixedSpace K)) : ℝ) / T)
      atTop (𝓝 (volume.real (normLeOne K ∩ realOrthant S ε) / ZLattice.covolume Λ)) := by
  classical
  let Λ' := ZLattice.comap ℝ Λ (toMixed K).toLinearMap
  have hset : {x | x ∈ toMixed K ⁻¹' (fundamentalCone K ∩ realOrthant S ε) ∧
      mixedEmbedding.norm (toMixed K x) ≤ 1} = toMixed K ⁻¹' (normLeOne K ∩ realOrthant S ε) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff]
    tauto
  have := ZLattice.covolume.tendsto_card_le_div_vadd' Λ' ((toMixed K).symm β)
    (X := toMixed K ⁻¹' (fundamentalCone K ∩ realOrthant S ε))
    (F := fun x ↦ mixedEmbedding.norm (toMixed K x)) (fun x r hx hr ↦ ?_) (fun x r hr ↦ ?_) ?_ ?_ ?_
  · convert this using 2 with T
    · congr 2
      refine Nat.card_congr ((toMixed K).toEquiv.subtypeEquiv fun x ↦ ?_).symm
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
      (toMixed K).coe_toHomeomorph, (volumePreserving_toMixed K).measure_preimage
      measurableSet_frontier.nullMeasurableSet]
    refine measure_mono_null ((frontier_inter_subset _ _).trans
      (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right))
      (measure_union_null (volume_frontier_normLeOne K) (volume_frontier_realOrthant ε))

end NumberField.mixedEmbedding

namespace NumberField.mixedEmbedding.fundamentalCone

open _root_.Ideal NumberField.Units
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- There are finitely many elements of `integerSet K` of norm `≤ T`: they correspond to the
principal ideals of norm `≤ T`, times the torsion. (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count
theorem finite_integerSet_norm_le (T : ℝ) :
    Finite {a : integerSet K // mixedEmbedding.norm (a : mixedSpace K) ≤ T} := by
  have : Finite {I : Ideal (𝓞 K) // absNorm I ≤ ⌊T⌋₊} :=
    (Ring.HasFiniteQuotients.finite_absNorm_le _).to_subtype
  refine Finite.of_injective (β := {I : Ideal (𝓞 K) // absNorm I ≤ ⌊T⌋₊} × torsion K)
    (fun a ↦ (⟨((integerSetEquiv K a.val).1 : Ideal (𝓞 K)), ?_⟩, (integerSetEquiv K a.val).2))
    fun a b h ↦ ?_
  · rw [integerSetEquiv_apply_fst, absNorm_span_singleton, ← intNorm]
    exact Nat.le_floor (by rw [intNorm_coe]; exact a.prop)
  · simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    refine Subtype.ext ((integerSetEquiv K).injective (Prod.ext ?_ h.2))
    exact Subtype.ext (Subtype.ext h.1)

/-- **Counting generators subject to a unit-invariant condition.** For a predicate `P` on `𝓞 K`
invariant under multiplication by units, the number of nonzero principal ideals divisible by `J`, of
norm `≤ s`, with a generator satisfying `P`, multiplied by the order of the torsion, is the number
of elements of `integerSet K` in `J`, satisfying `P`, of norm `≤ s` (the version of
`card_isPrincipal_dvd_norm_le` with a condition on the generators). (Not in NSW.) -/
-- blueprint: thm:fundamental-cone-count
theorem card_isPrincipal_dvd_norm_le_and (J : Ideal (𝓞 K)) (P : 𝓞 K → Prop)
    (hP : ∀ (u : (𝓞 K)ˣ) (x : 𝓞 K), P (u * x) ↔ P x) (s : ℝ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // J ∣ (I : Ideal (𝓞 K)) ∧
      (∃ α : 𝓞 K, (I : Ideal (𝓞 K)) = span {α} ∧ P α) ∧ absNorm (I : Ideal (𝓞 K)) ≤ s} *
        torsionOrder K =
      Nat.card {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ J ∧
        P (preimageOfMemIntegerSet a) ∧ mixedEmbedding.norm (a : mixedSpace K) ≤ s} := by
  -- a generator of `span {γ}` satisfies `P` iff `γ` does
  have hgen (γ : 𝓞 K) : (∃ α : 𝓞 K, span {γ} = span {α} ∧ P α) ↔ P γ := by
    refine ⟨fun ⟨α, hα, hPα⟩ ↦ ?_, fun h ↦ ⟨γ, rfl, h⟩⟩
    obtain ⟨u, hu⟩ := (span_singleton_eq_span_singleton.mp hα).symm
    rwa [← hu, mul_comm, hP]
  rw [torsionOrder, ← Nat.card_prod]
  refine Nat.card_congr (((integerSetEquiv K).subtypeEquiv
    (q := fun p ↦ J ∣ (p.1.val : Ideal (𝓞 K)) ∧
      (∃ α : 𝓞 K, (p.1.val : Ideal (𝓞 K)) = span {α} ∧ P α) ∧
      absNorm (p.1.val : Ideal (𝓞 K)) ≤ s)
    fun a ↦ ?_).trans ?_).symm
  · rw [integerSetEquiv_apply_fst, dvd_span_singleton, hgen, absNorm_span_singleton,
      ← intNorm, ← intNorm_coe]
  · refine (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun I : {I : (Ideal (𝓞 K))⁰ //
      Submodule.IsPrincipal (I : Ideal (𝓞 K))} ↦ J ∣ (I.val : Ideal (𝓞 K)) ∧
        (∃ α : 𝓞 K, (I.val : Ideal (𝓞 K)) = span {α} ∧ P α) ∧
        absNorm (I.val : Ideal (𝓞 K)) ≤ s)).trans (Equiv.prodCongrLeft fun _ ↦ ?_)
    refine (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun I : (Ideal (𝓞 K))⁰ ↦ Submodule.IsPrincipal (I : Ideal (𝓞 K)))
      (fun I ↦ J ∣ (I : Ideal (𝓞 K)) ∧ (∃ α : 𝓞 K, (I : Ideal (𝓞 K)) = span {α} ∧ P α) ∧
        absNorm (I : Ideal (𝓞 K)) ≤ s)).trans (Equiv.subtypeEquivRight fun I ↦ ?_)
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by obtain ⟨α, hα, -⟩ := h.2.1; exact ⟨α, hα⟩, h⟩⟩

end NumberField.mixedEmbedding.fundamentalCone
