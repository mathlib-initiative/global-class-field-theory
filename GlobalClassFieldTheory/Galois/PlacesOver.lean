/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.LocalFieldAtPlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Topology.Algebra.Valued.ValuativeRel

/-!
# Places in extensions and extensions of completions

For an algebraic extension `L / K`, places of `L` restrict to places of `K`, and for `L / K` Galois
the Galois group acts on the places of `L`, transitively on the places over a given place of `K`.
For `w` over `v` the completion `L_w` is an algebra over `K_v` (the continuous extension of
`K → L`), finite-dimensional with `[L_w : K_v] = e(w|v) f(w|v)`, and
`∑_{w ∣ v} [L_w : K_v] = [L : K]`.

## Main definitions

* `IsGlobalField.FinitePlace.comap`, `IsGlobalField.Place.comap`: restriction of places.
* `IsGlobalField.Place.instMulAction`: the action of `Gal(L/K)` on the places of `L`.
* `IsGlobalField.Place.decompositionGroup`: `G_w`.
* `IsDedekindDomain.HeightOneSpectrum.adicCompletion.algebraOfLiesOver`: `K_v → L_w`, in the
  Dedekind form.
* `IsGlobalField.FinitePlace.LiesOver`, `IsGlobalField.FinitePlace.instAlgebraCompletion`,
  `IsGlobalField.Place.algebraCompletion`, `IsGlobalField.Place.localDegree`.
* `IsGlobalField.Place.LiesOver`, `IsGlobalField.Place.algebraOfLiesOver`,
  `IsGlobalField.Place.over`: places over places, and a chosen place over each place.
* `IsGlobalField.FinitePlace.ramificationIdx`, `IsGlobalField.FinitePlace.inertiaDeg`,
  `IsGlobalField.FinitePlace.IsUnramifiedIn`: intrinsic ramification of places.

## Main statements

* `ValuationSubring.isDiscreteValuationRing_comap`, `ValuationSubring.comap_algebraMap_ne_top`,
  `ValuationSubring.isDiscreteValuationRing_pointwise_smul`: the restriction of a discrete
  valuation subring along an algebraic extension, and its pointwise translates by ring
  automorphisms, are discrete valuation rings.
* `IsGlobalField.Place.comap_smul`, `IsGlobalField.Place.comap_comap`.
* `IsGlobalField.Place.exists_smul_eq_of_comap_eq`, `IsGlobalField.Place.finite_comap_eq`.
* `IsDedekindDomain.HeightOneSpectrum.adicCompletion.finiteDimensional_of_liesOver`,
  `IsDedekindDomain.HeightOneSpectrum.adicCompletion.valuativeExtension_of_liesOver`: `L_w / K_v`
  is a finite valuative extension, in the Dedekind form;
  `IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_liesOver`: `w = v ^ e(w|v)` on `K_v`.
* `IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion_eq_ramificationIdx_mul_inertiaDeg`,
  `IsGlobalField.Place.sum_localDegree_eq`: local degrees.

## Implementation notes

This file formalises the first half of blueprint chapter `chap:galois` (nodes `def:place-action`,
`thm:place-action-transitive`, `def:decomposition-group`, `def:local-extension`,
`thm:local-degree`, `def:global-ramification`). The discrete valuation ring obligations of
restriction and of the Galois action are discharged by Mathlib-shaped `ValuationSubring` lemmas
(the value group of `A ∩ K` is a nontrivial subgroup of the value group `ℤ` of `A`, hence cyclic;
`dashboard/upstream-suggestions.md`, S20). The extension `K_v → L_w` is the completion of the
uniformly continuous `K → L`: explicit in the Dedekind form (Mathlib's
`uniformContinuous_algebraMap_liesOver`), and with the uniform continuity as a proof obligation
for intrinsic finite places. The `FiniteDimensional` and `ValuativeExtension` instances on
`L_w / K_v` make every `LocalField.*` statement apply (`rem:lean-conventions`, item 8). In the
Dedekind form, finite dimension is NSW's `K_𝔓 = i_𝔭(K) k_𝔭`: the `K_v`-span of a `K`-basis of `L`
is closed in `L_w` (a finite-dimensional subspace over `K_v`, made a complete nontrivially normed
field inside the proof only) and contains the dense image of `L`; the valuative extension comes
from `w = v ^ e(w|v)` on `K_v`, Mathlib's `valuation_liesOver` extended by density.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1

## Tags

place, decomposition group, completion, local degree, ramification index
-/

@[expose] public noncomputable section

open IsDedekindDomain NumberField
open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

section AKLB

variable {A : Type*} (K L : Type*) {B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Field K] [Field L] [Algebra K L]
  [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L] [Algebra B L]
  [IsFractionRing B L] [IsScalarTower A B L] (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
  [w.asIdeal.LiesOver v.asIdeal]

/-- For Dedekind `A ⊆ B` with fraction fields `K ⊆ L` and height-one primes `w ∣ v`, the algebra
`K_v → L_w`: the continuous extension of `K → L` (Mathlib's
`uniformContinuous_algebraMap_liesOver`). (NSW VIII §1: `K_𝔓 = i_𝔓(K) k_𝔭`.) -/
-- blueprint: def:local-extension
@[instance_reducible]
def adicCompletion.algebraOfLiesOver : Algebra (v.adicCompletion K) (w.adicCompletion L) :=
  ((adicCompletion.equiv L w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom _
      (uniformContinuous_algebraMap_liesOver K L v w).continuous).comp
        (adicCompletion.equiv K v).toRingHom)).toAlgebra

/-- `K_v → L_w` extends `K → L`: it sends `k ∈ K ⊆ K_v` to `k ∈ L ⊆ L_w`. -/
-- blueprint: def:local-extension
theorem adicCompletion.algebraMap_coe_of_liesOver (k : K) :
    letI := adicCompletion.algebraOfLiesOver K L v w
    algebraMap (v.adicCompletion K) (w.adicCompletion L) (k : v.adicCompletion K) =
      ((algebraMap K L k : L) : w.adicCompletion L) :=
  adicCompletion.ext L w <| UniformSpace.Completion.mapRingHom_coe
    (uniformContinuous_algebraMap_liesOver K L v w).continuous (WithVal.toVal _ k)

/-- `K_v → L_w` is continuous. -/
-- blueprint: def:local-extension
theorem adicCompletion.continuous_algebraMap_of_liesOver :
    letI := adicCompletion.algebraOfLiesOver K L v w
    Continuous (algebraMap (v.adicCompletion K) (w.adicCompletion L)) :=
  (adicCompletion.continuous_ofCompletion L w).comp
    (UniformSpace.Completion.continuous_map.comp (adicCompletion.continuous_toCompletion K v))

/-- The completions form a scalar tower `K ⊆ K_v ⊆ L_w`. -/
-- blueprint: def:local-extension
theorem adicCompletion.isScalarTower_of_liesOver :
    letI := adicCompletion.algebraOfLiesOver K L v w
    IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) :=
  letI := adicCompletion.algebraOfLiesOver K L v w
  .of_algebraMap_eq fun k ↦ (adicCompletion.algebraMap_coe_of_liesOver K L v w k).symm

/-- `L_w` is a topological `K_v`-module. -/
-- blueprint: def:local-extension
theorem adicCompletion.continuousSMul_of_liesOver :
    letI := adicCompletion.algebraOfLiesOver K L v w
    ContinuousSMul (v.adicCompletion K) (w.adicCompletion L) :=
  letI := adicCompletion.algebraOfLiesOver K L v w
  continuousSMul_of_algebraMap _ _ (adicCompletion.continuous_algebraMap_of_liesOver K L v w)

open scoped WithZero in
/-- For `L / K` finite, `L_w` is finite-dimensional over `K_v`, and in fact `L_w = K_v · L`: the
`K_v`-span of a `K`-basis of `L` is a finite-dimensional, hence closed, subspace of `L_w` (`K_v` is
a complete nontrivially normed field for any rank-one normalisation of its valuation), and it
contains the dense image of `L`. (NSW VIII §1: the completion `K_𝔓` is `i_𝔭(K) k_𝔭`. Deviation:
stated for any Dedekind `A ⊆ B`, without NSW's global-field hypothesis.) -/
-- blueprint: def:local-extension
theorem adicCompletion.finiteDimensional_of_liesOver [FiniteDimensional K L] :
    letI := adicCompletion.algebraOfLiesOver K L v w
    FiniteDimensional (v.adicCompletion K) (w.adicCompletion L) := by
  let := adicCompletion.algebraOfLiesOver K L v w
  have := adicCompletion.isScalarTower_of_liesOver K L v w
  have := adicCompletion.continuousSMul_of_liesOver K L v w
  -- `K_v` as a complete nontrivially normed field, with its own topology (`‖x‖ = 2 ^ (-v(x))`).
  -- Mathlib proves the `IsRankOneDiscrete` instance below in
  -- `NumberTheory/NumberField/Completion/FinitePlace.lean`, which this file does not import (it
  -- belongs in `AdicValuation/Completion.lean`, see upstream suggestion S10): same three lines.
  have : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).IsRankOneDiscrete := by
    have h : (v.valuation K).IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' _
    exact ⟨⟨h.generator, by rw [h.generator_zpowers_eq_valueGroup,
      adicCompletion_valueGroup_eq], h.generator_lt_one⟩⟩
  let : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two
  let : NontriviallyNormedField (v.adicCompletion K) :=
    Valued.toNontriviallyNormedField (v.adicCompletion K) ℤᵐ⁰
  -- the `K_v`-span `W` of a `K`-basis of `L`: closed in `L_w`, and containing `L`
  let b := Module.finBasis K L
  let W := Submodule.span (v.adicCompletion K)
    (Set.range fun i ↦ algebraMap L (w.adicCompletion L) (b i))
  have : FiniteDimensional (v.adicCompletion K) W :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hW : IsClosed (W : Set (w.adicCompletion L)) := W.isClosed_of_finiteDimensional
  have hL (l : L) : algebraMap L (w.adicCompletion L) l ∈ W := by
    rw [← b.sum_repr l, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K L (w.adicCompletion L),
      ← Algebra.smul_def]
    exact Submodule.smul_of_tower_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
  have hWtop : W = ⊤ :=
    eq_top_iff.2 fun x _ ↦ hW.closure_subset_iff.2 (Set.range_subset_iff.2 hL)
      (denseRange_algebraMap L w x)
  exact ⟨hWtop ▸ Submodule.fg_span (Set.finite_range _)⟩

/-- The valuation of `L_w` restricts to the `e(w|v)`-th power of the valuation of `K_v`: both sides
are locally constant away from `0`, and they agree on the dense subfield `K` (Mathlib's
`valuation_liesOver`). -/
-- blueprint: def:local-extension
theorem adicCompletion.valued_liesOver (x : v.adicCompletion K) :
    letI := adicCompletion.algebraOfLiesOver K L v w
    Valued.v x ^ w.asIdeal.ramificationIdx A =
      Valued.v (algebraMap (v.adicCompletion K) (w.adicCompletion L) x) := by
  let := adicCompletion.algebraOfLiesOver K L v w
  rcases eq_or_ne x 0 with rfl | hx
  · simp [(Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot).ne']
  have hφx : algebraMap (v.adicCompletion K) (w.adicCompletion L) x ≠ 0 := (map_ne_zero _).2 hx
  -- some `k ∈ K` has the valuation of `x` in `K_v`, and its image that of the image of `x` in `L_w`
  obtain ⟨k, hk₁, hk₂⟩ := DenseRange.mem_nhds (f := fun k : K ↦ (k : v.adicCompletion K))
    (denseRange_algebraMap K v)
    (Filter.inter_mem (Valued.locally_const ((Valuation.ne_zero_iff _).2 hx))
      ((adicCompletion.continuous_algebraMap_of_liesOver K L v w).continuousAt.preimage_mem_nhds
        (Valued.locally_const ((Valuation.ne_zero_iff _).2 hφx))))
  rw [← hk₁, ← Set.mem_preimage.1 hk₂, adicCompletion.algebraMap_coe_of_liesOver,
    valuedAdicCompletion_eq_valuation', valuedAdicCompletion_eq_valuation',
    valuation_liesOver L v w]

/-- `K_v → L_w` is a valuative extension: by `adicCompletion.valued_liesOver`, comparing valuations
of elements of `K_v` in `L_w` compares their `e(w|v)`-th powers, and `e(w|v) > 0`. (NSW VIII §1:
for global fields `K_𝔓 | k_𝔭` is an extension of local fields. Deviation: stated for any Dedekind
`A ⊆ B`.) -/
-- blueprint: def:local-extension
theorem adicCompletion.valuativeExtension_of_liesOver :
    letI := adicCompletion.algebraOfLiesOver K L v w
    ValuativeExtension (v.adicCompletion K) (w.adicCompletion L) := by
  let := adicCompletion.algebraOfLiesOver K L v w
  refine ⟨fun {a b} ↦ ?_⟩
  rw [Valuation.Compatible.vle_iff_le (v := Valued.v),
    Valuation.Compatible.vle_iff_le (v := Valued.v), ← adicCompletion.valued_liesOver,
    ← adicCompletion.valued_liesOver, pow_le_pow_iff_left₀ zero_le zero_le
      (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot).ne']

/-- **Local degree**: `[L_w : K_v] = e(w|v) f(w|v)` for height-one primes `w ∣ v` of Dedekind
domains with `L / K` finite. (NSW VIII §1, used in the proof of (8.1.10).) -/
-- blueprint: thm:local-degree
theorem finrank_adicCompletion_eq_ramificationIdx_mul_inertiaDeg [FiniteDimensional K L] :
    letI := adicCompletion.algebraOfLiesOver K L v w
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) =
      w.asIdeal.ramificationIdx A * Ideal.inertiaDeg w.asIdeal A :=
  sorry

end AKLB

end IsDedekindDomain.HeightOneSpectrum

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L]

/-- A discrete valuation subring of a field is a proper subring: its valuation is nontrivial. -/
-- blueprint: def:place-action
theorem ne_top_of_isDiscreteValuationRing (A : ValuationSubring L) [IsDiscreteValuationRing A] :
    A ≠ ⊤ := by
  obtain ⟨x, hx0, hx1⟩ := Valuation.IsNontrivial.exists_lt_one (v := A.valuation)
  intro h
  have : x⁻¹ ∈ A := h ▸ mem_top _
  rw [← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ (A.valuation.pos_iff.mpr hx0)] at this
  exact (this.trans_lt hx1).false

/-- The restriction `A ∩ K` of a discrete valuation subring `A` of `L` along a field embedding
`f : K → L` is a discrete valuation ring unless it is all of `K`: its value group is a nontrivial
subgroup of the value group `ℤ` of `A`. -/
-- blueprint: def:place-action
theorem isDiscreteValuationRing_comap (A : ValuationSubring L) [IsDiscreteValuationRing A]
    {f : K →+* L} (hf : A.comap f ≠ ⊤) : IsDiscreteValuationRing (A.comap f) := by
  set u := A.valuation.comap f
  have hu : u.valuationSubring = A.comap f := by
    ext x
    simp [u, Valuation.mem_valuationSubring_iff, ValuationSubring.valuation_le_one_iff]
  have : IsCyclic u.valueGroup := Subgroup.isCyclic_of_le (H' := A.valuation.valueGroup)
    (Subgroup.closure_mono fun _ ⟨x, hx⟩ => ⟨f x, hx⟩)
  have : u.IsNontrivial := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ A.comap f := by
      by_contra! H
      exact hf (top_unique fun x _ => H x)
    have hx' : 1 < u x := by
      rw [← not_le]
      exact fun h => hx ((A.valuation_le_one_iff _).mp h)
    exact ⟨x, (zero_lt_one.trans hx').ne', hx'.ne'⟩
  rw [← hu]
  infer_instance

/-- For `L / K` algebraic, a proper valuation subring of `L` restricts to a proper valuation subring
of `K`: a valuation subring of `L` containing `K` contains the inverse of each of its nonzero
elements, all of which are algebraic over `K`. -/
-- blueprint: def:place-action
theorem comap_algebraMap_ne_top [Algebra K L] [Algebra.IsAlgebraic K L] {A : ValuationSubring L}
    (hA : A ≠ ⊤) : A.comap (algebraMap K L) ≠ ⊤ := by
  intro h
  apply hA
  have hK (k : K) : algebraMap K L k ∈ A := mem_comap.mp (h ▸ mem_top k)
  let S : Subalgebra K L := { A.toSubring with algebraMap_mem' := hK }
  refine top_unique fun x _ => ?_
  rcases A.mem_or_inv_mem x with hx | hx
  · exact hx
  · have : x ∈ S := by
      simpa using S.inv_mem_of_algebraic (x := ⟨x⁻¹, hx⟩) (Algebra.IsAlgebraic.isAlgebraic _)
    exact this

section PointwiseActions

variable {G : Type*} [Group G] [MulSemiringAction G L]

/-- The pointwise translate `g • A` of a valuation subring is its pullback along `g⁻¹`. -/
-- blueprint: def:place-action
theorem pointwise_smul_eq_comap (g : G) (A : ValuationSubring L) :
    g • A = A.comap (MulSemiringAction.toRingHom G L g⁻¹) := by
  ext x
  exact mem_pointwise_smul_iff_inv_smul_mem

/-- The pointwise translate `g • A` of a discrete valuation subring is a discrete valuation
ring. -/
-- blueprint: def:place-action
theorem isDiscreteValuationRing_pointwise_smul (g : G) (A : ValuationSubring L)
    [IsDiscreteValuationRing A] : IsDiscreteValuationRing (g • A : ValuationSubring L) := by
  rw [pointwise_smul_eq_comap]
  refine isDiscreteValuationRing_comap A fun h => A.ne_top_of_isDiscreteValuationRing ?_
  refine top_unique fun x _ => ?_
  have : g • x ∈ A.comap (MulSemiringAction.toRingHom G L g⁻¹) := h ▸ mem_top _
  simpa using this

end PointwiseActions

end ValuationSubring

namespace IsGlobalField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

namespace FinitePlace

variable (K) in
/-- The restriction `w|_K = w ∩ K` of a finite place of an algebraic extension `L / K`: a discrete
valuation ring because `L / K` is algebraic and `w ≠ L`. (NSW VIII §1: `𝔓 ∣ 𝔭`.) -/
-- blueprint: def:place-action
def comap [Algebra.IsAlgebraic K L] (w : FinitePlace L) : FinitePlace K :=
  ⟨w.val.comap (algebraMap K L), w.val.isDiscreteValuationRing_comap
    (ValuationSubring.comap_algebraMap_ne_top w.val.ne_top_of_isDiscreteValuationRing)⟩

/-- `w` *lies over* `v`: `w|_K = v`. -/
-- blueprint: def:local-extension
class LiesOver (w : FinitePlace L) (v : FinitePlace K) : Prop where
  /-- The restriction of `w` to `K` is `v`. -/
  comap_eq : w.val.comap (algebraMap K L) = v.val

instance liesOver_comap [Algebra.IsAlgebraic K L] (w : FinitePlace L) : w.LiesOver (w.comap K) :=
  ⟨rfl⟩

/-- For `w` over `v`, the algebra `K_v → L_w`: the continuous extension of `K → L` (the uniform
continuity of `K → L` for the two adic valuations is the proof obligation). -/
-- blueprint: def:local-extension
instance instAlgebraCompletion {v : FinitePlace K} {w : FinitePlace L} [w.LiesOver v] :
    Algebra v.completion w.completion :=
  ((HeightOneSpectrum.adicCompletion.equiv L w.toHeightOneSpectrum).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal (v.toHeightOneSpectrum.valuation K))
        (WithVal (w.toHeightOneSpectrum.valuation L))) sorry).comp
      (HeightOneSpectrum.adicCompletion.equiv K v.toHeightOneSpectrum).toRingHom)).toAlgebra

/-- For `L / K` finite and `w` over `v`, `L_w` is finite-dimensional over `K_v`. -/
-- blueprint: def:local-extension
instance instFiniteDimensionalCompletion [FiniteDimensional K L] {v : FinitePlace K}
    {w : FinitePlace L} [w.LiesOver v] : FiniteDimensional v.completion w.completion :=
  sorry

/-- For `w` over `v`, `K_v → L_w` is a valuative extension, so `LocalField.*` applies to
`L_w / K_v`. -/
-- blueprint: def:local-extension
instance instValuativeExtensionCompletion {v : FinitePlace K} {w : FinitePlace L}
    [w.LiesOver v] : ValuativeExtension v.completion w.completion :=
  sorry

variable (K) in
/-- The local map `w|_K → w` of discrete valuation rings, as an algebra. -/
@[instance_reducible]
def algebraComap [Algebra.IsAlgebraic K L] (w : FinitePlace L) : Algebra (w.comap K).val w.val :=
  ((algebraMap K L).restrict (w.comap K).val w.val fun _ hx => hx).toAlgebra

variable (K) in
/-- The ramification index `e(w|v)` of a finite place `w` over `v = w|_K`: Mathlib's
`Ideal.ramificationIdx` of the maximal ideal of `w` over the discrete valuation ring `v`.
(NSW VIII §1.) -/
-- blueprint: def:global-ramification
def ramificationIdx [Algebra.IsAlgebraic K L] (w : FinitePlace L) : ℕ :=
  letI := w.algebraComap K
  (IsLocalRing.maximalIdeal w.val).ramificationIdx (w.comap K).val

variable (K) in
/-- The inertia degree `f(w|v)` of a finite place `w` over `v = w|_K`: Mathlib's
`Ideal.inertiaDeg` of the maximal ideal of `w` over the discrete valuation ring `v`. -/
-- blueprint: def:global-ramification
def inertiaDeg [Algebra.IsAlgebraic K L] (w : FinitePlace L) : ℕ :=
  letI := w.algebraComap K
  Ideal.inertiaDeg (IsLocalRing.maximalIdeal w.val) (w.comap K).val

/-- A finite place `v` of `K` is *unramified in* `L` if `e(w|v) = 1` for every `w ∣ v` (residue
fields are finite, so separability is automatic). -/
-- blueprint: def:global-ramification
def IsUnramifiedIn (v : FinitePlace K) (L : Type) [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] : Prop :=
  ∀ w : FinitePlace L, w.comap K = v → w.ramificationIdx K = 1

end FinitePlace

namespace Place

variable (K) in
/-- The restriction of places along an algebraic extension `L / K`: `FinitePlace.comap` at finite
places and Mathlib's `InfinitePlace.comap` at infinite places. -/
-- blueprint: def:place-action
def comap [Algebra.IsAlgebraic K L] : Place L → Place K
  | .inl w => .inl (w.comap K)
  | .inr w => .inr (w.comap (algebraMap K L))

variable (K L) in
/-- The action of `Gal(L/K)` on the places of `L`: `σ w = σ(w)` on valuation subrings, and
Mathlib's action on infinite places. (NSW VIII §1: `σ𝔓`.) -/
-- blueprint: def:place-action
instance instMulAction : MulAction Gal(L/K) (Place L) where
  smul σ v := match v with
    | .inl w => .inl ⟨σ • w.val, w.val.isDiscreteValuationRing_pointwise_smul σ⟩
    | .inr w => .inr (σ • w)
  one_smul
    | .inl w => congrArg Sum.inl (Subtype.ext (one_smul _ w.val))
    | .inr w => congrArg Sum.inr (one_smul _ w)
  mul_smul σ τ
    | .inl w => congrArg Sum.inl (Subtype.ext (mul_smul σ τ w.val))
    | .inr w => congrArg Sum.inr (mul_smul σ τ w)

/-- Restriction to `K` is invariant under `Gal(L/K)`: `(σ w)|_K = w|_K`. -/
-- blueprint: def:place-action
theorem comap_smul [Algebra.IsAlgebraic K L] (σ : Gal(L/K)) (w : Place L) :
    (σ • w).comap K = w.comap K := by
  rcases w with w | w
  · refine congrArg Sum.inl (Subtype.ext ?_)
    ext x
    simp [FinitePlace.comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  · refine congrArg Sum.inr ?_
    rw [NumberField.InfinitePlace.comap_smul]
    congr 1
    exact RingHom.ext fun x => σ.symm.commutes x

/-- For `L / K` finite Galois, `Gal(L/K)` acts transitively on the places of `L` over a given place
of `K`. (NSW VIII §1: `I_K(𝔭) = ∏_{σ ∈ G/G_𝔭} K_{σ𝔓}ˣ`.) -/
-- blueprint: thm:place-action-transitive
theorem exists_smul_eq_of_comap_eq [FiniteDimensional K L] [IsGalois K L] (w w' : Place L)
    (h : w.comap K = w'.comap K) : ∃ σ : Gal(L/K), σ • w = w' :=
  sorry

/-- For `L / K` finite, there are finitely many places of `L` over a given place of `K`. -/
-- blueprint: thm:place-action-transitive
theorem finite_comap_eq [FiniteDimensional K L] (v : Place K) :
    {w : Place L | w.comap K = v}.Finite :=
  sorry

variable (K) in
/-- The decomposition group `G_w = Stab_{Gal(L/K)}(w)` of a place `w` of `L`. (NSW VIII §1:
`G_𝔭`.) -/
-- blueprint: def:decomposition-group
abbrev decompositionGroup (w : Place L) : Subgroup Gal(L/K) :=
  MulAction.stabilizer Gal(L/K) w

variable (K) in
/-- The algebra `K_v → L_w` for every place `w` of `L` over `v = w|_K`:
`FinitePlace.instAlgebraCompletion` at finite places and Mathlib's
`AbsoluteValue.Completion.algebraOfLiesOver` at infinite places. -/
-- blueprint: def:local-extension
@[instance_reducible]
def algebraCompletion [Algebra.IsAlgebraic K L] :
    ∀ w : Place L, Algebra (w.comap K).completion w.completion
  | .inl w => FinitePlace.instAlgebraCompletion (v := w.comap K) (w := w)
  | .inr w =>
    letI : w.val.LiesOver (w.comap (algebraMap K L)).val := ⟨rfl⟩
    AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val

/-- A place `w` of `L` *lies over* a place `v` of `K` if `w|_K = v`. -/
class LiesOver [Algebra.IsAlgebraic K L] (w : Place L) (v : Place K) : Prop where
  /-- The restriction of `w` to `K` is `v`. -/
  comap_eq : w.comap K = v

instance liesOver_comap [Algebra.IsAlgebraic K L] (w : Place L) : w.LiesOver (w.comap K) :=
  ⟨rfl⟩

/-- For `w` over `v`, the algebra `K_v → L_w` (transported from `algebraCompletion` along
`w|_K = v`). -/
@[instance_reducible]
instance algebraOfLiesOver [Algebra.IsAlgebraic K L] (v : Place K) (w : Place L)
    [h : w.LiesOver v] : Algebra v.completion w.completion :=
  h.comap_eq ▸ algebraCompletion K w

/-- Restriction of places is transitive in towers: `(w|_L)|_K = w|_K`. -/
-- blueprint: def:place-action
theorem comap_comap {M : Type} [Field M] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [Algebra.IsAlgebraic K L] [Algebra.IsAlgebraic L M] [Algebra.IsAlgebraic K M] (w : Place M) :
    comap K (comap L w) = comap K w := by
  rcases w with w | w
  · exact congrArg Sum.inl (Subtype.ext (congrArg w.val.comap
      (IsScalarTower.algebraMap_eq K L M).symm))
  · exact congrArg Sum.inr (by
      rw [← NumberField.InfinitePlace.comap_comp, ← IsScalarTower.algebraMap_eq])

instance liesOver_comap_comap {M : Type} [Field M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [Algebra.IsAlgebraic K L] [Algebra.IsAlgebraic L M]
    [Algebra.IsAlgebraic K M] (w : Place M) : (comap L w).LiesOver (comap K w) :=
  ⟨comap_comap w⟩

/-- For `L / K` finite and `w` over `v`, `L_w` is finite-dimensional over `K_v`. -/
-- blueprint: def:local-extension
instance finiteDimensional_completion [FiniteDimensional K L] (v : Place K) (w : Place L)
    [w.LiesOver v] : FiniteDimensional v.completion w.completion :=
  sorry

/-- The completions in a tower `K ⊆ L ⊆ M` of places `u`, `v ∣ u`, `w ∣ v` form a scalar tower
`K_u ⊆ L_v ⊆ M_w`. -/
-- blueprint: def:local-extension
instance isScalarTower_completion {M : Type} [Field M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [Algebra.IsAlgebraic K L] [Algebra.IsAlgebraic L M]
    [Algebra.IsAlgebraic K M] (u : Place K) (v : Place L) (w : Place M) [v.LiesOver u]
    [w.LiesOver v] [w.LiesOver u] :
    IsScalarTower u.completion v.completion w.completion :=
  sorry

/-- Every place of `K` has a place of the algebraic extension `L` above it. -/
-- blueprint: thm:place-action-transitive
theorem exists_comap_eq [Algebra.IsAlgebraic K L] (v : Place K) : ∃ w : Place L, w.comap K = v :=
  sorry

variable (L) in
/-- A chosen place `w ∣ v` of `L` above a place `v` of `K` (NSW VIII §1: "for each `𝔭` we fix a
prime `𝔓 ∣ 𝔭`"); the constructions below do not depend on the choice. -/
def over [Algebra.IsAlgebraic K L] (v : Place K) : Place L :=
  (exists_comap_eq (L := L) v).choose

instance liesOver_over [Algebra.IsAlgebraic K L] (v : Place K) : (over L v).LiesOver v :=
  ⟨(exists_comap_eq (L := L) v).choose_spec⟩

variable (K) in
/-- The local degree `[L_w : K_v]` of a place `w` of `L` over `v = w|_K`. -/
-- blueprint: def:local-extension
def localDegree [Algebra.IsAlgebraic K L] (w : Place L) : ℕ :=
  Module.finrank (w.comap K).completion w.completion

/-- `∑_{w ∣ v} [L_w : K_v] = [L : K]` for every place `v` of a global field `K` and `L / K` finite
(`L ⊗_K K_v ≅ ∏_{w ∣ v} L_w` up to nilpotents). (NSW VIII §1, used in the proof of (8.1.10).) -/
-- blueprint: thm:local-degree
theorem sum_localDegree_eq [IsGlobalField K] [FiniteDimensional K L] (v : Place K) :
    ∑ᶠ (w : Place L) (_ : w.comap K = v), w.localDegree K = Module.finrank K L :=
  sorry

end Place

end IsGlobalField
