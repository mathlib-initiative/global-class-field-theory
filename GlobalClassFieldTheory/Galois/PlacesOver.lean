/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.LocalFieldAtPlace
public import GlobalClassFieldTheory.Foundations.WeakApproximation
public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Mathlib.NumberTheory.NumberField.Completion.Ramification
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Topology.Algebra.Valued.ValuativeRel

import GlobalClassFieldTheory.Foundations.SUnits
import Mathlib.RingTheory.RamificationInertia.Basic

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
* `IsGlobalField.FinitePlace.algebraOfLiesOver`: the local map `v → w` of the discrete valuation
  rings of places `w ∣ v`.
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
* `IsGlobalField.Place.exists_smul_eq_of_comap_eq`, `IsGlobalField.Place.finite_comap_eq`:
  `Gal(L/K)` acts transitively on the finitely many places over a place (from
  `IsGlobalField.FinitePlace.exists_smul_eq_of_comap_eq`,
  `IsGlobalField.FinitePlace.finite_comap_eq` and
  `NumberField.InfinitePlace.finite_setOf_comap_eq`);
  `IsGlobalField.Place.exists_comap_eq`: every place has a place above it in a finite extension
  (from `IsGlobalField.FinitePlace.exists_comap_eq`); `IsGlobalField.Place.instNonempty`: hence a
  global field has a place.
* `ValuationSubring.exists_heightOneSpectrum_of_comap_eq`: a valuation subring over a proper
  valuation subring `A` is a localisation of the integral closure of `A`, when that is Dedekind;
  `ValuationSubring.comap_algebraMap_injective_of_isPurelyInseparable`: in a purely inseparable
  extension, a valuation subring is determined by its restriction.
* `IsDedekindDomain.HeightOneSpectrum.adicCompletion.finiteDimensional_of_liesOver`,
  `IsDedekindDomain.HeightOneSpectrum.adicCompletion.valuativeExtension_of_liesOver`: `L_w / K_v`
  is a finite valuative extension, in the Dedekind form (from
  `IsDedekindDomain.HeightOneSpectrum.adicCompletion.span_range_algebraMap_eq_top`:
  `L_w = K_v · L`); `IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_liesOver`:
  `w = v ^ e(w|v)` on `K_v`.
* `IsGlobalField.FinitePlace.instFiniteDimensionalCompletion`,
  `IsGlobalField.FinitePlace.instValuativeExtensionCompletion`,
  `IsGlobalField.FinitePlace.instIsScalarTowerCompletion`,
  `IsGlobalField.FinitePlace.instContinuousSMulCompletion`: the same for finite places `w ∣ v` of
  fields (on the way `IsGlobalField.FinitePlace.uniformContinuous_algebraMap_liesOver`);
  `IsGlobalField.Place.finiteDimensional_completion`,
  `IsGlobalField.Place.continuousSMul_completion`,
  `IsGlobalField.Place.algebraMap_completion_algebraMap` (`K_v → L_w` extends `K → L`) and
  `IsGlobalField.Place.isScalarTower_completion` (towers) for all places.
* `IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion_eq_ramificationIdx_mul_inertiaDeg`,
  `IsGlobalField.Place.sum_localDegree_eq`: local degrees; on the way
  `IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.moduleFinite_of_liesOver` (`𝒪_w` is a
  finite `𝒪_v`-module, `adicCompletionIntegers.algebraOfLiesOver` the local map `𝒪_v → 𝒪_w`,
  the restriction of `K_v → L_w` by `adicCompletionIntegers.coe_algebraMap_of_liesOver`),
  `IsDedekindDomain.HeightOneSpectrum.adicCompletion.finrank_le_of_liesOver`
  (`[L_w : K_v] ≤ [L : K]`), `IsGlobalField.FinitePlace.sum_finrank_completion_of_isSeparable`
  (the separable case at finite places),
  `IsGlobalField.FinitePlace.sum_finrank_completion_of_pow_mem` (the purely inseparable steps
  `Lᵖ ⊆ M`), `IsGlobalField.Place.sum_localDegree_inr_eq` (infinite places) and
  `IsGlobalField.Place.sum_localDegree_eq_of_isScalarTower` (towers).

## Implementation notes

This file formalises the first half of blueprint chapter `chap:galois` (nodes `def:place-action`,
`thm:place-action-transitive`, `def:decomposition-group`, `def:local-extension`,
`thm:local-degree`, `def:global-ramification`). The discrete valuation ring obligations of
restriction and of the Galois action are discharged by Mathlib-shaped `ValuationSubring` lemmas
(the value group of `A ∩ K` is a nontrivial subgroup of the value group `ℤ` of `A`, hence cyclic;
`dashboard/upstream-suggestions.md`, S20). The extension `K_v → L_w` is the completion of the
uniformly continuous `K → L` (Mathlib's `uniformContinuous_algebraMap_liesOver`), stated in the
Dedekind form. The `FiniteDimensional` and `ValuativeExtension` instances on `L_w / K_v` make every
`LocalField.*` statement apply (`rem:lean-conventions`, item 8). In the Dedekind form, finite
dimension is NSW's `K_𝔓 = i_𝔭(K) k_𝔭`: the `K_v`-span of a `K`-basis of `L` is closed in `L_w` (a
finite-dimensional subspace over `K_v`, made a complete nontrivially normed field inside the proof
only, by a rank-one normalisation of its discrete valuation) and contains the dense image of `L`
(`adicCompletion.span_range_algebraMap_eq_top`, which also bounds `[L_w : K_v] ≤ [L : K]`); the
valuative extension comes from `w = v ^ e(w|v)` on `K_v`, Mathlib's `valuation_liesOver` extended
by density. The discreteness of `K_v` and the discrete valuation ring `𝒪_v` are instances: those
of `GlobalClassFieldTheory.Foundations.LocalFieldAtPlace`, and Mathlib's copies of
`NumberTheory/NumberField/Completion/FinitePlace.lean`, in scope in this file's proofs through the
private import of `GlobalClassFieldTheory.Foundations.SUnits` (instance search there finds the
latter; both are `Prop`s).

For intrinsic finite places `w ∣ v` the Dedekind form applies to the discrete valuation rings
`A = v`, `B = w` themselves: `FinitePlace.algebraOfLiesOver` (the restriction of `K → L`, not an
instance, like Mathlib's `Localization.AtPrime.algebraOfLiesOver`) comes with the scalar tower,
torsion-freeness and `LiesOver` instances the Dedekind statements need, stated under
`letI := FinitePlace.algebraOfLiesOver v w` so that they only fire after that `let`.
`FinitePlace.instAlgebraCompletion` is then literally `adicCompletion.algebraOfLiesOver` for
`A = v`, `B = w`, and its companion instances are the Dedekind theorems. At the level of all places
the algebra `Place.algebraOfLiesOver v w` is a transport along `w|_K = v`; its properties are
proved by substituting `v := w|_K` and splitting into finite places and Mathlib's
`AbsoluteValue.Completion.algebraOfLiesOver` at infinite places (whose definition is not exposed,
so only its API is used). The scalar tower of completions in a tower of fields is uniqueness of
continuous extensions: both maps `K_u → M_w` are continuous and agree on the dense subfield `K`
(`Place.denseRange_algebraMap`).

Transitivity and finiteness of the places over a place (`thm:place-action-transitive`) follow the
blueprint: for `L / K` separable the places over a finite place `v` are the localisations of the
integral closure of `v` in `L` (a Dedekind domain) at the primes over `𝔪_v`, on which `Gal(L/K)`
acts transitively (Mathlib's `Algebra.IsInvariant.exists_smul_of_under_eq`); a general finite
`L / K` is reduced to its separable closure `E` with the Frobenius `L → E`, `x ↦ x ^ p ^ n`
(`IsPurelyInseparable.iterateFrobenius`). The Mathlib-shaped helpers are
`dashboard/upstream-suggestions.md`, S28. `Place.exists_comap_eq` (from
`FinitePlace.exists_comap_eq` and Mathlib's `NumberField.InfinitePlace.comap_surjective`) is stated
for finite `L / K`: the algebraic form fails, an algebraically closed field having no discrete
valuation subring.

Local degrees (`thm:local-degree`). In the Dedekind form, `[L_w : K_v] = e(w|v) f(w|v)` for any
Dedekind `A ⊆ B` (no finiteness of residue fields, no separability): `𝒪_w` is a finite `𝒪_v`-module
because the coordinates in a `K_v`-basis of `L_w` are continuous (`K_v` complete, normed inside the
proofs as above), so Mathlib's `Ideal.sum_ramification_inertia_eq_finrank` applies to the local
extension `𝒪_v → 𝒪_w` with its single prime `𝔪_w`, whose ramification index and inertia degree
are `e(w|v)` (by `w = v ^ e(w|v)` on `K_v`) and `f(w|v)` (the residue fields are `A ⧸ v`,
`B ⧸ w`). The sum formula is proved by induction on `[L : K]`: for `L / K` separable it is
Mathlib's sum formula for the integral closure of `v` in `L` (finite places, through
`HeightOneSpectrum.adicCompletionRingEquiv`) and Mathlib's
`NumberField.InfinitePlace.sum_inertiaDeg_eq_finrank` (infinite places); otherwise `K` has
characteristic `p` and `M = K(Lᵖ) ≠ L`, and the formula for `M / K` and for `L / M` gives it for
`L / K`. For `Lᵖ ⊆ M ≠ L` there is one place `w` over each place `u` of `M`, and
`[L_w : M_u] = [L : M] = p`, because a uniformiser of `u` is a `p`-th power in `L`: this uses
`[L : Lᵖ] = p` for a global field of characteristic `p` (the Frobenius lemmas of
`GlobalClassFieldTheory.Foundations.SUnits`, imported for them), which genuinely fails for
non-excellent discrete valuation rings.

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
/-- `L_w = K_v · L`: for a finite `K`-basis `b` of `L`, the `K_v`-span of its image in `L_w` is all
of `L_w`. The span is a finite-dimensional, hence closed, subspace of `L_w` (`K_v` is a complete
nontrivially normed field for any rank-one normalisation of its valuation, inducing its own
topology), and it contains the dense image of `L`. (NSW VIII §1: the completion `K_𝔓` is
`i_𝔭(K) k_𝔭`. Deviation: stated for any Dedekind `A ⊆ B`, without NSW's global-field
hypothesis.) -/
-- blueprint: def:local-extension
theorem adicCompletion.span_range_algebraMap_eq_top {ι : Type*} [Finite ι]
    (b : Module.Basis ι K L) :
    letI := adicCompletion.algebraOfLiesOver K L v w
    Submodule.span (v.adicCompletion K)
      (Set.range fun i ↦ algebraMap L (w.adicCompletion L) (b i)) = ⊤ := by
  let := adicCompletion.algebraOfLiesOver K L v w
  have := adicCompletion.isScalarTower_of_liesOver K L v w
  have := adicCompletion.continuousSMul_of_liesOver K L v w
  have := Fintype.ofFinite ι
  -- `K_v` as a complete nontrivially normed field, with its own topology (`‖x‖ = 2 ^ (-v(x))`)
  let : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two
  let : NontriviallyNormedField (v.adicCompletion K) :=
    Valued.toNontriviallyNormedField (v.adicCompletion K) ℤᵐ⁰
  -- the span `W`: closed in `L_w`, and containing `L`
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
  exact eq_top_iff.2 fun x _ ↦ hW.closure_subset_iff.2 (Set.range_subset_iff.2 hL)
    (denseRange_algebraMap L w x)

/-- For `L / K` finite, `L_w` is finite-dimensional over `K_v`: it is spanned by a `K`-basis of `L`
(`adicCompletion.span_range_algebraMap_eq_top`). (NSW VIII §1: the completion `K_𝔓` is
`i_𝔭(K) k_𝔭`. Deviation: stated for any Dedekind `A ⊆ B`, without NSW's global-field
hypothesis.) -/
-- blueprint: def:local-extension
theorem adicCompletion.finiteDimensional_of_liesOver [FiniteDimensional K L] :
    letI := adicCompletion.algebraOfLiesOver K L v w
    FiniteDimensional (v.adicCompletion K) (w.adicCompletion L) := by
  let := adicCompletion.algebraOfLiesOver K L v w
  have h := adicCompletion.span_range_algebraMap_eq_top K L v w (Module.finBasis K L)
  exact ⟨h ▸ Submodule.fg_span (Set.finite_range _)⟩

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

open scoped WithZero in
/-- `𝒪_v` has a uniformiser of valuation `exp (-1)`, generating its maximal ideal. -/
-- blueprint: thm:local-degree
theorem adicCompletionIntegers.exists_uniformizer :
    ∃ π : v.adicCompletionIntegers K, Valued.v (π : v.adicCompletion K) = WithZero.exp (-1) ∧
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) = Ideal.span {π} := by
  obtain ⟨π, hπ⟩ := Valuation.exists_isUniformizer_of_isCyclic_of_nontrivial
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
  refine ⟨π, ?_, Valuation.IsUniformizer.is_generator hπ⟩
  rw [hπ.val, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
    (valuedAdicCompletion_surjective K v), Units.val_mk0]

/-- For `L / K` finite, `[L_w : K_v] ≤ [L : K]`: a `K`-basis of `L` spans `L_w` over `K_v`
(`adicCompletion.span_range_algebraMap_eq_top`). (NSW VIII §1: `K_𝔓 = i_𝔓(K) k_𝔭`.) -/
-- blueprint: thm:local-degree
theorem adicCompletion.finrank_le_of_liesOver [FiniteDimensional K L] :
    letI := adicCompletion.algebraOfLiesOver K L v w
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) ≤ Module.finrank K L := by
  let := adicCompletion.algebraOfLiesOver K L v w
  have h := adicCompletion.span_range_algebraMap_eq_top K L v w (Module.finBasis K L)
  exact (finrank_le_of_span_eq_top h).trans (Fintype.card_fin _).le

/-- The local map `𝒪_v → 𝒪_w` of the valuation rings of the completions: the restriction of
`K_v → L_w`, which maps `𝒪_v` into `𝒪_w` since `w = v ^ e(w|v)` on `K_v`
(`adicCompletion.valued_liesOver`). Not an instance, like `adicCompletion.algebraOfLiesOver`. -/
-- blueprint: thm:local-degree
@[instance_reducible]
def adicCompletionIntegers.algebraOfLiesOver :
    letI := adicCompletion.algebraOfLiesOver K L v w
    Algebra (v.adicCompletionIntegers K) (w.adicCompletionIntegers L) :=
  letI := adicCompletion.algebraOfLiesOver K L v w
  ((algebraMap (v.adicCompletion K) (w.adicCompletion L)).restrict _ _ fun x hx ↦ by
    rw [mem_adicCompletionIntegers] at hx ⊢
    rw [← adicCompletion.valued_liesOver]
    exact pow_le_one₀ zero_le hx).toAlgebra

/-- The local map `𝒪_v → 𝒪_w` is the restriction of `K_v → L_w`: it sends `x ∈ 𝒪_v ⊆ K_v` to
its image in `L_w`. -/
-- blueprint: thm:local-degree
theorem adicCompletionIntegers.coe_algebraMap_of_liesOver (x : v.adicCompletionIntegers K) :
    letI := adicCompletion.algebraOfLiesOver K L v w
    letI := adicCompletionIntegers.algebraOfLiesOver K L v w
    ((algebraMap (v.adicCompletionIntegers K) (w.adicCompletionIntegers L) x :
      w.adicCompletionIntegers L) : w.adicCompletion L) =
      algebraMap (v.adicCompletion K) (w.adicCompletion L) x :=
  rfl

open scoped WithZero in
/-- For `L / K` finite, `𝒪_w` is a finite `𝒪_v`-module: the coordinates in a `K_v`-basis of `L_w`
are continuous (a finite-dimensional Hausdorff vector space over the complete field `K_v`), so
they map a small multiple `c 𝒪_w` (`c ∈ K_vˣ`) into `𝒪_vⁿ`, and `x ↦ (c x)` embeds `𝒪_w` into
the finite module `𝒪_vⁿ` over the noetherian ring `𝒪_v`. No separability is needed. -/
-- blueprint: thm:local-degree
theorem adicCompletionIntegers.moduleFinite_of_liesOver [FiniteDimensional K L] :
    letI := adicCompletion.algebraOfLiesOver K L v w
    letI := adicCompletionIntegers.algebraOfLiesOver K L v w
    Module.Finite (v.adicCompletionIntegers K) (w.adicCompletionIntegers L) := by
  let := adicCompletion.algebraOfLiesOver K L v w
  let := adicCompletionIntegers.algebraOfLiesOver K L v w
  have := adicCompletion.continuousSMul_of_liesOver K L v w
  have := adicCompletion.finiteDimensional_of_liesOver K L v w
  let : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two
  let : NontriviallyNormedField (v.adicCompletion K) :=
    Valued.toNontriviallyNormedField (v.adicCompletion K) ℤᵐ⁰
  -- the coordinates `φ` are continuous, so `S = φ⁻¹(𝒪_vⁿ)` is a neighbourhood of `0`
  let φ := (Module.finBasis (v.adicCompletion K) (w.adicCompletion L)).equivFun
  have hφ : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  set S : Set (w.adicCompletion L) :=
    φ ⁻¹' Set.univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))
  have hS : S ∈ nhds 0 := (hφ.isOpen_preimage _ (isOpen_set_pi Set.finite_univ
    fun _ _ ↦ Valued.isOpen_valuationSubring _)).mem_nhds (by simp)
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hS
  -- some `c = ϖ ^ N ∈ K_vˣ` has `w(c) < γ`, so `c 𝒪_w ⊆ S`
  have hT : algebraMap (v.adicCompletion K) (w.adicCompletion L) ⁻¹'
      {x | Valued.v.restrict x < γ.val} ∈ nhds (0 : v.adicCompletion K) := by
    refine (adicCompletion.continuous_algebraMap_of_liesOver K L v w).continuousAt.preimage_mem_nhds
      ?_
    rw [map_zero]
    exact (Valued.isOpen_ball _ _).mem_nhds (by simp)
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one (v.adicCompletion K)
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hϖ1).eventually hT).exists
  have hc : ϖ ^ N ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp hϖ0)
  have hcS (x : w.adicCompletionIntegers L) : (ϖ ^ N) • (x : w.adicCompletion L) ∈ S := by
    apply hγ
    simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_right zero_le ((Valued.v.restrict_le_one_iff).mpr x.property)).trans_lt
      hN
  -- the injective `𝒪_v`-linear map `x ↦ φ (c x)` into `𝒪_vⁿ`
  let f : w.adicCompletionIntegers L →ₗ[v.adicCompletionIntegers K]
      (Fin (Module.finrank (v.adicCompletion K) (w.adicCompletion L)) →
        v.adicCompletionIntegers K) :=
    { toFun x i := ⟨φ ((ϖ ^ N) • (x : w.adicCompletion L)) i, hcS x i (Set.mem_univ i)⟩
      map_add' x y := by ext i; simp [smul_add]
      map_smul' r x := by
        funext i
        refine Subtype.ext ?_
        have h : ((r • x : w.adicCompletionIntegers L) : w.adicCompletion L) =
            (r : v.adicCompletion K) • (x : w.adicCompletion L) := by
          rw [Algebra.smul_def, Algebra.smul_def]
          rfl
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, MulMemClass.coe_mul, h,
          smul_comm (ϖ ^ N), map_smul] }
  refine Module.Finite.of_injective f fun x y hxy ↦ Subtype.ext (smul_right_injective _ hc
    (φ.injective (funext fun i ↦ congrArg Subtype.val (congrFun hxy i))))

/-- **Local degree**: `[L_w : K_v] = e(w|v) f(w|v)` for height-one primes `w ∣ v` of Dedekind
domains with `L / K` finite. (NSW VIII §1, used in the proof of (8.1.10).)

`𝒪_w` is a finite (`adicCompletionIntegers.moduleFinite_of_liesOver`), torsion-free, hence flat,
module over the discrete valuation ring `𝒪_v`, with the maximal ideal `𝔪_w` as the only prime over
`𝔪_v`, so `[L_w : K_v] = [𝒪_w : 𝒪_v] = e(𝔪_w|𝒪_v) f(𝔪_w|𝒪_v)` (Mathlib's
`Ideal.sum_ramification_inertia_eq_finrank`). The local ramification index is `e(w|v)`: by
`adicCompletion.valued_liesOver` a uniformiser of `𝒪_v` has valuation `exp (-e(w|v))` in `𝒪_w`,
so `𝔪_v 𝒪_w = 𝔪_w ^ e(w|v)`; the local inertia degree is `f(w|v)`, the residue fields being
`A ⧸ v` and `B ⧸ w` (`residueFieldEquivAdicCompletion`). -/
-- blueprint: thm:local-degree
theorem finrank_adicCompletion_eq_ramificationIdx_mul_inertiaDeg [FiniteDimensional K L] :
    letI := adicCompletion.algebraOfLiesOver K L v w
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) =
      w.asIdeal.ramificationIdx A * Ideal.inertiaDeg w.asIdeal A := by
  let := adicCompletion.algebraOfLiesOver K L v w
  let := adicCompletionIntegers.algebraOfLiesOver K L v w
  have := adicCompletionIntegers.moduleFinite_of_liesOver K L v w
  have : IsScalarTower (v.adicCompletionIntegers K) (w.adicCompletionIntegers L)
      (w.adicCompletion L) := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.IsTorsionFree (v.adicCompletionIntegers K) (w.adicCompletionIntegers L) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 fun x y h ↦ Subtype.ext
      ((algebraMap (v.adicCompletion K) (w.adicCompletion L)).injective (congrArg Subtype.val h))
  have he : w.asIdeal.ramificationIdx A ≠ 0 :=
    (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot).ne'
  -- valuations of elements of `𝒪_v` in `𝒪_w`
  have hval (x : v.adicCompletionIntegers K) :
      Valued.v ((algebraMap (v.adicCompletionIntegers K) (w.adicCompletionIntegers L) x :
        w.adicCompletionIntegers L) : w.adicCompletion L) =
        Valued.v (x : v.adicCompletion K) ^ w.asIdeal.ramificationIdx A := by
    rw [adicCompletionIntegers.coe_algebraMap_of_liesOver, ← adicCompletion.valued_liesOver]
  have hLO : (IsLocalRing.maximalIdeal (w.adicCompletionIntegers L)).LiesOver
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
    refine (Ideal.liesOver_iff _ _).2 (Ideal.ext fun x ↦ ?_)
    rw [Ideal.under_def, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      adicCompletionIntegers.isUnit_iff_valued_eq_one,
      adicCompletionIntegers.isUnit_iff_valued_eq_one, hval]
    refine not_congr ⟨fun h ↦ by rw [h, one_pow], fun h ↦ ?_⟩
    by_contra hne
    exact (pow_lt_one₀ zero_le (lt_of_le_of_ne ((mem_adicCompletionIntegers _ _ _).mp x.property)
      hne) he).ne h
  -- `𝔪_w` is the only prime of `𝒪_w` over `𝔪_v`
  have : Algebra.IsIntegral (v.adicCompletionIntegers K) (w.adicCompletionIntegers L) :=
    Algebra.IsIntegral.of_finite _ _
  let : Unique ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).primesOver
      (w.adicCompletionIntegers L)) :=
    { default := ⟨IsLocalRing.maximalIdeal _, inferInstance, hLO⟩
      uniq q := Subtype.ext (IsLocalRing.eq_maximalIdeal (Ideal.primesOver.isMaximal q)) }
  have hsum : (IsLocalRing.maximalIdeal (w.adicCompletionIntegers L)).ramificationIdx
        (v.adicCompletionIntegers K) *
      (IsLocalRing.maximalIdeal (w.adicCompletionIntegers L)).inertiaDeg
        (v.adicCompletionIntegers K) =
      Module.finrank (v.adicCompletionIntegers K) (w.adicCompletionIntegers L) := by
    have h := Ideal.sum_ramification_inertia_eq_finrank
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) (w.adicCompletionIntegers L)
    rwa [Fintype.sum_unique] at h
  rw [IsFractionRing.finrank_eq (v.adicCompletionIntegers K) (v.adicCompletion K)
    (w.adicCompletionIntegers L) (w.adicCompletion L), ← hsum]
  congr 1
  · -- `e`: `𝔪_v 𝒪_w = 𝔪_w ^ e(w|v)`, comparing the valuations of uniformisers
    obtain ⟨πv, hπv, hmv⟩ := adicCompletionIntegers.exists_uniformizer K v
    obtain ⟨πw, hπw, hmw⟩ := adicCompletionIntegers.exists_uniformizer L w
    have hmap : (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).map
        (algebraMap (v.adicCompletionIntegers K) (w.adicCompletionIntegers L)) =
        IsLocalRing.maximalIdeal (w.adicCompletionIntegers L) ^ w.asIdeal.ramificationIdx A := by
      rw [hmv, Ideal.map_span, Set.image_singleton, hmw, Ideal.span_singleton_pow,
        Ideal.span_singleton_eq_span_singleton]
      have h : Valued.v ((algebraMap _ (w.adicCompletionIntegers L) πv :
          w.adicCompletionIntegers L) : w.adicCompletion L) =
          Valued.v ((πw ^ w.asIdeal.ramificationIdx A : w.adicCompletionIntegers L) :
            w.adicCompletion L) := by
        rw [hval, hπv, SubmonoidClass.coe_pow, map_pow, hπw]
      exact associated_of_dvd_dvd ((adicCompletionIntegers.integers L w).dvd_iff_le.2 h.ge)
        ((adicCompletionIntegers.integers L w).dvd_iff_le.2 h.le)
    have hqne := IsDiscreteValuationRing.not_a_field (w.adicCompletionIntegers L)
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
        (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
        (IsLocalRing.maximalIdeal (w.adicCompletionIntegers L))
        (by rw [hmap]; exact fun h ↦ hqne ((Ideal.pow_eq_bot he).1 h)), hmap]
    exact multiplicity_pow_self_of_prime (Ideal.prime_of_isPrime hqne inferInstance) _
  · -- `f`: the residue fields are `A ⧸ v` and `B ⧸ w`
    rw [Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)),
      Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal]
    refine (Algebra.finrank_eq_of_equiv_equiv (residueFieldEquivAdicCompletion K v)
      (residueFieldEquivAdicCompletion L w) ?_).symm
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ ?_)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      residueFieldEquivAdicCompletion_mk, Ideal.Quotient.algebraMap_mk_of_liesOver]
    refine (Ideal.Quotient.algebraMap_mk_of_liesOver (IsLocalRing.maximalIdeal _)
      (IsLocalRing.maximalIdeal _) _).trans (congrArg (IsLocalRing.residue _) (Subtype.ext ?_))
    rw [adicCompletionIntegers.coe_algebraMap_of_liesOver, algebraMap_adicCompletionIntegers_apply,
      algebraMap_adicCompletionIntegers_apply, adicCompletion.algebraMap_coe_of_liesOver,
      ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B L]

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

/-- For `w` over `v`, the local map `v → w` of the discrete valuation rings of the two places (the
restriction of `K → L`), as an algebra: the Dedekind domains `A = v`, `B = w` over which the
extension `K_v → L_w` of completions is `HeightOneSpectrum.adicCompletion.algebraOfLiesOver`. Not an
instance, like Mathlib's `Localization.AtPrime.algebraOfLiesOver`. -/
-- blueprint: def:local-extension
@[instance_reducible]
def algebraOfLiesOver (v : FinitePlace K) (w : FinitePlace L) [h : w.LiesOver v] :
    Algebra v.val w.val :=
  ((algebraMap K L).restrict v.val w.val fun x hx ↦ by
    rw [← h.comap_eq] at hx
    exact hx).toAlgebra

/-- The discrete valuation rings of places `w ∣ v` form a scalar tower `v ⊆ w ⊆ L`. -/
-- blueprint: def:local-extension
instance isScalarTower_algebraOfLiesOver (v : FinitePlace K) (w : FinitePlace L)
    [w.LiesOver v] :
    letI := algebraOfLiesOver v w
    IsScalarTower v.val w.val L :=
  letI := algebraOfLiesOver v w
  .of_algebraMap_eq fun _ ↦ rfl

/-- The discrete valuation ring of `w ∣ v` is a torsion-free module over that of `v`: `v → w` is
injective. -/
-- blueprint: def:local-extension
instance isTorsionFree_algebraOfLiesOver (v : FinitePlace K) (w : FinitePlace L)
    [w.LiesOver v] :
    letI := algebraOfLiesOver v w
    Module.IsTorsionFree v.val w.val :=
  letI := algebraOfLiesOver v w
  Module.isTorsionFree_iff_algebraMap_injective.2 fun _ _ h ↦
    Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))

/-- For `w ∣ v`, the maximal ideal of the discrete valuation ring `w` lies over that of `v`: an
element of `K` is a nonunit of `v = w ∩ K` iff it is a nonunit of `w`. -/
-- blueprint: def:local-extension
instance liesOver_toHeightOneSpectrum (v : FinitePlace K) (w : FinitePlace L)
    [h : w.LiesOver v] :
    letI := algebraOfLiesOver v w
    w.toHeightOneSpectrum.asIdeal.LiesOver v.toHeightOneSpectrum.asIdeal := by
  let := algebraOfLiesOver v w
  have hmem (x : K) : x ∈ v.val ↔ algebraMap K L x ∈ w.val := by
    rw [← h.comap_eq, ValuationSubring.mem_comap]
  refine ⟨Ideal.ext fun a ↦ ValuationSubring.coe_mem_nonunits_iff.symm.trans
    (Iff.trans ?_ ValuationSubring.coe_mem_nonunits_iff)⟩
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, hmem, map_inv₀]
  exact or_congr (map_eq_zero (algebraMap K L)).symm Iff.rfl

/-- For `w ∣ v`, `K → L` is uniformly continuous for the adic valuations of the two places:
Mathlib's `HeightOneSpectrum.uniformContinuous_algebraMap_liesOver` for the discrete valuation rings
`A = v`, `B = w` (`algebraOfLiesOver`). -/
-- blueprint: def:local-extension
theorem uniformContinuous_algebraMap_liesOver (v : FinitePlace K) (w : FinitePlace L)
    [w.LiesOver v] :
    UniformContinuous (algebraMap (WithVal (v.toHeightOneSpectrum.valuation K))
      (WithVal (w.toHeightOneSpectrum.valuation L))) :=
  let := algebraOfLiesOver v w
  HeightOneSpectrum.uniformContinuous_algebraMap_liesOver K L v.toHeightOneSpectrum
    w.toHeightOneSpectrum

/-- For `w` over `v`, the algebra `K_v → L_w`: the continuous extension of `K → L`, which is
uniformly continuous for the two adic valuations (`uniformContinuous_algebraMap_liesOver`). It is
`HeightOneSpectrum.adicCompletion.algebraOfLiesOver` for the discrete valuation rings `A = v`,
`B = w`. -/
-- blueprint: def:local-extension
instance instAlgebraCompletion {v : FinitePlace K} {w : FinitePlace L} [w.LiesOver v] :
    Algebra v.completion w.completion :=
  ((HeightOneSpectrum.adicCompletion.equiv L w.toHeightOneSpectrum).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal (v.toHeightOneSpectrum.valuation K))
        (WithVal (w.toHeightOneSpectrum.valuation L)))
        (uniformContinuous_algebraMap_liesOver v w).continuous).comp
      (HeightOneSpectrum.adicCompletion.equiv K v.toHeightOneSpectrum).toRingHom)).toAlgebra

/-- For `w` over `v`, the completions form a scalar tower `K ⊆ K_v ⊆ L_w`: `K_v → L_w` extends
`K → L`. -/
-- blueprint: def:local-extension
instance instIsScalarTowerCompletion {v : FinitePlace K} {w : FinitePlace L} [w.LiesOver v] :
    IsScalarTower K v.completion w.completion :=
  let := algebraOfLiesOver v w
  HeightOneSpectrum.adicCompletion.isScalarTower_of_liesOver K L v.toHeightOneSpectrum
    w.toHeightOneSpectrum

/-- For `w` over `v`, `L_w` is a topological `K_v`-module: `K_v → L_w` is continuous. -/
-- blueprint: def:local-extension
instance instContinuousSMulCompletion {v : FinitePlace K} {w : FinitePlace L} [w.LiesOver v] :
    ContinuousSMul v.completion w.completion :=
  let := algebraOfLiesOver v w
  HeightOneSpectrum.adicCompletion.continuousSMul_of_liesOver K L v.toHeightOneSpectrum
    w.toHeightOneSpectrum

/-- For `L / K` finite and `w` over `v`, `L_w` is finite-dimensional over `K_v`:
`HeightOneSpectrum.adicCompletion.finiteDimensional_of_liesOver` for the discrete valuation rings
`A = v`, `B = w`. (NSW VIII §1: `K_𝔓 = i_𝔓(K) k_𝔭`.) -/
-- blueprint: def:local-extension
instance instFiniteDimensionalCompletion [FiniteDimensional K L] {v : FinitePlace K}
    {w : FinitePlace L} [w.LiesOver v] : FiniteDimensional v.completion w.completion :=
  let := algebraOfLiesOver v w
  HeightOneSpectrum.adicCompletion.finiteDimensional_of_liesOver K L v.toHeightOneSpectrum
    w.toHeightOneSpectrum

/-- For `w` over `v`, `K_v → L_w` is a valuative extension, so `LocalField.*` applies to
`L_w / K_v`: `HeightOneSpectrum.adicCompletion.valuativeExtension_of_liesOver` for the discrete
valuation rings `A = v`, `B = w`. -/
-- blueprint: def:local-extension
instance instValuativeExtensionCompletion {v : FinitePlace K} {w : FinitePlace L}
    [w.LiesOver v] : ValuativeExtension v.completion w.completion :=
  let := algebraOfLiesOver v w
  HeightOneSpectrum.adicCompletion.valuativeExtension_of_liesOver K L v.toHeightOneSpectrum
    w.toHeightOneSpectrum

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

end Place

end IsGlobalField

namespace IsDedekindDomain.HeightOneSpectrum

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- A Dedekind domain `R` lies in its localisation `R_v` at a height-one prime `v`. -/
-- blueprint: thm:place-action-transitive
theorem algebraMap_mem_valuationSubringAtPrime (v : HeightOneSpectrum R) (r : R) :
    algebraMap R K r ∈ v.valuationSubringAtPrime K :=
  ⟨r, 1, v.asIdeal.primeCompl.one_mem, by simp⟩

/-- The elements of `R` outside a height-one prime `v` are invertible in `R_v`. -/
-- blueprint: thm:place-action-transitive
theorem inv_algebraMap_mem_valuationSubringAtPrime (v : HeightOneSpectrum R) {s : R}
    (hs : s ∉ v.asIdeal) : (algebraMap R K s)⁻¹ ∈ v.valuationSubringAtPrime K :=
  ⟨1, s, hs, by simp⟩

/-- The localisation `R_v` is contained in every valuation subring of `K` which contains `R` and in
which the elements of `R` outside `v` are invertible. -/
-- blueprint: thm:place-action-transitive
theorem valuationSubringAtPrime_le {A : ValuationSubring K} (v : HeightOneSpectrum R)
    (hR : ∀ r : R, algebraMap R K r ∈ A) (hv : ∀ s ∉ v.asIdeal, (algebraMap R K s)⁻¹ ∈ A) :
    v.valuationSubringAtPrime K ≤ A := by
  rintro _ ⟨c, s, hs, rfl⟩
  exact A.mul_mem _ _ (hR c) (hv s hs)

/-- A height-one prime `v` of `R` is the trace on `R` of the maximal ideal of `R_v`: `r ∈ v` if and
only if `v(r) < 1`. -/
-- blueprint: thm:place-action-transitive
theorem algebraMap_mem_nonunits_valuationSubringAtPrime_iff (v : HeightOneSpectrum R) (r : R) :
    algebraMap R K r ∈ (v.valuationSubringAtPrime K).nonunits ↔ r ∈ v.asIdeal := by
  rw [ValuationSubring.mem_nonunits_iff, valuationSubringAtPrime_eq_valuationSubring,
    ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one,
    valuation_lt_one_iff_mem]

end IsDedekindDomain.HeightOneSpectrum

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L]

/-- The nonunits of `A.comap f` are the preimage of the nonunits of `A`. -/
-- blueprint: thm:place-action-transitive
theorem mem_nonunits_comap {A : ValuationSubring L} {f : K →+* L} {x : K} :
    x ∈ (A.comap f).nonunits ↔ f x ∈ A.nonunits := by
  rw [mem_nonunits_iff_or, mem_nonunits_iff_or, mem_comap, map_inv₀, map_eq_zero]

/-- A valuation subring contains `x` if and only if it contains a positive power of `x`. -/
-- blueprint: thm:place-action-transitive
theorem pow_mem_iff (A : ValuationSubring K) {x : K} {n : ℕ} (hn : n ≠ 0) :
    x ^ n ∈ A ↔ x ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_pow,
    pow_le_one_iff_of_nonneg zero_le hn]

section PurelyInseparable

variable [Algebra K L] [IsPurelyInseparable.HasExponent K L] (p : ℕ) [ExpChar K p]

/-- For `L / K` purely inseparable of exponent `≤ n`, a valuation subring `A` of `L` is recovered
from its restriction to `K` along the Frobenius `F : L → K`, `F(x) = x ^ p ^ n`: `x ∈ A` if and
only if `x ^ p ^ n ∈ A ∩ K`. -/
-- blueprint: thm:place-action-transitive
theorem comap_comap_iterateFrobenius (A : ValuationSubring L) {n : ℕ}
    (hn : IsPurelyInseparable.exponent K L ≤ n) :
    (A.comap (algebraMap K L)).comap (IsPurelyInseparable.iterateFrobenius K L p hn) = A := by
  ext x
  rw [mem_comap, mem_comap, IsPurelyInseparable.algebraMap_iterateFrobenius,
    A.pow_mem_iff (expChar_pow_pos K p n).ne']

/-- For `L / K` purely inseparable of exponent `≤ n`, the pullback of a valuation subring `A` of
`K` along the Frobenius `F : L → K`, `F(x) = x ^ p ^ n`, lies over `A`. -/
-- blueprint: thm:place-action-transitive
theorem comap_iterateFrobenius_comap (A : ValuationSubring K) {n : ℕ}
    (hn : IsPurelyInseparable.exponent K L ≤ n) :
    (A.comap (IsPurelyInseparable.iterateFrobenius K L p hn)).comap (algebraMap K L) = A := by
  ext x
  rw [mem_comap, mem_comap, IsPurelyInseparable.iterateFrobenius_algebraMap,
    A.pow_mem_iff (expChar_pow_pos K p n).ne']

end PurelyInseparable

variable (K L) in
/-- In a purely inseparable extension `L / K` with exponent (e.g. a finite one), a valuation
subring of `L` is determined by its restriction to `K` (`comap_comap_iterateFrobenius`). -/
-- blueprint: thm:place-action-transitive
theorem comap_algebraMap_injective_of_isPurelyInseparable [Algebra K L]
    [IsPurelyInseparable.HasExponent K L] :
    Function.Injective fun A : ValuationSubring L ↦ A.comap (algebraMap K L) := fun A B h ↦ by
  obtain ⟨p, _⟩ := ExpChar.exists K
  rw [← comap_comap_iterateFrobenius (K := K) p A le_rfl,
    ← comap_comap_iterateFrobenius (K := K) p B le_rfl]
  exact congrArg (comap · _) h

section IntegralClosure

variable [Algebra K L] (A : ValuationSubring K) {B : Type*} [CommRing B] [Algebra A B]
  [Algebra B L] [IsScalarTower A B L] [IsIntegralClosure B A L]

/-- The integral closure `B` of a valuation subring `A` of `K` in an extension `L` lies in every
valuation subring of `L` over `A`: valuation subrings are integrally closed. -/
-- blueprint: thm:place-action-transitive
theorem algebraMap_mem_of_comap_eq {W : ValuationSubring L} (hW : W.comap (algebraMap K L) = A)
    (b : B) : algebraMap B L b ∈ W := by
  have hA (a : A) : algebraMap A L a ∈ W := by
    rw [IsScalarTower.algebraMap_apply A K L, ← mem_comap, hW]
    exact a.property
  have hb : IsIntegral W (algebraMap B L b) :=
    IsIntegral.map_of_comp_eq ((algebraMap A L).codRestrict W hA) (RingHom.id L) rfl
      (IsIntegralClosure.isIntegral A L b).algebraMap
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hb
  exact hy ▸ y.property

variable [IsDedekindDomain B] [IsFractionRing B L]

/-- For a proper valuation subring `A` of `K` whose integral closure `B` in `L` is a Dedekind domain
with fraction field `L`, every valuation subring `W` of `L` over `A` is the localisation `B_Q` at
a height-one prime `Q` of `B` over the maximal ideal of `A`: `W ⊇ B`
(`algebraMap_mem_of_comap_eq`), so `W = B_Q` for `Q = 𝔪_W ∩ B`
(`HeightOneSpectrum.exists_valuationSubringAtPrime_eq`), and `Q ∩ A = 𝔪_W ∩ A = 𝔪_A`. -/
-- blueprint: thm:place-action-transitive
theorem exists_heightOneSpectrum_of_comap_eq (hA : A ≠ ⊤) {W : ValuationSubring L}
    (hW : W.comap (algebraMap K L) = A) :
    ∃ Q : HeightOneSpectrum B, Q.asIdeal.LiesOver (IsLocalRing.maximalIdeal A) ∧
      Q.valuationSubringAtPrime L = W := by
  have hWtop : W ≠ ⊤ := by
    rintro rfl
    exact hA (hW.symm.trans (top_unique fun x _ ↦ mem_comap.2 (mem_top _)))
  obtain ⟨Q, hQ⟩ := HeightOneSpectrum.exists_valuationSubringAtPrime_eq hWtop
    (algebraMap_mem_of_comap_eq A (B := B) hW)
  refine ⟨Q, (Ideal.liesOver_iff _ _).2 (Ideal.ext fun a ↦ ?_), hQ⟩
  rw [Ideal.under_def, Ideal.mem_comap,
    ← HeightOneSpectrum.algebraMap_mem_nonunits_valuationSubringAtPrime_iff (K := L), hQ,
    ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A K L,
    ← mem_nonunits_comap, hW]
  exact coe_mem_nonunits_iff.symm

end IntegralClosure

end ValuationSubring

namespace NumberField.InfinitePlace

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- For `L / K` finite, finitely many infinite places of `L` lie over a given infinite place `v` of
`K`: such a place is `mk ψ` for an embedding `ψ : L → ℂ` extending the embedding of `v` or its
conjugate, and each embedding of `K` has finitely many extensions (`minpoly.AlgHom.fintype`). -/
-- blueprint: thm:place-action-transitive
theorem finite_setOf_comap_eq [FiniteDimensional K L] (v : InfinitePlace K) :
    {w : InfinitePlace L | w.comap (algebraMap K L) = v}.Finite := by
  have hfin (φ : K →+* ℂ) : {ψ : L →+* ℂ | ψ.comp (algebraMap K L) = φ}.Finite := by
    let := φ.toAlgebra
    refine (Set.finite_range fun f : L →ₐ[K] ℂ ↦ (f : L →+* ℂ)).subset fun ψ hψ ↦ ?_
    exact ⟨{ ψ with commutes' := fun k ↦ RingHom.congr_fun hψ k }, rfl⟩
  refine (((hfin v.embedding).union (hfin (ComplexEmbedding.conjugate v.embedding))).image
    mk).subset fun w (hw : w.comap (algebraMap K L) = v) ↦ ⟨w.embedding, ?_, mk_embedding w⟩
  have hw' : mk (w.embedding.comp (algebraMap K L)) = mk v.embedding := by
    rw [← comap_mk, mk_embedding, mk_embedding, hw]
  rcases mk_eq_iff.1 hw' with h | h
  · exact Or.inl h
  · refine Or.inr (?_ : w.embedding.comp (algebraMap K L) = star v.embedding)
    rw [← h, star_star]

end NumberField.InfinitePlace

namespace IsGlobalField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

namespace FinitePlace

/-- For `L / K` finite Galois, `Gal(L/K)` acts transitively on the finite places of `L` over a
given finite place `v` of `K`. The integral closure `B` of the discrete valuation ring `v` in `L`
is a Dedekind domain on which `Gal(L/K)` acts with invariants `v`; the places `w, w'` over `v`
are the localisations `B_Q`, `B_Q'` at primes over `𝔪_v`
(`ValuationSubring.exists_heightOneSpectrum_of_comap_eq`), `Q' = σ Q` for some `σ`
(`Algebra.IsInvariant.exists_smul_of_under_eq`), and then `B_Q' ≤ σ w`, an equality of discrete
valuation rings. (NSW VIII §1: the primes `𝔓 ∣ 𝔭` are conjugate.) -/
-- blueprint: thm:place-action-transitive
theorem exists_smul_eq_of_comap_eq [FiniteDimensional K L] [IsGalois K L] {w w' : FinitePlace L}
    (h : w.comap K = w'.comap K) : ∃ σ : Gal(L/K), σ • w.val = w'.val := by
  let A := (w.comap K).val
  let B := integralClosure A L
  have : IsDedekindDomain B := integralClosure.isDedekindDomain A K L
  have : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  let := IsIntegralClosure.MulSemiringAction A K L B
  have := Algebra.isInvariant_of_isGalois A K L B
  have : SMulCommClass Gal(L/K) A B := ⟨fun σ a b ↦ map_smul (galRestrict A K L B σ) a b⟩
  have hA : A ≠ ⊤ := (w.comap K).val.ne_top_of_isDiscreteValuationRing
  obtain ⟨Q, hQ, hQw⟩ := A.exists_heightOneSpectrum_of_comap_eq (B := B) hA (W := w.val) rfl
  obtain ⟨Q', hQ', hQw'⟩ := A.exists_heightOneSpectrum_of_comap_eq (B := B) hA (W := w'.val)
    (congrArg Subtype.val h.symm)
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B Gal(L/K) Q.asIdeal Q'.asIdeal
    (hQ.over.symm.trans hQ'.over)
  have hBL (τ : Gal(L/K)) (b : B) : τ⁻¹ • algebraMap B L b = algebraMap B L (τ⁻¹ • b) :=
    (algebraMap_galRestrict_apply A τ⁻¹ b).symm
  have := w.val.isDiscreteValuationRing_pointwise_smul σ
  refine ⟨σ, (ValuationSubring.eq_of_le_of_ne_top _ (Q'.valuationSubringAtPrime_le
    (fun b ↦ ?_) fun s hs ↦ ?_) (σ • w.val).ne_top_of_isDiscreteValuationRing).symm.trans hQw'⟩
  · rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, hBL]
    exact A.algebraMap_mem_of_comap_eq rfl _
  · rw [hσ, Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hs
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, smul_inv'', hBL, ← hQw]
    exact Q.inv_algebraMap_mem_valuationSubringAtPrime hs

/-- For `L / K` finite separable, finitely many finite places of `L` lie over a given finite place
`v` of `K`: they are localisations of the integral closure `B` of `v` in `L`, a Dedekind domain, at
the finitely many primes over `𝔪_v` (`IsDedekindDomain.primesOver_finite`). -/
-- blueprint: thm:place-action-transitive
theorem finite_comap_eq_of_isSeparable [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (v : FinitePlace K) : {w : FinitePlace L | w.comap K = v}.Finite := by
  let A := v.val
  let B := integralClosure A L
  have : IsDedekindDomain B := integralClosure.isDedekindDomain A K L
  have : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  have hA : A ≠ ⊤ := v.val.ne_top_of_isDiscreteValuationRing
  have hfin : {Q : HeightOneSpectrum B |
      Q.asIdeal ∈ (IsLocalRing.maximalIdeal A).primesOver B}.Finite :=
    (IsDedekindDomain.primesOver_finite _ B).preimage fun _ _ _ _ h ↦ HeightOneSpectrum.ext h
  refine (hfin.image (HeightOneSpectrum.toFinitePlace L)).subset fun w hw ↦ ?_
  obtain ⟨Q, hQ, hQw⟩ := A.exists_heightOneSpectrum_of_comap_eq (B := B) hA (W := w.val)
    (congrArg Subtype.val hw)
  exact ⟨Q, ⟨Q.isPrime, hQ⟩, Subtype.ext hQw⟩

/-- For `L / K` finite, finitely many finite places of `L` lie over a given finite place of `K`:
restriction to the separable closure `E` of `K` in `L` is injective on the finite places of `L`,
`L / E` being purely inseparable
(`ValuationSubring.comap_algebraMap_injective_of_isPurelyInseparable`), and `E / K` is separable
(`finite_comap_eq_of_isSeparable`). -/
-- blueprint: thm:place-action-transitive
theorem finite_comap_eq [FiniteDimensional K L] (v : FinitePlace K) :
    {w : FinitePlace L | w.comap K = v}.Finite := by
  let E := separableClosure K L
  have hinj : Function.Injective (FinitePlace.comap (L := L) E) := fun w₁ w₂ h ↦ Subtype.ext
    (ValuationSubring.comap_algebraMap_injective_of_isPurelyInseparable E L
      (congrArg Subtype.val h))
  refine ((finite_comap_eq_of_isSeparable (L := E) v).preimage hinj.injOn).subset fun w hw ↦ ?_
  refine Eq.trans (Subtype.ext ?_) (hw : w.comap K = v)
  exact (w.val.comap_comap _ _).trans
    (congrArg w.val.comap (IsScalarTower.algebraMap_eq K E L).symm)

end FinitePlace

namespace Place

/-- For `L / K` finite Galois, `Gal(L/K)` acts transitively on the places of `L` over a given place
of `K`: at finite places by `FinitePlace.exists_smul_eq_of_comap_eq`, at infinite places by
Mathlib's `NumberField.InfinitePlace.exists_smul_eq_of_comap_eq`. (NSW VIII §1:
`I_K(𝔭) = ∏_{σ ∈ G/G_𝔭} K_{σ𝔓}ˣ`.) -/
-- blueprint: thm:place-action-transitive
theorem exists_smul_eq_of_comap_eq [FiniteDimensional K L] [IsGalois K L] (w w' : Place L)
    (h : w.comap K = w'.comap K) : ∃ σ : Gal(L/K), σ • w = w' := by
  rcases w with w | w <;> rcases w' with w' | w'
  · obtain ⟨σ, hσ⟩ := FinitePlace.exists_smul_eq_of_comap_eq (Sum.inl_injective h)
    exact ⟨σ, congrArg Sum.inl (Subtype.ext hσ)⟩
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inr_ne_inl h).elim
  · obtain ⟨σ, hσ⟩ := NumberField.InfinitePlace.exists_smul_eq_of_comap_eq (Sum.inr_injective h)
    exact ⟨σ, congrArg Sum.inr hσ⟩

/-- For `L / K` finite, there are finitely many places of `L` over a given place of `K`
(`FinitePlace.finite_comap_eq`, `NumberField.InfinitePlace.finite_setOf_comap_eq`). -/
-- blueprint: thm:place-action-transitive
theorem finite_comap_eq [FiniteDimensional K L] (v : Place K) :
    {w : Place L | w.comap K = v}.Finite := by
  rcases v with v | v
  · refine ((FinitePlace.finite_comap_eq v).image Sum.inl).subset ?_
    rintro (w | w) hw
    · exact ⟨w, Sum.inl_injective hw, rfl⟩
    · exact (Sum.inr_ne_inl hw).elim
  · refine ((NumberField.InfinitePlace.finite_setOf_comap_eq v).image Sum.inr).subset ?_
    rintro (w | w) hw
    · exact (Sum.inl_ne_inr hw).elim
    · exact ⟨w, Sum.inr_injective hw, rfl⟩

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

/-- For `L / K` finite and `w` over `v`, `L_w` is finite-dimensional over `K_v`:
`FinitePlace.instFiniteDimensionalCompletion` at finite places; at infinite places `[L_w : K_v]` is
`1` or `2` (Mathlib's `NumberField.InfinitePlace.IsUnramified.finrank_eq_one` and
`NumberField.InfinitePlace.IsRamified.finrank_eq_two`). -/
-- blueprint: def:local-extension
instance finiteDimensional_completion [FiniteDimensional K L] (v : Place K) (w : Place L)
    [w.LiesOver v] : FiniteDimensional v.completion w.completion := by
  obtain ⟨rfl⟩ := ‹w.LiesOver v›
  rcases w with w | w
  · exact FinitePlace.instFiniteDimensionalCompletion (v := w.comap K) (w := w)
  · have : w.val.LiesOver (w.comap (algebraMap K L)).val := ⟨rfl⟩
    let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    have hpos : 0 < Module.finrank (w.comap (algebraMap K L)).Completion w.Completion := by
      rcases w.isUnramified_or_isRamified K with hw | hw
      · rw [hw.finrank_eq_one (w.comap (algebraMap K L))]
        exact one_pos
      · rw [hw.finrank_eq_two (w.comap (algebraMap K L))]
        exact two_pos
    exact (.of_finrank_pos hpos :
      FiniteDimensional (w.comap (algebraMap K L)).Completion w.Completion)

/-- For `w` over `v`, `L_w` is a topological `K_v`-module: `K_v → L_w` is continuous
(`FinitePlace.instContinuousSMulCompletion` at finite places, Mathlib's
`AbsoluteValue.Completion.continuous_map` at infinite places). -/
-- blueprint: def:local-extension
instance continuousSMul_completion [Algebra.IsAlgebraic K L] (v : Place K) (w : Place L)
    [w.LiesOver v] : ContinuousSMul v.completion w.completion := by
  obtain ⟨rfl⟩ := ‹w.LiesOver v›
  rcases w with w | w
  · exact FinitePlace.instContinuousSMulCompletion (v := w.comap K) (w := w)
  · have : w.val.LiesOver (w.comap (algebraMap K L)).val := ⟨rfl⟩
    let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    exact (inferInstance : ContinuousSMul (w.comap (algebraMap K L)).Completion w.Completion)

/-- For `w` over `v`, `K_v → L_w` extends `K → L` (`FinitePlace.instIsScalarTowerCompletion` at
finite places, Mathlib's `AbsoluteValue.Completion.map_coe` at infinite places). -/
-- blueprint: def:local-extension
theorem algebraMap_completion_algebraMap [Algebra.IsAlgebraic K L] (v : Place K) (w : Place L)
    [w.LiesOver v] (k : K) :
    algebraMap v.completion w.completion (algebraMap K v.completion k) =
      algebraMap L w.completion (algebraMap K L k) := by
  obtain ⟨rfl⟩ := ‹w.LiesOver v›
  rcases w with w | w
  · exact (IsScalarTower.algebraMap_apply K (w.comap K).completion w.completion k).symm.trans
      (IsScalarTower.algebraMap_apply K L w.completion k)
  · have : w.val.LiesOver (w.comap (algebraMap K L)).val := ⟨rfl⟩
    let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    have key : algebraMap (w.comap (algebraMap K L)).Completion w.Completion
        (algebraMap K (w.comap (algebraMap K L)).Completion k) =
          algebraMap L w.Completion (algebraMap K L k) := by
      rw [AbsoluteValue.Completion.algebraMap_apply_of_liesOver,
        AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.algebraMap_def,
        AbsoluteValue.Completion.map_coe]
      rfl
    exact key

/-- The completions in a tower `K ⊆ L ⊆ M` of places `u`, `v ∣ u`, `w ∣ v` form a scalar tower
`K_u ⊆ L_v ⊆ M_w`: `K_u → M_w` and `K_u → L_v → M_w` are continuous
(`continuousSMul_completion`) and agree on the dense subfield `K` (`Place.denseRange_algebraMap`,
`algebraMap_completion_algebraMap`), so they are equal (uniqueness of continuous extensions). -/
-- blueprint: def:local-extension
instance isScalarTower_completion {M : Type} [Field M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [Algebra.IsAlgebraic K L] [Algebra.IsAlgebraic L M]
    [Algebra.IsAlgebraic K M] (u : Place K) (v : Place L) (w : Place M) [v.LiesOver u]
    [w.LiesOver v] [w.LiesOver u] :
    IsScalarTower u.completion v.completion w.completion := by
  have : T2Space w.completion := by
    rcases w with w | w
    · exact inferInstanceAs (T2Space w.completion)
    · exact inferInstanceAs (T2Space w.Completion)
  refine .of_algebraMap_eq fun x ↦ congrFun ((denseRange_algebraMap u).equalizer
    (continuous_algebraMap u.completion w.completion)
    ((continuous_algebraMap v.completion w.completion).comp
      (continuous_algebraMap u.completion v.completion)) (funext fun k ↦ ?_)) x
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
    algebraMap_completion_algebraMap u w, algebraMap_completion_algebraMap u v,
    algebraMap_completion_algebraMap v w, IsScalarTower.algebraMap_apply K L M]

end Place

namespace FinitePlace

/-- For `L / K` finite separable, every finite place `v` of `K` has a finite place of `L` above it:
the localisation of the integral closure `B` of `v` in `L`, a Dedekind domain, at a prime over
`𝔪_v` (which exists, `B` being integral over `v`) restricts to a valuation subring of `K`
containing `v` and different from `K`, hence to `v`. -/
-- blueprint: thm:place-action-transitive
theorem exists_comap_eq_of_isSeparable [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (v : FinitePlace K) : ∃ w : FinitePlace L, w.comap K = v := by
  let A := v.val
  let B := integralClosure A L
  have : IsDedekindDomain B := integralClosure.isDedekindDomain A K L
  have : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 <| by
    refine Function.Injective.of_comp (f := algebraMap B L) ?_
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq A K L,
      RingHom.coe_comp]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  obtain ⟨⟨P, hP, hPv⟩⟩ := Ideal.nonempty_primesOver (S := B) (IsLocalRing.maximalIdeal A)
  let Q : HeightOneSpectrum B :=
    ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field A) P⟩
  refine ⟨HeightOneSpectrum.toFinitePlace L Q, Subtype.ext (ValuationSubring.eq_of_le_of_ne_top A
    (fun a ha ↦ ?_) (ValuationSubring.comap_algebraMap_ne_top
      (HeightOneSpectrum.toFinitePlace L Q).val.ne_top_of_isDiscreteValuationRing)).symm⟩
  have := Q.algebraMap_mem_valuationSubringAtPrime (K := L) (algebraMap A B ⟨a, ha⟩)
  rwa [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A K L] at this

/-- For `L / K` finite, every finite place `v` of `K` has a finite place of `L` above it: take a
place `u` of the separable closure `E` of `K` in `L` over `v`
(`exists_comap_eq_of_isSeparable`) and its pullback along the Frobenius `F : L → E`,
`F(x) = x ^ p ^ n` (`ValuationSubring.comap_iterateFrobenius_comap`), a discrete valuation ring
(`ValuationSubring.isDiscreteValuationRing_comap`). This is `Place.exists_comap_eq` at finite
places, stated for finite `L / K`: the algebraic form fails, an algebraically closed field having
no discrete valuation subring. -/
-- blueprint: thm:place-action-transitive
theorem exists_comap_eq [FiniteDimensional K L] (v : FinitePlace K) :
    ∃ w : FinitePlace L, w.comap K = v := by
  let E := separableClosure K L
  obtain ⟨u, hu⟩ := exists_comap_eq_of_isSeparable (L := E) v
  obtain ⟨p, _⟩ := ExpChar.exists E
  let F := IsPurelyInseparable.iterateFrobenius E L p le_rfl
  have hu' := ValuationSubring.comap_iterateFrobenius_comap (L := L) p u.val le_rfl
  have hne : u.val.comap F ≠ ⊤ := fun h ↦ u.val.ne_top_of_isDiscreteValuationRing <| by
    rw [← hu', h]
    exact top_unique fun x _ ↦ ValuationSubring.mem_comap.2 (ValuationSubring.mem_top _)
  refine ⟨⟨u.val.comap F, u.val.isDiscreteValuationRing_comap hne⟩, Subtype.ext ?_⟩
  calc (u.val.comap F).comap (algebraMap K L)
      = ((u.val.comap F).comap (algebraMap E L)).comap (algebraMap K E) :=
        (congrArg (u.val.comap F).comap (IsScalarTower.algebraMap_eq K E L)).trans
          ((u.val.comap F).comap_comap _ _).symm
    _ = v.val := by rw [hu']; exact congrArg Subtype.val hu

end FinitePlace

namespace Place

/-- Every place of `K` has a place of the finite extension `L` above it: at finite places by
`FinitePlace.exists_comap_eq`, at infinite places by Mathlib's
`NumberField.InfinitePlace.comap_surjective`. (NSW VIII §1: for each `𝔭` there are primes
`𝔓 ∣ 𝔭`.) -/
-- blueprint: thm:place-action-transitive
theorem exists_comap_eq [FiniteDimensional K L] (v : Place K) : ∃ w : Place L, w.comap K = v := by
  rcases v with v | v
  · obtain ⟨w, hw⟩ := FinitePlace.exists_comap_eq (L := L) v
    exact ⟨.inl w, congrArg Sum.inl hw⟩
  · obtain ⟨w, hw⟩ := NumberField.InfinitePlace.comap_surjective (K := L) v
    exact ⟨.inr w, congrArg Sum.inr hw⟩

variable (L) in
/-- A chosen place `w ∣ v` of `L` above a place `v` of `K` (NSW VIII §1: "for each `𝔭` we fix a
prime `𝔓 ∣ 𝔭`"); the constructions below do not depend on the choice. -/
-- blueprint: thm:place-action-transitive
def over [FiniteDimensional K L] (v : Place K) : Place L :=
  (exists_comap_eq (L := L) v).choose

/-- The chosen place `over L v` lies over `v`: the specification of `Place.over`. -/
-- blueprint: thm:place-action-transitive
instance liesOver_over [FiniteDimensional K L] (v : Place K) : (over L v).LiesOver v :=
  ⟨(exists_comap_eq (L := L) v).choose_spec⟩

variable (K) in
open Polynomial in
/-- A global field has a place: an infinite place if it is a number field (Mathlib's
`NumberField.InfinitePlace K` is nonempty), and otherwise a finite place over the finite place of
`𝔽_p(t)` at a maximal ideal of `𝔽_p[t]` (`HeightOneSpectrum.toFinitePlace`), places extending
along the finite extension `K / 𝔽_p(t)` (`FinitePlace.exists_comap_eq`). (Not in NSW; standard.) -/
-- blueprint: thm:place-action-transitive
instance instNonempty [IsGlobalField K] : Nonempty (Place K) := by
  obtain _ | ⟨p, _, _, _⟩ := IsGlobalField.out (K := K)
  · exact ⟨.inr (Classical.arbitrary _)⟩
  · -- the place of `𝔽_p(t)` at a maximal ideal of `𝔽_p[t]`, which is not a field
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (ZMod p)[X]
    let 𝔭 : IsDedekindDomain.HeightOneSpectrum (ZMod p)[X] :=
      ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (Polynomial.not_isField _)⟩
    obtain ⟨w, -⟩ := FinitePlace.exists_comap_eq (L := K) (𝔭.toFinitePlace (RatFunc (ZMod p)))
    exact ⟨.inl w⟩

variable (K) in
/-- The local degree `[L_w : K_v]` of a place `w` of `L` over `v = w|_K`. -/
-- blueprint: def:local-extension
def localDegree [Algebra.IsAlgebraic K L] (w : Place L) : ℕ :=
  Module.finrank (w.comap K).completion w.completion

end Place

namespace FinitePlace

/-- For `w` over `v`, the local degree `[L_w : K_{w|_K}]` is `[L_w : K_v]`. -/
-- blueprint: thm:local-degree
theorem finrank_comap_completion [Algebra.IsAlgebraic K L] {v : FinitePlace K}
    (w : FinitePlace L) [w.LiesOver v] :
    Module.finrank (w.comap K).completion w.completion =
      Module.finrank v.completion w.completion := by
  obtain ⟨h⟩ := ‹w.LiesOver v›
  obtain rfl : w.comap K = v := Subtype.ext h
  rfl

/-- Every height-one prime `Q` of the integral closure `B` of the discrete valuation ring of a
finite place `v` in `L / K` algebraic gives a place `B_Q` over `v`: its restriction to `K` is a
valuation subring containing `v` and different from `K`, hence `v`. -/
-- blueprint: thm:local-degree
theorem comap_toFinitePlace_integralClosure [Algebra.IsAlgebraic K L] (v : FinitePlace K)
    [IsDedekindDomain (integralClosure v.val L)] [IsFractionRing (integralClosure v.val L) L]
    (Q : HeightOneSpectrum (integralClosure v.val L)) :
    (Q.toFinitePlace L).comap K = v := by
  refine Subtype.ext (ValuationSubring.eq_of_le_of_ne_top v.val (fun a ha ↦ ?_)
    (ValuationSubring.comap_algebraMap_ne_top
      (HeightOneSpectrum.toFinitePlace L Q).val.ne_top_of_isDiscreteValuationRing)).symm
  have := Q.algebraMap_mem_valuationSubringAtPrime (K := L)
    (algebraMap v.val (integralClosure v.val L) ⟨a, ha⟩)
  rwa [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply v.val K L] at this

/-- For a Dedekind domain `B ⊇ v` with fraction field `L` and a height-one prime `Q` of `B` over
`𝔪_v`, the local degree at the finite place `B_Q` is that of the Dedekind-form completion `L_Q`:
`HeightOneSpectrum.adicCompletionRingEquiv` is `K_v`-linear, both `K_v`-algebra structures being
continuous and extending `K → L`. -/
-- blueprint: thm:local-degree
theorem finrank_completion_toFinitePlace (v : FinitePlace K) {B : Type*} [CommRing B]
    [IsDedekindDomain B] [Algebra v.val B] [Module.IsTorsionFree v.val B] [Algebra B L]
    [IsFractionRing B L] [IsScalarTower v.val B L] (Q : HeightOneSpectrum B)
    [Q.asIdeal.LiesOver v.toHeightOneSpectrum.asIdeal] [(Q.toFinitePlace L).LiesOver v] :
    letI := HeightOneSpectrum.adicCompletion.algebraOfLiesOver K L v.toHeightOneSpectrum Q
    Module.finrank v.completion (Q.toFinitePlace L).completion =
      Module.finrank v.completion (Q.adicCompletion L) := by
  let := HeightOneSpectrum.adicCompletion.algebraOfLiesOver K L v.toHeightOneSpectrum Q
  have := HeightOneSpectrum.adicCompletion.isScalarTower_of_liesOver K L v.toHeightOneSpectrum Q
  let ψ := HeightOneSpectrum.adicCompletionRingEquiv L Q
  refine (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _) ψ.toRingEquiv ?_).symm
  refine RingHom.ext fun x ↦ congrFun ((HeightOneSpectrum.denseRange_algebraMap K
    v.toHeightOneSpectrum).equalizer
    (continuous_algebraMap v.completion (Q.toFinitePlace L).completion)
    (ψ.continuous.comp (HeightOneSpectrum.adicCompletion.continuous_algebraMap_of_liesOver K L _ Q))
    (funext fun k ↦ ?_)) x
  simp only [Function.comp_apply]
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K L,
    ← IsScalarTower.algebraMap_apply K v.completion (Q.adicCompletion L),
    IsScalarTower.algebraMap_apply K L (Q.adicCompletion L)]
  exact (ψ.commutes _).symm

/-- `∑_{w ∣ v} [L_w : K_v] = [L : K]` at a finite place `v`, for `L / K` finite separable. The
integral closure `B` of `v` in `L` is a finite (`L / K` separable), torsion-free module over the
discrete valuation ring `v`, so Mathlib's `Ideal.sum_ramification_inertia_eq_finrank` gives
`∑_Q e(Q) f(Q) = [B : v] = [L : K]` over the primes `Q` of `B` over `𝔪_v`; these correspond to the
places `B_Q` over `v` (`ValuationSubring.exists_heightOneSpectrum_of_comap_eq`,
`comap_toFinitePlace_integralClosure`), with local degree `e(Q) f(Q)`
(`finrank_completion_toFinitePlace`,
`HeightOneSpectrum.finrank_adicCompletion_eq_ramificationIdx_mul_inertiaDeg`). -/
-- blueprint: thm:local-degree
theorem sum_finrank_completion_of_isSeparable [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (v : FinitePlace K) :
    ∑ᶠ (w : FinitePlace L) (_ : w.comap K = v), Module.finrank (w.comap K).completion w.completion =
      Module.finrank K L := by
  let A := v.val
  let B := integralClosure A L
  have : IsDedekindDomain B := integralClosure.isDedekindDomain A K L
  have : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  have : Module.Finite A B := IsIntegralClosure.finite A K L B
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 <| by
    refine Function.Injective.of_comp (f := algebraMap B L) ?_
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq A K L,
      RingHom.coe_comp]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have hp : v.toHeightOneSpectrum.asIdeal ≠ ⊥ := v.toHeightOneSpectrum.ne_bot
  let : Fintype (v.toHeightOneSpectrum.asIdeal.primesOver B) :=
    (IsDedekindDomain.primesOver_finite v.toHeightOneSpectrum.asIdeal B).fintype
  -- the primes `Q` over `𝔪_v` are the places `B_Q` over `v`
  let φ (q : v.toHeightOneSpectrum.asIdeal.primesOver B) : FinitePlace L :=
    HeightOneSpectrum.toFinitePlace L
      ⟨q.val, inferInstance, Ideal.ne_bot_of_mem_primesOver hp q.prop⟩
  have hφ : Function.Injective φ := fun q q' h ↦ Subtype.ext
    (congrArg HeightOneSpectrum.asIdeal (HeightOneSpectrum.toFinitePlace_injective L h))
  have hrange : Set.range φ = {w | w.comap K = v} := by
    refine Set.Subset.antisymm ?_ fun w hw ↦ ?_
    · rintro _ ⟨q, rfl⟩
      exact comap_toFinitePlace_integralClosure v _
    · obtain ⟨Q, hQ, hQw⟩ := A.exists_heightOneSpectrum_of_comap_eq (B := B)
        v.val.ne_top_of_isDiscreteValuationRing (W := w.val) (congrArg Subtype.val hw)
      exact ⟨⟨Q.asIdeal, Q.isPrime, hQ⟩, Subtype.ext hQw⟩
  calc ∑ᶠ (w : FinitePlace L) (_ : w.comap K = v),
        Module.finrank (w.comap K).completion w.completion
      = ∑ᶠ (w : FinitePlace L) (_ : w ∈ Set.range φ),
          Module.finrank (w.comap K).completion w.completion := by rw [hrange]; rfl
    _ = ∑ᶠ q, Module.finrank ((φ q).comap K).completion (φ q).completion := finsum_mem_range hφ
    _ = ∑ q, Module.finrank ((φ q).comap K).completion (φ q).completion :=
        finsum_eq_sum_of_fintype _
    _ = ∑ q : v.toHeightOneSpectrum.asIdeal.primesOver B,
          q.val.ramificationIdx A * q.val.inertiaDeg A := Finset.sum_congr rfl fun q _ ↦ by
        let Q : HeightOneSpectrum B :=
          ⟨q.val, inferInstance, Ideal.ne_bot_of_mem_primesOver hp q.prop⟩
        have : Q.asIdeal.LiesOver v.toHeightOneSpectrum.asIdeal :=
          inferInstanceAs (q.val.LiesOver v.toHeightOneSpectrum.asIdeal)
        have : (Q.toFinitePlace L).LiesOver v :=
          ⟨congrArg Subtype.val (comap_toFinitePlace_integralClosure v Q)⟩
        exact (finrank_comap_completion (Q.toFinitePlace L)).trans
          ((finrank_completion_toFinitePlace v Q).trans
            (HeightOneSpectrum.finrank_adicCompletion_eq_ramificationIdx_mul_inertiaDeg K L
              v.toHeightOneSpectrum Q))
    _ = Module.finrank A B := Ideal.sum_ramification_inertia_eq_finrank _ B
    _ = Module.finrank K L := (IsFractionRing.finrank_eq A K B L).symm

open Polynomial in
/-- `∑_{w ∣ u} [L_w : M_u] = [L : M]` at a finite place `u`, for an extension `L / M` of global
fields of characteristic `p` with `Lᵖ ⊆ M ≠ L`. Write `L = Lᵖ(t)` for a separating transcendental
`t` (`FunctionField.closure_insert_range_frobenius_eq_top`). Every element of `M` is a `p`-th power
in `L`, since otherwise `L = Lᵖ(x) ⊆ M`
(`Subfield.closure_insert_range_frobenius_eq_top_of_notMem`); so a uniformiser `π` of `u` is
`y ^ p` with `y ∈ L`, `y ∉ M` (`π` is not a `p`-th power in `M_u`,
its valuation being `exp (-1)`), and `L = M(y)` has degree `≤ p`. There is a single place `w` over
`u` (`L / M` is purely inseparable), and `p ≤ [L_w : M_u] ≤ [L : M] ≤ p`: the image of `y` in `L_w`
has minimal polynomial `X ^ p - π` over `M_u`, and `L_w` is spanned by `L`
(`HeightOneSpectrum.adicCompletion.finrank_le_of_liesOver`). This is the global input in the
inseparable case: for a non-excellent discrete valuation ring the local degrees can be too small. -/
-- blueprint: thm:local-degree
theorem sum_finrank_completion_of_pow_mem {M : Type} [Field M] [Algebra M L]
    [FiniteDimensional M L] [IsGlobalField L] (p : ℕ) [Fact p.Prime] [CharP L p]
    (hp : ∀ x : L, x ^ p ∈ (algebraMap M L).range) (hM : Module.finrank M L ≠ 1)
    (u : FinitePlace M) :
    ∑ᶠ (w : FinitePlace L) (_ : w.comap M = u), Module.finrank (w.comap M).completion w.completion =
      Module.finrank M L := by
  have hp' := (Fact.out : p.Prime)
  have : CharP M p := (RingHom.charP_iff_charP (algebraMap M L) p).2 ‹_›
  -- `L = Lᵖ(t)` for a separating transcendental `t`
  obtain ⟨_, _, _⟩ := IsGlobalField.exists_isSeparable_functionField L p
  have ht := FunctionField.closure_insert_range_frobenius_eq_top (ZMod p) L p
  -- every element of `M` is a `p`-th power in `L`, else `L = Lᵖ(x) ⊆ M`
  have hfrob (x : M) : algebraMap M L x ∈ Set.range (frobenius L p) := by
    by_contra hx
    refine hM ?_
    have htop := Subfield.closure_insert_range_frobenius_eq_top_of_notMem p ht hx
    have hsurj : Function.Surjective (algebraMap M L) := by
      intro y
      have hy : y ∈ (algebraMap M L).fieldRange := by
        refine (Subfield.closure_le.2 (Set.insert_subset (RingHom.mem_fieldRange.2 ⟨x, rfl⟩) ?_))
          (htop ▸ Subfield.mem_top y)
        rintro _ ⟨z, rfl⟩
        obtain ⟨c, hc⟩ := RingHom.mem_range.1 (hp z)
        exact RingHom.mem_fieldRange.2 ⟨c, hc.trans (frobenius_def p z).symm⟩
      exact RingHom.mem_fieldRange.1 hy
    exact (AlgEquiv.ofBijective (Algebra.ofId M L)
      ⟨(algebraMap M L).injective, hsurj⟩).toLinearEquiv.finrank_eq.symm.trans
        (Module.finrank_self M)
  -- a uniformiser `π` of `u` is a `p`-th power `y ^ p` in `L`, but not in `M_u`
  obtain ⟨π, hπ⟩ := u.toHeightOneSpectrum.valuation_exists_uniformizer M
  obtain ⟨y, hy⟩ := hfrob π
  rw [frobenius_def] at hy
  have hnot (b : u.completion) : b ^ p ≠ algebraMap M u.completion π := by
    intro hb
    have h := congrArg Valued.v hb
    rw [map_pow, HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ] at h
    have hb0 : Valued.v b ≠ 0 := by
      intro h0
      rw [h0, zero_pow hp'.ne_zero] at h
      exact WithZero.exp_ne_zero h.symm
    rw [← WithZero.exp_log hb0, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at h
    have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp'.two_le
    rcases lt_trichotomy (WithZero.log (Valued.v b)) 0 with h3 | h3 | h3 <;> nlinarith
  -- `L = M(y)`, since `y ∉ Lᵖ ⊆ M`; so `[L : M] ≤ p`
  have hyM : y ∉ Set.range (frobenius L p) := by
    rintro ⟨z, hz⟩
    obtain ⟨c, hc⟩ := RingHom.mem_range.1 (hp z)
    have hcπ : c ^ p = π := (algebraMap M L).injective (by
      rw [map_pow, hc, ← frobenius_def p z, hz, hy])
    exact hnot (algebraMap M u.completion c) (by rw [← map_pow, hcπ])
  have hint : IsIntegral M y :=
    ⟨_, monic_X_pow_sub_C π hp'.ne_zero, by simp [eval₂_sub, hy]⟩
  have hadj : IntermediateField.adjoin M {y} = ⊤ := by
    have htop := Subfield.closure_insert_range_frobenius_eq_top_of_notMem p ht hyM
    refine IntermediateField.toSubfield_injective (top_unique ?_)
    rw [← htop, Subfield.closure_le]
    refine Set.insert_subset (IntermediateField.mem_adjoin_simple_self M y) ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨c, hc⟩ := RingHom.mem_range.1 (hp z)
    rw [frobenius_def, ← hc]
    exact IntermediateField.algebraMap_mem _ c
  have hleM : Module.finrank M L ≤ p := by
    rw [← IntermediateField.finrank_top', ← hadj, IntermediateField.adjoin.finrank hint]
    calc (minpoly M y).natDegree ≤ (X ^ p - C π).natDegree :=
          natDegree_le_of_dvd (minpoly.dvd M y (by simp [hy])) (X_pow_sub_C_ne_zero hp'.pos _)
      _ = p := natDegree_X_pow_sub_C _
  -- the unique place `w₀` over `u` (`L / M` is purely inseparable)
  obtain ⟨w₀, hw₀⟩ := exists_comap_eq (L := L) u
  have : IsPurelyInseparable.HasExponent M L :=
    (IsPurelyInseparable.hasExponent_iff' M L p).2 ⟨1, by simpa using hp⟩
  have hset : {w : FinitePlace L | w.comap M = u} = {w₀} := by
    ext w
    refine ⟨fun hw ↦ Subtype.ext
      (ValuationSubring.comap_algebraMap_injective_of_isPurelyInseparable M L
        (congrArg Subtype.val (hw.trans hw₀.symm))), fun h ↦ (Set.mem_singleton_iff.1 h) ▸ hw₀⟩
  have : w₀.LiesOver u := ⟨congrArg Subtype.val hw₀⟩
  rw [show (∑ᶠ (w : FinitePlace L) (_ : w.comap M = u),
      Module.finrank (w.comap M).completion w.completion) =
      ∑ᶠ (w : FinitePlace L) (_ : w ∈ ({w₀} : Set (FinitePlace L))),
        Module.finrank (w.comap M).completion w.completion by rw [← hset]; rfl,
    finsum_mem_singleton, finrank_comap_completion (v := u) w₀]
  -- `[L_w₀ : M_u] ≤ [L : M]`, and `≥ p`: the image of `y` has minimal polynomial `X ^ p - π`
  let := algebraOfLiesOver u w₀
  have hle : Module.finrank u.completion w₀.completion ≤ Module.finrank M L :=
    HeightOneSpectrum.adicCompletion.finrank_le_of_liesOver M L u.toHeightOneSpectrum
      w₀.toHeightOneSpectrum
  have hy' : aeval (algebraMap L w₀.completion y) (X ^ p - C (algebraMap M u.completion π)) =
      0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, ← map_pow, hy, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, sub_self]
  have hmin := minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_of_prime hp' hnot) hy'
    (monic_X_pow_sub_C _ hp'.ne_zero)
  have hge := minpoly.natDegree_le (A := u.completion) (algebraMap L w₀.completion y)
  rw [← hmin, natDegree_X_pow_sub_C] at hge
  omega

end FinitePlace

namespace Place

/-- For `w` over `v`, the local degree of `w` is `[L_w : K_v]`. -/
-- blueprint: thm:local-degree
theorem localDegree_eq_finrank [Algebra.IsAlgebraic K L] (w : Place L) (v : Place K)
    [w.LiesOver v] : w.localDegree K = Module.finrank v.completion w.completion := by
  obtain ⟨rfl⟩ := ‹w.LiesOver v›
  rfl

/-- A sum over the places of `L` over a finite place `v` of `K` is a sum over the finite places of
`L` over `v`. -/
-- blueprint: thm:local-degree
theorem finsum_comap_eq_inl [Algebra.IsAlgebraic K L] (v : FinitePlace K) (f : Place L → ℕ) :
    ∑ᶠ (w : Place L) (_ : w.comap K = .inl v), f w =
      ∑ᶠ (w : FinitePlace L) (_ : w.comap K = v), f (.inl w) := by
  have h : {w : Place L | w.comap K = .inl v} = Sum.inl '' {w | w.comap K = v} := by
    ext (w | w)
    · exact ⟨fun hw ↦ ⟨w, Sum.inl_injective hw, rfl⟩, fun ⟨w', hw', h⟩ ↦
        (Sum.inl_injective h) ▸ congrArg Sum.inl hw'⟩
    · exact ⟨fun hw ↦ (Sum.inr_ne_inl hw).elim, fun ⟨_, _, h⟩ ↦ (Sum.inl_ne_inr h).elim⟩
  calc ∑ᶠ (w : Place L) (_ : w.comap K = .inl v), f w
      = ∑ᶠ (w : Place L) (_ : w ∈ Sum.inl '' {w : FinitePlace L | w.comap K = v}), f w := by
        rw [← h]; rfl
    _ = _ := finsum_mem_image Sum.inl_injective.injOn

/-- A sum over the places of `L` over an infinite place `v` of `K` is a sum over the infinite
places of `L` over `v`. -/
-- blueprint: thm:local-degree
theorem finsum_comap_eq_inr [Algebra.IsAlgebraic K L] (v : InfinitePlace K) (f : Place L → ℕ) :
    ∑ᶠ (w : Place L) (_ : w.comap K = .inr v), f w =
      ∑ᶠ (w : InfinitePlace L) (_ : w.comap (algebraMap K L) = v), f (.inr w) := by
  have h : {w : Place L | w.comap K = .inr v} =
      Sum.inr '' {w | w.comap (algebraMap K L) = v} := by
    ext (w | w)
    · exact ⟨fun hw ↦ (Sum.inl_ne_inr hw).elim, fun ⟨_, _, h⟩ ↦ (Sum.inr_ne_inl h).elim⟩
    · exact ⟨fun hw ↦ ⟨w, Sum.inr_injective hw, rfl⟩, fun ⟨w', hw', h⟩ ↦
        (Sum.inr_injective h) ▸ congrArg Sum.inr hw'⟩
  calc ∑ᶠ (w : Place L) (_ : w.comap K = .inr v), f w
      = ∑ᶠ (w : Place L) (_ : w ∈ Sum.inr ''
          {w : InfinitePlace L | w.comap (algebraMap K L) = v}), f w := by
        rw [← h]; rfl
    _ = _ := finsum_mem_image Sum.inr_injective.injOn

/-- `∑_{w ∣ v} [L_w : K_v] = [L : K]` at an infinite place `v`: `K` is then a number field (a
function field has no archimedean place), and this is Mathlib's
`NumberField.InfinitePlace.sum_inertiaDeg_eq_finrank` (`[L_w : K_v] = 1` or `2`, counted by
`NumberField.InfinitePlace.mult`), the inertia degree being the local degree for any compatible
algebra (`NumberField.InfinitePlace.inertiaDeg_eq_finrank`). -/
-- blueprint: thm:local-degree
theorem sum_localDegree_inr_eq [IsGlobalField K] [FiniteDimensional K L] (v : InfinitePlace K) :
    ∑ᶠ (w : Place L) (_ : w.comap K = .inr v), w.localDegree K = Module.finrank K L := by
  have : NumberField K := by
    obtain h | ⟨p, _, _, _⟩ := ‹IsGlobalField K›.out
    · exact h
    · have : CharP K p := charP_of_injective_algebraMap' (RatFunc (ZMod p)) p
      exact (InfinitePlace.isEmpty_of_charP K p).elim v
  have : NumberField L := NumberField.of_module_finite K L
  rw [finsum_comap_eq_inr, ← InfinitePlace.sum_inertiaDeg_eq_finrank K L v]
  classical
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := (InfinitePlace.placesOver L v).toFinset)
    fun {w} _ ↦ ?_]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    have : w.LiesOver v := Set.mem_toFinset.1 hw
    obtain rfl := InfinitePlace.LiesOver.comap_eq w v
    let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    exact (InfinitePlace.inertiaDeg_eq_finrank _ w).symm
  · rw [Set.mem_toFinset]
    refine ⟨fun h ↦ h ▸ (⟨rfl⟩ : w.LiesOver (w.comap (algebraMap K L))), fun h ↦ ?_⟩
    have : w.LiesOver v := h
    exact InfinitePlace.LiesOver.comap_eq w v

/-- `∑_{w ∣ v} [L_w : K_v] = [L : K]` for `L / K` finite separable
(`FinitePlace.sum_finrank_completion_of_isSeparable`, `sum_localDegree_inr_eq`). -/
-- blueprint: thm:local-degree
theorem sum_localDegree_eq_of_isSeparable [IsGlobalField K] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (v : Place K) :
    ∑ᶠ (w : Place L) (_ : w.comap K = v), w.localDegree K = Module.finrank K L := by
  rcases v with v | v
  · rw [finsum_comap_eq_inl]
    exact FinitePlace.sum_finrank_completion_of_isSeparable v
  · exact sum_localDegree_inr_eq v

/-- `∑_{w ∣ u} [L_w : M_u] = [L : M]` for an extension `L / M` of global fields of characteristic
`p` with `Lᵖ ⊆ M ≠ L` (`FinitePlace.sum_finrank_completion_of_pow_mem`; there are no infinite
places in characteristic `p`). -/
-- blueprint: thm:local-degree
theorem sum_localDegree_eq_of_pow_mem {M : Type} [Field M] [Algebra M L] [FiniteDimensional M L]
    [IsGlobalField L] (p : ℕ) [Fact p.Prime] [CharP L p]
    (hp : ∀ x : L, x ^ p ∈ (algebraMap M L).range) (hM : Module.finrank M L ≠ 1) (u : Place M) :
    ∑ᶠ (w : Place L) (_ : w.comap M = u), w.localDegree M = Module.finrank M L := by
  rcases u with u | u
  · rw [finsum_comap_eq_inl]
    exact FinitePlace.sum_finrank_completion_of_pow_mem p hp hM u
  · have : CharP M p := (RingHom.charP_iff_charP (algebraMap M L) p).2 ‹_›
    exact (InfinitePlace.isEmpty_of_charP M p).elim u

/-- Local degrees are multiplicative in towers `K ⊆ M ⊆ L`:
`[L_w : K_{w|_K}] = [L_w : M_{w|_M}] [M_{w|_M} : K_{w|_K}]` (`isScalarTower_completion`). -/
-- blueprint: thm:local-degree
theorem localDegree_mul_localDegree {M : Type} [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [FiniteDimensional K M] [FiniteDimensional M L] [FiniteDimensional K L]
    (w : Place L) : w.localDegree M * (w.comap M).localDegree K = w.localDegree K := by
  rw [localDegree_eq_finrank (w.comap M) (w.comap K), mul_comm]
  exact Module.finrank_mul_finrank (w.comap K).completion (w.comap M).completion w.completion

/-- The local degree formula is transitive in towers `K ⊆ M ⊆ L`: grouping the places `w ∣ v` by
`m = w|_M`, `∑_{w ∣ v} [L_w : K_v] = ∑_{m ∣ v} [M_m : K_v] ∑_{w ∣ m} [L_w : M_m]`
(`localDegree_mul_localDegree`). -/
-- blueprint: thm:local-degree
theorem sum_localDegree_eq_of_isScalarTower {M : Type} [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [FiniteDimensional K M] [FiniteDimensional M L] [FiniteDimensional K L]
    (v : Place K)
    (hKM : ∑ᶠ (m : Place M) (_ : m.comap K = v), m.localDegree K = Module.finrank K M)
    (hML : ∀ m : Place M, m.comap K = v →
      ∑ᶠ (w : Place L) (_ : w.comap M = m), w.localDegree M = Module.finrank M L) :
    ∑ᶠ (w : Place L) (_ : w.comap K = v), w.localDegree K = Module.finrank K L := by
  classical
  set S := (finite_comap_eq (L := M) v).toFinset
  set T := (finite_comap_eq (L := L) v).toFinset
  have hcomap (w : Place L) : (w.comap M).comap K = w.comap K := comap_comap w
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := T) fun {w} _ ↦ by simp [T]]
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := S) fun {m} _ ↦ by simp [S]] at hKM
  rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := S) (g := comap M)
    fun w hw ↦ by simpa [S, T, hcomap] using hw, ← Module.finrank_mul_finrank K M L, ← hKM,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' : m.comap K = v := by simpa [S] using hm
  rw [← hML m hm', finsum_cond_eq_sum_of_cond_iff _ (t := T.filter (comap M · = m))
    fun {w} _ ↦ ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [← (Finset.mem_filter.1 hw).2, mul_comm, localDegree_mul_localDegree]
  · simp only [Finset.mem_filter, T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨(hcomap w).symm.trans (h ▸ hm'), h⟩, And.right⟩

/-- `∑_{w ∣ v} [L_w : K_v] = [L : K]` for every place `v` of a global field `K` and `L / K` finite
(`L ⊗_K K_v ≅ ∏_{w ∣ v} L_w` for `L / K` separable). (NSW VIII §1, used in the proof of
(8.1.10). Deviation: `L / K` need not be separable; the proof does not use the tensor product.)

By induction on `[L : K]`. If `L / K` is separable, this is
`sum_localDegree_eq_of_isSeparable` (Mathlib's `Ideal.sum_ramification_inertia_eq_finrank` at
finite places, `NumberField.InfinitePlace.sum_inertiaDeg_eq_finrank` at infinite places).
Otherwise `K` has characteristic `p > 0` and `M = K(Lᵖ) ≠ L`
(`Algebra.IsSeparable.of_adjoin_range_frobenius_eq_top`): the formula holds for `M / K` by
induction and for `L / M` by `sum_localDegree_eq_of_pow_mem`, hence for `L / K`
(`sum_localDegree_eq_of_isScalarTower`). -/
-- blueprint: thm:local-degree
theorem sum_localDegree_eq [IsGlobalField K] [FiniteDimensional K L] (v : Place K) :
    ∑ᶠ (w : Place L) (_ : w.comap K = v), w.localDegree K = Module.finrank K L := by
  induction hn : Module.finrank K L using Nat.strong_induction_on generalizing L v with
  | _ n ih =>
  subst hn
  by_cases hsep : Algebra.IsSeparable K L
  · exact sum_localDegree_eq_of_isSeparable v
  -- `L / K` is inseparable: the characteristic `p` is positive, and `M = K(Lᵖ) ≠ L`
  obtain ⟨p, hchar⟩ := CharP.exists K
  have hp : p.Prime := by
    rcases CharP.char_is_prime_or_zero K p with h | h
    · exact h
    · subst h
      have : CharZero K := CharP.charP_to_charZero K
      exact (hsep (Algebra.IsSeparable.of_integral K L)).elim
  have : Fact p.Prime := ⟨hp⟩
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : IsGlobalField L := IsGlobalField.of_finiteDimensional K L
  let M := IntermediateField.adjoin K (Set.range (frobenius L p))
  have hM : M ≠ ⊤ := fun h ↦ hsep (Algebra.IsSeparable.of_adjoin_range_frobenius_eq_top p h)
  have hML : Module.finrank M L ≠ 1 := fun h ↦
    hM (IntermediateField.finrank_eq_one_iff_eq_top.1 h)
  have hlt : Module.finrank K M < Module.finrank K L := by
    rw [← Module.finrank_mul_finrank K M L]
    have h1 : 0 < Module.finrank K M := Module.finrank_pos
    have h2 : 0 < Module.finrank M L := Module.finrank_pos
    exact lt_mul_of_one_lt_right h1 (by omega)
  refine sum_localDegree_eq_of_isScalarTower (M := M) v (ih _ hlt v rfl) fun m _ ↦
    sum_localDegree_eq_of_pow_mem p (fun x ↦ ⟨⟨x ^ p, IntermediateField.subset_adjoin K _
      ⟨x, frobenius_def p x⟩⟩, rfl⟩) hML m

end Place

end IsGlobalField
