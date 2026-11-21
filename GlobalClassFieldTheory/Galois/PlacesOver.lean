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

* `IsGlobalField.Place.exists_smul_eq_of_comap_eq`, `IsGlobalField.Place.finite_comap_eq`.
* `IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion_eq_ramificationIdx_mul_inertiaDeg`,
  `IsGlobalField.Place.sum_localDegree_eq`: local degrees.

## Implementation notes

This file formalises the first half of blueprint chapter `chap:galois` (nodes `def:place-action`,
`thm:place-action-transitive`, `def:decomposition-group`, `def:local-extension`,
`thm:local-degree`, `def:global-ramification`). The extension `K_v → L_w` is the completion of the
uniformly continuous `K → L`: explicit in the Dedekind form (Mathlib's
`uniformContinuous_algebraMap_liesOver`), and with the uniform continuity as a proof obligation
for intrinsic finite places. The `FiniteDimensional` and `ValuativeExtension` instances on
`L_w / K_v` make every `LocalField.*` statement apply (`rem:lean-conventions`, item 8).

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

/-- For `L / K` finite, `L_w` is finite-dimensional over `K_v`. -/
-- blueprint: def:local-extension
theorem adicCompletion.finiteDimensional_of_liesOver [FiniteDimensional K L] :
    letI := adicCompletion.algebraOfLiesOver K L v w
    FiniteDimensional (v.adicCompletion K) (w.adicCompletion L) :=
  sorry

/-- `K_v → L_w` is a valuative extension (the valuation of `L_w` restricts to that of `K_v`). -/
-- blueprint: def:local-extension
theorem adicCompletion.valuativeExtension_of_liesOver :
    letI := adicCompletion.algebraOfLiesOver K L v w
    ValuativeExtension (v.adicCompletion K) (w.adicCompletion L) :=
  sorry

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

namespace IsGlobalField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

namespace FinitePlace

variable (K) in
/-- The restriction `w|_K = w ∩ K` of a finite place of an algebraic extension `L / K`: a discrete
valuation ring because `L / K` is algebraic and `w ≠ L`. (NSW VIII §1: `𝔓 ∣ 𝔭`.) -/
-- blueprint: def:place-action
def comap [Algebra.IsAlgebraic K L] (w : FinitePlace L) : FinitePlace K :=
  ⟨w.val.comap (algebraMap K L), sorry⟩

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
    | .inl w => .inl ⟨σ • w.val, sorry⟩
    | .inr w => .inr (σ • w)
  one_smul := sorry
  mul_smul := sorry

/-- Restriction to `K` is invariant under `Gal(L/K)`: `(σ w)|_K = w|_K`. -/
-- blueprint: def:place-action
theorem comap_smul [Algebra.IsAlgebraic K L] (σ : Gal(L/K)) (w : Place L) :
    (σ • w).comap K = w.comap K :=
  sorry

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
    comap K (comap L w) = comap K w :=
  sorry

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
