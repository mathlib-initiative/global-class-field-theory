/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.GlobalField
public import Mathlib.FieldTheory.RatFunc.Valuation
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import Mathlib.Topology.Algebra.Algebra.Equiv

/-!
# Places of global fields and their completions

Following `rem:lean-conventions` (item 5), places are defined *intrinsically*: a finite place of a
field `K` is a valuation subring of `K` which is a discrete valuation ring, and a place is a
finite place or one of Mathlib's archimedean places `NumberField.InfinitePlace K`. The completion
at a finite place `v` is Mathlib's `adicCompletion` of `K` over the Dedekind ring `v` itself at its
maximal ideal. The usual presentations of the finite places (height-one primes of `𝓞 K` for number
fields; height-one primes of the rings of integers away from and at infinity for function fields)
are theorems.

## Main definitions

* `IsGlobalField.FinitePlace K`: discrete valuation subrings of `K`.
* `IsGlobalField.FinitePlace.completion`, `IsGlobalField.FinitePlace.integers`: `K_v` and `𝒪_v`.
* `IsDedekindDomain.HeightOneSpectrum.toFinitePlace`: the localisation `R_v` as a finite place.
* `FunctionField.ringOfIntegersAtInfinity`, `FunctionField.InfinitePlace`: the places over `∞`
  of a function field.
* `IsGlobalField.Place K`: all places; `IsGlobalField.Place.completion`,
  `IsGlobalField.Place.integers`, `IsGlobalField.Place.IsFinite`, `IsGlobalField.infinitePlaces`.

## Main statements

* `IsDedekindDomain.HeightOneSpectrum.toFinitePlace_injective`,
  `IsDedekindDomain.HeightOneSpectrum.adicCompletionRingEquiv`: height-one primes give finite
  places, with the same completion.
* `NumberField.finitePlaceEquiv`, `FunctionField.finitePlaceEquiv`: the presentations of the
  finite places of number fields and function fields.
* `IsGlobalField.finite_infinitePlace`, `NumberField.InfinitePlace.isEmpty_of_charP`.

## Implementation notes

This file formalises the section "Places and completions" of blueprint chapter
`chap:foundations` (nodes `def:finite-place-intrinsic`, `thm:height-one-to-finite-place`,
`thm:infinite-place-global`, `def:ff-infinite-places`, `thm:ff-places-partition`,
`thm:nf-places`, `def:place`). The places at infinity of a function field are the height-one
primes of the integral closure of the valuation ring `𝒪_∞` of `RatFunc.inftyValuation`
(`rem:lean-conventions`, B).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1

## Tags

place, valuation subring, completion, adic completion, infinite place, function field
-/

@[expose] public noncomputable section

open IsDedekindDomain NumberField Polynomial

namespace IsGlobalField

/-- The *finite places* of a field `K`: the valuation subrings of `K` which are discrete valuation
rings (NSW VIII §1: "the primes `𝔭` of `k`"). Deviation from NSW: places are realised as valuation
subrings rather than as equivalence classes of absolute values (`rem:lean-conventions`, item 5). -/
-- blueprint: def:finite-place-intrinsic
def FinitePlace (K : Type*) [Field K] : Type _ :=
  {A : ValuationSubring K // IsDiscreteValuationRing A}

namespace FinitePlace

variable {K : Type*} [Field K]

instance (v : FinitePlace K) : IsDiscreteValuationRing v.val := v.property

/-- The maximal ideal of the discrete valuation ring of a finite place, as a height-one prime. -/
-- blueprint: def:finite-place-intrinsic
def toHeightOneSpectrum (v : FinitePlace K) : HeightOneSpectrum v.val where
  asIdeal := IsLocalRing.maximalIdeal v.val
  isPrime := inferInstance
  ne_bot := IsDiscreteValuationRing.not_a_field _

/-- The completion `K_v` of `K` at a finite place `v`: Mathlib's `adicCompletion` of `K` over the
discrete valuation ring `v` at its maximal ideal (NSW VIII §1: `k_𝔭`). -/
-- blueprint: def:finite-place-intrinsic
abbrev completion (v : FinitePlace K) : Type _ :=
  v.toHeightOneSpectrum.adicCompletion K

/-- The valuation ring `𝒪_v` of the completion `K_v` at a finite place `v`. -/
-- blueprint: def:finite-place-intrinsic
abbrev integers (v : FinitePlace K) : ValuationSubring v.completion :=
  v.toHeightOneSpectrum.adicCompletionIntegers K

end FinitePlace

end IsGlobalField

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The finite place of `K` attached to a height-one prime `v` of a Dedekind domain `R` with
fraction field `K`: the localisation `R_v`, as a valuation subring of `K`
(`HeightOneSpectrum.valuationSubringAtPrime`). -/
-- blueprint: def:finite-place-intrinsic
def toFinitePlace (v : HeightOneSpectrum R) : IsGlobalField.FinitePlace K :=
  ⟨v.valuationSubringAtPrime K,
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot _⟩

/-- Distinct height-one primes give distinct finite places: `R_v` determines `v`. (Not in NSW;
bookkeeping.) -/
-- blueprint: thm:height-one-to-finite-place
theorem toFinitePlace_injective : Function.Injective (toFinitePlace (R := R) K) :=
  sorry

/-- The completion of `K` at a height-one prime `v` of `R` is the completion at the finite place
`toFinitePlace K v`: the two adic valuations of `K` agree, so the identity of `K` extends to a
continuous `K`-algebra isomorphism of the completions (which is unique, `K` being dense), carrying
`𝒪_v` onto the integers. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:height-one-to-finite-place
def adicCompletionRingEquiv (v : HeightOneSpectrum R) :
    v.adicCompletion K ≃A[K] (toFinitePlace K v).completion :=
  sorry

end IsDedekindDomain.HeightOneSpectrum

/-- A field of positive characteristic has no archimedean places: a ring homomorphism into `ℂ`
forces characteristic zero (`RingHom.charZero`). So `S_∞ = ∅` for function fields, as in
NSW VIII §3. -/
-- blueprint: thm:infinite-place-global
theorem NumberField.InfinitePlace.isEmpty_of_charP (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] : IsEmpty (InfinitePlace K) :=
  ⟨fun w ↦ by
    obtain ⟨φ, -⟩ := w.prop
    have := φ.charZero
    exact (Fact.out : p.Prime).ne_zero (CharP.eq K ‹_› (.ofCharZero K))⟩

namespace IsGlobalField

/-- A global field has finitely many archimedean places (NSW VIII §1): a number field has finitely
many complex embeddings (`NumberField.InfinitePlace.fintype`), and a global field of
characteristic `p > 0`, a finite extension of `𝔽_p(t)`, has none
(`NumberField.InfinitePlace.isEmpty_of_charP`). -/
-- blueprint: thm:infinite-place-global
theorem finite_infinitePlace (K : Type*) [Field K] [IsGlobalField K] :
    Finite (InfinitePlace K) := by
  obtain _ | ⟨p, _, _, _⟩ := IsGlobalField.out (K := K)
  · infer_instance
  · have := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) K).injective p
    have := NumberField.InfinitePlace.isEmpty_of_charP K p
    infer_instance

end IsGlobalField

namespace FunctionField

variable (Fq K : Type*) [Field Fq] [DecidableEq (RatFunc Fq)] [Field K] [Algebra (RatFunc Fq) K]

/-- The *ring of integers at infinity* of a function field `K / 𝔽_q(t)`: the integral closure in
`K` of the valuation ring `𝒪_∞ = {f : deg f ≤ 0}` of `RatFunc.inftyValuation`. (NSW VIII §1,
implicit. Correction to the spec brief: the integral closure of `𝔽_q[t⁻¹]` would also contain the
finite places with `v(t) = 0`; see `rem:lean-conventions`, B.) -/
-- blueprint: def:ff-infinite-places
def ringOfIntegersAtInfinity : Subalgebra (RatFunc.inftyValuation Fq).valuationSubring K :=
  integralClosure (RatFunc.inftyValuation Fq).valuationSubring K

/-- For `K / 𝔽_q(t)` finite separable, `ringOfIntegersAtInfinity Fq K` is a Dedekind domain (a
semilocal one: the integral closure of a discrete valuation ring). (NSW VIII §1, implicit.)

The valuation ring `𝒪_∞` is a discrete valuation ring, the value group of
`RatFunc.inftyValuation` being cyclic and nontrivial
(`Valuation.valuationSubring_isDiscreteValuationRing`), hence Dedekind; its integral closure in
the finite separable extension `K` of its fraction field `𝔽_q(t)` is Dedekind
(`integralClosure.isDedekindDomain`). -/
-- blueprint: def:ff-infinite-places
instance ringOfIntegersAtInfinity.instIsDedekindDomain [FunctionField Fq K]
    [Algebra.IsSeparable (RatFunc Fq) K] :
    IsDedekindDomain (ringOfIntegersAtInfinity Fq K) :=
  integralClosure.isDedekindDomain (RatFunc.inftyValuation Fq).valuationSubring (RatFunc Fq) K

/-- For `K / 𝔽_q(t)` finite, `K` is the fraction field of `ringOfIntegersAtInfinity Fq K`: the
fraction field of the valuation ring `𝒪_∞` is `𝔽_q(t)`, and the integral closure of a domain in a
finite extension of its fraction field has that extension as fraction field
(`integralClosure.isFractionRing_of_finite_extension`). (NSW VIII §1, implicit.) -/
-- blueprint: def:ff-infinite-places
instance ringOfIntegersAtInfinity.instIsFractionRing [FunctionField Fq K] :
    IsFractionRing (ringOfIntegersAtInfinity Fq K) K :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc Fq) K

/-- The places of `K` over the place `∞` of `𝔽_q(t)`: the height-one primes of
`ringOfIntegersAtInfinity Fq K`. -/
-- blueprint: def:ff-infinite-places
abbrev InfinitePlace : Type _ :=
  HeightOneSpectrum (ringOfIntegersAtInfinity Fq K)

/-- **The places of a function field.** For `K / 𝔽_q(t)` finite separable with `𝔽_q` finite,
`toFinitePlace` on both summands is a bijection from the height-one primes of the ring of integers
and the places over `∞` onto the finite places of `K` (NSW VIII §1, implicit). -/
-- blueprint: thm:ff-places-partition
def finitePlaceEquiv [Finite Fq] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K] :
    HeightOneSpectrum (ringOfIntegers Fq K) ⊕ FunctionField.InfinitePlace Fq K ≃
      IsGlobalField.FinitePlace K :=
  Equiv.ofBijective (Sum.elim (HeightOneSpectrum.toFinitePlace K)
    (HeightOneSpectrum.toFinitePlace K)) sorry

end FunctionField

/-- **The places of a number field.** For a number field `K`, `toFinitePlace` is a bijection from
the height-one primes of `𝓞 K` onto the finite places of `K` (NSW VIII §1, implicit). -/
-- blueprint: thm:nf-places
def NumberField.finitePlaceEquiv (K : Type*) [Field K] [NumberField K] :
    HeightOneSpectrum (𝓞 K) ≃ IsGlobalField.FinitePlace K :=
  Equiv.ofBijective (HeightOneSpectrum.toFinitePlace K) sorry

namespace IsGlobalField

/-- The *places* of a field `K`: the finite places and Mathlib's archimedean places (NSW VIII §1:
all primes, including the archimedean ones). -/
-- blueprint: def:place
def Place (K : Type*) [Field K] : Type _ :=
  FinitePlace K ⊕ InfinitePlace K

namespace Place

variable {K : Type*} [Field K]

/-- The completion `K_v` at a place `v`: `FinitePlace.completion` at finite places and Mathlib's
`InfinitePlace.Completion` (`ℝ` or `ℂ`) at infinite places. -/
-- blueprint: def:place
def completion : Place K → Type _
  | .inl v => v.completion
  | .inr w => w.Completion

instance instFieldCompletion : ∀ v : Place K, Field v.completion
  | .inl v => inferInstanceAs (Field v.completion)
  | .inr w => inferInstanceAs (Field w.Completion)

instance instUniformSpaceCompletion : ∀ v : Place K, UniformSpace v.completion
  | .inl v => inferInstanceAs (UniformSpace v.completion)
  | .inr w => inferInstanceAs (UniformSpace w.Completion)

instance instIsTopologicalRingCompletion : ∀ v : Place K, IsTopologicalRing v.completion
  | .inl v => inferInstanceAs (IsTopologicalRing v.completion)
  | .inr w => inferInstanceAs (IsTopologicalRing w.Completion)

instance instAlgebraCompletion : ∀ v : Place K, Algebra K v.completion
  | .inl v => inferInstanceAs (Algebra K v.completion)
  | .inr w => inferInstanceAs (Algebra K w.Completion)

/-- The integer ring `𝒪_v` of `K_v`: the valuation ring at finite places and the whole completion
at infinite places. -/
-- blueprint: def:place
def integers : ∀ v : Place K, Subring v.completion
  | .inl v => v.integers.toSubring
  | .inr _ => ⊤

instance isOpen_integers : Fact (∀ v : Place K, IsOpen (v.integers : Set v.completion)) :=
  ⟨fun v => match v with
    | .inl v => Valued.isOpen_valuationSubring (v.toHeightOneSpectrum.adicCompletion K)
    | .inr w => (isOpen_univ : IsOpen (Set.univ : Set w.Completion))⟩

/-- A place is *finite* if it is a left summand, i.e. a finite place. -/
-- blueprint: def:place
def IsFinite (v : Place K) : Prop :=
  v.isLeft

end Place

/-- The set `S_∞` of archimedean places of `K` (empty for function fields). -/
-- blueprint: def:place
def infinitePlaces (K : Type*) [Field K] : Set (Place K) :=
  Set.range Sum.inr

end IsGlobalField
