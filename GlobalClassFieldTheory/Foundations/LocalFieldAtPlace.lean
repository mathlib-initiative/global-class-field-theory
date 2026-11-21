/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.Place
public import Mathlib.NumberTheory.LocalField.Basic

/-!
# Completions of global fields are local fields

For a Dedekind domain `R` with finite quotients and fraction field `K`, the completion `K_v` at a
height-one prime `v` is a nonarchimedean local field: its valuation ring is compact (complete,
discrete, with finite residue field `R ⧸ v`). This is the gateway between global fields and the
local class field theory of `local-class-field-theory`: no `LocalField.*` result applies at a place
before `IsDedekindDomain.HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion`.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.residueFieldEquivAdicCompletion`: `R ⧸ v ≃+* κ(𝒪_v)`.

## Main statements

* `IsDedekindDomain.HeightOneSpectrum.finite_residueField_adicCompletionIntegers`,
  `IsDedekindDomain.HeightOneSpectrum.instCompactSpaceAdicCompletionIntegers`,
  `IsDedekindDomain.HeightOneSpectrum.instLocallyCompactSpaceAdicCompletion`.
* `IsDedekindDomain.HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion`: the gateway.
* `IsGlobalField.isDiscreteValuationRing_of_ne_top`,
  `IsGlobalField.FinitePlace.finite_residueField`,
  `IsGlobalField.Place.eventually_algebraMap_mem_integers`: the places of a global field.
* `IsGlobalField.FinitePlace.instHasFiniteQuotients`,
  `IsGlobalField.FinitePlace.instIsNonarchimedeanLocalFieldCompletion`: completions of global fields
  at finite places are local fields.

## Implementation notes

This file formalises the section "Places and completions" (second half) of blueprint chapter
`chap:foundations` (nodes `thm:adic-residue-finite`, `thm:adic-locally-compact`,
`thm:adic-is-local-field`, `thm:global-valuation-subring-dvr`, `thm:finite-place-local-field`).
The gateway instance is a dependency-change candidate for local-cft (spec brief §4); it is built
here first.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VII §1,
  Chapter VIII §1

## Tags

local field, completion, residue field, compact, discrete valuation ring
-/

@[expose] public noncomputable section

open IsDedekindDomain

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The residue field of the completed valuation ring `𝒪_v` is `R ⧸ v`: the map
`R → 𝒪_v → κ(𝒪_v)` is surjective (density of `K` in `K_v`) with kernel `v`. (Not in NSW;
standard.) -/
-- blueprint: thm:adic-residue-finite
def residueFieldEquivAdicCompletion :
    R ⧸ v.asIdeal ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  (Ideal.quotEquivOfEq (sorry : v.asIdeal = RingHom.ker
      ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
        (algebraMap R (v.adicCompletionIntegers K))))).trans
    (RingHom.quotientKerEquivOfSurjective (sorry : Function.Surjective
      ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
        (algebraMap R (v.adicCompletionIntegers K)))))

/-- If `R` has finite quotients, the residue field of `𝒪_v` is finite. -/
-- blueprint: thm:adic-residue-finite
theorem finite_residueField_adicCompletionIntegers [Ring.HasFiniteQuotients R] :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
  sorry

/-- If `R` has finite quotients, the valuation ring `𝒪_v` of `K_v` is compact: it is complete, a
discrete valuation ring and has finite residue field. (Not in NSW; standard.) -/
-- blueprint: thm:adic-locally-compact
instance instCompactSpaceAdicCompletionIntegers [Ring.HasFiniteQuotients R] :
    CompactSpace (v.adicCompletionIntegers K) :=
  sorry

/-- If `R` has finite quotients, `K_v` is locally compact: `𝒪_v` is a compact open neighbourhood
of `0`. (Not in NSW; standard.) -/
-- blueprint: thm:adic-locally-compact
instance instLocallyCompactSpaceAdicCompletion [Ring.HasFiniteQuotients R] :
    LocallyCompactSpace (v.adicCompletion K) :=
  sorry

/-- **The gateway.** For a Dedekind domain `R` with finite quotients and fraction field `K`, and a
height-one prime `v`, the completion `K_v` (with Mathlib's `ValuativeRel` and
`IsValuativeTopology`) is a nonarchimedean local field. (NSW VII §1's standing hypothesis on
`k_𝔭`. Dependency-change candidate: belongs in local-cft next to
`LocalField.isNonarchimedeanLocalField_of_finite`; built here first.) -/
-- blueprint: thm:adic-is-local-field
instance instIsNonarchimedeanLocalFieldAdicCompletion [Ring.HasFiniteQuotients R] :
    IsNonarchimedeanLocalField (v.adicCompletion K) :=
  sorry

end IsDedekindDomain.HeightOneSpectrum

namespace IsGlobalField

variable {K : Type*} [Field K] [IsGlobalField K]

/-- In a global field every valuation subring `A ≠ K` is a discrete valuation ring, so the finite
places are exactly the nontrivial valuation subrings (NSW VIII §1, implicit: "primes of `k`"). -/
-- blueprint: thm:global-valuation-subring-dvr
theorem isDiscreteValuationRing_of_ne_top (A : ValuationSubring K) (hA : A ≠ ⊤) :
    IsDiscreteValuationRing A :=
  sorry

/-- Every finite place of a global field has finite residue field. -/
-- blueprint: thm:global-valuation-subring-dvr
theorem FinitePlace.finite_residueField (v : FinitePlace K) :
    Finite (IsLocalRing.ResidueField v.val) :=
  sorry

/-- An element of a global field is integral at all but finitely many places: this is what makes
the diagonal embedding of `K` land in the adèles. (NSW VIII §1, implicit.) -/
-- blueprint: thm:global-valuation-subring-dvr
theorem Place.eventually_algebraMap_mem_integers (x : K) :
    ∀ᶠ v : Place K in Filter.cofinite, algebraMap K v.completion x ∈ v.integers :=
  sorry

/-- The discrete valuation ring of a finite place of a global field has finite quotients. -/
-- blueprint: thm:finite-place-local-field
instance FinitePlace.instHasFiniteQuotients (v : FinitePlace K) :
    Ring.HasFiniteQuotients v.val :=
  sorry

/-- The completion of a global field at a finite place is a nonarchimedean local field (NSW
VIII §1: `k_𝔭` is a local field): the gateway applied to the discrete valuation ring `v`. -/
-- blueprint: thm:finite-place-local-field
instance FinitePlace.instIsNonarchimedeanLocalFieldCompletion (v : FinitePlace K) :
    IsNonarchimedeanLocalField v.completion :=
  HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion K v.toHeightOneSpectrum

end IsGlobalField
