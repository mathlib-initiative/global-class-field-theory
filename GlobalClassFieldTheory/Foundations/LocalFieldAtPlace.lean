/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.Place
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Valuation.Discrete.RankOne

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

* `IsDedekindDomain.HeightOneSpectrum.ker_residue_comp_algebraMap_adicCompletionIntegers`,
  `IsDedekindDomain.HeightOneSpectrum.residue_comp_algebraMap_adicCompletionIntegers_surjective`:
  `R → κ(𝒪_v)` is surjective with kernel `v`.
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
The gateway instance is a dependency change for local-cft (spec brief §4), filed as
`upstream/local-cft/0001-adic-completion-local-field`: local-cft's new
`LocalClassFieldTheory/Foundations/AdicCompletion.lean` proves it, with the same name and
statement, together with the chain `ker_residue_comp_algebraMap_adicCompletionIntegers` …
`instLocallyCompactSpaceAdicCompletion` of this file (same names, statements and proofs). Until
the pin bump the gateway stays `sorry` here; the bump deletes the eight declarations of
`namespace IsDedekindDomain.HeightOneSpectrum` below and imports that module instead (the
proposal's README spells out the diff). The compactness of `𝒪_v` is Mathlib's criterion
`Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField`;
the discreteness of the valuation of `K_v` it needs is restated inside the proof, because Mathlib
proves it in `NumberTheory/NumberField/Completion/FinitePlace.lean`, which this file does not
import (upstream suggestion S10).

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

/-- The kernel of `R → 𝒪_v → κ(𝒪_v)` is `v`: an element `r ∈ R` lies in the maximal ideal of
`𝒪_v` iff it is not a unit of `𝒪_v`, i.e. iff its `v`-adic valuation is `< 1`. (Not in NSW;
standard.) -/
-- blueprint: thm:adic-residue-finite
theorem ker_residue_comp_algebraMap_adicCompletionIntegers :
    RingHom.ker ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap R (v.adicCompletionIntegers K))) = v.asIdeal := by
  ext r
  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, adicCompletionIntegers.isUnit_iff_valued_eq_one,
    algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
    valuation_eq_one_iff_notMem, not_not]

/-- The map `R → 𝒪_v → κ(𝒪_v)` is surjective: approximate `x ∈ 𝒪_v` to within `< 1` by some
`k ∈ K` (density of `K` in `K_v`), so that `k` is `v`-integral, and then approximate `k` to within
`< 1` by some `a ∈ R` (`exists_valuation_sub_lt_of_integer`). (Not in NSW; standard.) -/
-- blueprint: thm:adic-residue-finite
theorem residue_comp_algebraMap_adicCompletionIntegers_surjective :
    Function.Surjective ((IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap R (v.adicCompletionIntegers K))) := by
  have hval (k : K) : Valued.v (algebraMap K (v.adicCompletion K) k) = v.valuation K k :=
    valuedAdicCompletion_eq_valuation' v k
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  have hnhds : {z : v.adicCompletion K | Valued.v (z - x) < 1} ∈ nhds (x : v.adicCompletion K) :=
    Valued.mem_nhds.mpr ⟨1, fun z hz ↦ by simpa using hz⟩
  obtain ⟨_, hk, k, rfl⟩ := mem_closure_iff_nhds.mp (denseRange_algebraMap K v x) _ hnhds
  have hk : Valued.v (algebraMap K (v.adicCompletion K) k - x) < 1 := hk
  have hk1 : v.valuation K k ≤ 1 := by
    rw [← hval, ← sub_add_cancel (algebraMap K (v.adicCompletion K) k) (x : v.adicCompletion K)]
    exact (Valued.v.map_add _ _).trans (max_le hk.le x.property)
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer v hk1 1
  refine ⟨a, ?_⟩
  rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, adicCompletionIntegers.isUnit_iff_valued_eq_one]
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K a - k)) < 1 := by
    rw [hval]
    exact_mod_cast ha
  have hsum : ((algebraMap R (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap K (v.adicCompletion K) (algebraMap R K a - k) +
        (algebraMap K (v.adicCompletion K) k - x) := by
    rw [map_sub, sub_add_sub_cancel]
    rfl
  rw [hsum]
  exact ((Valued.v.map_add _ _).trans_lt (max_lt ha' hk)).ne

/-- The residue field of the completed valuation ring `𝒪_v` is `R ⧸ v`: the map
`R → 𝒪_v → κ(𝒪_v)` is surjective (density of `K` in `K_v`) with kernel `v`. (Not in NSW;
standard.) -/
-- blueprint: thm:adic-residue-finite
def residueFieldEquivAdicCompletion :
    R ⧸ v.asIdeal ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  (Ideal.quotEquivOfEq (ker_residue_comp_algebraMap_adicCompletionIntegers K v).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (residue_comp_algebraMap_adicCompletionIntegers_surjective K v))

/-- `residueFieldEquivAdicCompletion` sends the class of `r ∈ R` to the residue class of
`r ∈ 𝒪_v`. -/
-- blueprint: thm:adic-residue-finite
@[simp]
theorem residueFieldEquivAdicCompletion_mk (r : R) :
    residueFieldEquivAdicCompletion K v (Ideal.Quotient.mk v.asIdeal r) =
      IsLocalRing.residue (v.adicCompletionIntegers K) (algebraMap R _ r) :=
  rfl

/-- If `R` has finite quotients, the residue field of `𝒪_v` is finite: it is `R ⧸ v`
(`residueFieldEquivAdicCompletion`), and `v ≠ 0`. -/
-- blueprint: thm:adic-residue-finite
theorem finite_residueField_adicCompletionIntegers [Ring.HasFiniteQuotients R] :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
  have : Finite (R ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  .of_equiv _ (residueFieldEquivAdicCompletion K v).toEquiv

open scoped WithZero in
open Valued.integer in
/-- If `R` has finite quotients, the valuation ring `𝒪_v` of `K_v` is compact: it is complete, a
discrete valuation ring and has finite residue field. (Not in NSW; standard.) -/
-- blueprint: thm:adic-locally-compact
instance instCompactSpaceAdicCompletionIntegers [Ring.HasFiniteQuotients R] :
    CompactSpace (v.adicCompletionIntegers K) := by
  -- The valuation of `K_v` is discrete. Mathlib proves this instance in
  -- `NumberTheory/NumberField/Completion/FinitePlace.lean`, which this file does not import (it
  -- belongs in `AdicValuation/Completion.lean`, see upstream suggestion S10): same three lines.
  have : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).IsRankOneDiscrete := by
    have h : (v.valuation K).IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' _
    exact ⟨⟨h.generator, by rw [h.generator_zpowers_eq_valueGroup,
      adicCompletion_valueGroup_eq], h.generator_lt_one⟩⟩
  -- Mathlib's compactness criterion wants a rank-one normalisation; any one will do.
  let : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two
  -- `𝒪_v` is closed in the complete field `K_v`, a discrete valuation ring (its valuation is
  -- discrete) and has finite residue field `R ⧸ v`.
  exact compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.mpr
    ⟨(Valued.isClosed_valuationSubring _).completeSpace_coe,
      inferInstanceAs (IsDiscreteValuationRing Valued.v.valuationSubring),
      finite_residueField_adicCompletionIntegers K v⟩

/-- If `R` has finite quotients, `K_v` is locally compact: `𝒪_v` is a compact open neighbourhood
of `0`. (Not in NSW; standard.) -/
-- blueprint: thm:adic-locally-compact
instance instLocallyCompactSpaceAdicCompletion [Ring.HasFiniteQuotients R] :
    LocallyCompactSpace (v.adicCompletion K) :=
  have hc : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    isCompact_iff_compactSpace.mpr (instCompactSpaceAdicCompletionIntegers K v)
  hc.locallyCompactSpace_of_mem_nhds_of_addGroup <|
    (Valued.isOpen_valuationSubring (v.adicCompletion K)).mem_nhds (zero_mem _)

/-- **The gateway.** For a Dedekind domain `R` with finite quotients and fraction field `K`, and a
height-one prime `v`, the completion `K_v` (with Mathlib's `ValuativeRel` and
`IsValuativeTopology`) is a nonarchimedean local field. (NSW VII §1's standing hypothesis on
`k_𝔭`.) Pending dependency change: the proposal
`upstream/local-cft/0001-adic-completion-local-field/` adds this instance, with this name and
statement, to local-cft (`LocalClassFieldTheory/Foundations/AdicCompletion.lean`, next to
`LocalField.isNonarchimedeanLocalField_of_finite`), proved there from the locally compact
space above and a uniformiser of `v`; this declaration stays `sorry` until the pin bump, which
deletes it (the proposal's README spells out the adoption diff). -/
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
