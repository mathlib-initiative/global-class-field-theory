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
* `RatFunc.invert`: the automorphism `t ↦ t⁻¹` of `F(t)`.

## Main statements

* `IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsRankOneDiscrete`,
  `IsDedekindDomain.HeightOneSpectrum.instIsDiscreteValuationRingAdicCompletionIntegers`: the
  valuation of `K_v` is discrete of rank one and `𝒪_v` is a discrete valuation ring, for every
  Dedekind `R`.
* `IsDedekindDomain.HeightOneSpectrum.ker_residue_comp_algebraMap_adicCompletionIntegers`,
  `IsDedekindDomain.HeightOneSpectrum.residue_comp_algebraMap_adicCompletionIntegers_surjective`:
  `R → κ(𝒪_v)` is surjective with kernel `v`.
* `IsDedekindDomain.HeightOneSpectrum.finite_residueField_adicCompletionIntegers`,
  `IsDedekindDomain.HeightOneSpectrum.instCompactSpaceAdicCompletionIntegers`,
  `IsDedekindDomain.HeightOneSpectrum.instLocallyCompactSpaceAdicCompletion`.
* `IsDedekindDomain.HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion`: the gateway.
* `IsGlobalField.isDiscreteValuationRing_of_ne_top`,
  `IsGlobalField.FinitePlace.finite_residueField`,
  `IsGlobalField.Place.eventually_algebraMap_mem_integers`: the places of a global field; on the
  way `IsDedekindDomain.HeightOneSpectrum.finite_residueField_valuationSubringAtPrime` (the residue
  field of `R_v` is `R ⧸ v`),
  `IsDedekindDomain.HeightOneSpectrum.finite_setOf_notMem_valuationSubringAtPrime` (`x ∈ R_v` for
  almost all `v`) and `IsGlobalField.exists_isSeparable_functionField_mem` (a separable
  presentation over `𝔽_p(t)` with `t` in a given valuation subring).
* `Ring.HasFiniteQuotients.of_isDiscreteValuationRing`: a discrete valuation ring with finite
  residue field has finite quotients.
* `IsGlobalField.FinitePlace.instHasFiniteQuotients`,
  `IsGlobalField.FinitePlace.instIsNonarchimedeanLocalFieldCompletion`: completions of global fields
  at finite places are local fields.

## Implementation notes

This file formalises the section "Places and completions" (second half) of blueprint chapter
`chap:foundations` (nodes `thm:adic-residue-finite`, `thm:adic-locally-compact`,
`thm:adic-is-local-field`, `thm:global-valuation-subring-dvr`, `thm:finite-place-local-field`),
and the two instances of `def:finite-place-intrinsic` that make the completions discretely valued.
The gateway instance is a dependency change for local-cft (spec brief §4), filed as
`upstream/local-cft/0001-adic-completion-local-field`: local-cft's new
`LocalClassFieldTheory/Foundations/AdicCompletion.lean` proves it, with the same name and
statement, together with the chain `ker_residue_comp_algebraMap_adicCompletionIntegers` …
`instLocallyCompactSpaceAdicCompletion` of this file (same names, statements and proofs, except
that local-cft's compactness proof restates the discreteness of `K_v` proof-locally). Until
the pin bump the gateway stays `sorry` here; the bump deletes those eight declarations of
`namespace IsDedekindDomain.HeightOneSpectrum` below and imports that module instead (the
proposal's README spells out the diff). The compactness of `𝒪_v` is Mathlib's criterion
`Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField`.
The discreteness of the valuation of `K_v` it needs, and the discrete valuation ring `𝒪_v`, are
the two `Prop` instances at the top of that namespace, which the bump keeps: Mathlib proves both
for every Dedekind `R`, but in `NumberTheory/NumberField/Completion/FinitePlace.lean`, which this
file does not import, nor do its importers `Foundations/WeakApproximation.lean` and
`Galois/DecompositionGroup.lean`; stated once here, they replace the proof-local copies this file,
`Galois/PlacesOver.lean` and `Galois/DecompositionGroup.lean` had (upstream suggestion S10 moves
Mathlib's instances next to the completion, retiring these). `Galois/PlacesOver.lean` sees
Mathlib's instances as well, through its import of `Foundations/SUnits.lean` (which reaches the
number-field adèles), and instance search finds those there; being `Prop`s, the two pairs cannot
diamond.

A valuation subring `A ≠ K` of a global field is the localisation `R_v` of a Dedekind domain `R`
with finite quotients at a height-one prime: `R = 𝓞 K` for a number field, and for a function field
`R` is the ring of integers of a separable presentation over `𝔽_p(t)` in which `t ∈ A`. Such a
presentation exists because `t ∉ A` forces `t⁻¹ ∈ A`, and twisting by `RatFunc.invert`
(`t ↦ t⁻¹`) keeps the image `𝔽_p(t) = 𝔽_p(t⁻¹)`; so the residue fields at the places over `∞` are
reached without the finite quotients of `FunctionField.ringOfIntegersAtInfinity`.

The gateway applies at a finite place `v` of a global field with `R = v` itself, the discrete
valuation ring of the place: it has finite quotients because its residue field is finite, a nonzero
ideal of a discrete valuation ring being a power `𝔪ⁿ` of the maximal ideal, with `v ⧸ 𝔪ⁿ` finite
(`Ring.HasFiniteQuotients.of_isDiscreteValuationRing`, upstream suggestion S34).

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

open scoped WithZero in
/-- The valuation of `K_v` is discrete of rank one: its value group is that of the `v`-adic
valuation of `K` (`adicCompletion_valueGroup_eq`). Mathlib has this instance for every Dedekind
`R`, but in `NumberTheory/NumberField/Completion/FinitePlace.lean`, behind the number-field
imports, which neither this file nor `Galois/DecompositionGroup.lean` imports; it is stated here
for the files of the Dedekind-form development that do not import the number-field library
(upstream suggestion S10 moves Mathlib's instance next to the completion, retiring this one). The
class is a `Prop`, so no diamond arises where Mathlib's instance is in scope as well
(`Galois/PlacesOver.lean`). (Not in NSW; standard.) -/
-- blueprint: def:finite-place-intrinsic
instance adicCompletion.instIsRankOneDiscrete :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).IsRankOneDiscrete := by
  have h : (v.valuation K).IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' _
  exact ⟨⟨h.generator, by rw [h.generator_zpowers_eq_valueGroup, adicCompletion_valueGroup_eq],
    h.generator_lt_one⟩⟩

/-- The valuation ring `𝒪_v` of `K_v` is a discrete valuation ring, the valuation of `K_v` being
discrete of rank one (`adicCompletion.instIsRankOneDiscrete`). Mathlib has this instance for every
Dedekind `R` in the same number-field file; stated here for the same reason, and likewise a `Prop`.
(Not in NSW; standard.) -/
-- blueprint: def:finite-place-intrinsic
instance instIsDiscreteValuationRingAdicCompletionIntegers :
    IsDiscreteValuationRing (v.adicCompletionIntegers K) :=
  inferInstanceAs (IsDiscreteValuationRing Valued.v.valuationSubring)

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
  -- Mathlib's compactness criterion wants a rank-one normalisation of the discrete valuation
  -- (`adicCompletion.instIsRankOneDiscrete`); any one will do.
  let : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two
  -- `𝒪_v` is closed in the complete field `K_v`, a discrete valuation ring
  -- (`instIsDiscreteValuationRingAdicCompletionIntegers`) and has finite residue field `R ⧸ v`.
  exact compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.mpr
    ⟨(Valued.isClosed_valuationSubring _).completeSpace_coe,
      instIsDiscreteValuationRingAdicCompletionIntegers K v,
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

/-- The residue field of the localisation `R_v = valuationSubringAtPrime K v` of a Dedekind domain
`R` at a height-one prime `v` is `R ⧸ v` (`IsLocalization.AtPrime.equivQuotMaximalIdeal`, `v` being
maximal), hence finite if `R` has finite quotients. (Not in NSW; standard.) -/
-- blueprint: thm:global-valuation-subring-dvr
theorem finite_residueField_valuationSubringAtPrime [Ring.HasFiniteQuotients R] :
    Finite (IsLocalRing.ResidueField (v.valuationSubringAtPrime K)) :=
  have : Finite (R ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have := v.isMaximal
  .of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal _).toEquiv

variable (R) {K} in
/-- An element `x` of the fraction field `K` of a Dedekind domain `R` lies in the localisation
`R_v = valuationSubringAtPrime K v` for all but finitely many height-one primes `v`: `x ∉ R_v` means
`v(x) > 1`, which happens only on the finite support of `x` (`HeightOneSpectrum.Support.finite`).
(Not in NSW; standard.) -/
-- blueprint: thm:global-valuation-subring-dvr
theorem finite_setOf_notMem_valuationSubringAtPrime (x : K) :
    {v : HeightOneSpectrum R | x ∉ v.valuationSubringAtPrime K}.Finite :=
  (Support.finite R x).subset fun v (hv : x ∉ v.valuationSubringAtPrime K) ↦ by
    rwa [valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff,
      not_le] at hv

end IsDedekindDomain.HeightOneSpectrum

namespace RatFunc

open scoped Polynomial

variable {F : Type*} [Field F]

variable (F) in
/-- `t⁻¹` is transcendental over `F` in `F(t)`, since `t` is (`IsAlgebraic.inv_iff`). (Not in NSW;
standard.) -/
-- blueprint: thm:global-valuation-subring-dvr
theorem transcendental_inv_X : Transcendental F (X⁻¹ : RatFunc F) :=
  fun h ↦ transcendental_X (IsAlgebraic.inv_iff.mp h)

/-- The `F`-algebra automorphism of `F(t)` sending `t` to `t⁻¹`, the rational-function analogue of
`LaurentPolynomial.invert`: the extension to the fraction field of `p ↦ p(t⁻¹)`, which is injective
on `F[t]` since `t⁻¹` is transcendental (`transcendental_inv_X`). It is an involution. (Not in NSW;
standard. It exchanges the places `0` and `∞` of `F(t)`.) -/
-- blueprint: thm:global-valuation-subring-dvr
def invert : RatFunc F ≃ₐ[F] RatFunc F :=
  have hinj := transcendental_iff_injective.mp (transcendental_inv_X F)
  have hσ (p : F[X]) :
      IsFractionRing.liftAlgHom (K := RatFunc F) hinj (algebraMap F[X] (RatFunc F) p) =
        Polynomial.aeval X⁻¹ p :=
    IsFractionRing.lift_algebraMap hinj p
  have hσσ : (IsFractionRing.liftAlgHom (K := RatFunc F) hinj).comp
      (IsFractionRing.liftAlgHom hinj) = AlgHom.id F _ :=
    AlgHom.toRingHom_injective <| IsFractionRing.ringHom_ext (A := F[X]) fun p ↦ by
      have hX := hσ Polynomial.X
      rw [algebraMap_X, Polynomial.aeval_X] at hX
      simp only [AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgHom.id_apply]
      rw [hσ, ← Polynomial.aeval_algHom_apply, map_inv₀, hX, inv_inv, ← algebraMap_X,
        Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]
  AlgEquiv.ofAlgHom _ _ hσσ hσσ

/-- `invert` sends a polynomial `p(t)` to `p(t⁻¹)`. -/
-- blueprint: thm:global-valuation-subring-dvr
theorem invert_algebraMap (p : F[X]) :
    invert (algebraMap F[X] (RatFunc F) p) = Polynomial.aeval X⁻¹ p :=
  IsFractionRing.lift_algebraMap (transcendental_iff_injective.mp (transcendental_inv_X F)) p

/-- `invert` sends `t` to `t⁻¹`. -/
-- blueprint: thm:global-valuation-subring-dvr
@[simp]
theorem invert_X : invert (X : RatFunc F) = X⁻¹ := by
  simpa using invert_algebraMap (F := F) Polynomial.X

/-- `invert` is an involution. -/
-- blueprint: thm:global-valuation-subring-dvr
@[simp]
theorem invert_symm : (invert (F := F)).symm = invert :=
  rfl

end RatFunc

namespace IsGlobalField

open scoped NumberField Polynomial

/-- A global field of characteristic `p > 0` has, for every valuation subring `A`, a finite
separable presentation over `𝔽_p(t)` in which `t ∈ A`. (Not in NSW; standard.)

Take a separating transcendental `t` (`exists_isSeparable_functionField`). If `t ∉ A`, then
`t⁻¹ ∈ A`, and twisting the embedding `𝔽_p(t) → K` by the automorphism `t ↦ t⁻¹` of `𝔽_p(t)`
(`RatFunc.invert`) gives a presentation with the same image, hence again finite and separable, in
which `t` is sent to `t⁻¹`. -/
-- blueprint: thm:global-valuation-subring-dvr
theorem exists_isSeparable_functionField_mem (K : Type*) [Field K] [IsGlobalField K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (A : ValuationSubring K) :
    ∃ _ : Algebra (RatFunc (ZMod p)) K, FiniteDimensional (RatFunc (ZMod p)) K ∧
      Algebra.IsSeparable (RatFunc (ZMod p)) K ∧ algebraMap (RatFunc (ZMod p)) K RatFunc.X ∈ A := by
  obtain ⟨alg, hfin, hsep⟩ := exists_isSeparable_functionField K p
  by_cases hX : algebraMap (RatFunc (ZMod p)) K RatFunc.X ∈ A
  · exact ⟨alg, hfin, hsep, hX⟩
  -- `t⁻¹ ∈ A`: twist the embedding by `t ↦ t⁻¹`; the image, hence finiteness and separability, stay
  let e : RatFunc (ZMod p) ≃ₐ[ZMod p] RatFunc (ZMod p) := RatFunc.invert
  let f : RatFunc (ZMod p) →+* K := (algebraMap (RatFunc (ZMod p)) K).comp e.toRingEquiv.toRingHom
  have he : f.comp e.symm.toRingEquiv.toRingHom =
      (RingEquiv.refl K).toRingHom.comp (algebraMap (RatFunc (ZMod p)) K) :=
    RingHom.ext fun y ↦ congrArg (algebraMap _ K) (e.apply_symm_apply y)
  refine ⟨f.toAlgebra,
    @Module.Finite.of_equiv_equiv _ _ _ _ _ _ _ _ alg f.toAlgebra e.symm.toRingEquiv (.refl K) he
      hfin,
    @Algebra.IsSeparable.of_equiv_equiv _ _ _ _ _ _ _ _ alg f.toAlgebra e.symm.toRingEquiv
      (.refl K) he hsep, ?_⟩
  rw [RingHom.algebraMap_toAlgebra]
  simpa [f, e] using (A.mem_or_inv_mem _).resolve_left hX

variable {K : Type*} [Field K] [IsGlobalField K]

/-- A valuation subring `A ≠ K` of a global field is a discrete valuation ring with finite residue
field: it contains a Dedekind domain `R` with finite quotients and fraction field `K`, so it is the
localisation `R_v` at the height-one prime `v = 𝔪_A ∩ R`
(`HeightOneSpectrum.exists_valuationSubringAtPrime_eq`), a discrete valuation ring with residue
field `R ⧸ v` (`HeightOneSpectrum.finite_residueField_valuationSubringAtPrime`). For a number field
`R = 𝓞 K`, which every valuation subring contains; for a function field `R` is the ring of integers
of a separable presentation over `𝔽_p(t)` with `t ∈ A` (`exists_isSeparable_functionField_mem`),
which has finite quotients. (NSW VIII §1, implicit: "primes of `k`".) -/
-- blueprint: thm:global-valuation-subring-dvr
theorem isDiscreteValuationRing_and_finite_residueField_of_ne_top (A : ValuationSubring K)
    (hA : A ≠ ⊤) : IsDiscreteValuationRing A ∧ Finite (IsLocalRing.ResidueField A) := by
  obtain _ | ⟨p, _, alg, hfin⟩ := IsGlobalField.out (K := K)
  · -- number fields: `A ⊇ 𝓞 K`
    obtain ⟨v, rfl⟩ := HeightOneSpectrum.exists_valuationSubringAtPrime_eq hA
      (NumberField.RingOfIntegers.algebraMap_mem_valuationSubring A)
    exact ⟨(HeightOneSpectrum.toFinitePlace K v).property,
      v.finite_residueField_valuationSubringAtPrime K⟩
  -- function fields: `A ⊇ ringOfIntegers` for a separable presentation with `t ∈ A`
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) K).injective p
  clear hfin alg
  obtain ⟨_, _, _, hX⟩ := exists_isSeparable_functionField_mem K p A
  let : Algebra (ZMod p)[X] K :=
    ((algebraMap (RatFunc (ZMod p)) K).comp (algebraMap (ZMod p)[X] _)).toAlgebra
  have : IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) K := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨v, rfl⟩ := HeightOneSpectrum.exists_valuationSubringAtPrime_eq hA
    (FunctionField.algebraMap_ringOfIntegers_mem_of_X_mem hX)
  exact ⟨(HeightOneSpectrum.toFinitePlace K v).property,
    v.finite_residueField_valuationSubringAtPrime K⟩

/-- In a global field every valuation subring `A ≠ K` is a discrete valuation ring, so the finite
places are exactly the nontrivial valuation subrings (NSW VIII §1, implicit: "primes of `k`"). It
is the localisation of `𝓞 K` (number fields) or of the ring of integers of a suitable separable
presentation over `𝔽_p(t)` (function fields) at a height-one prime
(`isDiscreteValuationRing_and_finite_residueField_of_ne_top`). -/
-- blueprint: thm:global-valuation-subring-dvr
theorem isDiscreteValuationRing_of_ne_top (A : ValuationSubring K) (hA : A ≠ ⊤) :
    IsDiscreteValuationRing A :=
  (isDiscreteValuationRing_and_finite_residueField_of_ne_top A hA).1

/-- Every finite place of a global field has finite residue field: it is `R ⧸ v` for a Dedekind
domain `R` with finite quotients and a height-one prime `v` of `R`
(`isDiscreteValuationRing_and_finite_residueField_of_ne_top`; a discrete valuation subring is not
`K`). (NSW VIII §1, implicit.) -/
-- blueprint: thm:global-valuation-subring-dvr
theorem FinitePlace.finite_residueField (v : FinitePlace K) :
    Finite (IsLocalRing.ResidueField v.val) :=
  have hv : v.val ≠ ⊤ := by
    rw [Ne, ValuationSubring.eq_top_iff, not_not]
    infer_instance
  (isDiscreteValuationRing_and_finite_residueField_of_ne_top v.val hv).2

omit [IsGlobalField K] in
/-- An element `x ∈ K` lies in the integers `𝒪_v` of the completion `K_v` at a finite place `v` iff
it lies in the valuation subring `v`: the valuation of `K_v` restricts to the adic valuation of `K`
at the maximal ideal of the discrete valuation ring `v`, whose valuation subring is `v`
(`IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv`). (Not in NSW; bookkeeping.) -/
-- blueprint: thm:global-valuation-subring-dvr
theorem FinitePlace.algebraMap_mem_integers_iff (v : FinitePlace K) (x : K) :
    algebraMap K v.completion x ∈ v.integers ↔ x ∈ v.val := by
  have hval : Valued.v (algebraMap K v.completion x) = v.toHeightOneSpectrum.valuation K x :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ x
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, hval]
  exact (IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv v.val).le_one_iff_le_one.trans
    (v.val.valuation_le_one_iff x)

/-- An element `x` of a global field lies in all but finitely many finite places. Every finite
place is the localisation at a height-one prime of `𝓞 K` (number fields,
`NumberField.finitePlaceEquiv`), resp. of `ringOfIntegers` or `ringOfIntegersAtInfinity` of a
separable presentation (function fields, `FunctionField.finitePlaceEquiv`), and for each of these
Dedekind domains `x` lies in the localisation at almost every height-one prime
(`HeightOneSpectrum.finite_setOf_notMem_valuationSubringAtPrime`). (NSW VIII §1, implicit.) -/
-- blueprint: thm:global-valuation-subring-dvr
theorem FinitePlace.finite_setOf_notMem (x : K) : {v : FinitePlace K | x ∉ v.val}.Finite := by
  obtain _ | ⟨p, _, alg, hfin⟩ := IsGlobalField.out (K := K)
  · -- number fields: the finite places are the `(𝓞 K)_v`
    refine ((HeightOneSpectrum.finite_setOf_notMem_valuationSubringAtPrime (𝓞 K) x).image
      (HeightOneSpectrum.toFinitePlace K)).subset fun w hw ↦ ?_
    obtain ⟨v, rfl⟩ := (NumberField.finitePlaceEquiv K).surjective w
    exact ⟨v, hw, rfl⟩
  -- function fields: the finite places are the localisations of the two rings of integers
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) K).injective p
  clear hfin alg
  obtain ⟨_, _, _⟩ := exists_isSeparable_functionField K p
  let : Algebra (ZMod p)[X] K :=
    ((algebraMap (RatFunc (ZMod p)) K).comp (algebraMap (ZMod p)[X] _)).toAlgebra
  have : IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) K := .of_algebraMap_eq fun _ ↦ rfl
  classical
  refine (((HeightOneSpectrum.finite_setOf_notMem_valuationSubringAtPrime
      (FunctionField.ringOfIntegers (ZMod p) K) x).image (HeightOneSpectrum.toFinitePlace K)).union
    ((HeightOneSpectrum.finite_setOf_notMem_valuationSubringAtPrime
      (FunctionField.ringOfIntegersAtInfinity (ZMod p) K) x).image
        (HeightOneSpectrum.toFinitePlace K))).subset fun w hw ↦ ?_
  obtain ⟨v | v, rfl⟩ := (FunctionField.finitePlaceEquiv (ZMod p) K).surjective w
  · exact .inl ⟨v, hw, rfl⟩
  · exact .inr ⟨v, hw, rfl⟩

/-- An element of a global field is integral at all but finitely many places: this is what makes
the diagonal embedding of `K` land in the adèles. (NSW VIII §1, implicit.) At an infinite place
`𝒪_v = K_v`; at a finite place `v`, `x ∈ 𝒪_v` iff `x ∈ v`
(`FinitePlace.algebraMap_mem_integers_iff`), which fails for finitely many `v` only
(`FinitePlace.finite_setOf_notMem`). -/
-- blueprint: thm:global-valuation-subring-dvr
theorem Place.eventually_algebraMap_mem_integers (x : K) :
    ∀ᶠ v : Place K in Filter.cofinite, algebraMap K v.completion x ∈ v.integers := by
  refine Filter.eventually_cofinite.mpr
    (((FinitePlace.finite_setOf_notMem x).image Sum.inl).subset ?_)
  rintro (v | w) hv
  · exact ⟨v, fun h ↦ hv ((v.algebraMap_mem_integers_iff x).mpr h), rfl⟩
  · exact (hv trivial).elim

/-- A discrete valuation ring with finite residue field has finite quotients: a nonzero ideal is a
power `𝔪ⁿ = (ϖⁿ)` of the maximal ideal (`IsDiscreteValuationRing.ideal_eq_span_pow_irreducible`),
and `A ⧸ 𝔪ⁿ` is finite for a noetherian local ring `A` with finite residue field
(`IsLocalRing.finite_quotient_iff`, by the filtration of `A ⧸ 𝔪ⁿ` by the `𝔪ⁱ ⧸ 𝔪ⁱ⁺¹`, quotients of
finitely many copies of `A ⧸ 𝔪`). (Not in NSW; standard.) -/
-- blueprint: thm:finite-place-local-field
theorem _root_.Ring.HasFiniteQuotients.of_isDiscreteValuationRing (A : Type*) [CommRing A]
    [IsDomain A] [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)] :
    Ring.HasFiniteQuotients A where
  finiteQuotient {I} hI := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
    obtain ⟨n, rfl⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
    exact IsLocalRing.finite_quotient_iff.mpr
      ⟨n, by rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]⟩

/-- The discrete valuation ring of a finite place of a global field has finite quotients: its
residue field is finite (`FinitePlace.finite_residueField`), and a discrete valuation ring with
finite residue field has finite quotients `A ⧸ 𝔪ⁿ`
(`Ring.HasFiniteQuotients.of_isDiscreteValuationRing`). This is the hypothesis under which the
gateway `HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion` applies with `R = v`.
(NSW VIII §1, implicit: the residue field `κ(𝔭)` of a prime of a global field is finite.) -/
-- blueprint: thm:finite-place-local-field
instance FinitePlace.instHasFiniteQuotients (v : FinitePlace K) :
    Ring.HasFiniteQuotients v.val :=
  have := v.finite_residueField
  .of_isDiscreteValuationRing v.val

/-- The completion of a global field at a finite place is a nonarchimedean local field (NSW
VIII §1: `k_𝔭` is a local field): the gateway applied to the discrete valuation ring `v`. -/
-- blueprint: thm:finite-place-local-field
instance FinitePlace.instIsNonarchimedeanLocalFieldCompletion (v : FinitePlace K) :
    IsNonarchimedeanLocalField v.completion :=
  HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion K v.toHeightOneSpectrum

end IsGlobalField
