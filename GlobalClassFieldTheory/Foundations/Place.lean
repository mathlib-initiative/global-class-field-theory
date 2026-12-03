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
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Topology.Algebra.Algebra.Equiv

import Mathlib.FieldTheory.Finite.Valuation
import Mathlib.NumberTheory.RatFunc.Ostrowski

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
  places, with the same completion; `valuation_toHeightOneSpectrum_toFinitePlace` (the two adic
  valuations of `K` coincide), `eq_adicCompletionRingEquiv` (the isomorphism of completions is
  unique), `valued_adicCompletionRingEquiv_apply` and `adicCompletionRingEquiv_mem_integers_iff`
  (it preserves the valuations and the integers).
* `Valuation.IsEquiv.eq_of_surjective`: equivalent surjective `ℤᵐ⁰`-valued valuations are equal.
* `IsDedekindDomain.HeightOneSpectrum.exists_valuationSubringAtPrime_eq`,
  `IsDedekindDomain.HeightOneSpectrum.exists_toFinitePlace_eq`: conversely, a valuation subring
  `A ≠ K` containing a Dedekind domain `R` with fraction field `K` is the localisation of `R` at
  the height-one prime `𝔪_A ∩ R`; `ValuationSubring.mem_of_isIntegral`: valuation subrings are
  integrally closed; `NumberField.RingOfIntegers.algebraMap_mem_valuationSubring`: every valuation
  subring of `K` contains `𝓞 K`.
* `NumberField.finitePlaceEquiv`, `FunctionField.finitePlaceEquiv`: the presentations of the
  finite places of number fields and function fields; for function fields
  `FunctionField.comap_eq_valuationSubring_inftyValuation` (a valuation subring not containing
  `t` restricts to `𝒪_∞` on `𝔽_q(t)`, Ostrowski at `∞`).
* `IsGlobalField.finite_infinitePlace`, `NumberField.InfinitePlace.isEmpty_of_charP`.

## Implementation notes

This file formalises the section "Places and completions" of blueprint chapter
`chap:foundations` (nodes `def:finite-place-intrinsic`, `thm:height-one-to-finite-place`,
`thm:infinite-place-global`, `def:ff-infinite-places`, `thm:ff-places-partition`,
`thm:nf-places`, `def:place`). The places at infinity of a function field are the height-one
primes of the integral closure of the valuation ring `𝒪_∞` of `RatFunc.inftyValuation`
(`rem:lean-conventions`, B). The comparison `HeightOneSpectrum.adicCompletionRingEquiv` is the
completion (`UniformSpace.Completion.mapRingEquiv`) of the identity of `K`, which is a uniform
isomorphism between `K` with the `v`-adic valuation and `K` with the adic valuation of `R_v`
(`Valuation.IsEquiv.uniformContinuous_congr`), transported along `adicCompletion.equiv`.
`FunctionField.finitePlaceEquiv` splits the finite places by whether they contain `t`: those that
do contain `𝔽_q[t]` (the valuation is trivial on the finite field `𝔽_q`, Mathlib's
`FiniteField` instance of `Valuation.IsTrivialOn`), those that do not restrict to `𝒪_∞` on
`𝔽_q(t)` (the infinite half of Mathlib's Ostrowski theorem for `𝔽_q(t)`); either way they contain
the corresponding integral closure, so they are localisations of it at a height-one prime.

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

/-- The valuation subring of the finite place `toFinitePlace K v` is the localisation
`R_v = valuationSubringAtPrime K v`. -/
-- blueprint: def:finite-place-intrinsic
@[simp]
theorem coe_toFinitePlace (v : HeightOneSpectrum R) :
    (toFinitePlace K v).val = v.valuationSubringAtPrime K :=
  rfl

/-- Distinct height-one primes give distinct finite places: `R_v` determines `v`, since it is the
valuation subring of the `v`-adic valuation and `v ↦ (v.valuation K).valuationSubring` is
injective. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:height-one-to-finite-place
theorem toFinitePlace_injective : Function.Injective (toFinitePlace (R := R) K) := by
  intro v w h
  apply valuationSubring_valuation_injective K
  simp only [← valuationSubringAtPrime_eq_valuationSubring]
  exact congrArg Subtype.val h

open scoped WithZero in
/-- Two equivalent valuations of a field with values in `ℤᵐ⁰` which are both surjective are
equal: a uniformiser of the first is one of the second, and an element whose valuation is `1` for
one valuation has valuation `1` for the other. (Not in NSW; standard.) -/
-- blueprint: thm:height-one-to-finite-place
theorem _root_.Valuation.IsEquiv.eq_of_surjective {F : Type*} [Field F] {v w : Valuation F ℤᵐ⁰}
    (h : v.IsEquiv w) (hv : Function.Surjective v) (hw : Function.Surjective w) : v = w := by
  have hle {x : ℤᵐ⁰} (hx : x < 1) : x ≤ WithZero.exp (-1) := by
    rwa [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add, neg_add_cancel,
      WithZero.exp_zero]
  obtain ⟨π, hπ⟩ := hv (WithZero.exp (-1))
  obtain ⟨ϖ, hϖ⟩ := hw (WithZero.exp (-1))
  have hπ1 : v π < 1 := by simp [hπ]
  have hϖ1 : w ϖ < 1 := by simp [hϖ]
  have hwπ : w π = WithZero.exp (-1) := le_antisymm (hle (h.lt_one_iff_lt_one.1 hπ1))
    (hϖ ▸ h.le_iff_le.1 (hπ ▸ hle (h.lt_one_iff_lt_one.2 hϖ1)))
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hvx : v x ≠ 0 := by simpa using hx
  have h1 : v (x * π ^ WithZero.log (v x)) = 1 := by
    rw [map_mul, map_zpow₀, hπ, ← WithZero.exp_zsmul, smul_neg, smul_eq_mul, mul_one,
      WithZero.exp_neg, WithZero.exp_log hvx, mul_inv_cancel₀ hvx]
  have h2 := h.eq_one_iff_eq_one.1 h1
  rw [map_mul, map_zpow₀, hwπ, ← WithZero.exp_zsmul, smul_neg, smul_eq_mul, mul_one,
    WithZero.exp_neg, mul_inv_eq_one₀ WithZero.exp_ne_zero, WithZero.exp_log hvx] at h2
  exact h2.symm

/-- The two adic valuations of `K` attached to a height-one prime `v` of `R` coincide: the
`v`-adic valuation (with respect to `R`) and the adic valuation at the maximal ideal of the discrete
valuation ring `R_v = toFinitePlace K v`. Both have valuation subring `R_v`, so they are equivalent,
and both are surjective onto `ℤᵐ⁰`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:height-one-to-finite-place
@[simp]
theorem valuation_toHeightOneSpectrum_toFinitePlace (v : HeightOneSpectrum R) :
    (toFinitePlace K v).toHeightOneSpectrum.valuation K = v.valuation K := by
  refine Valuation.IsEquiv.eq_of_surjective ?_ (valuation_surjective K _) (valuation_surjective K v)
  refine (IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv (toFinitePlace K v).val).trans ?_
  rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]
  exact valuationSubringAtPrime_eq_valuationSubring v

/-- The completion of `K` at a height-one prime `v` of `R` is the completion at the finite place
`toFinitePlace K v`: the two adic valuations of `K` agree
(`valuation_toHeightOneSpectrum_toFinitePlace`), so the identity of `K` extends to a continuous
`K`-algebra isomorphism of the completions (which is unique, `K` being dense:
`eq_adicCompletionRingEquiv`), preserving the valuations (`valued_adicCompletionRingEquiv_apply`)
and hence carrying `𝒪_v` onto the integers (`adicCompletionRingEquiv_mem_integers_iff`). It is
built as the completion of the identity of `K`, viewed as a uniform isomorphism between `K` with
the two (equal) valuations. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:height-one-to-finite-place
def adicCompletionRingEquiv (v : HeightOneSpectrum R) :
    v.adicCompletion K ≃A[K] (toFinitePlace K v).completion :=
  have h : (v.valuation K).IsEquiv ((toFinitePlace K v).toHeightOneSpectrum.valuation K) :=
    .of_eq (valuation_toHeightOneSpectrum_toFinitePlace K v).symm
  -- v4.37.0-rc1: `AlgEquiv` dropped the `commutes'` field (now derived) and requires `map_smul'`;
  -- `ContinuousAlgEquiv` flattens those fields. Build its `toAlgEquiv` via `AlgEquiv.ofCommutes`
  -- (= the old `ofRingEquiv`): the same ring equiv and the same algebra-map compatibility proof,
  -- with `map_smul'` derived by Mathlib. `toRingEquiv`/`toEquiv` are defeq to the inputs.
  { toAlgEquiv := AlgEquiv.ofCommutes
      (((adicCompletion.equiv K v).trans
        (UniformSpace.Completion.mapRingEquiv (WithVal.congr _ _ (RingEquiv.refl K))
          h.uniformContinuous_congr.continuous h.symm.uniformContinuous_congr.continuous)).trans
        (adicCompletion.equiv K (toFinitePlace K v).toHeightOneSpectrum).symm)
      (fun _ => adicCompletion.ext _ _
        (UniformSpace.Completion.map_coe h.uniformContinuous_congr _))
    continuous_toFun := (adicCompletion.continuous_ofCompletion K _).comp
      (UniformSpace.Completion.continuous_map.comp (adicCompletion.continuous_toCompletion K v))
    continuous_invFun := (adicCompletion.continuous_ofCompletion K v).comp
      (UniformSpace.Completion.continuous_map.comp (adicCompletion.continuous_toCompletion K _)) }

/-- `adicCompletionRingEquiv` is the only continuous `K`-algebra isomorphism between the two
completions, `K` being dense in `v.adicCompletion K`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:height-one-to-finite-place
theorem eq_adicCompletionRingEquiv (v : HeightOneSpectrum R)
    (f : v.adicCompletion K ≃A[K] (toFinitePlace K v).completion) :
    f = adicCompletionRingEquiv K v :=
  ContinuousAlgEquiv.ext <| (denseRange_algebraMap K v).equalizer f.continuous
    (adicCompletionRingEquiv K v).continuous <| funext fun k ↦ by
      simp only [Function.comp_apply, AlgHomClass.commutes]

/-- `adicCompletionRingEquiv` preserves the valuations: they agree on the dense subfield `K`
(`valuation_toHeightOneSpectrum_toFinitePlace`) and are locally constant away from `0`. (Not in
NSW; bookkeeping.) -/
-- blueprint: thm:height-one-to-finite-place
@[simp]
theorem valued_adicCompletionRingEquiv_apply (v : HeightOneSpectrum R) (x : v.adicCompletion K) :
    Valued.v (adicCompletionRingEquiv K v x) = Valued.v x := by
  have hcl : IsClosed {x | Valued.v (adicCompletionRingEquiv K v x) = Valued.v x} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    filter_upwards [Valued.locally_const (x := x) (by simpa using hx0),
      (adicCompletionRingEquiv K v).continuous.continuousAt.preimage_mem_nhds
        (Valued.locally_const (x := adicCompletionRingEquiv K v x) (by simpa using hx0))]
      with y hy1 hy2
    simp_all
  refine (denseRange_algebraMap K v).induction_on x hcl fun k ↦ ?_
  rw [AlgHomClass.commutes, algebraMap_adicCompletion, algebraMap_adicCompletion,
    Function.comp_apply, Function.comp_apply, adicCompletion.valued_coe, adicCompletion.valued_coe,
    valuation_toHeightOneSpectrum_toFinitePlace]

/-- The inverse of `adicCompletionRingEquiv` preserves the valuations. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:height-one-to-finite-place
@[simp]
theorem valued_adicCompletionRingEquiv_symm_apply (v : HeightOneSpectrum R)
    (x : (toFinitePlace K v).completion) :
    Valued.v ((adicCompletionRingEquiv K v).symm x) = Valued.v x := by
  rw [← valued_adicCompletionRingEquiv_apply, ContinuousAlgEquiv.apply_symm_apply]

/-- `adicCompletionRingEquiv` carries `𝒪_v` onto the integers of the completion at the finite place
`toFinitePlace K v`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:height-one-to-finite-place
@[simp]
theorem adicCompletionRingEquiv_mem_integers_iff (v : HeightOneSpectrum R)
    {x : v.adicCompletion K} :
    adicCompletionRingEquiv K v x ∈ (toFinitePlace K v).integers ↔
      x ∈ v.adicCompletionIntegers K := by
  rw [mem_adicCompletionIntegers, mem_adicCompletionIntegers, valued_adicCompletionRingEquiv_apply]

/-- The inverse of `adicCompletionRingEquiv` carries the integers of the completion at the finite
place `toFinitePlace K v` onto `𝒪_v`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:height-one-to-finite-place
@[simp]
theorem adicCompletionRingEquiv_symm_mem_adicCompletionIntegers_iff (v : HeightOneSpectrum R)
    {x : (toFinitePlace K v).completion} :
    (adicCompletionRingEquiv K v).symm x ∈ v.adicCompletionIntegers K ↔
      x ∈ (toFinitePlace K v).integers := by
  rw [mem_adicCompletionIntegers, mem_adicCompletionIntegers,
    valued_adicCompletionRingEquiv_symm_apply]

/-- The finite place `toFinitePlace K v` contains `R`: the `v`-adic valuation is `≤ 1` on `R`.
(Not in NSW; bookkeeping.) -/
-- blueprint: thm:height-one-to-finite-place
theorem algebraMap_mem_toFinitePlace (v : HeightOneSpectrum R) (r : R) :
    algebraMap R K r ∈ (toFinitePlace K v).val := by
  rw [coe_toFinitePlace, valuationSubringAtPrime_eq_valuationSubring]
  exact v.valuation_le_one r

/-- A valuation subring `A` of a field `F` contains every element of `F` which is integral over a
ring `S` whose image lies in `A`: valuation rings are integrally closed. (Not in NSW; standard.) -/
-- blueprint: thm:height-one-to-finite-place
theorem _root_.ValuationSubring.mem_of_isIntegral {F S : Type*} [Field F] [CommRing S]
    [Algebra S F] (A : ValuationSubring F) (hS : ∀ s : S, algebraMap S F s ∈ A) {x : F}
    (hx : IsIntegral S x) : x ∈ A := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp <| hx.map_of_comp_eq
    ((algebraMap S F).codRestrict A hS) (RingHom.id F) (RingHom.ext fun _ ↦ rfl)
  exact y.property

variable {K} in
/-- Conversely to `toFinitePlace`, a valuation subring `A ≠ K` of the fraction field `K` of a
Dedekind domain `R` which contains `R` is the localisation `R_v = valuationSubringAtPrime K v` of
`R` at the height-one prime `v = 𝔪_A ∩ R`. The prime `v` is nonzero, since otherwise every nonzero
element of `R` would be a unit of `A` and `A ⊇ Frac R = K`. Every `s ∈ R ∖ v` is a unit of `A`, so
`R_v ⊆ A`, and an inclusion of valuation subrings of `K` whose source has dimension one and whose
target is not `K` is an equality (`ValuationSubring.eq_of_le_of_ne_top`): the discrete valuation
ring `R_v` has no valuation overring other than itself and `K`. (Not in NSW; standard. The
converse of `toFinitePlace` used by `thm:nf-places` and `thm:ff-places-partition`.) -/
-- blueprint: thm:height-one-to-finite-place
theorem exists_valuationSubringAtPrime_eq {A : ValuationSubring K} (hA : A ≠ ⊤)
    (hR : ∀ r : R, algebraMap R K r ∈ A) :
    ∃ v : HeightOneSpectrum R, v.valuationSubringAtPrime K = A := by
  let φ : R →+* A := (algebraMap R K).codRestrict A hR
  have hunit {r : R} (hr : r ∉ (IsLocalRing.maximalIdeal A).comap φ) :
      (algebraMap R K r)⁻¹ ∈ A := by
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not,
      A.valuation_eq_one_iff] at hr
    exact A.mem_of_valuation_le_one _ (by rw [map_inv₀]; exact (inv_eq_one.mpr hr).le)
  refine ⟨⟨(IsLocalRing.maximalIdeal A).comap φ, Ideal.IsPrime.comap φ, fun hbot ↦ hA ?_⟩, ?_⟩
  · refine top_unique fun x _ ↦ ?_
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R x
    rw [div_eq_mul_inv]
    refine A.mul_mem _ _ (hR a) (hunit ?_)
    rw [hbot]
    exact nonZeroDivisors.ne_zero hb
  · refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hA
    rintro x ⟨a, s, hs, rfl⟩
    exact A.mul_mem _ _ (hR a) (hunit hs)

variable {K} in
/-- A finite place `w` of the fraction field `K` of a Dedekind domain `R` whose valuation ring
contains `R` comes from a height-one prime of `R`: `w = toFinitePlace K v` for `v = 𝔪_w ∩ R`
(`exists_valuationSubringAtPrime_eq`; a discrete valuation subring is not all of `K`, its
valuation being nontrivial). With `toFinitePlace_injective`: the finite places of `K` containing
`R` are exactly the `toFinitePlace K v`, each for a unique `v`. (Not in NSW; standard.) -/
-- blueprint: thm:height-one-to-finite-place
theorem exists_toFinitePlace_eq (w : IsGlobalField.FinitePlace K)
    (hR : ∀ r : R, algebraMap R K r ∈ w.val) :
    ∃ v : HeightOneSpectrum R, toFinitePlace K v = w := by
  have hw : w.val ≠ ⊤ := by
    rw [Ne, ValuationSubring.eq_top_iff, not_not]
    infer_instance
  obtain ⟨v, hv⟩ := exists_valuationSubringAtPrime_eq hw hR
  exact ⟨v, Subtype.ext hv⟩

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

section finitePlaceEquiv

variable {Fq K}

omit [DecidableEq (RatFunc Fq)] in
/-- A valuation subring `A` of `K` containing `t` contains `ringOfIntegers Fq K`: the valuation of
`A ∩ 𝔽_q(t)` is trivial on the finite field `𝔽_q` and `≤ 1` at `t`, hence `≤ 1` on `𝔽_q[t]`, and
valuation rings are integrally closed. (NSW VIII §1, implicit; a step of the proof of
`FunctionField.finitePlaceEquiv`.) -/
-- blueprint: thm:ff-places-partition
theorem algebraMap_ringOfIntegers_mem_of_X_mem [Finite Fq] [Algebra Fq[X] K]
    [IsScalarTower Fq[X] (RatFunc Fq) K] {A : ValuationSubring K}
    (hX : algebraMap (RatFunc Fq) K RatFunc.X ∈ A) (x : ringOfIntegers Fq K) :
    algebraMap (ringOfIntegers Fq K) K x ∈ A := by
  refine A.mem_of_isIntegral (S := Fq[X]) (fun p ↦ ?_) ((mem_integralClosure_iff _ _).mp x.property)
  have hle : (A.comap (algebraMap (RatFunc Fq) K)).valuation RatFunc.X ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).mpr hX
  have hp := Polynomial.valuation_le_one_of_valuation_X_le_one Fq hle p
  rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap] at hp
  rwa [IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K, ← RatFunc.coePolynomial_eq_algebraMap]

/-- **Ostrowski at `∞`.** If `t ∉ A` for a valuation subring `A` of `K`, then `A ∩ 𝔽_q(t)` is the
valuation ring `𝒪_∞` of `RatFunc.inftyValuation`: its valuation is trivial on `𝔽_q` and `> 1` at
`t`, hence equivalent to the valuation at `∞`
(`RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X`). (NSW VIII §1, implicit; a step
of the proof of `FunctionField.finitePlaceEquiv`.) -/
-- blueprint: thm:ff-places-partition
theorem comap_eq_valuationSubring_inftyValuation [Finite Fq] {A : ValuationSubring K}
    (hX : algebraMap (RatFunc Fq) K RatFunc.X ∉ A) :
    A.comap (algebraMap (RatFunc Fq) K) = (RatFunc.inftyValuation Fq).valuationSubring := by
  have hlt : 1 < (A.comap (algebraMap (RatFunc Fq) K)).valuation RatFunc.X :=
    not_le.mp fun h ↦ hX (((A.comap (algebraMap (RatFunc Fq) K)).valuation_le_one_iff _).mp h)
  rw [← (A.comap (algebraMap (RatFunc Fq) K)).valuationSubring_valuation]
  exact (Valuation.isEquiv_iff_valuationSubring _ _).mp
    (RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X hlt)

/-- A valuation subring `A` of `K` not containing `t` contains `ringOfIntegersAtInfinity Fq K`:
`A ∩ 𝔽_q(t) = 𝒪_∞` (`comap_eq_valuationSubring_inftyValuation`) and valuation rings are integrally
closed. (NSW VIII §1, implicit; a step of the proof of `FunctionField.finitePlaceEquiv`.) -/
-- blueprint: thm:ff-places-partition
theorem algebraMap_ringOfIntegersAtInfinity_mem_of_X_notMem [Finite Fq] {A : ValuationSubring K}
    (hX : algebraMap (RatFunc Fq) K RatFunc.X ∉ A) (x : ringOfIntegersAtInfinity Fq K) :
    algebraMap (ringOfIntegersAtInfinity Fq K) K x ∈ A := by
  refine A.mem_of_isIntegral (S := (RatFunc.inftyValuation Fq).valuationSubring) (fun r ↦ ?_)
    ((mem_integralClosure_iff _ _).mp x.property)
  have hr : (r : RatFunc Fq) ∈ A.comap (algebraMap (RatFunc Fq) K) := by
    rw [comap_eq_valuationSubring_inftyValuation hX]
    exact r.property
  exact hr

variable [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K]

omit [DecidableEq (RatFunc Fq)] in
/-- `t` lies in every finite place of `K` coming from a height-one prime of
`ringOfIntegers Fq K`, which contains `𝔽_q[t]`. (NSW VIII §1, implicit; a step of the proof of
`FunctionField.finitePlaceEquiv`.) -/
-- blueprint: thm:ff-places-partition
theorem algebraMap_X_mem_toFinitePlace [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    (v : HeightOneSpectrum (ringOfIntegers Fq K)) :
    algebraMap (RatFunc Fq) K RatFunc.X ∈ (HeightOneSpectrum.toFinitePlace K v).val := by
  have h := HeightOneSpectrum.algebraMap_mem_toFinitePlace K v
    ⟨algebraMap Fq[X] K X, Subalgebra.algebraMap_mem _ X⟩
  rwa [Subalgebra.algebraMap_mk, Algebra.algebraMap_self_apply,
    IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) K, RatFunc.algebraMap_X] at h

/-- `t` lies in no place of `K` over `∞`: for such a place `A`, `A ∩ 𝔽_q(t)` contains `𝒪_∞` and is
not all of `𝔽_q(t)` (`K / 𝔽_q(t)` is integral and `A ≠ K`), so it is `𝒪_∞`, a discrete valuation
ring having no valuation overring but itself and `𝔽_q(t)`; and `t ∉ 𝒪_∞`. (NSW VIII §1, implicit;
a step of the proof of `FunctionField.finitePlaceEquiv`.) -/
-- blueprint: thm:ff-places-partition
theorem algebraMap_X_notMem_toFinitePlace (w : InfinitePlace Fq K) :
    algebraMap (RatFunc Fq) K RatFunc.X ∉ (HeightOneSpectrum.toFinitePlace K w).val := by
  have hle : (RatFunc.inftyValuation Fq).valuationSubring ≤
      (HeightOneSpectrum.toFinitePlace K w).val.comap (algebraMap (RatFunc Fq) K) :=
    fun r hr ↦ HeightOneSpectrum.algebraMap_mem_toFinitePlace K w
      ⟨algebraMap (RatFunc.inftyValuation Fq).valuationSubring K ⟨r, hr⟩,
        Subalgebra.algebraMap_mem _ _⟩
  have hne : (HeightOneSpectrum.toFinitePlace K w).val.comap (algebraMap (RatFunc Fq) K) ≠ ⊤ := by
    intro h
    have hA : (HeightOneSpectrum.toFinitePlace K w).val ≠ ⊤ := by
      rw [Ne, ValuationSubring.eq_top_iff, not_not]
      infer_instance
    refine hA (top_unique fun x _ ↦ ValuationSubring.mem_of_isIntegral _ (fun f ↦ ?_)
      (Algebra.IsIntegral.isIntegral (R := RatFunc Fq) x))
    exact ValuationSubring.mem_comap.mp (h ▸ ValuationSubring.mem_top f)
  intro h
  have hX : RatFunc.X ∈ (RatFunc.inftyValuation Fq).valuationSubring :=
    (ValuationSubring.eq_of_le_of_ne_top _ hle hne) ▸ h
  rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation.X] at hX
  simp at hX

end finitePlaceEquiv

/-- **The places of a function field.** For `K / 𝔽_q(t)` finite separable with `𝔽_q` finite,
`toFinitePlace` on both summands is a bijection from the height-one primes of the ring of integers
and the places over `∞` onto the finite places of `K` (NSW VIII §1, implicit).

Injectivity: `toFinitePlace` is injective on each summand (`toFinitePlace_injective`), and the two
images are disjoint because `t` lies in the places of the first kind and in none of the second
(`algebraMap_X_mem_toFinitePlace`, `algebraMap_X_notMem_toFinitePlace`). Surjectivity: a finite
place containing `t` contains `ringOfIntegers Fq K`, one not containing `t` contains
`ringOfIntegersAtInfinity Fq K` (Ostrowski at `∞`), and a finite place containing a Dedekind domain
with fraction field `K` is a localisation of it at a height-one prime
(`HeightOneSpectrum.exists_toFinitePlace_eq`). -/
-- blueprint: thm:ff-places-partition
def finitePlaceEquiv [Finite Fq] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K] :
    HeightOneSpectrum (ringOfIntegers Fq K) ⊕ FunctionField.InfinitePlace Fq K ≃
      IsGlobalField.FinitePlace K :=
  Equiv.ofBijective (Sum.elim (HeightOneSpectrum.toFinitePlace K)
    (HeightOneSpectrum.toFinitePlace K))
    ⟨(HeightOneSpectrum.toFinitePlace_injective K).sumElim
      (HeightOneSpectrum.toFinitePlace_injective K) fun v w h ↦
        algebraMap_X_notMem_toFinitePlace w (h ▸ algebraMap_X_mem_toFinitePlace v),
      fun A ↦ by
        by_cases hX : algebraMap (RatFunc Fq) K RatFunc.X ∈ A.val
        · obtain ⟨v, hv⟩ := HeightOneSpectrum.exists_toFinitePlace_eq A
            (algebraMap_ringOfIntegers_mem_of_X_mem hX)
          exact ⟨.inl v, hv⟩
        · obtain ⟨w, hw⟩ := HeightOneSpectrum.exists_toFinitePlace_eq A
            (algebraMap_ringOfIntegersAtInfinity_mem_of_X_notMem hX)
          exact ⟨.inr w, hw⟩⟩

/-- `finitePlaceEquiv` is `toFinitePlace` on the height-one primes of `ringOfIntegers Fq K`. -/
-- blueprint: thm:ff-places-partition
@[simp]
theorem finitePlaceEquiv_inl [Finite Fq] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K]
    (v : HeightOneSpectrum (ringOfIntegers Fq K)) :
    finitePlaceEquiv Fq K (.inl v) = HeightOneSpectrum.toFinitePlace K v :=
  rfl

/-- `finitePlaceEquiv` is `toFinitePlace` on the places over `∞`. -/
-- blueprint: thm:ff-places-partition
@[simp]
theorem finitePlaceEquiv_inr [Finite Fq] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K] (w : InfinitePlace Fq K) :
    finitePlaceEquiv Fq K (.inr w) = HeightOneSpectrum.toFinitePlace K w :=
  rfl

end FunctionField

/-- Every valuation subring of a field `K` contains the ring of integers `𝓞 K`: it contains `ℤ`
and is integrally closed. (Not in NSW; standard. The first half of the proof of
`thm:nf-places`.) -/
-- blueprint: thm:nf-places
theorem NumberField.RingOfIntegers.algebraMap_mem_valuationSubring {K : Type*} [Field K]
    (A : ValuationSubring K) (x : 𝓞 K) : algebraMap (𝓞 K) K x ∈ A := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (x.isIntegral_coe.tower_top (A := A))
  exact hy ▸ y.property

/-- **The places of a number field.** For a number field `K`, `toFinitePlace` is a bijection from
the height-one primes of `𝓞 K` onto the finite places of `K` (NSW VIII §1, implicit): it is
injective (`HeightOneSpectrum.toFinitePlace_injective`), and the valuation ring `A` of a finite
place contains `𝓞 K` (`RingOfIntegers.algebraMap_mem_valuationSubring`), hence is the localisation
of `𝓞 K` at `𝔪_A ∩ 𝓞 K` (`HeightOneSpectrum.exists_toFinitePlace_eq`). -/
-- blueprint: thm:nf-places
def NumberField.finitePlaceEquiv (K : Type*) [Field K] [NumberField K] :
    HeightOneSpectrum (𝓞 K) ≃ IsGlobalField.FinitePlace K :=
  Equiv.ofBijective (HeightOneSpectrum.toFinitePlace K)
    ⟨HeightOneSpectrum.toFinitePlace_injective K, fun w ↦
      HeightOneSpectrum.exists_toFinitePlace_eq w
        (RingOfIntegers.algebraMap_mem_valuationSubring w.val)⟩

/-- `NumberField.finitePlaceEquiv` is `toFinitePlace`. -/
-- blueprint: thm:nf-places
@[simp]
theorem NumberField.finitePlaceEquiv_apply (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    NumberField.finitePlaceEquiv K v = HeightOneSpectrum.toFinitePlace K v :=
  rfl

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
