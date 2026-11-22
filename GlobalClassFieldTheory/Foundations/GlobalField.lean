/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

import Mathlib.FieldTheory.SeparablyGenerated

/-!
# Global fields

A *global field* is an algebraic number field or a function field in one variable over a finite
field (NSW VIII §1: "a finite extension of `ℚ` or of `𝔽_p(t)`"). This file defines the class
`IsGlobalField K` intrinsically and records the basic finiteness facts used throughout.

## Main definitions

* `IsGlobalField K`: `K` is a number field, or a finite extension of `𝔽_p(t)` for some prime `p`.

## Main statements

* `IsGlobalField.ofNumberField`: number fields are global fields (an instance).
* `IsGlobalField.of_functionField`: function fields over finite fields are global fields.
* `IsGlobalField.exists_isSeparable_functionField`: a global field of characteristic `p` is a
  finite separable extension of `𝔽_p(t)` for a suitable embedding.
* `IsGlobalField.of_finiteDimensional`: finite extensions of global fields are global fields.
* `Polynomial.instHasFiniteQuotients`, `FunctionField.ringOfIntegers.instHasFiniteQuotients`:
  finite quotients of `𝔽_q[t]` and of the rings of integers of function fields.

## Implementation notes

This file formalises the section "Global fields" of blueprint chapter `chap:foundations`
(nodes `def:global-field`, `thm:polynomial-finite-quotients`,
`thm:function-field-finite-quotients`, `thm:ff-separating-transcendental`,
`thm:finite-ext-global`). Following `rem:lean-conventions` (item 2), `IsGlobalField` is an
intrinsic `Prop`-valued class; the function-field direction is a theorem, not an instance, since
its hypotheses mention a field `Fq` that does not occur in the conclusion.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1

## Tags

global field, number field, function field, finite quotients
-/

@[expose] public section

open Polynomial

/-- A field `K` is a *global field* if it is a number field, or if there are a prime `p` and an
embedding `𝔽_p(t) → K` making `K` a finite extension of `𝔽_p(t)` (NSW VIII §1: "algebraic number
fields and function fields in one variable over a finite field"). -/
-- blueprint: def:global-field
class IsGlobalField (K : Type*) [Field K] : Prop where
  /-- `K` is a number field or a finite extension of `𝔽_p(t)`. -/
  out : NumberField K ∨ ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra (RatFunc (ZMod p)) K),
    FiniteDimensional (RatFunc (ZMod p)) K

namespace IsGlobalField

/-- Number fields are global fields. -/
-- blueprint: def:global-field
instance (priority := 100) ofNumberField (K : Type*) [Field K] [NumberField K] :
    IsGlobalField K :=
  ⟨Or.inl inferInstance⟩

/-- A function field over a finite field is a global field (NSW VIII §1). This is a theorem, not
an instance (`rem:lean-conventions`, item 2): the field `Fq` does not occur in the conclusion.

The embedding `𝔽_p(t) → K` is the composite `𝔽_p(t) → 𝔽_q(t) → K`, where `p` is the
characteristic of `𝔽_q`; it is finite because `[𝔽_q(t) : 𝔽_p(t)] = [𝔽_q : 𝔽_p]`
(`RatFunc.rank_ratFunc_ratFunc`) and `K / 𝔽_q(t)` is finite. -/
-- blueprint: def:global-field
theorem of_functionField (Fq K : Type*) [Field Fq] [Finite Fq] [Field K]
    [Algebra (RatFunc Fq) K] [FunctionField Fq K] : IsGlobalField K := by
  -- `p = char 𝔽_q` is prime and `𝔽_q / 𝔽_p` is finite
  let p := ringChar Fq
  have : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  let : Algebra (ZMod p) Fq := (ZMod.castHom dvd_rfl Fq).toAlgebra
  have : Module.Finite (ZMod p) Fq := .of_finite
  -- `𝔽_q(t) / 𝔽_p(t)` is finite, of degree `[𝔽_q : 𝔽_p]`
  let : Algebra (ZMod p)[X] Fq[X] := Polynomial.algebra (ZMod p) Fq
  let : Algebra (RatFunc (ZMod p)) (RatFunc Fq) := RatFunc.liftAlgebra (ZMod p) (RatFunc Fq)
  have : FiniteDimensional (RatFunc (ZMod p)) (RatFunc Fq) :=
    Module.rank_lt_aleph0_iff.mp <| (RatFunc.rank_ratFunc_ratFunc (ZMod p) Fq).trans_lt <|
      Module.rank_lt_aleph0_iff.mpr inferInstance
  -- `K / 𝔽_p(t)` is finite through the tower `𝔽_p(t) ⊆ 𝔽_q(t) ⊆ K`
  let : Algebra (RatFunc (ZMod p)) K :=
    ((algebraMap (RatFunc Fq) K).comp (algebraMap (RatFunc (ZMod p)) (RatFunc Fq))).toAlgebra
  have : IsScalarTower (RatFunc (ZMod p)) (RatFunc Fq) K := .of_algebraMap_eq fun _ ↦ rfl
  exact ⟨.inr ⟨p, inferInstance, inferInstance, Module.Finite.trans (RatFunc Fq) K⟩⟩

/-- **Separating transcendentals.** A global field of characteristic `p > 0` admits an embedding
`𝔽_p(t) → K` for which `K / 𝔽_p(t)` is finite and separable, so Mathlib's function-field API
applies with `Fq = 𝔽_p`. (Not in NSW; standard: `𝔽_p` is perfect.)

The given finite extension `K / 𝔽_p(t)` makes `K` essentially of finite type over the perfect
field `𝔽_p`, so `K` has a separating transcendence basis `s` over `𝔽_p`
(`exists_isTranscendenceBasis_and_isSeparable_of_perfectField`). The image of `t` is a
transcendence basis as well, so `s = {x}` is a singleton
(`IsTranscendenceBasis.lift_cardinalMk_eq`); `K / 𝔽_p(x)` is separable, hence algebraic, and
essentially of finite type, hence finite (`Algebra.finite_of_essFiniteType_of_isAlgebraic`).
The new embedding is `𝔽_p(t) ≃ 𝔽_p(x) ⊆ K`, `t ↦ x` (`RatFunc.algEquivOfTranscendental`). -/
-- blueprint: thm:ff-separating-transcendental
theorem exists_isSeparable_functionField (K : Type*) [Field K] [IsGlobalField K] (p : ℕ)
    [Fact p.Prime] [CharP K p] :
    ∃ _ : Algebra (RatFunc (ZMod p)) K,
      FiniteDimensional (RatFunc (ZMod p)) K ∧ Algebra.IsSeparable (RatFunc (ZMod p)) K := by
  let : Algebra (ZMod p) K := (ZMod.castHom dvd_rfl K).toAlgebra
  -- a transcendental `x` such that `K / 𝔽_p(x)` is finite and separable
  obtain ⟨x, hx, hfin, hsep⟩ : ∃ x : K, ∃ _ : Transcendental (ZMod p) x,
      FiniteDimensional (IntermediateField.adjoin (ZMod p) {x}) K ∧
        Algebra.IsSeparable (IntermediateField.adjoin (ZMod p) {x}) K := by
    obtain _ | ⟨q, _, _, _⟩ := ‹IsGlobalField K›.out
    · -- number fields have characteristic zero
      exact absurd (CharP.cast_eq_zero K p) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    -- `q = p`, since `K` has characteristic `q` through `𝔽_q(t) → K`
    have : CharP K q := charP_of_injective_algebraMap' (RatFunc (ZMod q)) q
    obtain rfl := CharP.eq K ‹CharP K p› this
    -- `K` is essentially of finite type over `𝔽_p`, through `𝔽_p[t] → 𝔽_p(t) → K`
    let : Algebra (ZMod p)[X] K :=
      ((algebraMap (RatFunc (ZMod p)) K).comp (algebraMap (ZMod p)[X] _)).toAlgebra
    have : IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) K := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower (ZMod p) (ZMod p)[X] K := .of_algebraMap_eq' (Subsingleton.elim _ _)
    have : Algebra.EssFiniteType (ZMod p)[X] K :=
      have : Algebra.EssFiniteType (ZMod p)[X] (RatFunc (ZMod p)) :=
        .of_isLocalization _ (nonZeroDivisors _)
      .comp _ (RatFunc (ZMod p)) _
    have : Algebra.EssFiniteType (ZMod p) K := .comp _ (ZMod p)[X] _
    -- a separating transcendence basis `s` of `K / 𝔽_p`, since `𝔽_p` is perfect
    obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField (ZMod p) K
    -- `{t}` is a transcendence basis of `K / 𝔽_p` too, so `s = {x}` is a singleton
    have : Algebra.IsAlgebraic (ZMod p)[X] K :=
      (IsFractionRing.comap_isAlgebraic_iff (K := RatFunc (ZMod p))).mpr inferInstance
    have : FaithfulSMul (ZMod p)[X] K := (faithfulSMul_iff_algebraMap_injective _ _).mpr <|
      (algebraMap (RatFunc (ZMod p)) K).injective.comp (IsFractionRing.injective _ _)
    have hcard := hs.lift_cardinalMk_eq
      ((IsTranscendenceBasis.polynomial Unit (ZMod p)).algebraMap_comp (A := K))
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by simpa using hcard)
    rw [Finset.coe_singleton] at hsep
    -- `K / 𝔽_p(x)` is separable, hence algebraic, and essentially of finite type: it is finite
    have : Algebra.EssFiniteType (IntermediateField.adjoin (ZMod p) {x}) K :=
      .of_comp (ZMod p) _ _
    exact ⟨x, hs.1.transcendental ⟨x, Finset.mem_singleton_self x⟩,
      Algebra.finite_of_essFiniteType_of_isAlgebraic, hsep⟩
  -- transport along `𝔽_p(t) ≃ 𝔽_p(x)`, `t ↦ x`
  let e := RatFunc.algEquivOfTranscendental x hx
  let : Algebra (RatFunc (ZMod p)) K :=
    ((algebraMap (IntermediateField.adjoin (ZMod p) {x}) K).comp e.toRingHom).toAlgebra
  have he : (algebraMap (RatFunc (ZMod p)) K).comp e.symm.toRingEquiv =
      (RingEquiv.refl K : K →+* K).comp (algebraMap (IntermediateField.adjoin (ZMod p) {x}) K) :=
    RingHom.ext fun y ↦ congrArg (algebraMap _ K) (e.apply_symm_apply y)
  exact ⟨_, .of_equiv_equiv e.symm.toRingEquiv (.refl K) he,
    .of_equiv_equiv e.symm.toRingEquiv (.refl K) he⟩

/-- A finite extension of a global field is a global field (NSW VIII §1, tacitly). This is a
theorem used through `haveI` (`rem:lean-conventions`, item 4): `K` does not occur in the
conclusion.

If `K` is a number field, so is `L` (`NumberField.of_module_finite`). If `K` is finite over
`𝔽_p(t)`, then `L` is finite over `𝔽_p(t)` through the tower `𝔽_p(t) ⊆ K ⊆ L`. -/
-- blueprint: thm:finite-ext-global
theorem of_finiteDimensional (K L : Type*) [Field K] [Field L] [Algebra K L] [IsGlobalField K]
    [FiniteDimensional K L] : IsGlobalField L := by
  obtain _ | ⟨p, _, _, _⟩ := IsGlobalField.out (K := K)
  · exact ⟨.inl (NumberField.of_module_finite K L)⟩
  -- `L / 𝔽_p(t)` is finite through the tower `𝔽_p(t) ⊆ K ⊆ L`
  let : Algebra (RatFunc (ZMod p)) L :=
    ((algebraMap K L).comp (algebraMap (RatFunc (ZMod p)) K)).toAlgebra
  have : IsScalarTower (RatFunc (ZMod p)) K L := .of_algebraMap_eq fun _ ↦ rfl
  exact ⟨.inr ⟨p, inferInstance, inferInstance, Module.Finite.trans K L⟩⟩

end IsGlobalField

namespace Polynomial

/-- For a finite field `𝔽_q`, every quotient of `𝔽_q[t]` by a nonzero ideal is finite. (Not in
NSW; standard.) A nonzero ideal is principal, `(f)` with `f ≠ 0`, and `𝔽_q[t] ⧸ (f)` is
`AdjoinRoot f`, which has a power basis of size `deg f` over `𝔽_q`. -/
-- blueprint: thm:polynomial-finite-quotients
instance instHasFiniteQuotients (Fq : Type*) [Field Fq] [Finite Fq] :
    Ring.HasFiniteQuotients Fq[X] where
  finiteQuotient {I} hI := by
    obtain ⟨f, rfl⟩ := Submodule.IsPrincipal.principal I
    have hf : f ≠ 0 := by simpa using hI
    have : Module.Finite Fq (AdjoinRoot f) := (AdjoinRoot.powerBasis hf).finite
    exact Module.finite_of_finite Fq (M := AdjoinRoot f)

end Polynomial

namespace FunctionField.ringOfIntegers

/-- The ring of integers of a function field `K / 𝔽_q(t)`, finite separable over `𝔽_q(t)` with
`𝔽_q` finite, has finite quotients. (Not in NSW. Deviation: the separability hypothesis is
Mathlib's; it is harmless by `IsGlobalField.exists_isSeparable_functionField`.)

As Mathlib does for `𝓞 K` over `ℤ`: under separability the ring of integers is a Noetherian,
hence finite, `𝔽_q[t]`-module and a domain, so `Ring.HasFiniteQuotients.of_module_finite` applies
over `𝔽_q[t]`, which has finite quotients (`Polynomial.instHasFiniteQuotients`). -/
-- blueprint: thm:function-field-finite-quotients
instance instHasFiniteQuotients (Fq K : Type*) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq[X] K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K] :
    Ring.HasFiniteQuotients (FunctionField.ringOfIntegers Fq K) :=
  .of_module_finite Fq[X] _

end FunctionField.ringOfIntegers
