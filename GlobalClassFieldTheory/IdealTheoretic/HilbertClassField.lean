/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.IdealTheoretic.ArtinMapIdeals
public import GlobalClassFieldTheory.Reciprocity.Existence

/-!
# The Hilbert class field

The Hilbert class field `H_K ⊆ Kˢᵉᵖ` of a number field `K` is the abelian extension with norm group
`C_K^{(1)}` (the congruence subgroup of the trivial modulus): `Gal(H_K/K) ≅ Cl(𝓞 K)`,
`[H_K : K] = h_K`, and a prime splits completely in `H_K` iff it is principal.

## Main definitions

* `NumberField.Modulus.one`: the trivial modulus.
* `NumberField.hilbertClassField`: `H_K`.
* `NumberField.galHilbertClassFieldEquivClassGroup`: `Gal(H_K/K) ≃* Cl(𝓞 K)`.

## Main statements

* `NumberField.finrank_hilbertClassField`: `[H_K : K] = h_K`.
* `NumberField.splitsCompletely_hilbertClassField_iff_isPrincipal`.

## Implementation notes

This file formalises the nodes `def:hilbert-class-field` and `thm:hilbert-class-field` of blueprint
chapter `chap:ideal-theoretic` (not in NSW). `H_K` is the field given by the existence theorem
(`IsGlobalField.IdeleClassGroup.exists_range_norm_eq`) for `C_K^{(1)}`, unique by the existence
theorem's bijectivity; `C_K^{(1)}` is open of finite index (`C_K / C_K^{(1)} ≅ Cl_{(1)}` is finite).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.24),
  (8.3.14)

## Tags

Hilbert class field, class group, unramified extension, principal ideal
-/

@[expose] public noncomputable section

open NumberField IsDedekindDomain

namespace NumberField

variable (K : Type) [Field K] [NumberField K]

/-- The trivial modulus `(𝓞 K, ∅)`. -/
def Modulus.one : Modulus K where
  finite := ⊤
  finite_ne_bot := top_ne_bot
  infinite := ∅

variable {K} in
/-- Congruence subgroups have finite index (`C_K / C_K^𝔪 ≅ Cl_𝔪` is finite). -/
theorem Modulus.finiteIndex_congruenceSubgroup (𝔪 : Modulus K) :
    𝔪.congruenceSubgroup.FiniteIndex :=
  haveI := RayClassGroup.finite 𝔪
  haveI : Finite (IsGlobalField.IdeleClassGroup K ⧸ 𝔪.congruenceSubgroup) :=
    Finite.of_equiv _ 𝔪.quotientCongruenceSubgroupEquivRayClassGroup.symm.toEquiv
  Subgroup.finiteIndex_of_finite_quotient

/-- The **Hilbert class field** `H_K ⊆ Kˢᵉᵖ`: the abelian extension with norm group `C_K^{(1)}`
(given by the existence theorem). -/
-- blueprint: def:hilbert-class-field
def hilbertClassField : IntermediateField K (SeparableClosure K) :=
  (IsGlobalField.IdeleClassGroup.exists_range_norm_eq K (Modulus.one K).congruenceSubgroup
    (Modulus.isOpen_congruenceSubgroup _) (Modulus.finiteIndex_congruenceSubgroup _)).choose

instance : FiniteDimensional K (hilbertClassField K) :=
  (IsGlobalField.IdeleClassGroup.exists_range_norm_eq K (Modulus.one K).congruenceSubgroup
    (Modulus.isOpen_congruenceSubgroup _) (Modulus.finiteIndex_congruenceSubgroup _)).choose_spec.1

instance : IsAbelianGalois K (hilbertClassField K) :=
  (IsGlobalField.IdeleClassGroup.exists_range_norm_eq K (Modulus.one K).congruenceSubgroup
    (Modulus.isOpen_congruenceSubgroup _)
    (Modulus.finiteIndex_congruenceSubgroup _)).choose_spec.2.1

/-- `Gal(H_K/K) ≅ Cl(𝓞 K)` (through the Artin map on ideals). -/
-- blueprint: thm:hilbert-class-field
def galHilbertClassFieldEquivClassGroup : Gal(hilbertClassField K/K) ≃* ClassGroup (𝓞 K) :=
  sorry

/-- `galHilbertClassFieldEquivClassGroup` is the inverse of the Artin map: it sends the Frobenius
`Frob_w` of a place `w` of `H_K` over a prime `𝔭` of `𝓞 K` (unramified, `H_K / K` being unramified)
to the ideal class of `𝔭`. -/
-- blueprint: thm:hilbert-class-field
theorem galHilbertClassFieldEquivClassGroup_frobenius (P : HeightOneSpectrum (𝓞 K))
    (w : IsGlobalField.FinitePlace (hilbertClassField K)) (hw : w.comap K = P.toFinitePlace K) :
    haveI := IsGlobalField.of_finiteDimensional K (hilbertClassField K)
    galHilbertClassFieldEquivClassGroup K (w.frobenius K) =
      ClassGroup.mk0 ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩ :=
  sorry

/-- `[H_K : K] = h_K`. -/
-- blueprint: thm:hilbert-class-field
theorem finrank_hilbertClassField :
    Module.finrank K (hilbertClassField K) = NumberField.classNumber K :=
  sorry

/-- A prime `𝔭` of `𝓞 K` splits completely in `H_K` iff it is principal. -/
-- blueprint: thm:hilbert-class-field
theorem splitsCompletely_hilbertClassField_iff_isPrincipal (P : HeightOneSpectrum (𝓞 K)) :
    (∀ w : IsGlobalField.FinitePlace (hilbertClassField K), w.comap K = P.toFinitePlace K →
      w.ramificationIdx K = 1 ∧ w.inertiaDeg K = 1) ↔ Submodule.IsPrincipal P.asIdeal :=
  sorry

end NumberField
