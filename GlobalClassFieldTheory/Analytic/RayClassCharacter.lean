/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.IdealTheoretic.CongruenceSubgroup
public import Mathlib.NumberTheory.NumberField.HeckeLFunction
public import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
# Ray class characters and their `L`-series

Characters `χ : Cl_𝔪 → ℂˣ` of a ray class group are the finite-order Hecke characters, and their
`L`-series `L(s, χ) = ∑_{𝔞 prime to 𝔪} χ(𝔞) N𝔞^{-s}` converge absolutely for `Re s > 1`, with
an Euler product.

## Main definitions

* `NumberField.RayClassGroup.ofIdeal`: the ray class of an integral ideal prime to `𝔪`.
* `NumberField.RayClassCharacter`, `NumberField.RayClassCharacter.toHeckeCharacter`,
  `NumberField.RayClassCharacter.LSeries`.

## Main statements

* `NumberField.RayClassCharacter.LSeries_hasSum_of_one_lt_re`,
  `NumberField.RayClassCharacter.LSeries_eulerProduct`.

## Implementation notes

This file formalises the nodes `def:ray-class-character` and `thm:hecke-l-convergence` of blueprint
chapter `chap:analytic`, sequenced last: no node of chapters 8–10 depends on it. The Hecke
character of `χ` is `χ` composed with `C_K → C_K / C_K^𝔪 ≅ Cl_𝔪` on Mathlib's idèle class group
(`NumberField.IdeleClassGroup.isGlobalFieldMulEquiv`). It is continuous: `C_K^𝔪` is open
(`NumberField.Modulus.isOpen_congruenceSubgroup`), so `C_K / C_K^𝔪` is discrete, and
`isGlobalFieldMulEquiv` is induced by the topological isomorphism of adèle rings
`NumberField.AdeleRing.isGlobalFieldRingEquiv` (Mathlib's `Units.continuous_map`, and the universal
property of the quotient topology). The ray class `RayClassGroup.ofIdeal 𝔪 I` of a nonzero integral
ideal `I` prime to `𝔪_f` is the class of `I ∈ I^𝔪` (`Modulus.mem_idealsCoprime_iff_isCoprime`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.2), (9.1.3)
  (statements only; the analytic theory is not in NSW)

## Tags

Hecke character, ray class character, `L`-series, Euler product
-/

@[expose] public noncomputable section

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace NumberField

variable {K : Type} [Field K] [NumberField K]

open Classical in
/-- The ray class of a nonzero integral ideal `I` prime to `𝔪_f` (`1`, a junk value, otherwise):
the class in `Cl_𝔪 = I^𝔪 / P_{𝔪,1}` of `I`, which lies in `I^𝔪` by
`Modulus.mem_idealsCoprime_iff_isCoprime`. (Not in NSW, which has no chapter on `L`-series.) -/
-- blueprint: def:ray-class-character
def RayClassGroup.ofIdeal (𝔪 : Modulus K) (I : Ideal (𝓞 K)) : RayClassGroup 𝔪 :=
  if h : I ≠ ⊥ ∧ IsCoprime I 𝔪.finite then
    (QuotientGroup.mk
      (⟨Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) (by simpa using h.1),
        (Modulus.mem_idealsCoprime_iff_isCoprime (Units.val_mk0 _)).2 h.2⟩ :
        𝔪.idealsCoprime) : RayClassGroup 𝔪)
  else 1

/-- The **ray class characters** of modulus `𝔪`: characters `Cl_𝔪 → ℂˣ`. -/
-- blueprint: def:ray-class-character
abbrev RayClassCharacter (𝔪 : Modulus K) : Type :=
  RayClassGroup 𝔪 →* ℂˣ

/-- The finite-order Hecke character of a ray class character `χ`: `χ` composed with
`C_K → C_K / C_K^𝔪 ≅ Cl_𝔪` on Mathlib's idèle class group. It is continuous because `C_K^𝔪` is
open, so that it factors through the discrete group `C_K / C_K^𝔪`, and because the comparison
`IdeleClassGroup.isGlobalFieldMulEquiv` with Mathlib's idèle class group is induced by the
homeomorphism `AdeleRing.isGlobalFieldRingEquiv` of adèle rings. (Not in NSW, which has no chapter
on `L`-series; `C_K / C_K^𝔪 ≅ Cl_𝔪` is the proof of NSW (8.3.14).) -/
-- blueprint: def:ray-class-character
def RayClassCharacter.toHeckeCharacter {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) :
    HeckeCharacter (𝓞 K) K where
  toMonoidHom := (Units.coeHom ℂ).comp (χ.comp
    (𝔪.quotientCongruenceSubgroupEquivRayClassGroup.toMonoidHom.comp
      ((QuotientGroup.mk' _).comp (IdeleClassGroup.isGlobalFieldMulEquiv K).toMonoidHom)))
  continuous_toFun := by
    -- `C_K^𝔪` is open, so `C_K / C_K^𝔪` is discrete
    have : DiscreteTopology (IsGlobalField.IdeleClassGroup K ⧸ 𝔪.congruenceSubgroup) :=
      QuotientGroup.discreteTopology 𝔪.isOpen_congruenceSubgroup
    -- the comparison with Mathlib's idèle class group is induced by a homeomorphism of adèles
    have hcont : Continuous (IdeleClassGroup.isGlobalFieldMulEquiv K) := by
      rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
      exact QuotientGroup.continuous_mk.comp
        (Units.continuous_map (AdeleRing.isGlobalFieldRingEquiv K).continuous)
    exact (continuous_of_discreteTopology (f := fun y ↦
      ((χ (𝔪.quotientCongruenceSubgroupEquivRayClassGroup y) : ℂˣ) : ℂ))).comp
        (QuotientGroup.continuous_mk.comp hcont)

/-- The `L`-series `L(s, χ) = ∑_{𝔞 prime to 𝔪} χ(𝔞) N𝔞^{-s}` of a ray class character, the sum over
the nonzero integral ideals prime to `𝔪_f`. -/
-- blueprint: def:ray-class-character
def RayClassCharacter.LSeries {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) (s : ℂ) : ℂ :=
  ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I 𝔪.finite},
    (χ (RayClassGroup.ofIdeal 𝔪 I.val) : ℂ) * (Ideal.absNorm I.val : ℂ) ^ (-s)

/-- `L(s, χ)` converges absolutely for `Re s > 1`. -/
-- blueprint: thm:hecke-l-convergence
theorem RayClassCharacter.LSeries_hasSum_of_one_lt_re {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    (s : ℂ) (hs : 1 < s.re) :
    Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I 𝔪.finite} =>
        ‖(χ (RayClassGroup.ofIdeal 𝔪 I.val) : ℂ) * (Ideal.absNorm I.val : ℂ) ^ (-s)‖) ∧
      HasSum (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I 𝔪.finite} =>
        (χ (RayClassGroup.ofIdeal 𝔪 I.val) : ℂ) * (Ideal.absNorm I.val : ℂ) ^ (-s))
        (χ.LSeries s) :=
  sorry

/-- The Euler product
`L(s, χ) = ∏_{𝔭 ∤ 𝔪} (1 - χ(𝔭) N𝔭^{-s})^{-1}` for `Re s > 1`. -/
-- blueprint: thm:hecke-l-convergence
theorem RayClassCharacter.LSeries_eulerProduct {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) (s : ℂ)
    (hs : 1 < s.re) :
    HasProd (fun P : {P : HeightOneSpectrum (𝓞 K) // ¬ P.asIdeal ∣ 𝔪.finite} =>
        (1 - (χ (RayClassGroup.ofIdeal 𝔪 P.val.asIdeal) : ℂ) *
          (Ideal.absNorm P.val.asIdeal : ℂ) ^ (-s))⁻¹)
      (χ.LSeries s) :=
  sorry

end NumberField
