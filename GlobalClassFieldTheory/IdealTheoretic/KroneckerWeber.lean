/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.IdealTheoretic.ArtinMapIdeals
public import GlobalClassFieldTheory.Reciprocity.Existence
public import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# The Kronecker–Weber theorem

Every finite abelian extension of `ℚ` is contained in a cyclotomic field `ℚ(ζ_m)`: its norm group
contains some congruence subgroup `C_ℚ^{(m)∞}`, which is the norm group of `ℚ(ζ_m)`
(`Cl_{(m)∞}(ℚ) ≅ (ℤ/m)ˣ`), and the existence theorem is inclusion reversing.

## Main definitions

* `Rat.cyclotomicModulus`: the modulus `(m)∞` of `ℚ`.
* `Rat.rayClassGroupEquivZModUnits`: `Cl_{(m)∞}(ℚ) ≃* (ℤ/m)ˣ`.

## Main statements

* `Rat.exists_isCyclotomicExtension_of_isAbelianGalois`: Kronecker–Weber.

## Implementation notes

This file formalises the node `thm:kronecker-weber` of blueprint chapter `chap:ideal-theoretic`
(NSW VIII §3 mentions it; proof not in NSW).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §3

## Tags

Kronecker–Weber, cyclotomic field, abelian extension, rational numbers
-/

@[expose] public noncomputable section

open NumberField

open scoped nonZeroDivisors

namespace Rat

open Classical in
/-- The modulus `(m)∞` of `ℚ`: the ideal `(m)` and the real place. -/
def cyclotomicModulus (m : ℕ) [NeZero m] : NumberField.Modulus ℚ where
  finite := Ideal.span {(m : 𝓞 ℚ)}
  finite_ne_bot := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (NeZero.ne m))
  infinite := Finset.univ

/-- **Kronecker–Weber**: every finite abelian extension `L / ℚ` embeds in a cyclotomic field
`ℚ(ζ_m)`. (NSW VIII §3 mentions it; proof not in NSW.) -/
-- blueprint: thm:kronecker-weber
theorem exists_isCyclotomicExtension_of_isAbelianGalois (L : Type) [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsAbelianGalois ℚ L] :
    ∃ (m : ℕ) (_ : NeZero m) (M : Type) (_ : Field M) (_ : Algebra ℚ M)
      (_ : IsCyclotomicExtension {m} ℚ M), Nonempty (L →ₐ[ℚ] M) :=
  sorry

/-- `Cl_{(m)∞}(ℚ) ≅ (ℤ/m)ˣ` (a positive generator of an ideal prime to `m`, read modulo `m`). -/
-- blueprint: thm:kronecker-weber
def rayClassGroupEquivZModUnits (m : ℕ) [NeZero m] :
    NumberField.RayClassGroup (cyclotomicModulus m) ≃* (ZMod m)ˣ :=
  sorry

/-- `rayClassGroupEquivZModUnits` sends the class of the ideal `(n)`, for `n > 0` prime to `m`, to
`n mod m`. -/
-- blueprint: thm:kronecker-weber
theorem rayClassGroupEquivZModUnits_apply (m : ℕ) [NeZero m] (n : ℕ) (hn : Nat.Coprime n m)
    (I : (cyclotomicModulus m).idealsCoprime)
    (hI : ((I : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      ((Ideal.span {(n : 𝓞 ℚ)} : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ)) :
    rayClassGroupEquivZModUnits m (QuotientGroup.mk I) = ZMod.unitOfCoprime n hn :=
  sorry

end Rat
