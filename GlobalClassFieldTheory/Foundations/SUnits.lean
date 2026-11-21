/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.SIdeles

/-!
# The `S`-unit theorem

For a global field `K` and a finite nonempty set `S ⊇ S_∞` of places, the group `K_Sˣ` of
`S`-units is finitely generated of rank `#S - 1` (its torsion is the group of roots of unity of
`K`). For function fields this is proved through the divisor map and the finiteness of the class
group; for number fields from Dirichlet's unit theorem.

## Main definitions

None: this file only states theorems.

## Main statements

* `FunctionField.rank_sUnits`: the `S`-unit theorem for function fields.
* `IsGlobalField.sUnits_fg`, `IsGlobalField.rank_sUnits`: the `S`-unit theorem.

## Implementation notes

This file formalises the section "`S`-idèles and `S`-units" (the unit theorems) of blueprint
chapter `chap:foundations` (nodes `thm:ff-units`, `thm:s-unit-theorem`). The rank is
`Module.finrank ℤ (Additive (sUnits K S))`, the rank of the free part. The `S`-unit theorem is a
stated Mathlib TODO (`Mathlib.RingTheory.DedekindDomain.SInteger`); upstream suggestion.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §3
  (uses it; proof not in NSW)

## Tags

`S`-units, unit theorem, Dirichlet
-/

@[expose] public section

open Polynomial

namespace FunctionField

/-- **The `S`-unit theorem for function fields.** For a global function field `K` and a finite
nonempty set `S` of places, `K_Sˣ` is finitely generated of rank `#S - 1`. (NSW VIII §3 uses it;
proof not in NSW.) -/
-- blueprint: thm:ff-units
theorem rank_sUnits (Fq K : Type*) [Field Fq] [Finite Fq] [Field K] [Algebra Fq[X] K]
    [Algebra (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K] [FunctionField Fq K]
    [Algebra.IsSeparable (RatFunc Fq) K] [IsGlobalField K]
    (S : Finset (IsGlobalField.Place K)) (hS : S.Nonempty) :
    Group.FG (IsGlobalField.sUnits K S) ∧
      Module.finrank ℤ (Additive (IsGlobalField.sUnits K S)) = S.card - 1 :=
  sorry

end FunctionField

namespace IsGlobalField

variable (K : Type*) [Field K] [IsGlobalField K]

/-- **The `S`-unit theorem**, finite generation: for a finite nonempty set `S ⊇ S_∞` of places of a
global field, `K_Sˣ` is finitely generated. (NSW VIII §3 uses it; proof not in NSW.) -/
-- blueprint: thm:s-unit-theorem
theorem sUnits_fg (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S) (hS₂ : S.Nonempty) :
    Group.FG (sUnits K S) :=
  sorry

/-- **The `S`-unit theorem**, rank: for a finite nonempty set `S ⊇ S_∞` of places of a global
field, `K_Sˣ` has rank `#S - 1` (its torsion being the roots of unity of `K`). -/
-- blueprint: thm:s-unit-theorem
theorem rank_sUnits (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S) (hS₂ : S.Nonempty) :
    Module.finrank ℤ (Additive (sUnits K S)) = S.card - 1 :=
  sorry

end IsGlobalField
