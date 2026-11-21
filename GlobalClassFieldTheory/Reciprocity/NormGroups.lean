/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Reciprocity.ArtinMap

/-!
# Norm groups are open of finite index

Norm groups `N_{L/K} C_L` of finite separable extensions are open of finite index in `C_K`. Open
subgroups of the compact group `C_K^0` have finite index, and for number fields every open subgroup
of `C_K` has finite index.

## Main definitions

None: this file only states theorems.

## Main statements

* `IsGlobalField.IdeleClassGroup.isOpen_range_norm`,
  `IsGlobalField.IdeleClassGroup.finiteIndex_range_norm`: norm groups are open of finite index.
* `IsGlobalField.IdeleClassGroup.finiteIndex_of_isOpen_absValueOne`,
  `IsGlobalField.IdeleClassGroup.finiteIndex_of_isOpen_of_charZero`.

## Implementation notes

This file formalises the nodes `thm:norm-group-open` and `thm:existence-compact` of blueprint
chapter `chap:reciprocity`. Number fields are singled out by characteristic zero.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.24),
  (8.2.1), (8.3.14)

## Tags

norm group, idèle class group, finite index, open subgroup
-/

@[expose] public noncomputable section

open ClassFieldTheory

namespace IsGlobalField

variable (K : Type) [Field K] [IsGlobalField K]

/-- For `L / K` finite separable, `N_{L/K} C_L` is open in `C_K` (it contains the image of
`∏_{v ∈ S} N(L_wˣ) × ∏_{v ∉ S} 𝒪_vˣ`). (NSW (8.1.24), (8.2.1).) -/
-- blueprint: thm:norm-group-open
theorem IdeleClassGroup.isOpen_range_norm (L : Type) [Field L] [Algebra K L] [IsGlobalField L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    IsOpen ((IdeleClassGroup.norm K L).range : Set (IdeleClassGroup K)) :=
  sorry

/-- For `L / K` finite separable, `N_{L/K} C_L` has finite index in `C_K` (finite reciprocity for
the Galois closure). -/
-- blueprint: thm:norm-group-open
theorem IdeleClassGroup.finiteIndex_range_norm (L : Type) [Field L] [Algebra K L]
    [IsGlobalField L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    (IdeleClassGroup.norm K L).range.FiniteIndex :=
  sorry

/-- Open subgroups of the compact group `C_K^0` have finite index. (NSW (8.3.14).) -/
-- blueprint: thm:existence-compact
theorem IdeleClassGroup.finiteIndex_of_isOpen_absValueOne (H : Subgroup (absValueOne K))
    (hH : IsOpen (H : Set (absValueOne K))) : H.FiniteIndex :=
  sorry

/-- For a number field (characteristic zero), every open subgroup of `C_K` has finite index (it
contains `ℝ_{>0}`, which has no proper open subgroups). (NSW (8.2.1) Remark.) -/
-- blueprint: thm:existence-compact
theorem IdeleClassGroup.finiteIndex_of_isOpen_of_charZero [CharZero K]
    (H : Subgroup (IdeleClassGroup K)) (hH : IsOpen (H : Set (IdeleClassGroup K))) :
    H.FiniteIndex :=
  sorry

end IsGlobalField
