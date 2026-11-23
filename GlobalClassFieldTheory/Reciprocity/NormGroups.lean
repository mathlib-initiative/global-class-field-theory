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
* `IsGlobalField.IdeleClassGroup.finiteIndex_of_isOpen_absValueOne`: open subgroups of the compact
  group `C_K^0` have finite index;
  `IsGlobalField.IdeleClassGroup.finiteIndex_of_isOpen_of_charZero`: for number fields, open
  subgroups of `C_K` have finite index. On the way: `IsGlobalField.numberField_of_charZero` (a
  global field of characteristic zero is a number field) and `NNReal.instConnectedSpaceUnits`
  (`ℝ_{>0} = ℝ≥0ˣ` is connected).

## Implementation notes

This file formalises the nodes `thm:norm-group-open` and `thm:existence-compact` of blueprint
chapter `chap:reciprocity`. Number fields are singled out by characteristic zero.

Open subgroups of finite index (NSW (8.3.14), (8.2.1) Remark): `C_K^0` is compact
(`IsGlobalField.IdeleClassGroup.compactSpace_absValueOne`), so its quotient by an open subgroup is
finite. For a number field, an open subgroup `H` of `C_K` contains the image of the continuous
section `ℝ_{>0} → C_K` of the absolute value at an infinite place
(`IsGlobalField.IdeleClassGroup.absValueSection`), a connected subgroup through `1` (`H` is clopen),
so `C_K = C_K^0 · H` and `[C_K : H] = [C_K^0 : C_K^0 ∩ H]`. This is the blueprint's route (an open
subgroup contains `ℝ_{>0}`, which has no proper open subgroups, so it is determined by its
intersection with `C_K^0`), with the splitting `C_K ≅ C_K^0 × ℝ_{>0}`
(`IsGlobalField.IdeleClassGroup.absValueOneProdEquiv`) used through its section only. The
connectedness of `ℝ≥0ˣ` (`NNReal.instConnectedSpaceUnits`) is a Mathlib-shaped gap, stated in the
namespace Mathlib would use and recorded in `dashboard/upstream-suggestions.md`.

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

/-- Open subgroups of the compact group `C_K^0` have finite index. (NSW (8.3.14).)

`C_K^0` is compact (`IdeleClassGroup.compactSpace_absValueOne`), and the quotient of a compact
group by an open subgroup is discrete and compact, hence finite
(`Subgroup.quotient_finite_of_isOpen`). -/
-- blueprint: thm:existence-compact
theorem IdeleClassGroup.finiteIndex_of_isOpen_absValueOne (H : Subgroup (absValueOne K))
    (hH : IsOpen (H : Set (absValueOne K))) : H.FiniteIndex :=
  have := compactSpace_absValueOne K
  have := Subgroup.quotient_finite_of_isOpen H hH
  Subgroup.finiteIndex_of_finite_quotient

open scoped NNReal in
/-- `ℝ_{>0}`, realised as the unit group `ℝ≥0ˣ` of `ℝ≥0`, is connected: it is homeomorphic to
`{x : ℝ≥0 // x ≠ 0}` (`unitsHomeomorphNeZero`), the interval `(0, ∞)` of `ℝ≥0`. (Not in NSW;
standard. The analogue of Mathlib's `PathConnectedSpace ℂˣ`.) -/
-- blueprint: thm:existence-compact
instance _root_.NNReal.instConnectedSpaceUnits : ConnectedSpace ℝ≥0ˣ :=
  have : ConnectedSpace {x : ℝ≥0 // x ≠ 0} := by
    have h : IsConnected {x : ℝ≥0 | x ≠ 0} := by
      simpa only [Set.Ioi, pos_iff_ne_zero] using isConnected_Ioi (a := (0 : ℝ≥0))
    exact isConnected_iff_connectedSpace.mp h
  (unitsHomeomorphNeZero (G₀ := ℝ≥0)).symm.surjective.connectedSpace
    (unitsHomeomorphNeZero (G₀ := ℝ≥0)).symm.continuous

/-- A global field of characteristic zero is a number field: a finite extension of `𝔽_p(t)` has
characteristic `p` (NSW VIII §1: a global field is a number field or a function field over a
finite field). This is a theorem used through `haveI`, not an instance, as
`IsGlobalField.of_finiteDimensional`: `IsGlobalField.ofNumberField` goes the other way. -/
-- blueprint: thm:existence-compact
theorem numberField_of_charZero [CharZero K] : NumberField K := by
  obtain h | ⟨p, hp, _, _⟩ := IsGlobalField.out (K := K)
  · exact h
  · have := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) K).injective p
    exact absurd (CharP.cast_eq_zero K p) (Nat.cast_ne_zero.mpr hp.out.ne_zero)

/-- For a number field (characteristic zero), every open subgroup of `C_K` has finite index (it
contains `ℝ_{>0}`, which has no proper open subgroups). (NSW (8.2.1) Remark.)

The continuous section `s : ℝ_{>0} → C_K` of the absolute value at an infinite place `w`
(`IdeleClassGroup.absValueSection`) has connected image (`NNReal.instConnectedSpaceUnits`)
through `1`, so it lies in the open, hence clopen, subgroup `H`. Then `C_K = C_K^0 · H`: every
`x` is `(x s(|x|)⁻¹) s(|x|)` with `|x s(|x|)⁻¹| = 1` (`IdeleClassGroup.absValue_absValueSection`).
So `[C_K : H] = [C_K^0 : C_K^0 ∩ H]` (`Subgroup.relIndex_sup_right`, `C_K` being commutative),
which is finite by `IdeleClassGroup.finiteIndex_of_isOpen_absValueOne`, `C_K^0 ∩ H` being open
in `C_K^0`. -/
-- blueprint: thm:existence-compact
theorem IdeleClassGroup.finiteIndex_of_isOpen_of_charZero [CharZero K]
    (H : Subgroup (IdeleClassGroup K)) (hH : IsOpen (H : Set (IdeleClassGroup K))) :
    H.FiniteIndex := by
  have := numberField_of_charZero K
  -- the section `s : ℝ_{>0} → C_K` of `|·|` at an infinite place `w` lands in `H`
  let w : NumberField.InfinitePlace K := Classical.arbitrary _
  have hs : Set.range (absValueSection K w) ⊆ H :=
    (isPreconnected_range (map_continuous (absValueSection K w))).subset_isClopen
      ⟨H.isClosed_of_isOpen hH, hH⟩ ⟨1, ⟨1, map_one _⟩, H.one_mem⟩
  -- so `C_K = C_K^0 · H`: `x = (x s(|x|)⁻¹) s(|x|)`
  have hsup : absValueOne K ⊔ H = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    set y := absValueSection K w (absValue K x)
    have hy : x * y⁻¹ ∈ absValueOne K := by
      rw [mem_absValueOne_iff, map_mul, map_inv, absValue_absValueSection, mul_inv_cancel]
    have := Subgroup.mul_mem_sup hy (hs ⟨absValue K x, rfl⟩)
    rwa [inv_mul_cancel_right] at this
  -- and `[C_K : H] = [C_K^0 : C_K^0 ∩ H]`, finite by compactness
  have := finiteIndex_of_isOpen_absValueOne K (H.subgroupOf (absValueOne K))
    (Subgroup.subgroupOf_isOpen _ _ hH)
  have : H.Normal := ⟨fun n hn g ↦ by rwa [mul_comm g n, mul_inv_cancel_right]⟩
  constructor
  rw [← Subgroup.relIndex_top_right, ← hsup, Subgroup.relIndex_sup_right]
  exact Subgroup.FiniteIndex.index_ne_zero

end IsGlobalField
