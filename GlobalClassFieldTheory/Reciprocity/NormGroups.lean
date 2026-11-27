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
  On the way: `IsGlobalField.IdeleGroup.isOpen_range_norm` (for `L / K` finite Galois,
  `N_{L/K} J_L` is open in `J_K`) and `IsGlobalField.IdeleClassGroup.exists_isGalois_range_norm_le`
  (a norm group contains the norm group of a finite Galois extension).
* `IsGlobalField.IdeleClassGroup.finiteIndex_of_isOpen_absValueOne`: open subgroups of the compact
  group `C_K^0` have finite index;
  `IsGlobalField.IdeleClassGroup.finiteIndex_of_isOpen_of_charZero`: for number fields, open
  subgroups of `C_K` have finite index. On the way: `IsGlobalField.numberField_of_charZero` (a
  global field of characteristic zero is a number field) and `NNReal.instConnectedSpaceUnits`
  (`ℝ_{>0} = ℝ≥0ˣ` is connected).

## Implementation notes

This file formalises the nodes `thm:norm-group-open` and `thm:existence-compact` of blueprint
chapter `chap:reciprocity`. Number fields are singled out by characteristic zero.

Norm groups (NSW (8.1.24), the easy half of the existence theorem; its proof is not in NSW): both
properties pass from the norm group of a finite Galois extension `M ⊇ L` inside `Kˢᵉᵖ`, the
normal closure of an embedding of `L`, to the larger `N_{L/K} C_L`
(`IsGlobalField.IdeleClassGroup.exists_isGalois_range_norm_le`). Finite index is finite global
reciprocity for `M / K`, `C_K / N_{M/K} C_M ≃ Gal(M/K)ᵃᵇ` (NSW (8.1.23),
`IsGlobalField.IdeleClassGroup.normResidueMulEquiv`). Openness is read off the idèles: for
`S = S_∞ ∪ Ram(M/K)`, the idèles which are units outside `S` and local norms at the places of `S`
form an open neighbourhood of `1` in `J_K` (the local norm groups are open,
`IsGlobalField.Place.isOpen_range_unitsMap_norm`) consisting of idèlic norms (units are norms at
the unramified places,
`IsGlobalField.Place.exists_mem_units_norm_eq_of_notMem_infiniteOrRamifiedPlaces`; the local-norm
criterion `IsGlobalField.IdeleGroup.mem_range_norm_of_forall`). So `N_{M/K} J_M` is open
(`IsGlobalField.IdeleGroup.isOpen_range_norm`), and so is its image `N_{M/K} C_M`, the quotient
map `J_K → C_K` being open.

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

/-- **Idèlic norm groups are open**: for `L / K` finite Galois, `N_{L/K} J_L` is open in `J_K`.
It contains the neighbourhood `W` of `1` of the idèles which are units outside the finite set
`S = S_∞ ∪ Ram(L/K)` (`IsGlobalField.infiniteOrRamifiedPlaces`) and local norms at the places of
`S`. `W` is open: `J_{K,S}` is open (`IdeleGroup.isOpen_sIdeles`), and so are the local norm groups
`N_{L_w/K_v}(L_wˣ)` in `K_vˣ` (`Place.isOpen_range_unitsMap_norm`), the components `J_K → K_vˣ`
being continuous (`IdeleGroup.continuous_component`). An idèle of `W` is a local norm at every
place — at `v ∉ S` because the units of an unramified extension are norms of units
(`Place.exists_mem_units_norm_eq_of_notMem_infiniteOrRamifiedPlaces`, from local-cft's
`LocalField.IsUnramified.norm_units_surjective`) — hence an idèlic norm
(`IdeleGroup.mem_range_norm_of_forall`). (Used for NSW (8.1.24), whose proof is not in NSW:
`N_{K|k} I_K ⊇ ∏_{𝔭 ∈ S} N_{K_𝔓|k_𝔭} K_𝔓ˣ × ∏_{𝔭 ∉ S} U_𝔭`.) -/
-- blueprint: thm:norm-group-open
theorem IdeleGroup.isOpen_range_norm (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] : IsOpen ((IdeleGroup.norm K L).range : Set (IdeleGroup K)) := by
  set S := infiniteOrRamifiedPlaces K L
  -- the local norm groups at the chosen places over the places of `K`
  let N (v : Place K) : Subgroup (v.completion)ˣ :=
    (Units.map (Algebra.norm v.completion : (Place.over L v).completion →* v.completion)).range
  -- `W`: the idèles which are units outside `S` and local norms at the places of `S`, an open set
  let W : Set (IdeleGroup K) := (IdeleGroup.sIdeles K S : Set (IdeleGroup K)) ∩
    ⋂ v ∈ S, IdeleGroup.component K v ⁻¹' (N v : Set (v.completion)ˣ)
  have hW : IsOpen W := (IdeleGroup.isOpen_sIdeles K S).inter <| isOpen_biInter_finset fun v _ ↦
    (Place.isOpen_range_unitsMap_norm v (Place.over L v)).preimage
      (IdeleGroup.continuous_component K v)
  have h1 : (1 : IdeleGroup K) ∈ W :=
    ⟨one_mem _, Set.mem_iInter₂.2 fun v _ ↦ by
      rw [Set.mem_preimage, map_one]
      exact one_mem (N v)⟩
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (hW.mem_nhds h1) ?_)
  -- `W` consists of idèlic norms: at `v ∉ S`, units are norms of units
  rintro α ⟨hαS, hαN⟩
  refine IdeleGroup.mem_range_norm_of_forall fun v ↦ ?_
  by_cases hv : v ∈ S
  · exact Set.mem_iInter₂.1 hαN v hv
  · obtain ⟨y, -, hy⟩ := Place.exists_mem_units_norm_eq_of_notMem_infiniteOrRamifiedPlaces hv
      (Place.over L v) (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hαS v) hv)
    exact ⟨y, hy⟩

/-- **A norm group contains the norm group of a Galois closure**: for `L / K` finite separable,
some finite Galois extension `M ⊆ Kˢᵉᵖ` of `K` has `N_{M/K} C_M ⊆ N_{L/K} C_L`. Embed `L` into
`Kˢᵉᵖ` over `K` (Mathlib's `IsSepClosed.lift`) and take for `M` the normal closure of its image, an
extension of `L`, so that `N_{M/K} = N_{L/K} ∘ N_{M/L}`
(`IdeleClassGroup.range_norm_le_of_algHom`). (Not in NSW; standard: NSW (8.1.24) is stated for
finite separable extensions, (8.1.23) for Galois ones.) -/
-- blueprint: thm:norm-group-open
theorem IdeleClassGroup.exists_isGalois_range_norm_le (L : Type) [Field L] [Algebra K L]
    [IsGlobalField L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ (M : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K M)
      (_ : IsGalois K M),
      haveI := IsGlobalField.of_finiteDimensional K M
      (IdeleClassGroup.norm K M).range ≤ (IdeleClassGroup.norm K L).range := by
  -- `L ⊆ Kˢᵉᵖ` over `K`, and `M` the normal closure of `L` in `Kˢᵉᵖ`
  let : Algebra L (SeparableClosure K) :=
    (IsSepClosed.lift : L →ₐ[K] SeparableClosure K).toAlgebra
  have : IsScalarTower K L (SeparableClosure K) := IsScalarTower.of_algHom _
  let : Algebra L (IntermediateField.normalClosure K L (SeparableClosure K)) :=
    normalClosure.algebra K L (SeparableClosure K)
  have := IsGlobalField.of_finiteDimensional K
    (IntermediateField.normalClosure K L (SeparableClosure K))
  exact ⟨_, inferInstance, inferInstance, IdeleClassGroup.range_norm_le_of_algHom
    (IsScalarTower.toAlgHom K L (IntermediateField.normalClosure K L (SeparableClosure K)))⟩

/-- For `L / K` finite separable, `N_{L/K} C_L` is open in `C_K` (it contains the image of
`∏_{v ∈ S} N(L_wˣ) × ∏_{v ∉ S} 𝒪_vˣ`). (NSW (8.1.24), (8.2.1).)

It contains the norm group `N_{M/K} C_M` of a finite Galois extension `M` of `K` containing `L`
(`IdeleClassGroup.exists_isGalois_range_norm_le`), the image of the open subgroup `N_{M/K} J_M`
of `J_K` (`IdeleGroup.isOpen_range_norm`) under the open quotient map `J_K → C_K` (Mathlib's
`QuotientGroup.isOpenMap_coe`); a subgroup containing a neighbourhood of `1` is open.
Deviation from the blueprint's sketch: the open group `∏_{v ∈ S} N(M_wˣ) × ∏_{v ∉ S} 𝒪_vˣ` is
the one of the Galois closure `M`, the local-norm criterion for idèlic norms
(`IdeleGroup.mem_range_norm_of_forall`) and the openness of the local norm groups
(`Place.isOpen_range_unitsMap_norm`) being stated for Galois extensions. -/
-- blueprint: thm:norm-group-open
theorem IdeleClassGroup.isOpen_range_norm (L : Type) [Field L] [Algebra K L] [IsGlobalField L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    IsOpen ((IdeleClassGroup.norm K L).range : Set (IdeleClassGroup K)) := by
  obtain ⟨M, _, _, hM⟩ := IdeleClassGroup.exists_isGalois_range_norm_le K L
  have := IsGlobalField.of_finiteDimensional K M
  -- `N_{M/K} C_M` contains the image of the open `N_{M/K} J_M` under the open map `J_K → C_K`
  refine Subgroup.isOpen_mono hM (Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (Filter.mem_of_superset ((QuotientGroup.isOpenMap_coe _
      (IdeleGroup.isOpen_range_norm K M)).mem_nhds ⟨1, one_mem _, rfl⟩) ?_))
  rintro _ ⟨_, ⟨β, rfl⟩, rfl⟩
  exact ⟨QuotientGroup.mk β, rfl⟩

/-- For `L / K` finite separable, `N_{L/K} C_L` has finite index in `C_K` (finite reciprocity for
the Galois closure).

It contains the norm group `N_{M/K} C_M` of a finite Galois extension `M` of `K` containing `L`
(`IdeleClassGroup.exists_isGalois_range_norm_le`), whose index is finite: by finite global
reciprocity `C_K / N_{M/K} C_M ≃ Gal(M/K)ᵃᵇ` (`IdeleClassGroup.normResidueMulEquiv`, NSW
(8.1.23)). (NSW (8.1.24).) -/
-- blueprint: thm:norm-group-open
theorem IdeleClassGroup.finiteIndex_range_norm (L : Type) [Field L] [Algebra K L]
    [IsGlobalField L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    (IdeleClassGroup.norm K L).range.FiniteIndex := by
  obtain ⟨M, _, _, hM⟩ := IdeleClassGroup.exists_isGalois_range_norm_le K L
  have := IsGlobalField.of_finiteDimensional K M
  -- `C_K / N_{M/K} C_M ≃ Gal(M/K)ᵃᵇ` is finite
  have : Finite (IdeleClassGroup K ⧸ (IdeleClassGroup.norm K M).range) :=
    Finite.of_equiv _ (IdeleClassGroup.normResidueMulEquiv M).symm.toEquiv
  have : (IdeleClassGroup.norm K M).range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.finiteIndex_of_le hM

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
