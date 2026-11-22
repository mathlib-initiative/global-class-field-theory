/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.AdeleRing

/-!
# `S`-idèles and `S`-units

For a finite set `S` of places of a field `K`, the `S`-idèles
`J_{K,S} = ∏_{v ∈ S} K_vˣ × ∏_{v ∉ S} 𝒪_vˣ` form an open subgroup of `J_K`, and `J_K` is the
directed union of the `J_{K,S}`. The `S`-units `K_Sˣ` are the elements of `Kˣ` which are units at
every finite place outside `S`; for a global field and `S` large, `C_K = J_{K,S} / K_Sˣ`.

## Main definitions

* `IsGlobalField.IdeleGroup.sIdeles`: `J_{K,S} ≤ J_K`.
* `IsGlobalField.sUnits`: `K_Sˣ ≤ Kˣ`.
* `IsGlobalField.IdeleClassGroup.sIdelesQuotEquiv`: `J_{K,S} / K_Sˣ ≃* C_K` for `S` large.

## Main statements

* `IsGlobalField.IdeleGroup.isOpen_sIdeles`, `IsGlobalField.IdeleGroup.iSup_sIdeles_eq_top`: the
  `J_{K,S}` are open, and `J_K` is their union, directed by `IsGlobalField.IdeleGroup.sIdeles_mono`.
* `IsGlobalField.IdeleGroup.unitEmbedding_mem_sIdeles_iff`: `x ∈ K_Sˣ` iff its principal idèle
  lies in `J_{K,S}`.
* `IsGlobalField.IdeleGroup.exists_finset_mul_sIdeles_eq_top`: `J_K = Kˣ J_{K,S}` for `S` large.

## Implementation notes

This file formalises the section "`S`-idèles and `S`-units" of blueprint chapter
`chap:foundations` (nodes `def:s-ideles`, `thm:ideles-union-s-ideles`, `def:s-units`,
`thm:idele-class-finite-index-S`). Both `J_{K,S}` and `K_Sˣ` are explicit infima of subgroups.
The generic `ValuationSubring.mem_unitGroup_iff_mem_and_inv_mem` (stated in the namespace Mathlib
would use, directly above its user `IsGlobalField.mem_sUnits`; upstream suggestion S31) puts `K_Sˣ`
in the same unit-of-a-submonoid form as `J_{K,S}` (`IsGlobalField.IdeleGroup.mem_sIdeles`), so that
`IsGlobalField.IdeleGroup.unitEmbedding_mem_sIdeles_iff` is a place-by-place comparison.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1
  (proof of (8.1.2)) and §3

## Tags

`S`-idèles, `S`-units, idèle class group
-/

@[expose] public noncomputable section

namespace IsGlobalField

variable (K : Type*) [Field K]

namespace IdeleGroup

/-- The **`S`-idèles** `J_{K,S} = ∏_{v ∈ S} K_vˣ × ∏_{v ∉ S} 𝒪_vˣ ≤ J_K` for a finite set `S` of
places: the idèles whose component at every `v ∉ S` is a unit of `𝒪_v`. (NSW VIII §1, proof of
(8.1.2): `I_K^S`.) -/
-- blueprint: def:s-ideles
def sIdeles (S : Finset (Place K)) : Subgroup (IdeleGroup K) :=
  ⨅ (v : Place K) (_ : v ∉ S), (v.integers.toSubmonoid.units).comap (component K v)

variable {K} in
/-- An idèle `x` is an `S`-idèle iff `x_v ∈ 𝒪_v` and `(x⁻¹)_v ∈ 𝒪_v` at every place `v ∉ S`,
i.e. `x_v ∈ 𝒪_vˣ` for all `v ∉ S` (NSW VIII §1, proof of (8.1.2)). -/
-- blueprint: def:s-ideles
theorem mem_sIdeles {S : Finset (Place K)} {x : IdeleGroup K} :
    x ∈ sIdeles K S ↔ ∀ v ∉ S, (x : AdeleRing K) v ∈ v.integers ∧
      ((x⁻¹ : IdeleGroup K) : AdeleRing K) v ∈ v.integers := by
  simp only [sIdeles, Subgroup.mem_iInf, Subgroup.mem_comap, Submonoid.mem_units_iff]
  rfl

/-- `J_{K,S}` is open in `J_K` (NSW VIII §1, proof of (8.1.2)). The set
`U_S = ∏_{v ∈ S} K_v × ∏_{v ∉ S} 𝒪_v` is open in the restricted product `𝔸_K` (every `𝒪_v` is
open in `K_v`), the topology of `J_K = 𝔸_Kˣ` is induced by `x ↦ (x, x⁻¹)`, and
`J_{K,S} = {x : x ∈ U_S ∧ x⁻¹ ∈ U_S}` (`mem_sIdeles`). -/
-- blueprint: def:s-ideles
theorem isOpen_sIdeles (S : Finset (Place K)) : IsOpen (sIdeles K S : Set (IdeleGroup K)) := by
  have hU : IsOpen {a : AdeleRing K | ∀ v, v ∉ S → a v ∈ v.integers} :=
    RestrictedProduct.isOpen_forall_imp_mem Place.isOpen_integers.out
  have h : (sIdeles K S : Set (IdeleGroup K)) =
      Units.val ⁻¹' {a : AdeleRing K | ∀ v, v ∉ S → a v ∈ v.integers} ∩
        (fun x : IdeleGroup K ↦ ((x⁻¹ : IdeleGroup K) : AdeleRing K)) ⁻¹'
          {a : AdeleRing K | ∀ v, v ∉ S → a v ∈ v.integers} :=
    Set.ext fun _ ↦ mem_sIdeles.trans forall₂_and
  exact h ▸ (hU.preimage Units.continuous_val).inter (hU.preimage Units.continuous_coe_inv)

/-- The `S`-idèles grow with `S`: `J_{K,S} ≤ J_{K,T}` for `S ⊆ T`, so the `J_{K,S}` form a directed
family (`Monotone.directed_le`). (NSW (8.1.2) proof: the transition maps of `I_K = lim_S I_K^S`
are the inclusions.) -/
-- blueprint: thm:ideles-union-s-ideles
theorem sIdeles_mono : Monotone (sIdeles K) :=
  fun _ _ hST _ hx ↦ mem_sIdeles.2 fun v hv ↦ mem_sIdeles.1 hx v fun h ↦ hv (hST h)

/-- `J_K` is the directed union of the `J_{K,S}`: an idèle is a unit at almost all places. (NSW
(8.1.2) proof: `I_K = lim_S I_K^S`.) An idèle `x` lies in `J_{K,S}` for `S` the finite set of
places at which `x` or `x⁻¹` is not integral: both are adèles, integral at all but finitely many
places. The family is directed (`sIdeles_mono`), so this supremum is the union
(`Subgroup.coe_iSup_of_directed`). Deviation from NSW: `S` runs through all finite sets of places,
not only those containing the infinite places; the union is the same, since `𝒪_v = K_v` at an
infinite place `v`, so that `J_{K,S} = J_{K,S ∪ S_∞}`. -/
-- blueprint: thm:ideles-union-s-ideles
theorem iSup_sIdeles_eq_top : ⨆ S : Finset (Place K), sIdeles K S = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  -- the places at which `x` or `x⁻¹` is not integral: finitely many (restricted product)
  have hx : {v : Place K | ¬((x : AdeleRing K) v ∈ v.integers ∧
      ((x⁻¹ : IdeleGroup K) : AdeleRing K) v ∈ v.integers)}.Finite :=
    Filter.eventually_cofinite.1 <|
      (x : AdeleRing K).property.and ((x⁻¹ : IdeleGroup K) : AdeleRing K).property
  exact Subgroup.mem_iSup_of_mem hx.toFinset <| mem_sIdeles.2 fun v hv ↦
    not_not.1 fun h ↦ hv (hx.mem_toFinset.2 h)

end IdeleGroup

/-- The **`S`-units** `K_Sˣ = {x ∈ Kˣ : x ∈ 𝒪_vˣ for all finite v ∉ S}` for a set `S` of places.
For number fields with `S ⊇ S_∞` this is Mathlib's `Set.unit` along `NumberField.finitePlaceEquiv`.
(NSW VIII §3: `𝒪_{K,S}ˣ`.) -/
-- blueprint: def:s-units
def sUnits (S : Set (Place K)) : Subgroup Kˣ :=
  ⨅ (v : FinitePlace K) (_ : Sum.inl v ∉ S), v.val.unitGroup

/-- An element `x` of `Fˣ` lies in the unit group of a valuation subring `A` of a field `F` iff
`x` and `x⁻¹` both lie in `A`: `A.valuation x = 1` iff `A.valuation x ≤ 1` and
`A.valuation x⁻¹ = (A.valuation x)⁻¹ ≤ 1`. So `A.unitGroup` is the group of units of `A` viewed as
a submonoid of `F`, in the form of `Submonoid.mem_units_iff`. (Not in NSW; standard. Upstream
suggestion S31.) -/
-- blueprint: def:s-units
theorem _root_.ValuationSubring.mem_unitGroup_iff_mem_and_inv_mem {F : Type*} [Field F]
    (A : ValuationSubring F) (x : Fˣ) :
    x ∈ A.unitGroup ↔ (x : F) ∈ A ∧ ((x⁻¹ : Fˣ) : F) ∈ A := by
  rw [A.mem_unitGroup_iff, le_antisymm_iff, Units.val_inv_eq_inv_val, A.valuation_le_one_iff,
    Valuation.one_le_val_iff _ x.ne_zero, A.valuation_le_one_iff]

variable {K} in
/-- An element `x ∈ Kˣ` is an `S`-unit iff `x` and `x⁻¹` lie in the valuation subring `v` of `K`
at every finite place `v ∉ S` (NSW VIII §3: `𝒪_{K,S}ˣ` is the unit group of the ring of `S`-integers
`𝒪_{K,S} = {a ∈ K : v_𝔓(a) ≥ 0 for all 𝔓 ∉ S}`). -/
-- blueprint: def:s-units
theorem mem_sUnits {S : Set (Place K)} {x : Kˣ} :
    x ∈ sUnits K S ↔
      ∀ v : FinitePlace K, Sum.inl v ∉ S → (x : K) ∈ v.val ∧ ((x⁻¹ : Kˣ) : K) ∈ v.val := by
  simp only [sUnits, Subgroup.mem_iInf, ValuationSubring.mem_unitGroup_iff_mem_and_inv_mem]

/-- An element `x ∈ Kˣ` is an `S`-unit iff its principal idèle is an `S`-idèle:
`K_Sˣ = Kˣ ∩ J_{K,S}` (NSW VIII §3: `𝒪_{K,S}ˣ`, with `J_{K,S}` the `I_K^S` of the proof of
(8.1.2)). Both sides are conditions at the places `v ∉ S` (`IdeleGroup.mem_sIdeles`,
`mem_sUnits`). At a finite place `v` the components of the principal idèle of `x` and of its
inverse are `x, x⁻¹ ∈ K ⊆ K_v`, which lie in `𝒪_v` iff they lie in the valuation subring `v`
(`FinitePlace.algebraMap_mem_integers_iff`); at an infinite place `𝒪_v = K_v`, so there is no
condition. Deviation from NSW: `S` is any finite set of places (NSW takes `S ⊇ S_∞`); whether `S`
contains the infinite places is irrelevant on both sides. -/
-- blueprint: def:s-units
theorem IdeleGroup.unitEmbedding_mem_sIdeles_iff [IsGlobalField K] (S : Finset (Place K))
    (x : Kˣ) : IdeleGroup.unitEmbedding K x ∈ IdeleGroup.sIdeles K S ↔ x ∈ sUnits K S := by
  rw [IdeleGroup.mem_sIdeles, mem_sUnits]
  refine ⟨fun h v hv ↦ ?_, ?_⟩
  · -- a finite place `v ∉ S`: the components of the principal idèle of `x` and of its inverse
    exact ⟨(v.algebraMap_mem_integers_iff _).1 (h (.inl v) hv).1,
      (v.algebraMap_mem_integers_iff _).1 (h (.inl v) hv).2⟩
  · rintro h (v | w) hv
    · exact ⟨(v.algebraMap_mem_integers_iff _).2 (h v hv).1,
        (v.algebraMap_mem_integers_iff _).2 (h v hv).2⟩
    · -- an infinite place `w`: `𝒪_w = K_w` (`Place.integers (.inr w) = ⊤`), no condition
      exact ⟨trivial, trivial⟩

/-- For a global field there is a finite nonempty set `S₀ ⊇ S_∞` of places such that
`J_K = Kˣ J_{K,S}` for every finite `S ⊇ S₀` (NSW VIII §3: "`Cl_S` is finite"). -/
-- blueprint: thm:idele-class-finite-index-S
theorem IdeleGroup.exists_finset_mul_sIdeles_eq_top [IsGlobalField K] :
    ∃ S₀ : Finset (Place K), infinitePlaces K ⊆ S₀ ∧ S₀.Nonempty ∧
      ∀ S : Finset (Place K), S₀ ⊆ S →
        IdeleGroup.principalSubgroup K ⊔ IdeleGroup.sIdeles K S = ⊤ :=
  sorry

/-- If `J_K = Kˣ J_{K,S}`, then `C_K ≅ J_{K,S} / K_Sˣ`: the map `J_{K,S} → C_K` is onto with kernel
the principal `S`-idèles (`= K_Sˣ` by `unitEmbedding_mem_sIdeles_iff`). (NSW VIII §3.) -/
-- blueprint: thm:idele-class-finite-index-S
def IdeleClassGroup.sIdelesQuotEquiv [IsGlobalField K] (S : Finset (Place K))
    (hS : IdeleGroup.principalSubgroup K ⊔ IdeleGroup.sIdeles K S = ⊤) :
    IdeleGroup.sIdeles K S ⧸
        (IdeleGroup.principalSubgroup K).subgroupOf (IdeleGroup.sIdeles K S) ≃*
      IdeleClassGroup K :=
  (QuotientGroup.quotientMulEquivOfEq (sorry :
      (IdeleGroup.principalSubgroup K).subgroupOf (IdeleGroup.sIdeles K S) =
        ((QuotientGroup.mk' (IdeleGroup.principalSubgroup K)).comp
          (IdeleGroup.sIdeles K S).subtype).ker)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (sorry : Function.Surjective
      ((QuotientGroup.mk' (IdeleGroup.principalSubgroup K)).comp
        (IdeleGroup.sIdeles K S).subtype)))

end IsGlobalField
