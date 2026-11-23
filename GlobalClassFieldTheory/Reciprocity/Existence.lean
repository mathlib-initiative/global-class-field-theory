/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Reciprocity.NormGroups
public import GlobalClassFieldTheory.SecondInequality.Basic

/-!
# The existence theorem

For a global field `K`, the norm groups `N_{L/K} C_L` (`L / K` finite separable) are exactly the
open subgroups of finite index of `C_K`, and `L ↦ N_{L/K} C_L` is an inclusion-reversing bijection
from the finite abelian extensions of `K` inside `Kˢᵉᵖ` onto them (NSW (8.1.24)). The proof reduces
to subgroups of prime index `p` with `μ_p ⊆ K` (Kummer: the norm group of `K((K_Sˣ)^{1/p})`) or
`p = char K` (Artin–Schreier). As a consequence the universal norms form the connected component
`D_K` of `C_K`, so the Artin map is onto for number fields and injective for function fields.

## Main definitions

* `IsGlobalField.IdeleClassGroup.ContainsNormSubgroup`: `H` contains some norm group.
* `IsGlobalField.IdeleClassGroup.normGroupOrderIso`: the existence theorem as an order isomorphism.

## Main statements

* `IsGlobalField.IdeleClassGroup.ContainsNormSubgroup.of_comap_norm`: descent along the norm of a
  finite separable `K' / K`.
* `IsGlobalField.IdeleClassGroup.containsNormSubgroup_of_forall_index_prime`,
  `IsGlobalField.IdeleClassGroup.containsNormSubgroup_of_index_prime_of_hasEnoughRootsOfUnity`,
  `IsGlobalField.IdeleClassGroup.containsNormSubgroup_of_index_eq_charP`: the steps.
* `IsGlobalField.IdeleClassGroup.exists_range_norm_eq`: the existence theorem.
* `IsGlobalField.universalNormSubgroup_eq_connectedComponent`: NSW (8.2.1).
* `IsGlobalField.surjective_artinMap_of_charZero`, `IsGlobalField.injective_artinMap_of_charP`.

## Implementation notes

This file formalises the nodes `def:contains-norm-subgroup`, `thm:existence-reduction-prime`,
`thm:existence-kummer`, `thm:existence-artin-schreier`, `thm:existence`,
`thm:norm-group-connected-component` and `thm:artin-map-injective-mod-D` of blueprint chapter
`chap:reciprocity`, mirroring local-cft's `LocalField.ContainsNormSubgroup` and its existence
theorem. Number fields are singled out by characteristic zero, function fields by a positive
characteristic. NSW's refinement of (8.1.26), `coker(C_K → G_Kᵃᵇ) = Ẑ/ℤ` for function fields, is
prose only (`thm:ff-hilbert-class-field`).

The descent `ContainsNormSubgroup.of_comap_norm` is local-cft's argument: a finite extension `L`
of `K'` inside `K'ˢᵉᵖ` is finite separable over `K`, so it embeds into `Kˢᵉᵖ` (Mathlib's
`IsSepClosed.lift`), and the norm group of the normal closure of its image lies in
`N_{K'/K}(N_{L/K'} C_L)` by transitivity of the norm (`IsGlobalField.IdeleClassGroup.norm_norm`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.24)–(8.1.26),
  (8.2.1), (8.2.2); the proof of (8.1.24) is not in NSW

## Tags

existence theorem, norm group, abelian extension, Kummer theory, Artin–Schreier
-/

@[expose] public noncomputable section

open ClassFieldTheory

namespace IsGlobalField

variable (K : Type) [Field K] [IsGlobalField K]

namespace IdeleClassGroup

/-- `H ≤ C_K` **contains a norm subgroup** if `N_{L/K} C_L ≤ H` for some finite (separable)
extension `L ⊆ Kˢᵉᵖ` of `K`. (Mirrors local-cft's `LocalField.ContainsNormSubgroup`.) -/
-- blueprint: def:contains-norm-subgroup
def ContainsNormSubgroup (H : Subgroup (IdeleClassGroup K)) : Prop :=
  ∃ (L : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K L),
    haveI := IsGlobalField.of_finiteDimensional K L
    (IdeleClassGroup.norm K L).range ≤ H

variable {K}

/-- Containing a norm subgroup is upward closed. -/
-- blueprint: def:contains-norm-subgroup
theorem ContainsNormSubgroup.mono {H H' : Subgroup (IdeleClassGroup K)}
    (h : ContainsNormSubgroup K H) (hle : H ≤ H') : ContainsNormSubgroup K H' :=
  let ⟨L, hL, hN⟩ := h
  ⟨L, hL, hN.trans hle⟩

/-- `C_K` contains a norm subgroup. -/
-- blueprint: def:contains-norm-subgroup
theorem ContainsNormSubgroup.top : ContainsNormSubgroup K ⊤ :=
  ⟨⊥, inferInstance, le_top⟩

/-- Containing a norm subgroup descends along norms: if `H.comap N_{K'/K}` contains a norm subgroup
of `C_{K'}` for a finite separable `K' / K`, then `H` contains a norm subgroup of `C_K`. (A step of
the proof of NSW (8.1.24), not in NSW; mirrors local-cft's
`LocalField.ContainsNormSubgroup.of_comap_norm`.)

If `N_{L/K'} C_L ≤ N_{K'/K}⁻¹(H)` for `L ⊆ K'ˢᵉᵖ` finite over `K'`, then `L / K` is finite
separable, so it embeds into `Kˢᵉᵖ` over `K` (Mathlib's `IsSepClosed.lift`); for the normal
closure `M ⊆ Kˢᵉᵖ` of its image, transitivity of the norm (`IdeleClassGroup.norm_norm`) gives
`N_{M/K} C_M = N_{K'/K}(N_{L/K'}(N_{M/L} C_M)) ≤ N_{K'/K}(N_{L/K'} C_L) ≤ H`. -/
-- blueprint: def:contains-norm-subgroup
theorem ContainsNormSubgroup.of_comap_norm {K' : Type} [Field K'] [Algebra K K']
    [IsGlobalField K'] [FiniteDimensional K K'] [Algebra.IsSeparable K K']
    {H : Subgroup (IdeleClassGroup K)}
    (h : ContainsNormSubgroup K' (H.comap (IdeleClassGroup.norm K K'))) :
    ContainsNormSubgroup K H := by
  obtain ⟨L, hL, hN⟩ := h
  have := IsGlobalField.of_finiteDimensional K' L
  -- `L / K` is finite separable, through the tower `K ⊆ K' ⊆ L`
  have : FiniteDimensional K L := Module.Finite.trans K' L
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.trans K K' L
  -- embed `L` into `Kˢᵉᵖ` over `K`, and take the normal closure `M` of its image
  let : Algebra L (SeparableClosure K) :=
    (IsSepClosed.lift : L →ₐ[K] SeparableClosure K).toAlgebra
  have : IsScalarTower K L (SeparableClosure K) := IsScalarTower.of_algHom _
  refine ⟨IntermediateField.normalClosure K L (SeparableClosure K), inferInstance, ?_⟩
  let : Algebra L (IntermediateField.normalClosure K L (SeparableClosure K)) :=
    normalClosure.algebra K L (SeparableClosure K)
  have : FiniteDimensional L (IntermediateField.normalClosure K L (SeparableClosure K)) :=
    Module.Finite.of_restrictScalars_finite K L _
  have := IsGlobalField.of_finiteDimensional K
    (IntermediateField.normalClosure K L (SeparableClosure K))
  -- `N_{M/K} = N_{K'/K} ∘ N_{L/K'} ∘ N_{M/L}`
  rintro _ ⟨x, rfl⟩
  rw [← IdeleClassGroup.norm_norm K _ L, ← IdeleClassGroup.norm_norm K L K']
  exact hN ⟨_, rfl⟩

variable (K)

/-- **Reduction to prime index**: if, for every finite separable `K' / K`, every open subgroup of
`C_{K'}` of prime index `p` contains a norm subgroup, where moreover `μ_p ⊆ K'` when `p ≠ char K`,
then every open subgroup of finite index of `C_K` contains one. (Proof of NSW (8.1.24), not in NSW;
mirrors local-cft's `LocalField.containsNormSubgroup_of_forall_index_prime`.) -/
-- blueprint: thm:existence-reduction-prime
theorem containsNormSubgroup_of_forall_index_prime
    (h : ∀ (K' : IntermediateField K (SeparableClosure K)) [FiniteDimensional K K']
      [IsGlobalField K'] (p : ℕ) [Fact p.Prime], ((p : K) ≠ 0 → HasEnoughRootsOfUnity K' p) →
        ∀ H : Subgroup (IdeleClassGroup K'), IsOpen (H : Set (IdeleClassGroup K')) →
          H.index = p → ContainsNormSubgroup K' H)
    (H : Subgroup (IdeleClassGroup K)) (hH : IsOpen (H : Set (IdeleClassGroup K)))
    (hfin : H.FiniteIndex) : ContainsNormSubgroup K H :=
  sorry

/-- **Existence, Kummer step**: for `p ≠ char K` prime with `μ_p ⊆ K`, an open subgroup `H ≤ C_K` of
index `p` contains the norm group of a Kummer extension `K(Δ^{1/p})` (the norm group of
`K((K_Sˣ)^{1/p})` is `Kˣ E_S / Kˣ`). (Proof of NSW (8.1.24), not in NSW; NSW (8.2.1)(vi) proof.) -/
-- blueprint: thm:existence-kummer
theorem containsNormSubgroup_of_index_prime_of_hasEnoughRootsOfUnity (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (H : Subgroup (IdeleClassGroup K))
    (hH : IsOpen (H : Set (IdeleClassGroup K))) (hHp : H.index = p) :
    ContainsNormSubgroup K H :=
  sorry

/-- **Existence, Artin–Schreier step**: if `K` has characteristic `p` and `H ≤ C_K` is open of index
`p`, then `H` contains a norm subgroup. (Proof of NSW (8.1.24), not in NSW.) -/
-- blueprint: thm:existence-artin-schreier
theorem containsNormSubgroup_of_index_eq_charP (p : ℕ) [Fact p.Prime] [CharP K p]
    (H : Subgroup (IdeleClassGroup K)) (hH : IsOpen (H : Set (IdeleClassGroup K)))
    (hHp : H.index = p) : ContainsNormSubgroup K H :=
  sorry

/-- **The existence theorem**: every open subgroup of finite index of `C_K` is the norm group
`N_{L/K} C_L` of a finite abelian extension `L ⊆ Kˢᵉᵖ`. (NSW (8.1.24); proof not in NSW.) -/
-- blueprint: thm:existence
theorem exists_range_norm_eq (H : Subgroup (IdeleClassGroup K))
    (hH : IsOpen (H : Set (IdeleClassGroup K))) (hfin : H.FiniteIndex) :
    ∃ (L : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K L),
      IsAbelianGalois K L ∧
        haveI := IsGlobalField.of_finiteDimensional K L
        (IdeleClassGroup.norm K L).range = H :=
  sorry

/-- **The existence theorem**, as an order isomorphism: `L ↦ N_{L/K} C_L` is an inclusion-reversing
bijection from the finite abelian extensions of `K` inside `Kˢᵉᵖ` onto the open subgroups of finite
index of `C_K`. (NSW (8.1.24).) -/
-- blueprint: thm:existence
def normGroupOrderIso :
    {L : IntermediateField K (SeparableClosure K) // FiniteDimensional K L ∧ IsAbelianGalois K L} ≃o
      {H : Subgroup (IdeleClassGroup K) //
        IsOpen (H : Set (IdeleClassGroup K)) ∧ H.FiniteIndex}ᵒᵈ where
  toEquiv := Equiv.ofBijective
    (fun L =>
      haveI := L.property.1
      haveI := IsGlobalField.of_finiteDimensional K L.val
      OrderDual.toDual ⟨(IdeleClassGroup.norm K L.val).range, sorry⟩)
    sorry
  map_rel_iff' := sorry

end IdeleClassGroup

/-- **Universal norms and the connected component**: `⋂_L N_{L/K} C_L = D_K`, the connected
component of `1` in `C_K` (trivial for function fields). (NSW (8.2.1)(ii), (iii).) -/
-- blueprint: thm:norm-group-connected-component
theorem universalNormSubgroup_eq_connectedComponent :
    (universalNormSubgroup K : Set (IdeleClassGroup K)) = connectedComponent 1 :=
  sorry

/-- For a number field, `0 → D_K → C_K → G_Kᵃᵇ → 0` is exact: the Artin map is surjective. (NSW
(8.1.25), (8.2.2).) -/
-- blueprint: thm:artin-map-injective-mod-D
theorem surjective_artinMap_of_charZero [CharZero K] : Function.Surjective (artinMap K) :=
  sorry

/-- For a global function field, the Artin map `C_K → G_Kᵃᵇ` is injective. (NSW (8.1.26).) -/
-- blueprint: thm:artin-map-injective-mod-D
theorem injective_artinMap_of_charP (p : ℕ) [Fact p.Prime] [CharP K p] :
    Function.Injective (artinMap K) :=
  sorry

end IsGlobalField
