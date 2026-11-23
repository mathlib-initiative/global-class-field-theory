/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.SecondInequality.Basic

/-!
# `H¹(G, C_L) = 0`

For a finite Galois extension `L / K` of global fields, `H¹(Gal(L/K), C_L) = 0` (NSW (8.1.12)): the
cyclic case is the class field axiom; for `p`-groups induct through a cyclic subextension of degree
`p` with inflation–restriction and `C_L^N = C_{L^N}`; in general restriction to the Sylow subgroups
is injective. The identification of the invariants `C_L^N` with the idèle class group of the fixed
field, equivariantly, is the bridge needed for the cyclic layers of
`groupCohomology.natCard_H2_dvd_of_cyclic_layers`.

## Main definitions

* `IsGlobalField.IdeleClassGroup.quotientToInvariantsIso`: `(C_L|_H)^N ≅ C_{L^N}` over
  `H/N ≅ Gal(L^N/L^H)`.
* `IsGlobalField.IdeleClassGroup.fixedFieldToInvariants`: the transition map `C_{L^N} → C_L` into
  the `N`-invariants, the inverse of `quotientToInvariantsIso`.

## Main statements

* `IsGlobalField.IdeleClassGroup.fixedFieldToInvariants_bijective`: `C_{L^N} = C_L^N`.
* `IsGlobalField.IdeleClassGroup.quotientToInvariantsIso_inv_hom_apply`,
  `IsGlobalField.IdeleClassGroup.map_quotientToInvariantsIso_hom_apply`: the bridge is the inverse
  of the transition map.
* `IsGlobalField.IdeleClassGroup.isZero_groupCohomology_one`: `H¹(G, C_L) = 0`.

## Implementation notes

This file formalises the nodes `thm:idele-class-quotient-invariants` and
`thm:h1-idele-class-trivial` of blueprint chapter `chap:h1-h2`. The bridge is stated for any group
isomorphism `e : H/N ≃* Gal(L^N/L^H)` compatible with restriction (there is exactly one), with the
algebra `L^H → L^N` given by the inclusion of fixed fields (as local-cft's
`SeparableClosure.fixedFieldAlgebra`); it is the analogue of local-cft's
`LocalField.natCard_H2_quotientToInvariants_units_of_isCyclic` (`rem:lean-conventions`, D).

The bridge is built explicitly, by the pattern "forward map as data, bijectivity as `Prop`s,
`LinearEquiv.ofBijective`": its inverse is the transition map `C_{L^N} → C_L`
(`IdeleClassGroup.fixedFieldToInvariants`, a `LinearMap.codRestrict` of `IdeleClassGroup.map`),
which lands in the `N`-invariants and is a bijection onto them by `thm:idele-class-invariants` for
`L / L^N` (`IdeleClassGroup.map_injective_of_isGalois`,
`IdeleClassGroup.exists_map_eq_of_forall_smul_eq`), once the action of `Gal(L/L^N)` on `C_L` is
identified with that of `N = Gal(L/L^N) ≤ Gal(L/K)` (`IdeleClassGroup.restrictScalars_smul` of
`thm:idele-class-base-change`, and Mathlib's Galois correspondence
`IntermediateField.fixingSubgroup_fixedField`). Its `H/N`-equivariance is the equivariance of the
transition maps along compatible automorphisms, `IsGlobalField.IdeleClassGroup.smul_map_eq_map_smul`
of `def:idele-class-transition` (in `GlobalClassFieldTheory.IdeleCohomology.GaloisAction`, with the
adèle and idèle forms and the two place-level lemmas behind them, all first proved in this file for
this node), of which that node's `IsGlobalField.IdeleClassGroup.map_smul` is the case `τ = σ|_F`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1,
  (8.1.12)

## Tags

idèle class group, first cohomology, inflation–restriction, invariants, transition map
-/

@[expose] public noncomputable section

open CategoryTheory

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The transition map `C_{L^N} → C_L` (`IdeleClassGroup.map`), as a map into the `N`-invariants of
the `H`-module `C_L`, the carrier of
`(Rep.res H.subtype (IdeleClassGroup.galRep K L)).quotientToInvariants (N.subgroupOf H)`: the
elements of `N` fix `L^N` pointwise, so they fix the image of `C_{L^N}`
(`IdeleClassGroup.smul_map_eq_map_smul` with `τ = 1`). Pinned by `fixedFieldToInvariants_apply`
(`rfl`); bijective for `N ≤ H` (`fixedFieldToInvariants_bijective`). (NSW VIII §1:
`C_K ⊆ C^{G_K}`.) -/
-- blueprint: thm:idele-class-quotient-invariants
def IdeleClassGroup.fixedFieldToInvariants [IsGlobalField L] [FiniteDimensional K L]
    (H N : Subgroup Gal(L/K)) [IsGlobalField (IntermediateField.fixedField N)] :
    Additive (IdeleClassGroup (IntermediateField.fixedField N)) →ₗ[ℤ]
      Representation.invariants ((Rep.res H.subtype (IdeleClassGroup.galRep K L)).ρ.comp
        (N.subgroupOf H).subtype) :=
  LinearMap.codRestrict _
    (IdeleClassGroup.map (IntermediateField.fixedField N) L).toAdditive.toIntLinearMap
    fun y g => congrArg Additive.ofMul <|
      (IdeleClassGroup.smul_map_eq_map_smul (τ := (1 : Gal(IntermediateField.fixedField N /
        IntermediateField.fixedField N))) (fun x => (IntermediateField.mem_fixedField_iff N _).1
          x.property _ (Subgroup.mem_subgroupOf.1 g.property)) y.toMul).trans
        (congrArg _ (one_smul _ _))

/-- `IdeleClassGroup.fixedFieldToInvariants` is the transition map `C_{L^N} → C_L`. -/
-- blueprint: thm:idele-class-quotient-invariants
theorem IdeleClassGroup.fixedFieldToInvariants_apply [IsGlobalField L] [FiniteDimensional K L]
    (H N : Subgroup Gal(L/K)) [IsGlobalField (IntermediateField.fixedField N)]
    (y : Additive (IdeleClassGroup (IntermediateField.fixedField N))) :
    (IdeleClassGroup.fixedFieldToInvariants K L H N y).val =
      Additive.ofMul (IdeleClassGroup.map (IntermediateField.fixedField N) L y.toMul) :=
  rfl

/-- For `N ≤ H`, the transition map `C_{L^N} → C_L` is a bijection onto the `N`-invariants:
Theorem `thm:idele-class-invariants` for the Galois extension `L / L^N`. It is injective
(`IdeleClassGroup.map_injective_of_isGalois`); an `N`-invariant class `c` is
`Gal(L/L^N)`-invariant, because `τ ∈ Gal(L/L^N)` acts on `C_L` as its image in `Gal(L/K)`
(`IdeleClassGroup.restrictScalars_smul`), which fixes `L^N`, hence lies in `Gal(L/L^N) = N`
(Galois correspondence, Mathlib's `IntermediateField.fixingSubgroup_fixedField`) and in `H`; so `c`
comes from `C_{L^N}` (`IdeleClassGroup.exists_map_eq_of_forall_smul_eq`). (NSW VIII §1:
`C_K = C^{G_K}`.) -/
-- blueprint: thm:idele-class-quotient-invariants
theorem IdeleClassGroup.fixedFieldToInvariants_bijective [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (H N : Subgroup Gal(L/K)) (hNH : N ≤ H)
    [IsGlobalField (IntermediateField.fixedField N)] :
    Function.Bijective (IdeleClassGroup.fixedFieldToInvariants K L H N) := by
  refine ⟨fun y₁ y₂ h => Additive.toMul.injective <|
    IdeleClassGroup.map_injective_of_isGalois (IntermediateField.fixedField N) L
      (congrArg (fun z => Additive.toMul z.val) h), fun x => ?_⟩
  obtain ⟨y, hy⟩ := IdeleClassGroup.exists_map_eq_of_forall_smul_eq
    (K := IntermediateField.fixedField N) (c := Additive.toMul x.val) fun τ => by
      have hτ : AlgEquiv.restrictScalars K τ ∈ N :=
        (IntermediateField.fixingSubgroup_fixedField N).le
          ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => τ.commutes ⟨z, hz⟩)
      rw [← IdeleClassGroup.restrictScalars_smul K τ]
      exact congrArg Additive.toMul (x.property ⟨⟨_, hNH hτ⟩, Subgroup.mem_subgroupOf.2 hτ⟩)
  exact ⟨Additive.ofMul y, Subtype.ext (congrArg Additive.ofMul hy)⟩

/-- **Invariants of idèle classes under a normal subgroup**: for subgroups `N ⊴ H ≤ Gal(L/K)` with
fixed fields `L^N ⊇ L^H`, the `H/N`-module `(C_L|_H)^N` is the idèle class group `C_{L^N}` as a
`Gal(L^N/L^H)`-module, restricted along the restriction isomorphism `e : H/N ≃* Gal(L^N/L^H)`.
(NSW VIII §1: `C_K = C^{G_K}`; the bridge of `rem:lean-conventions`, D.)

Construction: the inverse of the isomorphism is the transition map `C_{L^N} → C_L` onto the
`N`-invariants (`IdeleClassGroup.fixedFieldToInvariants`, bijective by
`IdeleClassGroup.fixedFieldToInvariants_bijective`; pinned by
`quotientToInvariantsIso_inv_hom_apply`, `rfl`), and it is `H/N`-equivariant because for
`σ ∈ H` the automorphisms `σ` of `L` and `e(σ N)` of `L^N` are compatible (the hypothesis on `e`),
so `σ (map x) = map (e(σ N) x)` (`IdeleClassGroup.smul_map_eq_map_smul`). -/
-- blueprint: thm:idele-class-quotient-invariants
def IdeleClassGroup.quotientToInvariantsIso [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (H N : Subgroup Gal(L/K)) (hNH : N ≤ H) [(N.subgroupOf H).Normal]
    [IsGlobalField (IntermediateField.fixedField N)] :
    letI := (IntermediateField.inclusion
      (IntermediateField.fixedField_antitone hNH)).toRingHom.toAlgebra
    ∀ (e : (H ⧸ N.subgroupOf H) ≃*
        Gal(IntermediateField.fixedField N/IntermediateField.fixedField H)),
      (∀ (σ : H) (x : IntermediateField.fixedField N),
        ((e (QuotientGroup.mk σ) x : IntermediateField.fixedField N) : L) = (σ : Gal(L/K)) x) →
      ((Rep.res H.subtype (IdeleClassGroup.galRep K L)).quotientToInvariants (N.subgroupOf H) ≅
        Rep.res e.toMonoidHom (IdeleClassGroup.galRep (IntermediateField.fixedField H)
          (IntermediateField.fixedField N))) :=
  letI := (IntermediateField.inclusion
    (IntermediateField.fixedField_antitone hNH)).toRingHom.toAlgebra
  fun e he => Iso.symm <| Rep.mkIso <| .mk
    (LinearEquiv.ofBijective (IdeleClassGroup.fixedFieldToInvariants K L H N)
      (IdeleClassGroup.fixedFieldToInvariants_bijective K L H N hNH)) fun q => by
    induction q using QuotientGroup.induction_on with
    | H σ =>
      refine LinearMap.ext fun y => Subtype.ext ?_
      exact congrArg Additive.ofMul
        (IdeleClassGroup.smul_map_eq_map_smul (fun x => (he σ x).symm) y.toMul).symm

/-- The inverse of `IdeleClassGroup.quotientToInvariantsIso` is the transition map
`C_{L^N} → C_L` (`IdeleClassGroup.map`), onto the `N`-invariants. -/
-- blueprint: thm:idele-class-quotient-invariants
theorem IdeleClassGroup.quotientToInvariantsIso_inv_hom_apply [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] (H N : Subgroup Gal(L/K)) (hNH : N ≤ H)
    [(N.subgroupOf H).Normal] [IsGlobalField (IntermediateField.fixedField N)] :
    letI := (IntermediateField.inclusion
      (IntermediateField.fixedField_antitone hNH)).toRingHom.toAlgebra
    ∀ (e : (H ⧸ N.subgroupOf H) ≃*
        Gal(IntermediateField.fixedField N/IntermediateField.fixedField H))
      (he : ∀ (σ : H) (x : IntermediateField.fixedField N),
        ((e (QuotientGroup.mk σ) x : IntermediateField.fixedField N) : L) = (σ : Gal(L/K)) x)
      (y : Additive (IdeleClassGroup (IntermediateField.fixedField N))),
      ((IdeleClassGroup.quotientToInvariantsIso K L H N hNH e he).inv.hom y).val =
        Additive.ofMul (IdeleClassGroup.map (IntermediateField.fixedField N) L y.toMul) :=
  fun _ _ _ => rfl

/-- `IdeleClassGroup.quotientToInvariantsIso` sends an `N`-invariant idèle class `x` of `L` to the
idèle class of `L^N` whose image under the transition map `C_{L^N} → C_L` is `x`. -/
-- blueprint: thm:idele-class-quotient-invariants
theorem IdeleClassGroup.map_quotientToInvariantsIso_hom_apply [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] (H N : Subgroup Gal(L/K)) (hNH : N ≤ H)
    [(N.subgroupOf H).Normal] [IsGlobalField (IntermediateField.fixedField N)] :
    letI := (IntermediateField.inclusion
      (IntermediateField.fixedField_antitone hNH)).toRingHom.toAlgebra
    ∀ (e : (H ⧸ N.subgroupOf H) ≃*
        Gal(IntermediateField.fixedField N/IntermediateField.fixedField H))
      (he : ∀ (σ : H) (x : IntermediateField.fixedField N),
        ((e (QuotientGroup.mk σ) x : IntermediateField.fixedField N) : L) = (σ : Gal(L/K)) x)
      (x : (Rep.res H.subtype (IdeleClassGroup.galRep K L)).quotientToInvariants
        (N.subgroupOf H)),
      Additive.ofMul (IdeleClassGroup.map (IntermediateField.fixedField N) L
        ((IdeleClassGroup.quotientToInvariantsIso K L H N hNH e he).hom.hom x).toMul) = x.val :=
  fun e he x =>
    (IdeleClassGroup.quotientToInvariantsIso_inv_hom_apply K L H N hNH e he _).symm.trans
      (congrArg Subtype.val (Rep.inv_hom_apply _ _ _ x))

/-- **`H¹` of the idèle class group vanishes**: `H¹(Gal(L/K), C_L) = 0` for every finite Galois
`L / K`. (NSW (8.1.12).) -/
-- blueprint: thm:h1-idele-class-trivial
theorem IdeleClassGroup.isZero_groupCohomology_one [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] :
    Limits.IsZero (groupCohomology (IdeleClassGroup.galRep K L) 1) :=
  sorry

end IsGlobalField
