/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Cohomology.H1Trivial

/-!
# `#H²(G, C_L)` divides `[L : K]`, and the Hasse principle for `H²(G, Lˣ)`

For a finite Galois extension `L / K` of global fields, `#H²(Gal(L/K), C_L) ∣ [L : K]` (NSW
(8.1.19)), by local-cft's `groupCohomology.natCard_H2_dvd_of_cyclic_layers` applied to `C_L`
(cyclic layers by the class field axiom and the invariants bridge). From `H¹(G, C_L) = 0` the
sequence `0 → H²(G, Lˣ) → H²(G, J_L) → H²(G, C_L)` is exact, so a global Brauer class which is split
at every place is trivial (NSW (8.1.17)).

## Main definitions

None: this file only states theorems.

## Main statements

* `IsGlobalField.IdeleClassGroup.isZero_groupCohomology_one_res`: `H¹(N, C_L) = 0` for every
  subgroup `N ≤ Gal(L/K)`.
* `IsGlobalField.IdeleClassGroup.natCard_groupCohomology_two_quotientToInvariants_of_isCyclic`: the
  cyclic layers `#H²(H/N, C_L^N) = [H : N]`.
* `IsGlobalField.IdeleClassGroup.natCard_groupCohomology_two_dvd`: `#H²(G, C_L) ∣ [L : K]`.
* `IsGlobalField.IdeleClassGroup.groupCohomologyTwo_exact`: the Brauer sequence of a finite layer.
* `IsGlobalField.groupCohomologyTwo_units_injective_localization`: the Hasse principle.

## Implementation notes

This file formalises the nodes `thm:h2-idele-class-dvd`, `def:brauer-ses` and
`thm:global-brauer-injects-local` of blueprint chapter `chap:h1-h2`. The localisation map
`H²(G, Lˣ) → ∏_v H²(Gal(L_w/K_v), L_wˣ)` is the composite of `H²(G, Lˣ) → H²(G, J_L)` with the local
components at the chosen places `IsGlobalField.Place.over L v` (it lands in the direct sum).

The divisibility `#H²(G, C_L) ∣ [L : K]` is local-cft's abstract order bound
`groupCohomology.natCard_H2_dvd_of_cyclic_layers`, whose two hypotheses are proved here for `C_L`.
`H¹(N, C_L) = 0` is `H¹(Gal(L/L^N), C_L) = 0` along `N ≃* Gal(L/L^N)`, the Galois action on `C_L`
not depending on the base (`IdeleClassGroup.restrictScalars_smul`). A cyclic layer
`H²(H/N, C_L^N)` is `H²(Gal(L^N/L^H), C_{L^N})` along the bridge
`IdeleClassGroup.quotientToInvariantsIso` and the restriction isomorphism `H/N ≃* Gal(L^N/L^H)`
(`IsGalois.exists_mulEquiv_quotient_subgroupOf`), exactly as for the cyclic layers in degree `1`
(`IdeleClassGroup.isZero_groupCohomology_one_quotientToInvariants_of_isCyclic`), and has order
`[L^N : L^H] = [H : N]` by the class field axiom
(`IdeleClassGroup.natCard_groupCohomology_two_of_isCyclic`).

The Brauer sequence is read off Mathlib's long exact cohomology sequence of the idèle class
sequence `0 → Lˣ → J_L → C_L → 0` (`groupCohomology.mapShortComplex₁_exact`,
`groupCohomology.mapShortComplex₂_exact`), with `H¹(G, C_L) = 0` from
`IsGlobalField.IdeleClassGroup.isZero_groupCohomology_one`.

The Hasse principle composes two injections: `H²(G, Lˣ) → H²(G, J_L)`, by the Brauer sequence, and
the local components `c ↦ (c_v)_v` on `H²(G, J_L)`, as the isomorphism
`IsGlobalField.IdeleGroup.groupCohomologyTwoIso` onto the direct sum is `c ↦ ∑_v ι_v(c_v)`
(`IsGlobalField.IdeleGroup.groupCohomologyTwoIso_hom_apply`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.1), (8.1.2),
  (8.1.12), (8.1.14), (8.1.15) proof, (8.1.17), (8.1.19)

## Tags

idèle class group, second cohomology, Brauer group, Hasse principle
-/

@[expose] public noncomputable section

open CategoryTheory

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- **`H¹` of the idèle class group vanishes on every subgroup**: `H¹(N, C_L) = 0` for every
subgroup `N ≤ Gal(L/K)`. Along the restriction isomorphism `N ≃* Gal(L/L^N)` (Mathlib's
`IntermediateField.subgroupEquivAlgEquiv`), under which the Galois action on `C_L` does not depend
on the base (`IdeleClassGroup.restrictScalars_smul`), this is `H¹(Gal(L/L^N), C_L) = 0`
(`IdeleClassGroup.isZero_groupCohomology_one`) for the Galois extension `L / L^N` of global fields
(`IsGlobalField.of_finiteDimensional`). (NSW (8.1.12), for `L / L^N`; the hypothesis on `H¹` of
local-cft's `groupCohomology.natCard_H2_dvd_of_cyclic_layers`.) -/
-- blueprint: thm:h2-idele-class-dvd
theorem IdeleClassGroup.isZero_groupCohomology_one_res [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] (N : Subgroup Gal(L/K)) :
    Limits.IsZero (groupCohomology (Rep.res N.subtype (IdeleClassGroup.galRep K L)) 1) := by
  have := IsGlobalField.of_finiteDimensional K (IntermediateField.fixedField N)
  -- `H¹(N, C_L) ≅ H¹(Gal(L/L^N), C_L) = 0`, by the identity of `C_L`
  exact (IdeleClassGroup.isZero_groupCohomology_one (IntermediateField.fixedField N) L).of_iso
    (groupCohomology.mapIso (IntermediateField.subgroupEquivAlgEquiv N)
      (B := Rep.res N.subtype (IdeleClassGroup.galRep K L))
      (A := IdeleClassGroup.galRep (IntermediateField.fixedField N) L) (LinearEquiv.refl ℤ _)
      (fun σ => LinearMap.ext fun x => congrArg Additive.ofMul
        (IdeleClassGroup.restrictScalars_smul K (IntermediateField.subgroupEquivAlgEquiv N σ)
          x.toMul)) 1)

/-- **The cyclic layers of `C_L` in degree `2`**: for subgroups `N ≤ H` of `Gal(L/K)` with `N`
normal in `H` and `H/N` cyclic, `#H²(H/N, C_L^N) = [H : N]`. Along the bridge `C_L^N ≅ C_{L^N}`
(`IdeleClassGroup.quotientToInvariantsIso`, for the restriction isomorphism
`H/N ≃* Gal(L^N/L^H)` of `IsGalois.exists_mulEquiv_quotient_subgroupOf`), this is the class field
axiom `#H²(Gal(L^N/L^H), C_{L^N}) = [L^N : L^H]` for the cyclic extension `L^N / L^H`
(`IdeleClassGroup.natCard_groupCohomology_two_of_isCyclic`), the fixed fields being global fields
(`IsGlobalField.of_finiteDimensional`), and `[L^N : L^H] = #Gal(L^N/L^H) = #(H/N) = [H : N]`.
(NSW (8.1.1) for `L^N / L^H`, with NSW VIII §1: `C_K = C^{G_K}`; the hypothesis on the cyclic
layers of local-cft's `groupCohomology.natCard_H2_dvd_of_cyclic_layers`, the analogue of
local-cft's `LocalField.natCard_H2_quotientToInvariants_units_of_isCyclic`.) -/
-- blueprint: thm:h2-idele-class-dvd
theorem IdeleClassGroup.natCard_groupCohomology_two_quotientToInvariants_of_isCyclic
    [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L]
    (H N : Subgroup Gal(L/K)) (hNH : N ≤ H) [(N.subgroupOf H).Normal]
    (hcyc : IsCyclic (H ⧸ N.subgroupOf H)) :
    Nat.card (groupCohomology
      (Rep.quotientToInvariants (Rep.res H.subtype (IdeleClassGroup.galRep K L))
        (N.subgroupOf H)) 2) = N.relIndex H := by
  let := (IntermediateField.inclusion
    (IntermediateField.fixedField_antitone hNH)).toRingHom.toAlgebra
  have := IsGlobalField.of_finiteDimensional K (IntermediateField.fixedField H)
  have := IsGlobalField.of_finiteDimensional K (IntermediateField.fixedField N)
  have : IsScalarTower (IntermediateField.fixedField H) (IntermediateField.fixedField N) L :=
    .of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (IntermediateField.fixedField H) (IntermediateField.fixedField N) :=
    FiniteDimensional.left _ _ L
  -- `L^N / L^H` is cyclic, with group `H/N`
  obtain ⟨_, e, he⟩ := IsGalois.exists_mulEquiv_quotient_subgroupOf H N hNH
  have : IsCyclic Gal(IntermediateField.fixedField N/IntermediateField.fixedField H) :=
    e.isCyclic.1 hcyc
  -- `H²(H/N, C_L^N) ≅ H²(H/N, C_{L^N}) ≅ H²(Gal(L^N/L^H), C_{L^N})`, of order `[L^N : L^H]`
  refine (Nat.card_congr ((groupCohomology.functor ℤ _ 2).mapIso
      (IdeleClassGroup.quotientToInvariantsIso K L H N hNH e he) ≪≫
    groupCohomology.mapIso e (LinearEquiv.refl ℤ _) (fun _ => rfl) 2).toLinearEquiv.toEquiv).trans
    ?_
  -- `[L^N : L^H] = #Gal(L^N/L^H) = #(H/N) = [H : N]`
  rw [IdeleClassGroup.natCard_groupCohomology_two_of_isCyclic, ← IsGalois.card_aut_eq_finrank,
    Subgroup.relIndex, Subgroup.index, Nat.card_congr e.toEquiv]

/-- **`#H²(G, C_L)` divides the degree**: `#H²(Gal(L/K), C_L) ∣ [L : K]`; in particular
`H²(Gal(L/K), C_L)` is finite. (NSW (8.1.19).)

local-cft's order bound `groupCohomology.natCard_H2_dvd_of_cyclic_layers` (restriction to the
Sylow subgroups, and inflation–restriction through cyclic layers on a `p`-group) applied to `C_L`:
`H¹` vanishes on every subgroup of `Gal(L/K)` (`IdeleClassGroup.isZero_groupCohomology_one_res`),
and the cyclic layers have `#H²(H/N, C_L^N) = [H : N]`
(`IdeleClassGroup.natCard_groupCohomology_two_quotientToInvariants_of_isCyclic`); finally
`#Gal(L/K) = [L : K]`. -/
-- blueprint: thm:h2-idele-class-dvd
theorem IdeleClassGroup.natCard_groupCohomology_two_dvd [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] :
    Nat.card (groupCohomology (IdeleClassGroup.galRep K L) 2) ∣ Module.finrank K L :=
  (groupCohomology.natCard_H2_dvd_of_cyclic_layers _
    (IdeleClassGroup.isZero_groupCohomology_one_res K L) fun H N hNH _ hcyc =>
      (IdeleClassGroup.natCard_groupCohomology_two_quotientToInvariants_of_isCyclic K L H N hNH
        hcyc).dvd).trans (IsGalois.card_aut_eq_finrank K L).dvd

/-- **The Brauer sequence of a finite layer**: `0 → H²(G, Lˣ) → H²(G, J_L) → H²(G, C_L)` is exact
(long exact sequence of `0 → Lˣ → J_L → C_L → 0` and `H¹(G, C_L) = 0`). (NSW (8.1.15) proof,
(8.1.14) diagram.)

Both parts come from Mathlib's long exact cohomology sequence of the short exact idèle class
sequence (`IdeleClassGroup.shortComplex_shortExact`): the exactness at `H²(G, J_L)` is
`groupCohomology.mapShortComplex₂_exact`, and `H²(G, Lˣ) → H²(G, J_L)` is a monomorphism because
`H¹(G, C_L) → H²(G, Lˣ) → H²(G, J_L)` is exact (`groupCohomology.mapShortComplex₁_exact`) with
`H¹(G, C_L) = 0` (`IdeleClassGroup.isZero_groupCohomology_one`, NSW (8.1.12)). -/
-- blueprint: def:brauer-ses
theorem IdeleClassGroup.groupCohomologyTwo_exact [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] :
    Mono ((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f) ∧
      ((IdeleClassGroup.shortComplex K L).map (groupCohomology.functor ℤ Gal(L/K) 2)).Exact :=
  ⟨-- `H¹(G, C_L) → H²(G, Lˣ) → H²(G, J_L)` is exact, with `H¹(G, C_L) = 0`
    (groupCohomology.mapShortComplex₁_exact (IdeleClassGroup.shortComplex_shortExact K L)
      (i := 1) (j := 2) rfl).mono_g
      ((IdeleClassGroup.isZero_groupCohomology_one K L).eq_of_src _ _),
    -- `H²(G, Lˣ) → H²(G, J_L) → H²(G, C_L)` is exact
    groupCohomology.mapShortComplex₂_exact (IdeleClassGroup.shortComplex_shortExact K L) 2⟩

/-- **Hasse principle for `H²(G, Lˣ)`**: the localisation map
`H²(Gal(L/K), Lˣ) → ⊕_v H²(Gal(L_w/K_v), L_wˣ)`, `x ↦ (x_v)_v`, is injective: a global Brauer class
split everywhere locally is trivial. (NSW (8.1.17), injectivity.)

The localisation map is the composite of `H²(G, Lˣ) → H²(G, J_L)`, which is injective by the
Brauer sequence (`IdeleClassGroup.groupCohomologyTwo_exact`: `H¹(G, C_L) = 0`; the bottom row of
NSW's diagram in the proof of (8.1.14)), with the local components `c ↦ (c_v)_v` on `H²(G, J_L)`,
which are jointly injective: the isomorphism `H²(G, J_L) ≅ ⊕_v H²(Gal(L_w/K_v), L_wˣ)` of NSW
(8.1.2) is `c ↦ ∑_v ι_v(c_v)` (`IdeleGroup.groupCohomologyTwoIso_hom_apply`), so two classes with
the same local components have the same image under it. -/
-- blueprint: thm:global-brauer-injects-local
theorem groupCohomologyTwo_units_injective_localization [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] :
    Function.Injective fun (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) (v : Place K) =>
      (IdeleGroup.localComponent K L v (Place.over L v)).hom
        (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom x) :=
  fun _ _ hxy =>
    -- `H²(G, Lˣ) → H²(G, J_L)` is injective: the Brauer sequence, as `H¹(G, C_L) = 0`
    (ModuleCat.mono_iff_injective _).1 (IdeleClassGroup.groupCohomologyTwo_exact K L).1 <|
      -- a class of `H²(G, J_L) ≅ ⊕_v H²(Gal(L_w/K_v), L_wˣ)` is determined by its local components
      (IdeleGroup.groupCohomologyTwoIso K L).toLinearEquiv.injective <|
        (IdeleGroup.groupCohomologyTwoIso_hom_apply K L _).trans <|
          (finsum_congr fun v => congrArg _ (congrFun hxy v)).trans
            (IdeleGroup.groupCohomologyTwoIso_hom_apply K L _).symm

end IsGlobalField
