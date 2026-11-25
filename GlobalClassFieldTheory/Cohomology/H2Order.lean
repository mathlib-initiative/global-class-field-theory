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

* `IsGlobalField.IdeleClassGroup.natCard_groupCohomology_two_dvd`: `#H²(G, C_L) ∣ [L : K]`.
* `IsGlobalField.IdeleClassGroup.groupCohomologyTwo_exact`: the Brauer sequence of a finite layer.
* `IsGlobalField.groupCohomologyTwo_units_injective_localization`: the Hasse principle.

## Implementation notes

This file formalises the nodes `thm:h2-idele-class-dvd`, `def:brauer-ses` and
`thm:global-brauer-injects-local` of blueprint chapter `chap:h1-h2`. The localisation map
`H²(G, Lˣ) → ∏_v H²(Gal(L_w/K_v), L_wˣ)` is the composite of `H²(G, Lˣ) → H²(G, J_L)` with the local
components at the chosen places `IsGlobalField.Place.over L v` (it lands in the direct sum).

The Brauer sequence is read off Mathlib's long exact cohomology sequence of the idèle class
sequence `0 → Lˣ → J_L → C_L → 0` (`groupCohomology.mapShortComplex₁_exact`,
`groupCohomology.mapShortComplex₂_exact`), with `H¹(G, C_L) = 0` from
`IsGlobalField.IdeleClassGroup.isZero_groupCohomology_one`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.14), (8.1.15)
  proof, (8.1.17), (8.1.19)

## Tags

idèle class group, second cohomology, Brauer group, Hasse principle
-/

@[expose] public noncomputable section

open CategoryTheory

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- **`#H²(G, C_L)` divides the degree**: `#H²(Gal(L/K), C_L) ∣ [L : K]`. (NSW (8.1.19).) -/
-- blueprint: thm:h2-idele-class-dvd
theorem IdeleClassGroup.natCard_groupCohomology_two_dvd [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] :
    Nat.card (groupCohomology (IdeleClassGroup.galRep K L) 2) ∣ Module.finrank K L :=
  sorry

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
split everywhere locally is trivial. (NSW (8.1.17), injectivity.) -/
-- blueprint: thm:global-brauer-injects-local
theorem groupCohomologyTwo_units_injective_localization [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] :
    Function.Injective fun (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) (v : Place K) =>
      (IdeleGroup.localComponent K L v (Place.over L v)).hom
        (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom x) :=
  sorry

end IsGlobalField
