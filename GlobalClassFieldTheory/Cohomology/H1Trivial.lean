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

## Main statements

* `IsGlobalField.IdeleClassGroup.isZero_groupCohomology_one`: `H¹(G, C_L) = 0`.

## Implementation notes

This file formalises the nodes `thm:idele-class-quotient-invariants` and
`thm:h1-idele-class-trivial` of blueprint chapter `chap:h1-h2`. The bridge is stated for any group
isomorphism `e : H/N ≃* Gal(L^N/L^H)` compatible with restriction (there is exactly one), with the
algebra `L^H → L^N` given by the inclusion of fixed fields (as local-cft's
`SeparableClosure.fixedFieldAlgebra`); it is the analogue of local-cft's
`LocalField.natCard_H2_quotientToInvariants_units_of_isCyclic` (`rem:lean-conventions`, D).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.12)

## Tags

idèle class group, first cohomology, inflation–restriction, invariants
-/

@[expose] public noncomputable section

open CategoryTheory

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- **Invariants of idèle classes under a normal subgroup**: for subgroups `N ⊴ H ≤ Gal(L/K)` with
fixed fields `L^N ⊇ L^H`, the `H/N`-module `(C_L|_H)^N` is the idèle class group `C_{L^N}` as a
`Gal(L^N/L^H)`-module, restricted along the restriction isomorphism `e : H/N ≃* Gal(L^N/L^H)`.
(NSW VIII §1: `C_K = C^{G_K}`; the bridge of `rem:lean-conventions`, D.) -/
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
  sorry

/-- **`H¹` of the idèle class group vanishes**: `H¹(Gal(L/K), C_L) = 0` for every finite Galois
`L / K`. (NSW (8.1.12).) -/
-- blueprint: thm:h1-idele-class-trivial
theorem IdeleClassGroup.isZero_groupCohomology_one [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] :
    Limits.IsZero (groupCohomology (IdeleClassGroup.galRep K L) 1) :=
  sorry

end IsGlobalField
