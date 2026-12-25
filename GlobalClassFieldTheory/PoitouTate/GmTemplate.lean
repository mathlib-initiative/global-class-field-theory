/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.PoitouTate.ExactSequence
public import GlobalClassFieldTheory.InvariantMap.BrauerHasseNoether

/-!
# The 𝔾ₘ template: Poitou–Tate at `i = 2` and the Brauer group

The `i = 2` tier of the global Poitou–Tate sequence, for the multiplicative-group coefficients
`𝔾ₘ = K̄ˣ` (`Field.absoluteGaloisGroup.unitsRep`), is the Albert–Brauer–Hasse–Noether exact
sequence. This file records the group-world bridge from the continuous cohomology
`H²_cont(G_K, K̄ˣ)` to `IsGlobalField`'s profinite Brauer group
`Br K = ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2` (the global analogue of
the local seam's `LocalField.continuousCohomologyShaIso`), and the compatibility of the `i = 2`
Poitou–Tate duality row with `IsGlobalField.brauerGroup_exact`
(Neukirch–Schmidt–Wingberg VIII §6).

## Main definitions

* `ContinuousCohomology.globalBrauerShaIso`: `H²_cont(G_K, K̄ˣ) ≅ Br K`.

## Main statements

* `ContinuousCohomology.poitouTate_brauer_i2`: the `i = 2` 𝔾ₘ row recovers Brauer–Hasse–Noether.

## Implementation notes

`Field.absoluteGaloisGroup.unitsRep K` is a `Rep ℤ (absoluteGaloisGroup K)`, whereas
`continuousCohomology` consumes a `TopRep`; the faithful topological model of the discrete
`G_K`-module `K̄ˣ` (`Field.absoluteGaloisGroup.isDiscrete_unitsRep`) is
`ContinuousCohomology.discreteModel (Field.absoluteGaloisGroup.unitsRep K)`, used below.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §6
-/

@[expose] public noncomputable section

open CategoryTheory IsGlobalField

namespace ContinuousCohomology

/-- **The global 𝔾ₘ group-world bridge**: for a global field `K`, the continuous cohomology
`H²_cont(G_K, K̄ˣ)` of the multiplicative group is isomorphic to `IsGlobalField`'s profinite Brauer
group `Br K = ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2` (the global
analogue of the local seam's `LocalField.continuousCohomologyShaIso`). The 𝔾ₘ module `K̄ˣ` is taken
through its discrete topological model `discreteModel (Field.absoluteGaloisGroup.unitsRep K)`. -/
-- blueprint: def:pt-gm-brauer-bridge
def globalBrauerShaIso (K : Type) [Field K] [IsGlobalField K] :
    (forgetTopModuleCat ℤ).obj
        (continuousCohomology 2 (discreteModel (Field.absoluteGaloisGroup.unitsRep K))) ≅
      ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2 :=
  sorry

/-- **The `i = 2` Poitou–Tate row recovers Brauer–Hasse–Noether**: for a global field `K`, the
`i = 2` global Poitou–Tate row for the multiplicative coefficients `𝔾ₘ = K̄ˣ` is exact, and this
exactness is the Albert–Brauer–Hasse–Noether sequence `IsGlobalField.brauerGroup_exact`,
transported along the group-world bridge `globalBrauerShaIso`
(Neukirch–Schmidt–Wingberg VIII §6). -/
-- blueprint: thm:pt-gm-i2
theorem poitouTate_brauer_i2 (K : Type) [Field K] [IsGlobalField K] :
    (poitouTateRow (discreteModel (Field.absoluteGaloisGroup.unitsRep K)) 2
      (le_refl 2)).Exact := by
  -- the i = 2 row for 𝔾ₘ, bridged to `Br K` by `globalBrauerShaIso`, is the
  -- Albert–Brauer–Hasse–Noether exact sequence `IsGlobalField.brauerGroup_exact`
  have _bridge := globalBrauerShaIso K
  have _bhn := IsGlobalField.brauerGroup_exact K
  sorry

end ContinuousCohomology
