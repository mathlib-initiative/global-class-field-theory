/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.LocalFieldAtPlace
public import LocalClassFieldTheory.TateDuality.AbsoluteGaloisGroupDuality
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# The restricted product of local cohomology groups

For a global field `K`, a topological `G_K = Aut(K̄/K)`-module `A` and a degree `i`, this file
defines the group `P^i(K, A)` in which the global Poitou–Tate sequence lives: the restricted
product, over all places `v` of `K`, of the local cohomology groups `H^i(K_v, A)` with respect to
the unramified subgroups (Neukirch–Schmidt–Wingberg VIII §6).

For each place `v`, the completion `K_v` has absolute Galois group `G_{K_v}` and the embedding
`K → K_v` induces `G_{K_v} → G_K` (`Field.absoluteGaloisGroup.map`); restricting `A` along it gives
the local module `localRestriction A v`, whose continuous cohomology receives the localisation map
at `v` and into which `ContinuousCohomology.tateShafarevich` is the intersection of the kernels.

## Main definitions

* `ContinuousCohomology.localRestriction`: the restriction of `A` to the decomposition group at `v`.
* `ContinuousCohomology.unramifiedSubgroup`: the unramified classes `H^i_{nr}(K_v, A)`.
* `ContinuousCohomology.restrictedLocalCohomology`: the restricted product `P^i(K, A)`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §6
-/

@[expose] public noncomputable section

open CategoryTheory IsGlobalField
open scoped RestrictedProduct

namespace ContinuousCohomology

variable {K : Type} [Field K] [IsGlobalField K]

/-- The restriction of a topological `G_K`-module `A` to the decomposition group at a place `v`:
the `Aut(K̄_v/K_v)`-module obtained by restricting the action along the continuous homomorphism
`G_{K_v} → G_K` induced by `K → K_v` (`Field.absoluteGaloisGroup.map`). These are exactly the
modules whose continuous cohomology receives the localisation maps defining
`ContinuousCohomology.tateShafarevich Place.completion A i`. -/
abbrev localRestriction (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (v : Place K) :
    TopRep ℤ (Field.absoluteGaloisGroup v.completion) :=
  TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K v.completion) :
    Field.absoluteGaloisGroup v.completion →* Field.absoluteGaloisGroup K) A

/-- The subgroup `H^i_{nr}(K_v, A) ≤ H^i(K_v, A)` of **unramified classes** at a place `v`: the
image of the inflation from the cohomology of the unramified quotient, with respect to which the
restricted product `P^i(K, A)` is taken (Neukirch–Schmidt–Wingberg VIII §6). -/
-- blueprint: def:pt-unramified-subgroup
def unramifiedSubgroup (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (i : ℕ) (v : Place K) :
    AddSubgroup (continuousCohomology i (localRestriction A v)) :=
  sorry

/-- The **restricted product** `P^i(K, A) = ∏'_v H^i(K_v, A)` of the local cohomology groups at all
places `v` of `K`, taken with respect to the unramified subgroups `unramifiedSubgroup A i v` along
the cofinite filter: a tuple `(x_v)_v` with `x_v ∈ H^i(K_v, A)` and `x_v` unramified for almost all
`v`. It carries the restricted-product topology and `AddCommGroup` structure of Mathlib's
`RestrictedProduct`, and houses the middle term of the global Poitou–Tate sequence
(Neukirch–Schmidt–Wingberg VIII §6). -/
-- blueprint: def:pt-restricted-product
abbrev restrictedLocalCohomology (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (i : ℕ) : Type :=
  Πʳ v : Place K, [continuousCohomology i (localRestriction A v), unramifiedSubgroup A i v]

end ContinuousCohomology
