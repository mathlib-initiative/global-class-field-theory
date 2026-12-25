/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.PoitouTate.ExactSequence

/-!
# Duality and finiteness of the global Tate–Shafarevich group

For a global field `K` and a finite discrete `G_K`-module `A` with Cartier dual
`A' = cartierDualSha`, the global Poitou–Tate theorem gives a perfect duality
`Ш²(K, A') ≅ Ш¹(K, A)^∨` between the second Tate–Shafarevich group of the dual and the Pontryagin
dual of the first Tate–Shafarevich group of `A` (Neukirch–Schmidt–Wingberg VIII §6, theorem T2),
and the Tate–Shafarevich groups are finite.

## Main statements

* `ContinuousCohomology.tateShafarevichDuality`: `Ш²(K, A') ≅ Ш¹(K, A)^∨`.
* `ContinuousCohomology.finite_tateShafarevich`: `Ш^i(K, A)` is finite.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §6
-/

@[expose] public noncomputable section

open CategoryTheory IsGlobalField LocalField

namespace ContinuousCohomology

variable {K : Type} [Field K] [IsGlobalField K]

/-- **Tate–Shafarevich duality** (Neukirch–Schmidt–Wingberg VIII §6, T2): for a finite discrete
`G_K`-module `A` with Cartier dual `A' = cartierDualSha K A`, the second Tate–Shafarevich group of
the dual is isomorphic to the Pontryagin dual of the first Tate–Shafarevich group of `A`,
`Ш²(K, A') ≅ Ш¹(K, A)^∨` (the Pontryagin dual presented additively via `Additive`). -/
-- blueprint: thm:pt-sha-duality
def tateShafarevichDuality (A : TopRep ℤ (Field.absoluteGaloisGroup K)) :
    tateShafarevich (Place.completion (K := K)) (cartierDualSha K A) 2 ≃+
      Additive (PontryaginDual
        (Multiplicative (tateShafarevich (Place.completion (K := K)) A 1))) :=
  sorry

/-- **The global Tate–Shafarevich group is finite** (Neukirch–Schmidt–Wingberg VIII §6): for a
finite discrete `G_K`-module `A`, `Ш^i(K, A)` is finite in every degree `i`. -/
-- blueprint: thm:pt-sha-finite
theorem finite_tateShafarevich (A : TopRep ℤ (Field.absoluteGaloisGroup K)) [Finite A]
    (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) :
    Finite (tateShafarevich (Place.completion (K := K)) A i) := by
  sorry

end ContinuousCohomology
