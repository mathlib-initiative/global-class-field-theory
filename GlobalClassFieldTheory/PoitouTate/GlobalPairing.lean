/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.PoitouTate.Localization

/-!
# The global Tate pairing

For a global field `K`, a finite discrete `G_K`-module `A` with Cartier dual `A' = cartierDualSha`,
and `0 ≤ i ≤ 2`, the **global Tate pairing**
`P^i(K, A') × P^{2-i}(K, A) → ℚ/ℤ`, `⟨(x_v), (y_v)⟩ = ∑_v ⟨x_v, y_v⟩_v`, is the (finite) sum over
all places of the local Tate pairings `LocalField.localTatePairingSha`
(Neukirch–Schmidt–Wingberg VIII §6). It is nondegenerate, place by place, from local Tate duality
(`LocalField.localTatePairingSha_res_perfect`).

## Main definitions

* `ContinuousCohomology.globalTatePairing`: the global Tate pairing.

## Main statements

* `ContinuousCohomology.globalTatePairing_perfect`: nondegeneracy of the global Tate pairing.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §6
-/

@[expose] public noncomputable section

open CategoryTheory IsGlobalField LocalField

namespace ContinuousCohomology

variable {K : Type} [Field K] [IsGlobalField K]

/-- The **global Tate pairing** `P^i(K, A') × P^{2-i}(K, A) → ℚ/ℤ`, the finite sum over all places
`v` of `K` of the local Tate pairings `⟨x_v, y_v⟩_v = LocalField.localTatePairingSha (K_v) …`
(Neukirch–Schmidt–Wingberg VIII §6). Here `A' = cartierDualSha K A` is the Cartier dual of `A`. -/
-- blueprint: def:pt-global-pairing
def globalTatePairing (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (i : ℕ) (hi : i ≤ 2) :
    restrictedLocalCohomology (cartierDualSha K A) i →+
      restrictedLocalCohomology A (2 - i) →+ ClassFieldTheory.QModZ :=
  sorry

/-- **Nondegeneracy of the global Tate pairing**: both adjoints of the global Tate pairing
`P^i(K, A') × P^{2-i}(K, A) → ℚ/ℤ` are bijective, assembled place by place from local Tate duality
(`LocalField.localTatePairingSha_res_perfect`), for `0 ≤ i ≤ 2`. -/
-- blueprint: thm:pt-global-pairing-perfect
theorem globalTatePairing_perfect (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (i : ℕ)
    (hi : i ≤ 2) :
    Function.Bijective (globalTatePairing A i hi) ∧
      Function.Bijective (globalTatePairing A i hi).flip := by
  sorry

end ContinuousCohomology
