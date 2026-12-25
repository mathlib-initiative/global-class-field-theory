/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.PoitouTate.GlobalPairing
public import Mathlib.Topology.Algebra.PontryaginDual

/-!
# The global Poitou–Tate exact sequence

For a global field `K`, a finite discrete `G_K`-module `A` with Cartier dual
`A' = cartierDualSha`, and `0 ≤ i ≤ 2`, the global Tate pairing of
`GlobalClassFieldTheory.PoitouTate.GlobalPairing` has, as its adjoint, a map
`P^i(K, A) → H^{2-i}(G_K, A')^∨` into the Pontryagin dual. The nine-term **Poitou–Tate sequence**
(Neukirch–Schmidt–Wingberg VIII §6) is assembled as the three exact duality rows
`H^i(G_K, A) → P^i(K, A) → H^{2-i}(G_K, A')^∨`.

## Main definitions

* `ContinuousCohomology.poitouTateDualityMap`: the adjoint `P^i(K, A) → H^{2-i}(G_K, A')^∨`.
* `ContinuousCohomology.poitouTateRow`: the duality row as a `ShortComplex (ModuleCat ℤ)`.

## Main statements

* `ContinuousCohomology.poitouTateRow_exact`: exactness of each duality row (nine-term sequence).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §6
-/

@[expose] public noncomputable section

open CategoryTheory IsGlobalField LocalField

namespace ContinuousCohomology

variable {K : Type} [Field K] [IsGlobalField K]

/-- The **Poitou–Tate duality map** `P^i(K, A) → H^{2-i}(G_K, A')^∨`, the adjoint of the global
Tate pairing into the Pontryagin dual of the dual-side cohomology
(`H^{2-i}(G_K, A')`, `A' = cartierDualSha K A`), presented as an additive group via `Additive`
(mirroring `IsGlobalField.tateNakayamaDuality`). -/
-- blueprint: def:pt-duality-map
def poitouTateDualityMap (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (i : ℕ) :
    restrictedLocalCohomology A i →+
      Additive (PontryaginDual
        (Multiplicative (continuousCohomology (2 - i) (cartierDualSha K A)))) :=
  sorry

/-- The **Poitou–Tate duality row** `H^i(G_K, A) → P^i(K, A) → H^{2-i}(G_K, A')^∨`, as a short
complex of `ℤ`-modules: the localisation map into the restricted product, followed by the duality
map into the Pontryagin dual of `H^{2-i}(G_K, A')` (`A' = cartierDualSha K A`). The three terms of
the nine-term Poitou–Tate sequence are these rows for `i = 0, 1, 2`
(Neukirch–Schmidt–Wingberg VIII §6). -/
-- blueprint: def:pt-row
def poitouTateRow (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (i : ℕ) (hi : i ≤ 2) :
    ShortComplex (ModuleCat ℤ) where
  X₁ := ModuleCat.of ℤ (continuousCohomology i A)
  X₂ := ModuleCat.of ℤ (restrictedLocalCohomology A i)
  X₃ := ModuleCat.of ℤ (Additive (PontryaginDual
    (Multiplicative (continuousCohomology (2 - i) (cartierDualSha K A)))))
  f := sorry
  g := sorry
  zero := sorry

/-- **The nine-term Poitou–Tate sequence**: each duality row
`H^i(G_K, A) → P^i(K, A) → H^{2-i}(G_K, A')^∨` is exact, `0 ≤ i ≤ 2`
(Neukirch–Schmidt–Wingberg VIII §6). -/
-- blueprint: thm:pt-nine-term
theorem poitouTateRow_exact (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (i : ℕ) (hi : i ≤ 2) :
    (poitouTateRow A i hi).Exact := by
  sorry

end ContinuousCohomology
