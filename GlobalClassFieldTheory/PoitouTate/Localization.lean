/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.PoitouTate.RestrictedProduct

/-!
# The global localisation map

For a global field `K` and a topological `G_K`-module `A`, the **localisation map**
`loc^i : H^i(G_K, A) → P^i(K, A)` assembles the per-place localisation maps
`H^i(G_K, A) → H^i(K_v, A)` (Neukirch–Schmidt–Wingberg VIII §6). Its kernel is the global
Tate–Shafarevich group `Ш^i(K, A) = ContinuousCohomology.tateShafarevich Place.completion A i`.

## Main definitions

* `ContinuousCohomology.localizationCochain`: the localisation map `H^i(G_K, A) → P^i(K, A)`.

## Main statements

* `ContinuousCohomology.tateShafarevich_eq_ker_localizationCochain`: `Ш^i(K, A)` is the kernel of
  the localisation map.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §6
-/

@[expose] public noncomputable section

open CategoryTheory IsGlobalField

namespace ContinuousCohomology

variable {K : Type} [Field K] [IsGlobalField K]

/-- The **global localisation map** `loc^i : H^i(G_K, A) → P^i(K, A)`, assembling the per-place
localisation maps `H^i(G_K, A) → H^i(K_v, A)` induced by the restriction
`ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K v.completion)) (𝟙 _) i` into
the restricted product. Its kernel is the global Tate–Shafarevich group
(`ContinuousCohomology.tateShafarevich_eq_ker_localizationCochain`). -/
-- blueprint: def:pt-localization-map
def localizationCochain (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (i : ℕ) :
    continuousCohomology i A →+ restrictedLocalCohomology A i :=
  sorry

/-- The **global Tate–Shafarevich group is the kernel of the localisation map**: the intersection
of the kernels of the per-place localisation maps `H^i(G_K, A) → H^i(K_v, A)`
(`ContinuousCohomology.tateShafarevich`, Neukirch–Schmidt–Wingberg Definition 8.6.2) is exactly the
kernel of the assembled localisation map `loc^i` into the restricted product `P^i(K, A)`. -/
-- blueprint: thm:pt-sha-eq-ker
theorem tateShafarevich_eq_ker_localizationCochain (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    (i : ℕ) :
    tateShafarevich (Place.completion (K := K)) A i = (localizationCochain A i).ker :=
  sorry

end ContinuousCohomology
