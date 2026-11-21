/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Cohomology.H2Order

/-!
# The idèlic invariant map

For a finite Galois extension `L / K` of global fields of degree `n`, the idèlic invariant map
`inv_{L/K} : H²(G, J_L) → (1/n)ℤ/ℤ` is the (finite) sum of the local invariants of the local
components, `c ↦ ∑_v inv_v(c_v)` (NSW (8.1.10)). It is compatible with inflation, restriction and
corestriction, and surjective for cyclic `L / K` (NSW (8.1.15), first part).

## Main definitions

* `IsGlobalField.IdeleGroup.inv`: `inv_{L/K} : H²(G, J_L) →+ (1/n)ℤ/ℤ`.

## Main statements

* `IsGlobalField.IdeleGroup.inv_inf`, `IsGlobalField.IdeleGroup.inv_res`,
  `IsGlobalField.IdeleGroup.inv_cor`: NSW (8.1.10).
* `IsGlobalField.IdeleGroup.inv_surjective_of_isCyclic`.

## Implementation notes

This file formalises the nodes `def:sum-local-inv`, `thm:sum-local-inv-inf-res` and
`thm:sum-local-inv-surjective` of blueprint chapter `chap:invariant-map`. The local invariant
`inv_v(c_v) ∈ (1/n_v)ℤ/ℤ` is included in `(1/n)ℤ/ℤ` by CFT_clean's `ClassFieldTheory.cyclicIncl`
(`n_v ∣ n`); local components are taken at the chosen places `IsGlobalField.Place.over L v`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.10), (8.1.15)

## Tags

invariant map, idèle group, local invariants, inflation, restriction, corestriction
-/

@[expose] public noncomputable section

open CategoryTheory ClassFieldTheory

namespace IsGlobalField.IdeleGroup

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The **idèlic invariant map** `inv_{L/K} : H²(G, J_L) →+ (1/n)ℤ/ℤ`, `c ↦ ∑_v inv_v(c_v)` (a
finite sum), each `inv_v(c_v) ∈ (1/n_v)ℤ/ℤ` included into `(1/n)ℤ/ℤ` by
`ClassFieldTheory.cyclicIncl`. (NSW (8.1.10).) -/
-- blueprint: def:sum-local-inv
def inv [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] :
    groupCohomology (galRep K L) 2 →+ cyclicTarget (Module.finrank K L) where
  toFun c := ∑ᶠ v : Place K,
    cyclicIncl (sorry : Module.finrank v.completion (Place.over L v).completion ∣
        Module.finrank K L) Module.finrank_pos.ne'
      (Place.inv v (Place.over L v) ((localComponent K L v (Place.over L v)).hom c))
  map_zero' := sorry
  map_add' := sorry

/-- **The idèlic invariant map and inflation**: `inv_{L'/K} ∘ inf = inv_{L/K}` in `ℚ/ℤ` for
`K ⊆ L ⊆ L'` with `L / K`, `L' / K` Galois. (NSW (8.1.10).) -/
-- blueprint: thm:sum-local-inv-inf-res
theorem inv_inf {L' : Type} [Field L'] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K L']
    [IsGalois K L'] [FiniteDimensional L L'] (c : groupCohomology (galRep K L) 2) :
    (inv K L' ((galoisMap K K L L' 2).hom c) : QModZ) = (inv K L c : QModZ) :=
  sorry

/-- **The idèlic invariant map and restriction**: `inv_{L/K'} ∘ res = [K' : K] · inv_{L/K}` for
`K ⊆ K' ⊆ L`. (NSW (8.1.10).) -/
-- blueprint: thm:sum-local-inv-inf-res
theorem inv_res {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L]
    [IsGlobalField K] [IsGlobalField K'] [FiniteDimensional K K'] [FiniteDimensional K L]
    [IsGalois K L] [FiniteDimensional K' L] [IsGalois K' L] (c : groupCohomology (galRep K L) 2) :
    (inv K' L ((galoisMap K K' L L 2).hom c) : QModZ) =
      Module.finrank K K' • (inv K L c : QModZ) :=
  sorry

/-- **The idèlic invariant map and corestriction**: `inv_{L/K} ∘ cor = inv_{L/K'}` for
`K ⊆ K' ⊆ L`. (NSW (8.1.10).) -/
-- blueprint: thm:sum-local-inv-inf-res
theorem inv_cor {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L]
    [IsGlobalField K] [IsGlobalField K'] [FiniteDimensional K K'] [FiniteDimensional K L]
    [IsGalois K L] [FiniteDimensional K' L] [IsGalois K' L]
    (c : groupCohomology (galRep K' L) 2) :
    (inv K L ((cor K L K').hom c) : QModZ) = (inv K' L c : QModZ) :=
  sorry

/-- **Surjectivity of the idèlic invariant map for cyclic extensions**: for `L / K` cyclic,
`inv_{L/K} : H²(G, J_L) → (1/n)ℤ/ℤ` is surjective (some place is inert, by the first inequality).
(NSW (8.1.15), first part.) -/
-- blueprint: thm:sum-local-inv-surjective
theorem inv_surjective_of_isCyclic [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] : Function.Surjective (inv K L) :=
  sorry

end IsGlobalField.IdeleGroup
