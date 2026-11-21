/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.InvariantMap.Reciprocity

/-!
# The global invariant map

For a cyclic extension `L / K` of global fields, `0 → H²(G, Lˣ) → H²(G, J_L) → H²(G, C_L) → 0` is
exact and the idèlic invariant map, which kills the global Brauer classes and is onto, induces
`inv_{L/K} : H²(G, C_L) ≃+ (1/n)ℤ/ℤ` (NSW (8.1.15)). For a general finite Galois `L / K` the map
`H²(G, J_L) → H²(G, C_L)` need not be onto (NSW, before (8.1.20)); following NSW (8.1.20)–(8.1.21),
`inv_{L/K}` is transported from a cyclic extension `M / K` of the same degree, the inflations of
`H²(L|K)` and `H²(M|K)` to a common `H²(N|K)` coinciding.

## Main definitions

* `IsGlobalField.IdeleClassGroup.invOfIsCyclic`: the invariant map of a cyclic layer.
* `IsGlobalField.IdeleClassGroup.inv`: `inv_{L/K} : H²(G, C_L) ≃+ (1/n)ℤ/ℤ`.

## Main statements

* `IsGlobalField.IdeleClassGroup.invOfIsCyclic_map_ideles`: `invOfIsCyclic` is induced by the
  idèlic invariant map.
* `IsGlobalField.IdeleClassGroup.range_inflation_eq_of_isCyclic`: NSW (8.1.20).
* `IsGlobalField.IdeleClassGroup.natCard_groupCohomology_two`,
  `IsGlobalField.IdeleClassGroup.inv_eq_invOfIsCyclic`,
  `IsGlobalField.IdeleClassGroup.inv_map_ideles`: NSW (8.1.21).

## Implementation notes

This file formalises the nodes `def:global-inv-cyclic`, `thm:h2-cyclic-comparison`,
`def:global-inv` and `thm:global-inv-iso` of blueprint chapter `chap:invariant-map`. Deviation from
the spec brief (`rem:lean-conventions`, I): `inv_{L/K}` is not induced from the idèles for
non-cyclic `L / K`. Both invariant maps are `sorry`-valued: `invOfIsCyclic` is pinned by
`invOfIsCyclic_map_ideles` (`H²(G, J_L) → H²(G, C_L)` is onto for cyclic `L / K`), and `inv` by
`inv_eq_invOfIsCyclic` together with the inflation compatibility
`IsGlobalField.IdeleClassGroup.inv_inf` and `range_inflation_eq_of_isCyclic`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.15),
  (8.1.19)–(8.1.21)

## Tags

invariant map, idèle class group, second cohomology, cyclic extension
-/

@[expose] public noncomputable section

open CategoryTheory ClassFieldTheory

namespace IsGlobalField.IdeleClassGroup

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- **The invariant map of a cyclic layer**: for `L / K` cyclic, `inv_{L/K}` induces
`H²(G, C_L) ≃+ (1/n)ℤ/ℤ` (the idèlic invariant map kills `H²(G, Lˣ)`, is onto, and
`0 → H²(G, Lˣ) → H²(G, J_L) → H²(G, C_L) → 0` is exact as `H³(G, Lˣ) ≅ H¹(G, Lˣ) = 0`). Pinned by
`invOfIsCyclic_map_ideles`. (NSW (8.1.15) and the paragraph after (8.1.19).) -/
-- blueprint: def:global-inv-cyclic
def invOfIsCyclic [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic Gal(L/K)] :
    groupCohomology (galRep K L) 2 ≃+ cyclicTarget (Module.finrank K L) :=
  sorry

/-- The cyclic invariant map is induced by the idèlic invariant map:
`invOfIsCyclic(c̄) = inv_{L/K}(c)` for `c ∈ H²(G, J_L)`. -/
-- blueprint: def:global-inv-cyclic
theorem invOfIsCyclic_map_ideles [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] (c : groupCohomology (IdeleGroup.galRep K L) 2) :
    invOfIsCyclic K L
        (((groupCohomology.functor ℤ Gal(L/K) 2).map (shortComplex K L).g).hom c) =
      IdeleGroup.inv K L c :=
  sorry

/-- **Comparison with a cyclic layer of the same degree**: for `L / K` finite Galois of degree `n`,
`M / K` cyclic of degree `n` and `N ⊇ LM` finite Galois over `K`, the inflations of
`H²(Gal(L/K), C_L)` and `H²(Gal(M/K), C_M)` to `H²(Gal(N/K), C_N)` coincide. (NSW (8.1.20), proof of
the claim `H²(K|k) = H²(k_n|k)`.) -/
-- blueprint: thm:h2-cyclic-comparison
theorem range_inflation_eq_of_isCyclic {M N : Type} [Field M] [Field N] [Algebra K M]
    [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N]
    [IsGlobalField K] [IsGlobalField L] [IsGlobalField M] [IsGlobalField N]
    [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K M] [IsGalois K M]
    [IsCyclic Gal(M/K)] [FiniteDimensional K N] [IsGalois K N] [FiniteDimensional L N]
    [FiniteDimensional M N] (h : Module.finrank K L = Module.finrank K M) :
    LinearMap.range (galoisMap K K L N 2).hom = LinearMap.range (galoisMap K K M N 2).hom :=
  sorry

/-- **The global invariant map** `inv_{L/K} : H²(Gal(L/K), C_L) ≃+ (1/n)ℤ/ℤ`: for `x`, choose a
cyclic `M / K` of degree `n` and `y ∈ H²(M|K)` with the same inflation to `LM`, and put
`inv(x) = invOfIsCyclic(y)`; independent of the choices. (NSW (8.1.21). Deviation from the spec
brief: not induced from the idèles for non-cyclic `L / K`, `rem:lean-conventions`, I.) -/
-- blueprint: def:global-inv
def inv [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] :
    groupCohomology (galRep K L) 2 ≃+ cyclicTarget (Module.finrank K L) :=
  sorry

/-- **`H²(G, C_L)` is cyclic of order `[L : K]`**: `#H²(G, C_L) = [L : K]`. (NSW (8.1.21).) -/
-- blueprint: thm:global-inv-iso
theorem natCard_groupCohomology_two [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] :
    Nat.card (groupCohomology (galRep K L) 2) = Module.finrank K L :=
  sorry

/-- For `L / K` cyclic, `inv_{L/K}` is the cyclic invariant map. -/
-- blueprint: thm:global-inv-iso
theorem inv_eq_invOfIsCyclic [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] (x : groupCohomology (galRep K L) 2) :
    inv K L x = invOfIsCyclic K L x :=
  sorry

/-- `inv_{L/K}(c̄) = inv_{L/K}(c)` for the image `c̄ ∈ H²(G, C_L)` of `c ∈ H²(G, J_L)`. (NSW
(8.1.21) and the diagram after it.) -/
-- blueprint: thm:global-inv-iso
theorem inv_map_ideles [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (c : groupCohomology (IdeleGroup.galRep K L) 2) :
    inv K L (((groupCohomology.functor ℤ Gal(L/K) 2).map (shortComplex K L).g).hom c) =
      IdeleGroup.inv K L c :=
  sorry

end IsGlobalField.IdeleClassGroup
