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
components, `c ↦ ∑_v inv_v(c_v)` (NSW VIII §1, the definition before (8.1.10)). It is compatible
with inflation, restriction and corestriction (NSW (8.1.10)), and surjective for cyclic `L / K`
(NSW (8.1.15), first part).

## Main definitions

* `IsGlobalField.IdeleGroup.inv`: `inv_{L/K} : H²(G, J_L) →+ (1/n)ℤ/ℤ`.

## Main statements

* `IsGlobalField.Place.finrank_completion_dvd_finrank`: `[L_w : K_v] ∣ [L : K]`.
* `IsGlobalField.IdeleGroup.finite_setOf_localComponent_ne_zero`: `c_v = 0` at almost all `v`.
* `IsGlobalField.IdeleGroup.coe_inv_apply`: the value of `inv_{L/K}(c)` in `ℚ/ℤ` is
  `∑_v inv_v(c_v)`.
* `IsGlobalField.IdeleGroup.inv_inf`, `IsGlobalField.IdeleGroup.inv_res`,
  `IsGlobalField.IdeleGroup.inv_cor`: NSW (8.1.10).
* `IsGlobalField.IdeleGroup.inv_surjective_of_isCyclic`.

## Implementation notes

This file formalises the nodes `def:sum-local-inv`, `thm:sum-local-inv-inf-res` and
`thm:sum-local-inv-surjective` of blueprint chapter `chap:invariant-map`. The local invariant
`inv_v(c_v) ∈ (1/n_v)ℤ/ℤ` is included in `(1/n)ℤ/ℤ` by CFT_clean's `ClassFieldTheory.cyclicIncl`
(`n_v ∣ n` by Lagrange, restriction `Gal(L_w/K_v) → Gal(L/K)` being injective:
`Place.finrank_completion_dvd_finrank`); local components are taken at the chosen places
`IsGlobalField.Place.over L v`. The sum is finite because the local components of `c` are the
components of its image in the direct sum `⊕_v H²(Gal(L_w/K_v), L_wˣ)` (`groupCohomologyTwoIso`,
`finite_setOf_localComponent_ne_zero`), and a finitely supported sum of additive maps is additive
(`finsum_add_distrib`). Consumers read `inv_{L/K}` in `ℚ/ℤ` through `coe_inv_apply`, the sum of the
local invariants, without unfolding it.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., VIII §1,
  (8.1.10), (8.1.15)

## Tags

invariant map, idèle group, local invariants, inflation, restriction, corestriction
-/

@[expose] public noncomputable section

open CategoryTheory ClassFieldTheory

namespace IsGlobalField.IdeleGroup

variable (K L : Type) [Field K] [Field L] [Algebra K L]

variable {K L} in
/-- **Local degrees divide the global degree**: for `L / K` finite Galois and a place `w ∣ v`,
`[L_w : K_v] ∣ [L : K]`. `L_w / K_v` is Galois (`Place.isGalois_completion`), so
`[L_w : K_v] = #Gal(L_w/K_v)`, and restriction `Gal(L_w/K_v) → Gal(L/K)` is injective
(`Place.restrictGal_injective`), so `#Gal(L_w/K_v) ∣ #Gal(L/K) = [L : K]` (Lagrange). (NSW VIII §1
before (8.1.10): the decomposition groups `G_𝔭 = G(K_𝔭|k_𝔭)` are subgroups of `G = G(K|k)`, so
`inv_{K_𝔭|k_𝔭}` takes values in `(1/[K_𝔭:k_𝔭])ℤ/ℤ ⊆ (1/[K:k])ℤ/ℤ`.) -/
-- blueprint: def:sum-local-inv
theorem _root_.IsGlobalField.Place.finrank_completion_dvd_finrank [FiniteDimensional K L]
    [IsGalois K L] (v : Place K) (w : Place L) [w.LiesOver v] :
    Module.finrank v.completion w.completion ∣ Module.finrank K L := by
  rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank K L]
  exact Subgroup.card_dvd_of_injective _ (Place.restrictGal_injective v w)

/-- **The local components of a class have finite support**: for `c ∈ H²(G, J_L)`, `c_v = 0` at
almost all places `v` of `K`. The `c_v` are the components of the image of `c` in
`⊕_v H²(Gal(L_w/K_v), L_wˣ)` (`groupCohomologyTwoIso_hom_comp_π`), read on the direct sum
(`ModuleCat.coprodIsoDirectSum_inv_comp_π`), whose elements have finitely many nonzero components.
(NSW VIII §1 before (8.1.10): `H²(G, I_K) ≅ ⊕_𝔭 H²(G_𝔭, K_𝔭ˣ)`, so the sum
`∑_𝔭 inv_{K_𝔭|k_𝔭}(c_𝔭)` is finite.) -/
-- blueprint: def:sum-local-inv
theorem finite_setOf_localComponent_ne_zero [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (c : groupCohomology (galRep K L) 2) :
    {v : Place K | (localComponent K L v (Place.over L v)).hom c ≠ 0}.Finite := by
  classical
  -- the image of `c` in the coproduct, read as an element `d` of the direct sum
  obtain ⟨d, hd⟩ : ∃ d, (ModuleCat.coprodIsoDirectSum _).inv d =
      (groupCohomologyTwoIso K L).hom.hom c :=
    ⟨_, Iso.hom_inv_id_apply _ _⟩
  refine d.support.finite_toSet.subset fun v hv ↦ ?_
  rw [Set.mem_ofPred_eq, ← groupCohomologyTwoIso_hom_comp_π, ModuleCat.comp_apply, ← hd,
    ← ModuleCat.comp_apply, ModuleCat.coprodIsoDirectSum_inv_comp_π] at hv
  rwa [Finset.mem_coe, DFinsupp.mem_support_iff]

/-- The **idèlic invariant map** `inv_{L/K} : H²(G, J_L) →+ (1/n)ℤ/ℤ`, `c ↦ ∑_v inv_v(c_v)` (a
finite sum, `finite_setOf_localComponent_ne_zero`), each `inv_v(c_v) ∈ (1/n_v)ℤ/ℤ` included into
`(1/n)ℤ/ℤ` by `ClassFieldTheory.cyclicIncl` (`n_v ∣ n`, `Place.finrank_completion_dvd_finrank`),
the local components `c_v` taken at the chosen places `w = Place.over L v`. A finitely supported sum
of additive maps is additive. (NSW VIII §1, the definition before (8.1.10).) -/
-- blueprint: def:sum-local-inv
def inv [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] :
    groupCohomology (galRep K L) 2 →+ cyclicTarget (Module.finrank K L) where
  toFun c := ∑ᶠ v : Place K,
    cyclicIncl (Place.finrank_completion_dvd_finrank v (Place.over L v)) Module.finrank_pos.ne'
      (Place.inv v (Place.over L v) ((localComponent K L v (Place.over L v)).hom c))
  map_zero' := by simp only [map_zero, finsum_zero]
  map_add' c d := by
    simp only [map_add]
    refine finsum_add_distrib ((finite_setOf_localComponent_ne_zero K L c).subset ?_)
      ((finite_setOf_localComponent_ne_zero K L d).subset ?_) <;>
    exact fun v hv h ↦ hv (by simp only [h, map_zero])

/-- The idèlic invariant map, as a value in `ℚ/ℤ`, is the (finite) sum of the local invariants
`inv_v(c_v) ∈ ℚ/ℤ` of the local components at the chosen places `w ∣ v`: the inclusion of
`(1/n)ℤ/ℤ` into `ℚ/ℤ` is injective, so it commutes with `finsum`, and `cyclicIncl` does not change
the value in `ℚ/ℤ`. (NSW VIII §1, the definition before (8.1.10).) -/
-- blueprint: def:sum-local-inv
theorem coe_inv_apply [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (c : groupCohomology (galRep K L) 2) :
    (inv K L c : QModZ) = ∑ᶠ v : Place K,
      (Place.inv v (Place.over L v) ((localComponent K L v (Place.over L v)).hom c) : QModZ) :=
  (cyclicTarget (Module.finrank K L)).subtype.map_finsum_of_injective Subtype.val_injective _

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
