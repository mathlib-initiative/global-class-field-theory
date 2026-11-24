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
* `finprod_fiberwise`, `finsum_fiberwise`: fibrewise products / sums of a finitely supported
  function (Mathlib-shaped).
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

NSW (8.1.10) is proved term by term from the local components (`thm:local-components-inf-res`:
`localComponent_inf`, `localComponent_res`, `localComponent_cor`, and `inv_localComponent_eq`, the
independence of the chosen place `w ∣ v`) and the local identities (`Place.inv_inf`,
`Place.inv_res`). For restriction and corestriction the places `v'` of `K'` are grouped by their
restriction `v = v'|_K` (`finsum_fiberwise`, the `finsum` form of Mathlib's
`Finset.sum_fiberwise_of_maps_to`, upstream suggestion S73), and for restriction
`∑_{v' ∣ v} [K'_{v'} : K_v] = [K' : K]` (`Place.sum_localDegree_eq`).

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
`K ⊆ L ⊆ L'` with `L / K`, `L' / K` Galois. (NSW (8.1.10).)

Term by term (`coe_inv_apply`): at a place `v` of `K`, let `w = w'|_L` for the chosen place
`w' ∣ v` of `L'`. The local component of `inf c` at `w'` is the local inflation of `c_w`
(`localComponent_inf`, NSW (8.1.4)(i)), whose invariant is `inv_v(c_w)` (`Place.inv_inf`, the
local identity (7.1.4)), and `inv_v(c_w)` does not depend on the place `w ∣ v`
(`inv_localComponent_eq`). -/
-- blueprint: thm:sum-local-inv-inf-res
theorem inv_inf {L' : Type} [Field L'] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K L']
    [IsGalois K L'] [FiniteDimensional L L'] (c : groupCohomology (galRep K L) 2) :
    (inv K L' ((galoisMap K K L L' 2).hom c) : QModZ) = (inv K L c : QModZ) := by
  rw [coe_inv_apply, coe_inv_apply]
  refine finsum_congr fun v ↦ ?_
  -- the place `w = w'|_L` below the chosen place `w' ∣ v` of `L'`
  let w := (Place.over L' v).comap L
  have : w.LiesOver v := ⟨(Place.comap_comap _).trans Place.LiesOver.comap_eq⟩
  rw [localComponent_inf K L v w (Place.over L' v) c, Place.inv_inf v w (Place.over L' v)]
  exact inv_localComponent_eq v (Place.over L v) w c

/-- **Fibrewise products of a finitely supported function**: for `g : α → β` and `f : α → M` with
finite multiplicative support, `∏ᶠ b, ∏ᶠ (a) (_ : g a = b), f a = ∏ᶠ a, f a`. On the finset of the
support both sides are `Finset` products (`finprod_eq_prod`, `finprod_cond_eq_prod_of_cond_iff`),
only the fibres over its image being nontrivial
(`Finset.mulSupport_of_fiberwise_prod_subset_image`), and `Finset.prod_fiberwise_of_maps_to`
applies. (Not in NSW; the `finprod` form of Mathlib's `Finset.prod_fiberwise_of_maps_to`, used to
group the places of `K'` by their restriction to `K`.) -/
-- blueprint: thm:sum-local-inv-inf-res
@[to_additive /-- **Fibrewise sums of a finitely supported function**: for `g : α → β` and
`f : α → M` with finite support, `∑ᶠ b, ∑ᶠ (a) (_ : g a = b), f a = ∑ᶠ a, f a`. (Not in NSW; the
`finsum` form of Mathlib's `Finset.sum_fiberwise_of_maps_to`.) -/]
theorem _root_.finprod_fiberwise {α β M : Type*} [CommMonoid M] (g : α → β) {f : α → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ (b : β) (a : α) (_ : g a = b), f a = ∏ᶠ a, f a := by
  classical
  have h₁ (b : β) : ∏ᶠ (a : α) (_ : g a = b), f a = ∏ a ∈ hf.toFinset with g a = b, f a :=
    finprod_cond_eq_prod_of_cond_iff f fun {a} ha ↦ by
      rw [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨hf.mem_toFinset.2 ha, h⟩, And.right⟩
  simp_rw [h₁]
  rw [finprod_eq_prod_of_mulSupport_subset _
      (hf.toFinset.mulSupport_of_fiberwise_prod_subset_image f g),
    Finset.prod_fiberwise_of_maps_to (fun a ha ↦ Finset.mem_image_of_mem g ha),
    finprod_eq_prod f hf]

/-- **The idèlic invariant map and restriction**: `inv_{L/K'} ∘ res = [K' : K] · inv_{L/K}` for
`K ⊆ K' ⊆ L`. (NSW (8.1.10).)

Term by term (`coe_inv_apply`): at a place `v'` of `K'` over `v`, the chosen place `w ∣ v'` lies
over `v`; the local component of `res c` at `w` is the local restriction of `c_w`
(`localComponent_res`, NSW (8.1.4)(ii)), whose invariant is `[K'_{v'} : K_v] · inv_v(c_w)`
(`Place.inv_res`, the local identity (7.1.4)), and `inv_v(c_w)` does not depend on the place
`w ∣ v` (`inv_localComponent_eq`). Grouping the places `v'` by `v = v'|_K` (`finsum_fiberwise`;
finitely many `v'` lie over each `v`, `Place.finite_comap_eq`),
`∑_{v' ∣ v} [K'_{v'} : K_v] = [K' : K]` (`Place.sum_localDegree_eq`). -/
-- blueprint: thm:sum-local-inv-inf-res
theorem inv_res {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L]
    [IsGlobalField K] [IsGlobalField K'] [FiniteDimensional K K'] [FiniteDimensional K L]
    [IsGalois K L] [FiniteDimensional K' L] [IsGalois K' L] (c : groupCohomology (galRep K L) 2) :
    (inv K' L ((galoisMap K K' L L 2).hom c) : QModZ) =
      Module.finrank K K' • (inv K L c : QModZ) := by
  -- `F v = inv_v(c_v)` at the chosen place over `v`, finitely supported
  set F : Place K → QModZ := fun v ↦
    (Place.inv v (Place.over L v) ((localComponent K L v (Place.over L v)).hom c) : QModZ) with hF
  have hFfin : F.support.Finite := (finite_setOf_localComponent_ne_zero K L c).subset
    fun v hv h ↦ hv (by rw [hF]; dsimp only; rw [h, map_zero, ZeroMemClass.coe_zero])
  -- the term of `v'` is `[K'_{v'} : K_v] • F v` for `v = v'|_K`
  have hterm (v' : Place K') :
      (Place.inv v' (Place.over L v')
        ((localComponent K' L v' (Place.over L v')).hom ((galoisMap K K' L L 2).hom c)) : QModZ) =
        v'.localDegree K • F (v'.comap K) := by
    have : (Place.over L v').LiesOver (v'.comap K) :=
      ⟨(Place.comap_comap (L := K') _).symm.trans (congrArg _ Place.LiesOver.comap_eq)⟩
    rw [localComponent_res K L (v'.comap K) v' (Place.over L v') c,
      Place.inv_res (v'.comap K) v' (Place.over L v'),
      inv_localComponent_eq (v'.comap K) (Place.over L (v'.comap K)) (Place.over L v') c,
      Place.localDegree_eq_finrank v' (v'.comap K)]
  rw [coe_inv_apply, coe_inv_apply, finsum_congr hterm]
  -- group the places `v'` of `K'` by `v = v'|_K`: `∑_{v' ∣ v} [K'_{v'} : K_v] = [K' : K]`
  have hfib (v : Place K) : ∑ᶠ (v' : Place K') (_ : v'.comap K = v),
      v'.localDegree K • F (v'.comap K) = Module.finrank K K' • F v := by
    have hT := Place.finite_comap_eq (L := K') v
    rw [← Place.sum_localDegree_eq (L := K') v,
      finsum_cond_eq_sum_of_cond_iff _ (p := (Place.comap K · = v)) (t := hT.toFinset)
        fun {_} _ ↦ hT.mem_toFinset.symm,
      finsum_cond_eq_sum_of_cond_iff _ (p := (Place.comap K · = v)) (t := hT.toFinset)
        fun {_} _ ↦ hT.mem_toFinset.symm,
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun v' hv' ↦ by rw [(hT.mem_toFinset.1 hv' : v'.comap K = v)]
  have hsupp : (Function.support fun v' : Place K' ↦ v'.localDegree K • F (v'.comap K)).Finite :=
    (hFfin.preimage' fun v _ ↦ Place.finite_comap_eq v).subset fun v' hv' h ↦
      hv' (by dsimp only; rw [h, smul_zero])
  rw [← finsum_fiberwise (Place.comap K) hsupp, finsum_congr hfib, smul_finsum' _ hFfin]

/-- **The idèlic invariant map and corestriction**: `inv_{L/K} ∘ cor = inv_{L/K'}` for
`K ⊆ K' ⊆ L`. (NSW (8.1.10).)

Term by term (`coe_inv_apply`): the invariant of the local component of `cor c` at a place `v` of
`K` is the sum of the invariants of the local components of `c` at the places `v' ∣ v` of `K'`
(`localComponent_cor`: NSW (8.1.4)(iii) combined with the local identity `inv ∘ cor = inv`,
(7.1.4)), and grouping the places of `K'` by their restriction to `K` gives the sum over all places
of `K'` (`finsum_fiberwise`; the local components of `c` vanish at almost all places,
`finite_setOf_localComponent_ne_zero`). -/
-- blueprint: thm:sum-local-inv-inf-res
theorem inv_cor {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L]
    [IsGlobalField K] [IsGlobalField K'] [FiniteDimensional K K'] [FiniteDimensional K L]
    [IsGalois K L] [FiniteDimensional K' L] [IsGalois K' L]
    (c : groupCohomology (galRep K' L) 2) :
    (inv K L ((cor K L K').hom c) : QModZ) = (inv K' L c : QModZ) := by
  rw [coe_inv_apply, coe_inv_apply]
  refine (finsum_congr fun v ↦ localComponent_cor K L v (Place.over L v) c).trans
    (finsum_fiberwise (Place.comap K) ((finite_setOf_localComponent_ne_zero K' L c).subset ?_))
  intro v' hv' h
  have h' : localComponent K' L v' (Place.over L v') c = 0 := h
  exact hv' (by dsimp only; rw [h', map_zero, ZeroMemClass.coe_zero])

/-- **Surjectivity of the idèlic invariant map for cyclic extensions**: for `L / K` cyclic,
`inv_{L/K} : H²(G, J_L) → (1/n)ℤ/ℤ` is surjective (some place is inert, by the first inequality).
(NSW (8.1.15), first part.) -/
-- blueprint: thm:sum-local-inv-surjective
theorem inv_surjective_of_isCyclic [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] : Function.Surjective (inv K L) :=
  sorry

end IsGlobalField.IdeleGroup
