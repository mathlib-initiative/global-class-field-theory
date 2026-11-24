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
* `IsGlobalField.Place.localDegree_comap_eq_one_of_decompositionGroup_le_fixingSubgroup`: a place
  whose decomposition group fixes a subextension splits in it.
* `IsGlobalField.Place.exists_pow_dvd_finrank_completion_of_isCyclic`: in a cyclic extension, every
  prime power `p ^ k ≠ 1` dividing `[L : K]` divides some local degree `[L_w : K_v]`.
* `IsGlobalField.IdeleGroup.exists_localComponent_eq_and_eq_zero`: a class of `H²(G, J_L)` with one
  prescribed local component and all others zero.
* `IsGlobalField.IdeleGroup.inv_surjective_of_isCyclic`: NSW (8.1.15), first part.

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

NSW (8.1.15) proves surjectivity for `[L : K]` a prime power, from a prime inert in the
subextension of degree `p` (which exists by the first inequality), and passes to general degrees by
(8.1.10). Here the first-inequality argument runs in `L` itself, one prime power `p ^ k ∣ n` at a
time (`Place.exists_pow_dvd_finrank_completion_of_isCyclic`): if `p ^ k` divided no local degree,
every decomposition group would lie in the subgroup of index `p` (`Gal(L/K)` is cyclic), so every
place would split in its fixed field `E`
(`Place.localDegree_comap_eq_one_of_decompositionGroup_le_fixingSubgroup`) and
`N_{E/K} C_E = C_K`. The local invariants are values of `inv_{L/K}`, at the classes supported at
one place (`exists_localComponent_eq_and_eq_zero`), so `1/p^k` is a value, and Bézout assembles the
prime powers into the generator `1/n` of `(1/n)ℤ/ℤ`; the inflation compatibility is not needed.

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

variable {K L} in
/-- **A place whose decomposition group fixes a subextension splits in it**: for `L / K` finite
Galois, a subextension `E` and a place `w` of `L` whose decomposition group `G_w` fixes `E`, the
local degree `[E_{w|_E} : K_v]` is `1` (`v = w|_K`). Every `τ ∈ Gal(L_w/K_v)` restricts to an
element of `G_w` (`Place.range_restrictGal`) and acts on `L ⊆ L_w` through it
(`Place.restrictGal_commutes`), so it fixes `E`; by continuity
(`Place.continuous_algEquiv_completion`) and density of `E` in `E_{w|_E}`
(`Place.denseRange_algebraMap`) it fixes the image of `E_{w|_E}` in `L_w`, which therefore lies in
`K_v` (`L_w / K_v` is Galois, `Place.isGalois_completion`); so `K_v → E_{w|_E}` is onto
(`Place.isScalarTower_completion`). (Used in the proof of NSW (8.1.15): a prime `𝔭` with
`G_𝔭 ⊆ G(K|K')` splits in `K'`. The form at every place of
`FinitePlace.localDegree_comap_eq_one_of_frobenius_mem_fixingSubgroup`, and the converse of
`FinitePlace.decompositionGroup_le_fixingSubgroup`.) -/
-- blueprint: thm:sum-local-inv-surjective
theorem _root_.IsGlobalField.Place.localDegree_comap_eq_one_of_decompositionGroup_le_fixingSubgroup
    [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (E : IntermediateField K L)
    (w : Place L) (h : Place.decompositionGroup K w ≤ E.fixingSubgroup) :
    (w.comap E).localDegree K = 1 := by
  rw [Place.localDegree_eq_finrank (w.comap E) (w.comap K)]
  -- `Gal(L_w/K_v)` restricts into `G_w`, which fixes `E`
  have hfix (τ : Gal(w.completion/(w.comap K).completion)) (z : L) (hz : z ∈ E) :
      τ (algebraMap L w.completion z) = algebraMap L w.completion z := by
    have hτ : Place.restrictGal (w.comap K) w τ ∈ E.fixingSubgroup :=
      h (Place.range_restrictGal (w.comap K) w ▸ ⟨τ, rfl⟩)
    rw [← Place.restrictGal_commutes (w.comap K) w τ z,
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ z hz]
  -- so `Gal(L_w/K_v)` fixes the image of `E_{w|_E}`, in which `E` is dense
  have hfix' (τ : Gal(w.completion/(w.comap K).completion)) (y : (w.comap E).completion) :
      τ (algebraMap (w.comap E).completion w.completion y) =
        algebraMap (w.comap E).completion w.completion y := by
    have hτ : Continuous τ := Place.continuous_algEquiv_completion (w.comap K) w τ
    refine congrFun ((Place.denseRange_algebraMap (w.comap E)).equalizer
      (hτ.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _) (funext fun z ↦ ?_)) y
    simp only [Function.comp_apply]
    rw [Place.algebraMap_completion_algebraMap (w.comap E) w z]
    exact hfix τ _ z.property
  -- hence lies in `K_v` (`L_w / K_v` is Galois), and `K_v → E_{w|_E}` is onto
  have hsurj : Function.Surjective
      (algebraMap (w.comap K).completion (w.comap E).completion) := by
    intro y
    obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
      (F := (w.comap K).completion) (E := w.completion) _).2 (hfix' · y)
    refine ⟨c, (algebraMap (w.comap E).completion w.completion).injective ?_⟩
    have := Place.isScalarTower_completion (w.comap K) (w.comap E) w
    rw [← IsScalarTower.algebraMap_apply, hc]
  exact Subalgebra.bot_eq_top_iff_finrank_eq_one.1
    (eq_top_iff.2 fun y _ ↦ Algebra.mem_bot.2 (hsurj y))

variable {K L} in
/-- **Places of large local degree in a cyclic extension**: for `L / K` cyclic and a prime power
`p ^ k ≠ 1` dividing `[L : K]`, some place `v` of `K` has `p ^ k ∣ [L_w : K_v]` at the chosen
place `w ∣ v`.

Let `H ≤ Gal(L/K)` be the subgroup of index `p` (`⟨g ^ p⟩` for a generator `g`,
`Subgroup.index_zpowers_zpow`) and `E = L^H`, cyclic over `K` and different from `K`. If
`p ^ k ∤ [L_w : K_v] = #G_w` (`Place.natCard_decompositionGroup`), then `p` divides the index of
`G_w`, as `#G_w · [G : G_w] = [L : K]`, so `G_w ≤ H` (`IsCyclic.subgroup_le_iff_index_dvd`), `v`
splits in `E` (`Place.localDegree_comap_eq_one_of_decompositionGroup_le_fixingSubgroup`) and every
unit of `K_v` is a local norm from `E` (`Algebra.range_unitsMap_norm_eq_top_of_finrank_eq_one`,
`Place.range_unitsMap_norm_eq`). If this happened at every place, every idèle of `K` would be a
norm (`IdeleGroup.mem_range_norm_iff_forall`), so `N_{E/K} C_E = C_K`, against the first
inequality (`IdeleClassGroup.range_norm_ne_top_of_isCyclic`). (NSW (8.1.15) proof, prime-power
case, where a prime of `k` inert in the subextension of degree `p` has `G_𝔭 = G`. Deviation:
`[L : K]` need not be a prime power.) -/
-- blueprint: thm:sum-local-inv-surjective
theorem _root_.IsGlobalField.Place.exists_pow_dvd_finrank_completion_of_isCyclic [IsGlobalField K]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] {p k : ℕ} (hp : p.Prime)
    (hk : k ≠ 0) (hpk : p ^ k ∣ Module.finrank K L) :
    ∃ v : Place K, p ^ k ∣ Module.finrank v.completion (Place.over L v).completion := by
  by_contra! h
  -- `H = ⟨g ^ p⟩` for a generator `g` of `Gal(L/K)` has index `p`
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  set H := Subgroup.zpowers (g ^ (p : ℤ))
  have hH : H.index = p := by
    rw [Subgroup.index_zpowers_zpow (eq_top_iff.2 fun x _ ↦ hg x),
      orderOf_eq_card_of_forall_mem_zpowers hg, IsGalois.card_aut_eq_finrank,
      Int.gcd_natCast_natCast]
    exact Nat.gcd_eq_left ((dvd_pow_self p hk).trans hpk)
  -- every decomposition group lies in `H`: `p` divides its index
  have hle (v : Place K) : Place.decompositionGroup K (Place.over L v) ≤ H := by
    rw [IsCyclic.subgroup_le_iff_index_dvd, hH]
    by_contra hpd
    refine h v ?_
    rw [← Place.natCard_decompositionGroup v]
    refine (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd)).dvd_of_dvd_mul_right
      ?_
    rw [Subgroup.card_mul_index, IsGalois.card_aut_eq_finrank]
    exact hpk
  -- the fixed field `E` of `H`: cyclic over `K`, and `E ≠ K`
  set E := IntermediateField.fixedField H
  have : IsGalois K E := IsGalois.of_fixedField_normal_subgroup H
  have : IsCyclic Gal(E/K) := (IsGalois.normalAutEquivQuotient H).isCyclic.1
    (isCyclic_of_surjective _ (QuotientGroup.mk'_surjective H))
  have : IsGlobalField E := IsGlobalField.of_finiteDimensional K E
  have hE1 : Module.finrank K E ≠ 1 := fun h1 ↦ hp.one_lt.ne' <| hH.symm.trans <|
    Subgroup.index_eq_one.2 <| (IntermediateField.fixingSubgroup_fixedField H).symm.trans <|
      (congrArg IntermediateField.fixingSubgroup (IntermediateField.finrank_eq_one_iff.1 h1)).trans
        IntermediateField.fixingSubgroup_bot
  -- every place of `K` splits in `E`, so `N_{E/K} C_E = C_K`
  refine IdeleClassGroup.range_norm_ne_top_of_isCyclic K E hE1 (eq_top_iff.2 fun c _ ↦ ?_)
  obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨β, hβ⟩ := (IdeleGroup.mem_range_norm_iff_forall K E α).2 fun v ↦ by
    set w := Place.over L v
    have : (w.comap E).LiesOver v := ⟨(Place.comap_comap _).trans Place.LiesOver.comap_eq⟩
    have hdeg := Place.localDegree_comap_eq_one_of_decompositionGroup_le_fixingSubgroup E w
      ((hle v).trans (IntermediateField.fixingSubgroup_fixedField H).ge)
    rw [Place.range_unitsMap_norm_eq v (Place.over E v) (w.comap E),
      Algebra.range_unitsMap_norm_eq_top_of_finrank_eq_one
        ((Place.localDegree_eq_finrank (w.comap E) v).symm.trans hdeg)]
    exact Subgroup.mem_top _
  exact ⟨QuotientGroup.mk β, by rw [IdeleClassGroup.norm, QuotientGroup.map_mk, hβ]⟩

variable {K L} in
open CategoryTheory.Limits in
/-- **A class of `H²(G, J_L)` with one prescribed local component**: for a place `v` of `K` and
`y ∈ H²(Gal(L_w/K_v), L_wˣ)` at the chosen place `w ∣ v`, some `c ∈ H²(G, J_L)` has `c_v = y` and
`c_u = 0` at every other place `u`: the preimage of `y` in the summand of `v` under
`H²(G, J_L) ≅ ⊕_v H²(Gal(L_w/K_v), L_wˣ)`, whose components are the local components
(`groupCohomologyTwoIso_hom_comp_π`). (NSW (8.1.2), used in the proof of (8.1.15).) -/
-- blueprint: thm:sum-local-inv-surjective
theorem exists_localComponent_eq_and_eq_zero [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (v : Place K)
    (y : groupCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) 2) :
    ∃ c : groupCohomology (galRep K L) 2, (localComponent K L v (Place.over L v)).hom c = y ∧
      ∀ u ≠ v, (localComponent K L u (Place.over L u)).hom c = 0 := by
  classical
  refine ⟨(groupCohomologyTwoIso K L).inv.hom ((Sigma.ι (fun u : Place K ↦ groupCohomology
    (Rep.ofAlgebraAutOnUnits u.completion (Place.over L u).completion) 2) v).hom y), ?_,
    fun u hu ↦ ?_⟩ <;>
  rw [← groupCohomologyTwoIso_hom_comp_π, ModuleCat.comp_apply, Iso.inv_hom_id_apply,
    ← ModuleCat.comp_apply]
  · rw [Sigma.ι_π_eq_id]
    rfl
  · rw [Sigma.ι_π_of_ne _ (Ne.symm hu)]
    rfl

/-- **Surjectivity of the idèlic invariant map for cyclic extensions**: for `L / K` cyclic,
`inv_{L/K} : H²(G, J_L) → (1/n)ℤ/ℤ` is surjective. (NSW (8.1.15), first part.)

Every local invariant `inv_v(y)` at a place `v` is a value of `inv_{L/K}`, at the class with local
component `y` at `v` and `0` at the other places (`exists_localComponent_eq_and_eq_zero`,
`coe_inv_apply`). For a prime power `p ^ k ∣ n`, `k ≠ 0`, some place `v` has `p ^ k ∣ [L_w : K_v]`
(`Place.exists_pow_dvd_finrank_completion_of_isCyclic`, by the first inequality), so `1/p^k`, an
element of `(1/[L_w : K_v])ℤ/ℤ`, is a value. The values form a subgroup, and `1/(ab) = s/b + t/a`
for coprime `a`, `b` with `as + bt = 1`, so `1/m` is a value for every `m ∣ n`, by induction on the
factorisation (`Nat.recOnPosPrimePosCoprime`); and `1/n` generates `(1/n)ℤ/ℤ`. (Deviation from
NSW, which proves the case of prime-power degree, with a prime inert in the subextension of degree
`p`, and passes to general `n` by the inflation compatibility (8.1.10): here the first-inequality
argument runs in `L` itself, one prime power at a time, and Bézout assembles the prime powers.) -/
-- blueprint: thm:sum-local-inv-surjective
theorem inv_surjective_of_isCyclic [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] : Function.Surjective (inv K L) := by
  have hn : Module.finrank K L ≠ 0 := Module.finrank_pos.ne'
  -- the values of `inv_{L/K}` in `ℚ/ℤ`
  set R := ((cyclicTarget (Module.finrank K L)).subtype.comp (inv K L)).range
  -- (1) the local invariants at a place `v` are values: at the class `c` with `c_v = y` and
  -- `c_u = 0` for `u ≠ v`
  have hloc (v : Place K) (x : cyclicTarget
      (Module.finrank v.completion (Place.over L v).completion)) : (x : QModZ) ∈ R := by
    obtain ⟨y, rfl⟩ := (Place.inv v (Place.over L v)).surjective x
    obtain ⟨c, hcv, hcu⟩ := exists_localComponent_eq_and_eq_zero v y
    refine ⟨c, ?_⟩
    rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, coe_inv_apply,
      finsum_eq_single _ v fun u hu ↦ by rw [hcu u hu, map_zero, ZeroMemClass.coe_zero], hcv]
  -- (2) `1/p^k` for the prime powers `p^k ∣ n`: a place of local degree divisible by `p^k`
  have hpow (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) (hpk : p ^ k ∣ Module.finrank K L) :
      cyclicGen (p ^ k) ∈ R := by
    obtain ⟨v, hv⟩ := Place.exists_pow_dvd_finrank_completion_of_isCyclic hp hk hpk
    exact hloc v ⟨cyclicGen (p ^ k), cyclicGen_mem_of_dvd hv Module.finrank_pos.ne'⟩
  -- (3) `1/m` for every divisor `m` of `n`: `1/(ab) = s/b + t/a` if `as + bt = 1`
  have hdiv (m : ℕ) : m ∣ Module.finrank K L → cyclicGen m ∈ R := by
    induction m using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp hk => exact hpow p k hp hk.ne'
    | zero => exact fun h ↦ absurd (Nat.eq_zero_of_zero_dvd h) hn
    | one => exact fun _ ↦ (cyclicGen_eq_zero_of_le_one le_rfl).symm ▸ zero_mem R
    | coprime a b ha hb hab iha ihb =>
      intro habn
      have h1 : (1 : ℚ) = a * a.gcdA b + b * a.gcdB b := by
        have h := Nat.gcd_eq_gcd_ab a b
        rw [hab.gcd_eq_one, Nat.cast_one] at h
        exact_mod_cast h
      have key : cyclicGen (a * b) = a.gcdA b • cyclicGen b + a.gcdB b • cyclicGen a := by
        have ha0 : (a : ℚ) ≠ 0 := by positivity
        have hb0 : (b : ℚ) ≠ 0 := by positivity
        rw [cyclicGen, cyclicGen, cyclicGen, qmod, qmod, qmod, ← map_zsmul, ← map_zsmul,
          ← map_add, zsmul_eq_mul, zsmul_eq_mul]
        congr 1
        push_cast
        field_simp
        linear_combination h1
      rw [key]
      exact add_mem (zsmul_mem (ihb ((Dvd.intro_left _ rfl).trans habn)) _)
        (zsmul_mem (iha ((Dvd.intro _ rfl).trans habn)) _)
  -- (4) `1/n` generates `(1/n)ℤ/ℤ`
  intro x
  obtain ⟨c, hc⟩ := hdiv _ dvd_rfl
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 x.property
  refine ⟨z • c, Subtype.ext ?_⟩
  rw [map_zsmul, AddSubgroup.coe_zsmul, ← hz]
  exact congrArg (z • ·) hc

end IsGlobalField.IdeleGroup
