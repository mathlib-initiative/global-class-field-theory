/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.InvariantMap.Basic
public import GlobalClassFieldTheory.Galois.AbsoluteGalois

/-!
# The Albert–Brauer–Hasse–Noether theorem and Hasse's norm theorem

For a finite Galois extension `L / K` of global fields of degree `n`,
`0 → H²(G, Lˣ) → ⊕_v H²(Gal(L_w/K_v), L_wˣ) → (1/n)ℤ/ℤ` is exact (onto for cyclic `L / K`), and in
the limit `0 → Br(K) → ⊕_v Br(K_v) → ℚ/ℤ → 0` is exact (NSW (8.1.16), (8.1.17)). For a cyclic
extension, an element of `Kˣ` which is a local norm everywhere is a global norm (Hasse).

## Main definitions

* `IsGlobalField.brauerShortComplex`: `H²(G, Lˣ) → ⊕_v H²(Gal(L_w/K_v), L_wˣ) → (1/n)ℤ/ℤ`.

## Main statements

* `IsGlobalField.brauerShortComplex_exact`, `IsGlobalField.brauerGroup_exact`:
  Albert–Brauer–Hasse–Noether.
* `IsGlobalField.IdeleGroup.mem_range_of_inv_eq_zero`: a class of `H²(G, J_L)` with vanishing sum of
  local invariants comes from `H²(G, Lˣ)` (NSW (8.1.16) on a finite layer); the cyclic case
  `IsGlobalField.IdeleGroup.mem_range_of_inv_eq_zero_of_isCyclic` (NSW (8.1.15)).
* `IsGlobalField.IdeleGroup.eq_of_forall_inv_localComponent_eq`,
  `IsGlobalField.IdeleGroup.exists_forall_inv_localComponent_eq`: a class of `H²(G, J_L)` is
  determined by its local invariants, and every finitely supported family of local invariants
  occurs.
* `IsGlobalField.IdeleGroup.exists_isCyclic_forall_localDegree_dvd`: a finite cyclic `M / K` whose
  local degrees are multiples of those of `L` on the support of a class of `H²(G, J_L)`.
* `IsGlobalField.IdeleGroup.groupCohomologyTwoIso_hom_comp_desc_apply`,
  `IsGlobalField.brauerShortComplex_g_groupCohomologyTwoIso_hom_apply`: maps out of
  `⊕_v H²(Gal(L_w/K_v), L_wˣ)` read on `H²(G, J_L)`; the second map of `brauerShortComplex` is the
  idèlic invariant map.
* `IsGlobalField.exists_norm_eq_of_forall_isLocalNorm`: Hasse's norm theorem; on the way
  `TateCohomology.mem_range_norm_of_isZero_tateCohomology_neg_one` (for `0 → A → B → C → 0` short
  exact with `Ĥ⁻¹(G, C) = 0`, an element of `A` whose image in `B` is a norm is a norm: the
  exactness of `Ĥ⁻¹(G, C) → Ĥ⁰(G, A) → Ĥ⁰(G, B)` at `Ĥ⁰(G, A)`, on elements) and
  `IsGlobalField.IdeleGroup.map_norm_eq_prod_automorphisms` (`N_{L/K} : J_L → J_K` followed by
  `J_K → J_L` is `α ↦ ∏_σ σ α`).

## Implementation notes

This file formalises the nodes `thm:abhn` and `thm:hasse-norm` of blueprint chapter
`chap:invariant-map`. `Br(K)` is
`ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2` (`rem:lean-conventions`, item
12); the local Brauer groups are identified with their images under
the local invariant maps (`ℚ/ℤ` at finite places, `(1/2)ℤ/ℤ` at real places, `0` at complex
places), and the localisation map `Br(K) → ⊕_v Br(K_v)` is pinned by its values on the finite
layers `H²(Gal(F_U/K), F_Uˣ)` (the local invariants of the local components).

On a finite layer the second map of `brauerShortComplex`, read on
`H²(G, J_L) ≅ ⊕_v H²(Gal(L_w/K_v), L_wˣ)`, is the idèlic invariant map `IdeleGroup.inv`, so the
sequence is a complex by the reciprocity law `IsGlobalField.inv_map_units_eq_zero`, injective by
the Brauer sequence (`IdeleClassGroup.groupCohomologyTwo_exact`) and onto for cyclic `L / K` by
`IdeleGroup.inv_surjective_of_isCyclic`. For exactness in the middle NSW passes to the limit
((8.1.16), from (8.1.15) by (8.1.14)(i) and (8.1.9)); here the argument runs in finite layers. For
cyclic `L / K` the cyclic invariant map `IdeleClassGroup.invOfIsCyclic` is injective on
`H²(G, C_L)`. In general a finite cyclic `M / K` with large local degrees (NSW (8.1.9),
`exists_isCyclic_forall_dvd_localDegree`) carries a class `d ∈ H²(Gal(M/K), J_M)` with the local
invariants of the given class `c`, global by the cyclic case, and the descent lemma
`IsGlobalField.exists_inv_eq_of_smul_inv_eq_zero` (the Hasse principle and inflation–restriction
for units in a compositum `N = LM`, as in NSW's proof of (8.1.14)(i)) brings it down to a class of
`H²(G, Lˣ)` with the local invariants of `c`, which is therefore `c`.

Hasse's norm theorem follows the blueprint sketch: the principal idèle of `a` is an idèlic norm
`N_{L/K} β` (`IdeleGroup.mem_range_norm_iff_forall`), so its class in `Ĥ⁰(G, Lˣ)` dies in
`Ĥ⁰(G, J_L)`, and `Ĥ⁻¹(G, C_L) = 0` (`IdeleClassGroup.isZero_tateCohomology_neg_one_of_isCyclic`)
makes `Ĥ⁰(G, Lˣ) → Ĥ⁰(G, J_L)` injective. The long exact sequence of Tate cohomology groups is not
formed: its exactness at `Ĥ⁰(G, A)` is proved on elements for every short exact sequence of
representations of a finite group, by the chase that defines the connecting map, through
CFT_clean's `Ĥ⁻¹(G, A) ≅ ker (N_G : A_G → A^G)` (`TateCohomology.tateCohomologyNegOneIsoKerNorm`).
This lemma is pure Tate-cohomology algebra, a candidate for CFT_clean's Tate API. The norm `N_G` of
`J_L` is identified with the idèlic norm by the corestriction formula
`IdeleGroup.norm_map_eq_prod_smul` for `K' = L`, as on idèle classes
(`IdeleClassGroup.map_norm_eq_prod_automorphisms`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.1), (8.1.2),
  (8.1.9), (8.1.14), (8.1.15), (8.1.16), (8.1.17); Chapter I §2 (`Ĥ⁻¹`, `Ĥ⁰` of a finite group)
  and §3 (the long exact cohomology sequence)

## Tags

Brauer group, Albert–Brauer–Hasse–Noether, Hasse principle, Hasse norm theorem
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ClassFieldTheory

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

variable {K L} in
/-- **Maps out of `⊕_v H²(Gal(L_w/K_v), L_wˣ)`, read on `H²(G, J_L)`**: for a family of maps
`φ_v : H²(Gal(L_w/K_v), L_wˣ) → X`, the induced map on the direct sum, after
`H²(G, J_L) ≅ ⊕_v H²(Gal(L_w/K_v), L_wˣ)`, is `c ↦ ∑_v φ_v(c_v)` (a finite sum) on the local
components `c_v` at the chosen places `w = Place.over L v`: the isomorphism is `c ↦ ∑_v ι_v(c_v)`
(`IdeleGroup.groupCohomologyTwoIso_hom_apply`), the induced map is additive, and on the summand of
`v` it is `φ_v` (Mathlib's `Sigma.ι_comp_desc`). (NSW (8.1.2); bookkeeping for (8.1.17), where
`inv_k` is the sum of the local invariant maps.) -/
-- blueprint: thm:abhn
theorem IdeleGroup.groupCohomologyTwoIso_hom_comp_desc_apply [IsGlobalField K]
    [FiniteDimensional K L] [IsGalois K L] {X : ModuleCat ℤ}
    (φ : (v : Place K) →
      (groupCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) 2 ⟶ X))
    (c : groupCohomology (IdeleGroup.galRep K L) 2) :
    ((IdeleGroup.groupCohomologyTwoIso K L).hom ≫ Sigma.desc φ).hom c =
      ∑ᶠ v : Place K, (φ v).hom ((IdeleGroup.localComponent K L v (Place.over L v)).hom c) := by
  -- `c ↦ ∑_v ι_v(c_v)`, a finite sum: `c_v = 0` at almost all `v`
  rw [ModuleCat.comp_apply, IdeleGroup.groupCohomologyTwoIso_hom_apply,
    map_finsum _ ((IdeleGroup.finite_setOf_localComponent_ne_zero K L c).subset fun v hv h ↦
      hv (by rw [h, map_zero]))]
  exact finsum_congr fun v ↦ by rw [← ModuleCat.comp_apply, Sigma.ι_comp_desc]

/-- The Albert–Brauer–Hasse–Noether sequence of a finite layer,
`H²(G, Lˣ) → ⊕_v H²(Gal(L_w/K_v), L_wˣ) → (1/n)ℤ/ℤ`, `x ↦ (x_v)_v ↦ ∑_v inv_v`. (NSW (8.1.15),
(8.1.17).) The first map is `H²(G, Lˣ) → H²(G, J_L)` followed by
`H²(G, J_L) ≅ ⊕_v H²(Gal(L_w/K_v), L_wˣ)` (`IdeleGroup.groupCohomologyTwoIso`). On the summand of
`v` the second map is the local invariant map `inv_v`, with values in `(1/[L_w : K_v])ℤ/ℤ`,
included into `(1/n)ℤ/ℤ` as `[L_w : K_v] ∣ n` (`Place.finrank_completion_dvd_finrank`); it is
additive, hence `ℤ`-linear. Read on `H²(G, J_L)`, the second map is the idèlic invariant map
`IdeleGroup.inv` (`IdeleGroup.groupCohomologyTwoIso_hom_comp_desc_apply`), so the composite
vanishes by the reciprocity law `IsGlobalField.inv_map_units_eq_zero` (NSW (8.1.15)). -/
-- blueprint: thm:abhn
def brauerShortComplex [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] : ShortComplex (ModuleCat ℤ) where
  X₁ := groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2
  X₂ := ∐ fun v : Place K =>
    groupCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) 2
  X₃ := ModuleCat.of ℤ (cyclicTarget (Module.finrank K L))
  f := (groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f ≫
    (IdeleGroup.groupCohomologyTwoIso K L).hom
  g := Sigma.desc fun v => ModuleCat.ofHom
    { toFun := fun x => cyclicIncl (Place.finrank_completion_dvd_finrank v (Place.over L v))
          Module.finrank_pos.ne' (Place.inv v (Place.over L v) x)
      map_add' := fun x y =>
        ((cyclicIncl (Place.finrank_completion_dvd_finrank v (Place.over L v))
          Module.finrank_pos.ne').comp (Place.inv v (Place.over L v)).toAddMonoidHom).map_add x y
      map_smul' := fun c x =>
        map_intCast_smul ((cyclicIncl (Place.finrank_completion_dvd_finrank v (Place.over L v))
          Module.finrank_pos.ne').comp (Place.inv v (Place.over L v)).toAddMonoidHom) ℤ ℤ c x }
  zero := by
    -- the composite is `inv_{L/K}` on the idèlic class of `x`, zero by the reciprocity law
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    refine (IdeleGroup.groupCohomologyTwoIso_hom_comp_desc_apply _
      (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom
        x)).trans ?_
    exact inv_map_units_eq_zero K L x

variable {K L} in
/-- **The second map of the Albert–Brauer–Hasse–Noether sequence is the sum of the local
invariants**: read on `H²(G, J_L)` through `H²(G, J_L) ≅ ⊕_v H²(Gal(L_w/K_v), L_wˣ)`, the second
map of `brauerShortComplex` is the idèlic invariant map `inv_{L/K} = ∑_v inv_v`
(`IdeleGroup.groupCohomologyTwoIso_hom_comp_desc_apply`; `IdeleGroup.inv` is that finite sum).
(NSW (8.1.17): `inv_k` is the sum of the local invariant maps.) -/
-- blueprint: thm:abhn
theorem brauerShortComplex_g_groupCohomologyTwoIso_hom_apply [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] (c : groupCohomology (IdeleGroup.galRep K L) 2) :
    (brauerShortComplex K L).g.hom ((IdeleGroup.groupCohomologyTwoIso K L).hom.hom c) =
      IdeleGroup.inv K L c :=
  IdeleGroup.groupCohomologyTwoIso_hom_comp_desc_apply _ c

variable {K L} in
/-- **A class of `H²(G, J_L)` is determined by its local invariants**: if `c, c' ∈ H²(G, J_L)`
have `inv_v(c_v) = inv_v(c'_v)` at every place `v` (local components at the chosen places
`w ∣ v`), then `c = c'`. The local invariant maps `Place.inv` are isomorphisms, so `c_v = c'_v`
for every `v`, and `H²(G, J_L) ≅ ⊕_v H²(Gal(L_w/K_v), L_wˣ)` is `c ↦ ∑_v ι_v(c_v)`
(`IdeleGroup.groupCohomologyTwoIso_hom_apply`). (NSW (8.1.2) and the local invariant isomorphisms
`inv_{K_𝔭|k_𝔭}` of NSW VIII §1, before (8.1.10).) -/
-- blueprint: thm:abhn
theorem IdeleGroup.eq_of_forall_inv_localComponent_eq [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] {c c' : groupCohomology (IdeleGroup.galRep K L) 2}
    (h : ∀ v : Place K, (Place.inv v (Place.over L v)
      ((IdeleGroup.localComponent K L v (Place.over L v)).hom c) : QModZ) =
        Place.inv v (Place.over L v) ((IdeleGroup.localComponent K L v (Place.over L v)).hom c')) :
    c = c' :=
  (IdeleGroup.groupCohomologyTwoIso K L).toLinearEquiv.injective <|
    (IdeleGroup.groupCohomologyTwoIso_hom_apply K L c).trans <|
      (finsum_congr fun v ↦ congrArg _
        ((Place.inv v (Place.over L v)).injective (Subtype.ext (h v)))).trans
          (IdeleGroup.groupCohomologyTwoIso_hom_apply K L c').symm

variable {K L} in
/-- **Idèlic classes with prescribed local invariants**: for a finite set `S` of places of `K` and
values `t_v ∈ (1/[L_w : K_v])ℤ/ℤ` at the places `v ∈ S`, with `t_v = 0` outside `S`, some
`c ∈ H²(G, J_L)` has `inv_v(c_v) = t_v` at every place `v`: the sum over `v ∈ S` of the classes
with local component `inv_v⁻¹(t_v)` at `v` and `0` at every other place
(`IdeleGroup.exists_localComponent_eq_and_eq_zero`). (NSW (8.1.2) and the local invariant
isomorphisms; used for (8.1.16).) -/
-- blueprint: thm:abhn
theorem IdeleGroup.exists_forall_inv_localComponent_eq [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (S : Finset (Place K)) (t : Place K → QModZ) (hS : ∀ v ∉ S, t v = 0)
    (ht : ∀ v ∈ S, t v ∈ cyclicTarget (Module.finrank v.completion (Place.over L v).completion)) :
    ∃ c : groupCohomology (IdeleGroup.galRep K L) 2, ∀ v : Place K, (Place.inv v (Place.over L v)
      ((IdeleGroup.localComponent K L v (Place.over L v)).hom c) : QModZ) = t v := by
  classical
  -- for `v ∈ S`, a class with local invariant `t v` at `v` and local component `0` elsewhere
  choose! e he using fun v (hv : v ∈ S) ↦ IdeleGroup.exists_localComponent_eq_and_eq_zero v
    ((Place.inv v (Place.over L v)).symm ⟨t v, ht v hv⟩)
  refine ⟨∑ v ∈ S, e v, fun u ↦ ?_⟩
  rw [map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
  by_cases hu : u ∈ S
  · rw [Finset.sum_eq_single u (fun v hv hvu ↦ by
        rw [(he v hv).2 u (Ne.symm hvu), map_zero, ZeroMemClass.coe_zero])
      (fun h ↦ absurd hu h), (he u hu).1, AddEquiv.apply_symm_apply]
  · rw [hS u hu]
    exact Finset.sum_eq_zero fun v hv ↦ by
      rw [(he v hv).2 u (fun h ↦ hu (h ▸ hv)), map_zero, ZeroMemClass.coe_zero]

variable {K L} in
/-- **Exactness of `H²(G, Lˣ) → H²(G, J_L) → (1/n)ℤ/ℤ` for a cyclic layer**: for `L / K` cyclic,
a class `c ∈ H²(G, J_L)` with `inv_{L/K}(c) = 0` comes from `H²(G, Lˣ)`. Its image `c̄` in
`H²(G, C_L)` has `invOfIsCyclic(c̄) = inv_{L/K}(c) = 0`
(`IdeleClassGroup.invOfIsCyclic_map_ideles`), so `c̄ = 0`, `invOfIsCyclic` being an isomorphism,
and the Brauer sequence `H²(G, Lˣ) → H²(G, J_L) → H²(G, C_L)` is exact
(`IdeleClassGroup.groupCohomologyTwo_exact`). (NSW (8.1.15).) -/
-- blueprint: thm:abhn
theorem IdeleGroup.mem_range_of_inv_eq_zero_of_isCyclic [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    {c : groupCohomology (IdeleGroup.galRep K L) 2} (hc : IdeleGroup.inv K L c = 0) :
    c ∈ LinearMap.range ((groupCohomology.functor ℤ Gal(L/K) 2).map
      (IdeleClassGroup.shortComplex K L).f).hom :=
  (ShortComplex.moduleCat_exact_iff _).1 (IdeleClassGroup.groupCohomologyTwo_exact K L).2 c <|
    (IdeleClassGroup.invOfIsCyclic K L).map_eq_zero_iff.1
      ((IdeleClassGroup.invOfIsCyclic_map_ideles K L c).trans hc)

variable {K L} in
/-- **A cyclic extension whose local degrees are multiples of those of `L` on the support of a
class**: for `c ∈ H²(G, J_L)` there is a finite cyclic `M / K` (inside `Kˢᵉᵖ`) with
`[L_w : K_v] ∣ [M_u : K_v]` at every place `u` of `M` over a place `v` with `c_v ≠ 0` (`w ∣ v`
the chosen place of `L`). `M` is the cyclic extension of `exists_isCyclic_forall_dvd_localDegree`
for the finite support `S` of the local components of `c`
(`IdeleGroup.finite_setOf_localComponent_ne_zero`) and `m = [L : K]`: at finite `v ∈ S`,
`[L_w : K_v] ∣ [L : K] ∣ [M_u : K_v]` (`Place.finrank_completion_dvd_finrank`); at infinite
`v ∈ S`, `c_v ≠ 0` forces `[L_w : K_v] = 2` (`Place.two_le_finrank_completion_of_ne_zero`), so `w`
is complex over the real place `v`, `u` is complex and `[M_u : K_v] = 2`
(`Place.localDegree_inr_eq_two_of_isRamified`). (NSW (8.1.9); the argument of
`exists_isCyclic_mem_range_inflation`, NSW (8.1.14)(i), for idèlic classes.) -/
-- blueprint: thm:abhn
theorem IdeleGroup.exists_isCyclic_forall_localDegree_dvd [IsGlobalField K]
    [FiniteDimensional K L] [IsGalois K L] (c : groupCohomology (IdeleGroup.galRep K L) 2) :
    ∃ M : IntermediateField K (SeparableClosure K), ∃ _ : FiniteDimensional K M,
      IsGalois K M ∧ IsCyclic Gal(M/K) ∧ ∀ u : Place M,
        (IdeleGroup.localComponent K L (u.comap K) (Place.over L (u.comap K))).hom c ≠ 0 →
          (Place.over L (u.comap K)).localDegree K ∣ u.localDegree K := by
  -- the finite set `S` of places `v` with `c_v ≠ 0`
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place K), ∀ v, v ∈ S ↔
      (IdeleGroup.localComponent K L v (Place.over L v)).hom c ≠ 0 :=
    ⟨_, fun v ↦ (IdeleGroup.finite_setOf_localComponent_ne_zero K L c).mem_toFinset⟩
  -- a cyclic `M / K` with `[L : K] ∣ [M_u : K_v]` at the finite `v ∈ S`, in which the real
  -- places of `S` become complex
  obtain ⟨M, hMfd, hMgal, hMcyc, hfin, hinf⟩ :=
    exists_isCyclic_forall_dvd_localDegree K S (Module.finrank K L) Module.finrank_pos
  refine ⟨M, hMfd, hMgal, hMcyc, fun u hu ↦ ?_⟩
  rw [← hS] at hu
  rcases u with u | u
  · -- finite places: `[L_w : K_v] ∣ [L : K] ∣ [M_u : K_v]`
    rw [Place.localDegree_eq_finrank (Place.over L _) (Place.comap K (.inl u : Place M))]
    exact (Place.finrank_completion_dvd_finrank _ _).trans (hfin _ hu (.inl u) rfl)
  · -- infinite places: `c_v ≠ 0` forces `[L_w : K_v] = 2`, so `v` is real and `u` complex
    have h2 : 2 ≤ (Place.over L (Place.comap K (.inr u : Place M))).localDegree K := by
      rw [Place.localDegree_eq_finrank _ (Place.comap K (.inr u : Place M))]
      exact Place.two_le_finrank_completion_of_ne_zero _ _ ((hS _).1 hu)
    obtain ⟨w, hw⟩ : ∃ w : NumberField.InfinitePlace L,
        Place.over L (Place.comap K (.inr u : Place M)) = .inr w := by
      rcases hw : Place.over L (Place.comap K (.inr u : Place M)) with w | w
      · have h := (Place.liesOver_over (L := L) (Place.comap K (.inr u : Place M))).comap_eq
        rw [hw] at h
        exact (Sum.inl_ne_inr h).elim
      · exact ⟨w, rfl⟩
    have hwv : w.comap (algebraMap K L) = u.comap (algebraMap K M) := by
      have h := (Place.liesOver_over (L := L) (Place.comap K (.inr u : Place M))).comap_eq
      rw [hw] at h
      exact Sum.inr_injective h
    rw [hw] at h2 ⊢
    have hram : w.IsRamified K := (w.isUnramified_or_isRamified K).resolve_left fun h ↦ by
      rw [Place.localDegree_inr_eq_one_of_isUnramified h] at h2
      omega
    have hreal : (u.comap (algebraMap K M)).IsReal := hwv ▸ hram.isReal
    rw [Place.localDegree_inr_eq_two_of_isRamified hram,
      Place.localDegree_inr_eq_two_of_isRamified
        (NumberField.InfinitePlace.isRamified_iff.2 ⟨hinf _ hu hreal u rfl, hreal⟩)]

variable {K L} in
/-- **Exactness of `H²(G, Lˣ) → H²(G, J_L) → (1/n)ℤ/ℤ`**: for `L / K` finite Galois, a class
`c ∈ H²(G, J_L)` with `inv_{L/K}(c) = 0` comes from `H²(G, Lˣ)`. (NSW (8.1.16) on a finite layer,
which NSW obtains from the cyclic case (8.1.15) by (8.1.14)(i) and (8.1.9).)

Deviation from NSW: the limit over all layers is not formed, the argument runs in finite layers.
Let `M / K` be cyclic with `[L_w : K_v] ∣ [M_u : K_v]` wherever `c_v ≠ 0`
(`IdeleGroup.exists_isCyclic_forall_localDegree_dvd`, NSW (8.1.9)), so that the local invariants
of `c` are local invariants of `M` too, and let `d ∈ H²(Gal(M/K), J_M)` have the local invariants
of `c` (`IdeleGroup.exists_forall_inv_localComponent_eq`). Then `inv_{M/K}(d) = inv_{L/K}(c) = 0`,
so `d` comes from some `y ∈ H²(Gal(M/K), Mˣ)` (the cyclic case
`IdeleGroup.mem_range_of_inv_eq_zero_of_isCyclic`, NSW (8.1.15)). In the compositum `N = LM`, the
local degrees `[L_u : K_v]` kill the local invariants of `y`, which are those of `c`, so the
inflation of `y` to `N` is the inflation of some `γ ∈ H²(G, Lˣ)` with the same local invariants
(`exists_inv_eq_of_smul_inv_eq_zero`: the Hasse principle for `N / L` and inflation–restriction,
as in the proof of NSW (8.1.14)(i)). The image of `γ` in `H²(G, J_L)` has the local invariants of
`c`, hence is `c` (`IdeleGroup.eq_of_forall_inv_localComponent_eq`). -/
-- blueprint: thm:abhn
theorem IdeleGroup.mem_range_of_inv_eq_zero [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L]
    {c : groupCohomology (IdeleGroup.galRep K L) 2} (hc : IdeleGroup.inv K L c = 0) :
    c ∈ LinearMap.range ((groupCohomology.functor ℤ Gal(L/K) 2).map
      (IdeleClassGroup.shortComplex K L).f).hom := by
  -- a cyclic `M / K` whose local degrees are multiples of those of `L` where `c_v ≠ 0`
  obtain ⟨M, hMfd, hMgal, hMcyc, hdiv⟩ := IdeleGroup.exists_isCyclic_forall_localDegree_dvd c
  have : IsGlobalField M := IsGlobalField.of_finiteDimensional K M
  -- the finite set `S` of places `v` with `c_v ≠ 0`
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place K), ∀ v, v ∈ S ↔
      (IdeleGroup.localComponent K L v (Place.over L v)).hom c ≠ 0 :=
    ⟨_, fun v ↦ (IdeleGroup.finite_setOf_localComponent_ne_zero K L c).mem_toFinset⟩
  -- a class `d ∈ H²(Gal(M/K), J_M)` with the local invariants of `c`
  obtain ⟨d, hd⟩ := IdeleGroup.exists_forall_inv_localComponent_eq (L := M) S
    (fun v ↦ (Place.inv v (Place.over L v)
      ((IdeleGroup.localComponent K L v (Place.over L v)).hom c) : QModZ))
    (fun v hv ↦ by rw [not_not.1 (mt (hS v).2 hv), map_zero, ZeroMemClass.coe_zero])
    fun v hv ↦ by
      -- `inv_v(c_v) ∈ (1/[L_w : K_v])ℤ/ℤ ⊆ (1/[M_u : K_v])ℤ/ℤ`
      have hcomap : (Place.over M v).comap K = v := (Place.liesOver_over v).comap_eq
      have h := hdiv (Place.over M v) (by rw [hcomap]; exact (hS v).1 hv)
      rw [hcomap, Place.localDegree_eq_finrank (Place.over L v) v,
        Place.localDegree_eq_finrank (Place.over M v) v] at h
      exact cyclicTarget_dvd_le h Module.finrank_pos.ne' (Place.inv v (Place.over L v) _).property
  -- `inv_{M/K}(d) = inv_{L/K}(c) = 0`, so `d` comes from `y ∈ H²(Gal(M/K), Mˣ)`: the cyclic case
  have hd0 : IdeleGroup.inv K M d = 0 := by
    refine Subtype.ext ?_
    rw [IdeleGroup.coe_inv_apply, finsum_congr hd, ← IdeleGroup.coe_inv_apply, hc,
      ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
  obtain ⟨y, hy⟩ := IdeleGroup.mem_range_of_inv_eq_zero_of_isCyclic hd0
  -- `L` inside `Kˢᵉᵖ` (`IsSepClosed.lift`) and the compositum `N = LM`
  obtain ⟨N, φ, hMN, hNfd, hNgal⟩ : ∃ (N : IntermediateField K (SeparableClosure K))
      (_ : L →ₐ[K] N), M ≤ N ∧ FiniteDimensional K N ∧ IsGalois K N := by
    let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
    let e : L ≃ₐ[K] ι.fieldRange := AlgEquiv.ofInjectiveField ι
    have : FiniteDimensional K ι.fieldRange := e.toLinearEquiv.finiteDimensional
    have : IsGalois K ι.fieldRange := IsGalois.of_algEquiv e
    exact ⟨ι.fieldRange ⊔ M, (IntermediateField.inclusion le_sup_left).comp e.toAlgHom,
      le_sup_right, inferInstance, inferInstance⟩
  let : Algebra L N := φ.toAlgebra
  have : IsScalarTower K L N := .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  let : Algebra M N := (IntermediateField.inclusion hMN).toAlgebra
  have : IsScalarTower K M N := .of_algebraMap_eq fun _ ↦ rfl
  have : IsGlobalField N := IsGlobalField.of_finiteDimensional K N
  have : FiniteDimensional M N := FiniteDimensional.right K M N
  have : FiniteDimensional L N := FiniteDimensional.right K L N
  have : IsGalois L N := IsGalois.tower_top_of_isGalois K L N
  -- descent of `y` to `γ ∈ H²(G, Lˣ)` with the same local invariants: the local degrees
  -- `[L_u : K_v]` kill the local invariants of `y`, which are those of `c`
  obtain ⟨γ, hγ, -⟩ := exists_inv_eq_of_smul_inv_eq_zero K M L N y fun u ↦ by
    rw [hy, hd, ← IdeleGroup.inv_localComponent_eq (u.comap K) (Place.over L (u.comap K)) u c,
      Place.localDegree_eq_finrank u (u.comap K)]
    exact nsmul_eq_zero_of_mem_cyclicTarget (Place.inv (u.comap K) u _).property
  -- the image of `γ` in `H²(G, J_L)` has the local invariants of `c`, hence is `c`
  exact ⟨γ, IdeleGroup.eq_of_forall_inv_localComponent_eq fun v ↦ by rw [hγ v, hy, hd v]⟩

/-- **Albert–Brauer–Hasse–Noether, finite layer**: for `L / K` finite Galois,
`0 → H²(G, Lˣ) → ⊕_v H²(Gal(L_w/K_v), L_wˣ) → (1/n)ℤ/ℤ` is exact, and onto `(1/n)ℤ/ℤ` when `L / K`
is cyclic. (NSW (8.1.15), (8.1.16), (8.1.17).)

Read on `H²(G, J_L) ≅ ⊕_v H²(Gal(L_w/K_v), L_wˣ)` (`IdeleGroup.groupCohomologyTwoIso`), the
second map is the idèlic invariant map (`brauerShortComplex_g_groupCohomologyTwoIso_hom_apply`).
Injectivity: `H²(G, Lˣ) → H²(G, J_L)` is injective, by the Brauer sequence
(`IdeleClassGroup.groupCohomologyTwo_exact`, `H¹(G, C_L) = 0`; the Hasse principle
`groupCohomologyTwo_units_injective_localization`). Exactness in the middle:
`IdeleGroup.mem_range_of_inv_eq_zero` (NSW (8.1.15), (8.1.16)). Surjectivity for cyclic `L / K`:
the idèlic invariant map is onto (`IdeleGroup.inv_surjective_of_isCyclic`, NSW (8.1.15)). -/
-- blueprint: thm:abhn
theorem brauerShortComplex_exact [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] :
    Mono (brauerShortComplex K L).f ∧ (brauerShortComplex K L).Exact ∧
      (IsCyclic Gal(L/K) → Epi (brauerShortComplex K L).g) := by
  refine ⟨?_, ?_, fun _ ↦ ?_⟩
  · -- `H²(G, Lˣ) → H²(G, J_L)` is injective, and `H²(G, J_L) ≅ ⊕_v H²(Gal(L_w/K_v), L_wˣ)`
    exact (ModuleCat.mono_iff_injective _).2 <|
      (IdeleGroup.groupCohomologyTwoIso K L).toLinearEquiv.injective.comp
        ((ModuleCat.mono_iff_injective _).1 (IdeleClassGroup.groupCohomologyTwo_exact K L).1)
  · -- a class with vanishing sum of local invariants comes from `H²(G, Lˣ)`
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    obtain ⟨c, rfl⟩ := (IdeleGroup.groupCohomologyTwoIso K L).toLinearEquiv.surjective y
    obtain ⟨x, rfl⟩ := IdeleGroup.mem_range_of_inv_eq_zero
      ((brauerShortComplex_g_groupCohomologyTwoIso_hom_apply c).symm.trans hy)
    exact ⟨x, rfl⟩
  · -- for cyclic `L / K` the idèlic invariant map is onto
    rw [ModuleCat.epi_iff_surjective]
    intro t
    obtain ⟨c, rfl⟩ := IdeleGroup.inv_surjective_of_isCyclic K L t
    exact ⟨_, brauerShortComplex_g_groupCohomologyTwoIso_hom_apply c⟩

/-- **Albert–Brauer–Hasse–Noether**: `0 → Br(K) → ⊕_v Br(K_v) → ℚ/ℤ → 0` is exact. Here
`Br(K) = Ĥ²(G_K, (Kˢᵉᵖ)ˣ)`, `Br(K_v)` is identified with `ℚ/ℤ`, `(1/2)ℤ/ℤ`, `0` (finite, real,
complex `v`) by the local invariant maps, and the localisation map `loc` is pinned by its values
`inv_v(c_v)` on the classes coming from the finite layers `H²(Gal(F_U/K), F_Uˣ)`. (NSW (8.1.17).) -/
-- blueprint: thm:abhn
theorem brauerGroup_exact [IsGlobalField K] :
    ∃ loc : ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2 →+
        (Place K →₀ QModZ),
      Function.Injective loc ∧ (∀ x, (loc x).sum (fun _ q => q) = 0) ∧
      (∀ y : Place K →₀ QModZ,
        (∀ v : NumberField.InfinitePlace K,
          (v.IsReal → 2 • y (Sum.inr v) = 0) ∧ (v.IsComplex → y (Sum.inr v) = 0)) →
        y.sum (fun _ q => q) = 0 → y ∈ loc.range) ∧
      ∀ (U : OpenNormalSubgroup Gal(SeparableClosure K/K))
        (c : groupCohomology (Rep.quotientToInvariants (SeparableClosure.unitsRep K)
          (U : Subgroup Gal(SeparableClosure K/K))) 2) (v : Place K),
        haveI : FiniteDimensional K
            (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
          SeparableClosure.finiteDimensional_fixedField K U.toOpenSubgroup
        haveI := SeparableClosure.isGalois_fixedField K U
        haveI : IsGlobalField
            (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
          IsGlobalField.of_finiteDimensional K _
        loc ((colimit.ι (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2)
              (Opposite.op U) ≫
            eqToHom (ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide)).symm).hom c) v =
          (Place.inv v (Place.over _ v)
            ((IdeleGroup.localComponent K _ v (Place.over _ v)).hom
              (((groupCohomology.functor ℤ _ 2).map (IdeleClassGroup.shortComplex K _).f).hom
                ((SeparableClosure.quotientCohH2UnitsIso K U).hom.hom c))) : QModZ) :=
  sorry

/-- **Exactness of `Ĥ⁻¹(G, C) → Ĥ⁰(G, A) → Ĥ⁰(G, B)` at `Ĥ⁰(G, A)` when `Ĥ⁻¹(G, C) = 0`**, on
elements: for a short exact sequence `0 → A → B → C → 0` of representations of a finite group `G`
with `Ĥ⁻¹(G, C) = 0`, an element `a ∈ A` whose image `f a ∈ B` is a norm `N_G b` is itself a norm
`N_G a'`, `a' ∈ A`. (NSW I §3, the long exact cohomology sequence, here for Tate cohomology at
`Ĥ⁰(G, A)`; NSW I §2: `Ĥ⁻¹(G, A) = ker N_G / I_G A`, `Ĥ⁰(G, A) = A^G / N_G A`.)

This is the diagram chase that defines the connecting map `δ : Ĥ⁻¹(G, C) → Ĥ⁰(G, A)`. The element
`g b` has norm `N_G (g b) = g (N_G b) = g (f a) = 0` (CFT_clean's `TateCohomology.repHom_norm_apply`
and `TateCohomology.shortExact_function_exact`), so its class in the coinvariants `C_G` lies in the
kernel of the norm `N_G : C_G → C^G`, which is `Ĥ⁻¹(G, C) = 0` (CFT_clean's
`TateCohomology.tateCohomologyNegOneIsoKerNorm`): `g b ∈ I_G C`. CFT_clean's chase
`TateCohomology.negSeam_pullback_diff_mem_norm_range` (the well-definedness step of its explicit
connecting map in degree `-1`: `I_G C = g (I_G B)`, so `b = b' + f a'` with `b' ∈ I_G B`, killed by
`N_G`, and `f (N_G a') = N_G b = f a`) then makes `a` a norm. CFT_clean's low-degree Tate API binds
`Fintype G` through `Fintype.ofFinite`, to which the given instance is transported (`Fintype` is a
subsingleton). -/
-- blueprint: thm:hasse-norm
theorem _root_.TateCohomology.mem_range_norm_of_isZero_tateCohomology_neg_one.{u} {k G : Type u}
    [CommRing k] [Group G] [Fintype G] {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact)
    (hC : IsZero (tateCohomology S.X₃ (-1))) {a : S.X₁}
    (ha : S.f.hom a ∈ LinearMap.range S.X₂.ρ.norm) :
    a ∈ LinearMap.range S.X₁.ρ.norm := by
  -- CFT_clean's low-degree Tate API binds `Fintype G` through `Fintype.ofFinite`
  have : Finite G := inferInstance
  obtain rfl : ‹Fintype G› = Fintype.ofFinite G := Subsingleton.elim _ _
  obtain ⟨b, hb⟩ := ha
  -- `N_G (g b) = g (N_G b) = g (f a) = 0`: the class of `g b` in `C_G` lies in the kernel of the
  -- norm `C_G → Cᴳ`
  have hmem : Representation.Coinvariants.mk S.X₃.ρ (S.g.hom b) ∈
      LinearMap.ker (TateCohomology.normCoinvariantsToInvariants S.X₃).hom := by
    rw [LinearMap.mem_ker]
    refine Subtype.ext ?_
    rw [← Rep.coinvariantsMk_app_hom, TateCohomology.normCoinvariantsToInvariants_coinvariantsMk,
      ← TateCohomology.repHom_norm_apply, hb]
    exact (TateCohomology.shortExact_function_exact hS).apply_apply_eq_zero a
  -- that kernel is `Ĥ⁻¹(G, C) = 0`, so `g b ∈ I_G C`, and the chase makes `a` a norm
  have h0 := ModuleCat.subsingleton_of_isZero
    (hC.of_iso (TateCohomology.tateCohomologyNegOneIsoKerNorm S.X₃).symm)
  exact TateCohomology.negSeam_pullback_diff_mem_norm_range hS hb.symm
    (congrArg Subtype.val (@Subsingleton.elim _ h0 ⟨_, hmem⟩ 0))

/-- **The idèlic norm is the product of the automorphisms**: for `L / K` finite Galois, the idèlic
norm `N_{L/K} : J_L → J_K` followed by the embedding `J_K → J_L` is `α ↦ ∏_{σ ∈ Gal(L/K)} σ α`, the
norm `N_G` of the `Gal(L/K)`-module `J_L`. (NSW VIII §1; the idèlic analogue of Mathlib's
`Algebra.norm_eq_prod_automorphisms`, and the form on representatives of
`IdeleClassGroup.map_norm_eq_prod_automorphisms`.)

This is the corestriction formula `IdeleGroup.norm_map_eq_prod_smul` for `K' = L`: the group
`Gal(L/L)` is trivial, so the whole of `Gal(L/K)` is a left transversal of its image
(`Subgroup.isComplement_univ_left`), and the embedding `J_L → J_L` is the identity, as it is
idempotent (`IdeleGroup.map_map`) and injective (`IdeleGroup.map_injective`). -/
-- blueprint: thm:hasse-norm
theorem IdeleGroup.map_norm_eq_prod_automorphisms [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [Fintype Gal(L/K)] (α : IdeleGroup L) :
    IdeleGroup.map K L (IdeleGroup.norm K L α) = ∏ σ : Gal(L/K), σ • α := by
  -- `Gal(L/K)` is a left transversal of the trivial subgroup `Gal(L/L)`
  have hT : Subgroup.IsComplement ((Finset.univ : Finset Gal(L/K)) : Set Gal(L/K))
      (AlgEquiv.restrictScalarsHom K : Gal(L/L) →* Gal(L/K)).range := by
    rw [Finset.coe_univ, Subgroup.isComplement_univ_left]
    exact ⟨1, Set.ext fun σ ↦ ⟨fun ⟨τ, hτ⟩ ↦ by
      rw [Set.mem_singleton_iff, ← hτ, Subsingleton.elim τ 1, map_one], fun h ↦ ⟨1, by
        rw [Set.mem_singleton_iff] at h; rw [h, map_one]⟩⟩⟩
  rw [IdeleGroup.norm_map_eq_prod_smul K L L Finset.univ hT α]
  -- the embedding `J_L → J_L` is the identity
  refine Finset.prod_congr rfl fun σ _ ↦ congrArg (σ • ·) ?_
  exact IdeleGroup.map_injective L L (IdeleGroup.map_map L L α)

/-- **Hasse's norm theorem**: for `L / K` cyclic and `a ∈ Kˣ`, if `a` is a norm from `L_wˣ` at every
place `v` (with `w ∣ v`), then `a` is a norm from `Lˣ`. (Consequence of NSW (8.1.1) and (8.1.2);
not stated in NSW.)

The principal idèle of `a` has local norms as components, so it is an idèlic norm `N_{L/K} β`,
`β ∈ J_L` (`IdeleGroup.mem_range_norm_iff_forall`, NSW (8.1.2) in degree `0`). In `J_L`, the norm
`N_G β = ∏_σ σ β` of the `Gal(L/K)`-module `J_L` is the image of `N_{L/K} β`
(`IdeleGroup.map_norm_eq_prod_automorphisms`), i.e. the principal idèle of `a ∈ Lˣ`: the class of
`a` in `Ĥ⁰(G, Lˣ) = Kˣ / N Lˣ` dies in `Ĥ⁰(G, J_L)`. The idèle class sequence
`0 → Lˣ → J_L → C_L → 0` (`IdeleClassGroup.shortComplex_shortExact`) and
`Ĥ⁻¹(G, C_L) = 0` (`IdeleClassGroup.isZero_tateCohomology_neg_one_of_isCyclic`, NSW (8.1.1)) make
`Ĥ⁰(G, Lˣ) → Ĥ⁰(G, J_L)` injective, on elements
(`TateCohomology.mem_range_norm_of_isZero_tateCohomology_neg_one`): `a = ∏_σ σ c` for some
`c ∈ Lˣ`, which is `N_{L/K}(c)` (Mathlib's `Algebra.norm_eq_prod_automorphisms`). -/
-- blueprint: thm:hasse-norm
theorem exists_norm_eq_of_forall_isLocalNorm [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] (a : Kˣ)
    (ha : ∀ v : Place K, Units.map (algebraMap K v.completion : K →* v.completion) a ∈
      (Units.map (Algebra.norm v.completion :
        (Place.over L v).completion →* v.completion)).range) :
    ∃ b : Lˣ, Units.map (Algebra.norm K : L →* K) b = a := by
  -- the principal idèle of `a` is an idèlic norm `N_{L/K} β` (NSW (8.1.2) in degree `0`)
  obtain ⟨β, hβ⟩ := (IdeleGroup.mem_range_norm_iff_forall K L (IdeleGroup.unitEmbedding K a)).2 ha
  -- so in `J_L`, `N_G β = ∏_σ σ β` is the principal idèle of `a ∈ Lˣ`
  have hN : (IdeleGroup.galRep K L).ρ.norm (Additive.ofMul β) =
      (IdeleClassGroup.shortComplex K L).f.hom
        (Additive.ofMul (Units.map (algebraMap K L : K →* L) a)) := by
    apply Additive.toMul.injective
    refine (Representation.norm_ofMulDistribMulAction_eq (Additive.ofMul β)).trans ?_
    rw [toMul_ofMul, ← IdeleGroup.map_norm_eq_prod_automorphisms, hβ, IdeleGroup.map_unitEmbedding]
    rfl
  -- `Ĥ⁻¹(G, C_L) = 0`, so `a` is a norm `N_G c = ∏_σ σ c` of some `c ∈ Lˣ`
  obtain ⟨c, hc⟩ : ∃ c : Lˣ, ∏ σ : Gal(L/K), σ • c = Units.map (algebraMap K L : K →* L) a := by
    obtain ⟨c, hc⟩ := TateCohomology.mem_range_norm_of_isZero_tateCohomology_neg_one
      (IdeleClassGroup.shortComplex_shortExact K L)
      (IdeleClassGroup.isZero_tateCohomology_neg_one_of_isCyclic K L) ⟨_, hN⟩
    exact ⟨Additive.toMul c, (Representation.norm_ofMulDistribMulAction_eq (G := Gal(L/K))
      (M := Lˣ) c).symm.trans (congrArg Additive.toMul hc)⟩
  -- `N_{L/K}(c) = ∏_σ σ c = a` (Mathlib's `Algebra.norm_eq_prod_automorphisms`)
  refine ⟨c, Units.ext ((algebraMap K L).injective ?_)⟩
  rw [Units.coe_map, Algebra.norm_eq_prod_automorphisms]
  have := congrArg Units.val hc
  rw [Units.coe_prod] at this
  exact this

end IsGlobalField
