/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.IdeleCohomology.BaseChange
public import GlobalClassFieldTheory.IdeleCohomology.LocalFactors
public import GlobalClassFieldTheory.IdeleCohomology.TateCohomology
public import GlobalClassFieldTheory.Archimedean.InvariantMap

import GlobalClassFieldTheory.Foundations.SIdeles

/-!
# Cohomology of the idèle group

For a finite Galois extension `L / K` of global fields with group `G`,
`Ĥ^q(G, J_L) ≅ ⊕_v Ĥ^q(Gal(L_w/K_v), L_wˣ)` (NSW (8.1.2)): first for the `S`-idèles `J_{L,S}` with
`S ⊇ S_∞ ∪ Ram(L/K)` (products commute with Tate cohomology, the unramified local units are
cohomologically trivial, Shapiro on the finitely many `v ∈ S`), then for `J_L = ⋃_S J_{L,S}` by the
filtered-colimit lemma. In particular `H¹(G, J_L) = 0`, `H²(G, J_L) = ⊕_v H²(G_w, L_wˣ)` with
explicit local components, and an idèle is a norm iff all its components are local norms.

## Main definitions

* `IsGlobalField.IdeleGroup.sIdelesOver`: `J_{L,S}` as a subgroup of `J_L`;
  `IsGlobalField.IdeleGroup.sIdelesOver.instMulDistribMulAction`: the restricted
  `Gal(L/K)`-action.
* `IsGlobalField.IdeleGroup.sIdelesRep`: `J_{L,S}` as `Rep ℤ Gal(L/K)`.
* `IsGlobalField.IdeleGroup.localFactorProj`: the projection `J_L → J_L(v)`, `x ↦ x_v`.
* `IsGlobalField.IdeleGroup.sIdelesLocalFactor`, `IsGlobalField.IdeleGroup.sIdelesLocalFactorRep`:
  `J_{L,S} ∩ J_L(v)` (with `sIdelesLocalFactor.instMulDistribMulAction`), which is `J_L(v)` for
  `v ∈ S` and `U_L(v)` for `v ∉ S`
  (`IsGlobalField.IdeleGroup.sIdelesLocalFactorRepIsoLocalFactorRep`,
  `IsGlobalField.IdeleGroup.sIdelesLocalFactorRepIsoLocalUnitsRep`).
* `IsGlobalField.IdeleGroup.sIdelesProj`, `IsGlobalField.IdeleGroup.sIdelesToLocalFactor`: the
  projections `J_{L,S} → J_{L,S} ∩ J_L(v)` and `J_{L,S} → J_L(v)` as maps of representations.
* `IsGlobalField.IdeleGroup.sIdelesRepToPi`, `IsGlobalField.IdeleGroup.sIdelesRepIsoPi`:
  `J_{L,S} ≅ ∏_v (J_{L,S} ∩ J_L(v))` in `Rep ℤ Gal(L/K)`.
* `CategoryTheory.Limits.Pi.isoSubtypeOfIsZero`: a product of objects which are zero outside `p`
  is the product over `p`.
* `IsGlobalField.IdeleGroup.tateCohomologySIdelesIso`: `Ĥ^q(G, J_{L,S}) ≅ ∏_{v ∈ S} Ĥ^q(G_w, L_wˣ)`.
* `IsGlobalField.IdeleGroup.sIdelesInclusion`, `IsGlobalField.IdeleGroup.sIdelesToIdeles`: the
  inclusions `J_{L,S} ⊆ J_{L,T}` and `J_{L,S} ⊆ J_L` as maps of representations;
  `IsGlobalField.IdeleGroup.sIdelesFunctor`, `IsGlobalField.IdeleGroup.sIdelesCocone`: the
  diagram `S ↦ J_{L,S}` over the finite sets `S ⊇ S₀` and its cocone with vertex `J_L`.
* `IsGlobalField.IdeleGroup.isColimitSIdelesCocone`,
  `IsGlobalField.IdeleGroup.isColimitTateCohomologySIdelesCocone`: `J_L = lim_S J_{L,S}` and
  `Ĥ^q(G, J_L) = lim_S Ĥ^q(G, J_{L,S})`.
* `IsGlobalField.IdeleGroup.localFactorToSIdeles`, `IsGlobalField.IdeleGroup.localFactorToIdeles`,
  `IsGlobalField.IdeleGroup.idelesToLocalFactor`: the inclusions `J_L(v) ⊆ J_{L,S}` (`v ∈ S`),
  `J_L(v) ⊆ J_L` and the projection `J_L → J_L(v)` as maps of representations.
* `IsGlobalField.IdeleGroup.tateCohomologySIdelesToSigma`: `Ĥ^q(G, J_{L,S}) → ⊕_v Ĥ^q(G_w, L_wˣ)`,
  `c ↦ ∑_{v ∈ S} ι_v(Sh_v(c_v))`; `IsGlobalField.IdeleGroup.tateCohomologySigmaCocone`,
  `IsGlobalField.IdeleGroup.isColimitTateCohomologySigmaCocone`: the direct sum as the colimit of
  the `Ĥ^q(G, J_{L,S})`.
* `IsGlobalField.infiniteOrRamifiedPlaces`: the finite set `S_∞ ∪ Ram(L/K)`.
* `IsGlobalField.IdeleGroup.tateCohomologyIso`: `Ĥ^q(G, J_L) ≅ ⊕_v Ĥ^q(G_w, L_wˣ)`.
* `IsGlobalField.IdeleGroup.groupCohomologyTwoIso`: `H²(G, J_L) ≅ ⊕_v H²(Gal(L_w/K_v), L_wˣ)`;
  `IsGlobalField.IdeleGroup.localComponent`: the local component `c ↦ c_v = π_w(res c)` at a place
  `w ∣ v`.
* `IsGlobalField.IdeleGroup.galoisMap`, `IsGlobalField.IdeleGroup.cor`: change of layer
  (inflation, restriction) and corestriction on idèle cohomology.

## Main statements

* `IsGlobalField.IdeleGroup.mem_sIdelesOver_iff`: membership in `J_{L,S}`, componentwise;
  `IsGlobalField.IdeleGroup.smul_mem_sIdelesOver`: `J_{L,S}` is `Gal(L/K)`-stable;
  `IsGlobalField.IdeleGroup.sIdelesOver.val_smul`: the restricted action is the action on `J_L`.
* `IsGlobalField.IdeleGroup.sIdelesRepToPi_bijective`: `x ↦ (x_v)_v` is a bijection from `J_{L,S}`
  onto the families of elements of the `J_{L,S} ∩ J_L(v)`
  (`IsGlobalField.IdeleGroup.eq_of_forall_localFactorProj_eq`,
  `IsGlobalField.IdeleGroup.exists_mem_sIdelesOver_forall_localFactorProj_eq`).
* `IsGlobalField.IdeleGroup.isZero_tateCohomology_sIdelesLocalFactorRep`: for
  `S ⊇ S_∞ ∪ Ram(L/K)` the factors `v ∉ S` have no Tate cohomology.
* `IsGlobalField.IdeleGroup.tateCohomologySIdelesIso_hom_comp_π`: the `v`-component of
  `Ĥ^q(G, J_{L,S}) ≅ ∏_{v ∈ S} Ĥ^q(Gal(L_w/K_v), L_wˣ)` is the projection `x ↦ x_v` followed by
  Shapiro; `IsGlobalField.IdeleGroup.tateCohomologyFunctor_map_sIdelesToLocalFactor_eq_zero`: for
  `v ∉ S` the projection induces `0`.
* `IsGlobalField.IdeleGroup.tateCohomologyIso_hom_comp_π`: the `v`-component of
  `Ĥ^q(G, J_L) ≅ ⊕_v Ĥ^q(G_w, L_wˣ)` is the projection `x ↦ x_v` followed by Shapiro;
  `IsGlobalField.IdeleGroup.ι_comp_tateCohomologyIso_inv`: on the `v`-th summand the inverse is
  Shapiro backwards followed by the inclusion `J_L(v) ⊆ J_L`;
  `IsGlobalField.IdeleGroup.tateCohomologyFunctor_map_sIdelesToIdeles_comp_tateCohomologyIso_hom`:
  on `Ĥ^q(G, J_{L,S})` it is `tateCohomologySIdelesToSigma`.
* `IsGlobalField.IdeleGroup.isZero_groupCohomology_one`: `H¹(G, J_L) = 0`.
* `IsGlobalField.IdeleGroup.groupCohomologyTwoIso_hom_apply`: `H²(G, J_L) ≅ ⊕_v H²(G_w, L_wˣ)` is
  `c ↦ ∑_v ι_v(c_v)` (a finite sum); `IsGlobalField.IdeleGroup.groupCohomologyTwoIso_hom_comp_π`:
  its `v`-component is the local component at the chosen place over `v`. On the way:
  `TateCohomology.tateCohomologyCoindIsoOfInjective_hom_comp_isoGroupCohomology` and
  `IsGlobalField.IdeleGroup.tateCohomologyLocalFactorIso_hom_comp_isoGroupCohomology` (Tate–Shapiro
  is Shapiro under `Ĥⁿ ≅ Hⁿ`, `n ≥ 1`), `ModuleCat.finsum_ι_π_apply` (an element of a direct sum of
  modules is the finite sum of its components).
* `IsGlobalField.IdeleGroup.localComponent_inf`, `IsGlobalField.IdeleGroup.localComponent_res`,
  `IsGlobalField.IdeleGroup.localComponent_cor`: NSW (8.1.4). On the way:
  `IsGlobalField.IdeleGroup.inv_localComponent_eq` (the invariant of a local component does not
  depend on the place over `v`, through `IsGlobalField.IdeleGroup.localComponent_smul`, with
  `IsGlobalField.Place.completionEquivOfSMulEq_algebraMap_of_liesOver_refl`, and
  `IsGlobalField.Place.inv_galoisUnitsIso`), `IsGlobalField.Place.galoisUnitsMap_surjective`
  (local restriction is onto in degree two), `groupCohomology.map_conj_eq_id` (inner
  automorphisms act trivially) and `TateCohomology.dcTerm_eq_map_comp_cor` (the terms of
  CFT_clean's double coset formula as change of group maps followed by corestriction).
* `IsGlobalField.IdeleGroup.mem_range_norm_iff_forall`: idèlic norms are local norms
  (`IsGlobalField.IdeleGroup.component_norm_mem_range_unitsMap_norm`,
  `IsGlobalField.IdeleGroup.mem_range_norm_of_forall`); on the way
  `IsGlobalField.IdeleGroup.component_norm` (`(Nα)_v = ∏_{w ∣ v} N_{L_w/K_v}(α_w)` in `K_vˣ`),
  `IsGlobalField.Place.norm_completionEquivOfSMulEq` and
  `IsGlobalField.Place.range_unitsMap_norm_eq` (the local norm groups of the places over `v`
  coincide), and `IsGlobalField.Place.exists_mem_units_norm_eq_of_notMem_infiniteOrRamifiedPlaces`
  (for `v ∉ S_∞ ∪ Ram(L/K)`, every unit of `𝒪_v` is the norm of a unit of `𝒪_w`).

## Implementation notes

This file formalises the rest of blueprint chapter `chap:idele-cohomology` (nodes
`def:s-idele-rep`, `thm:s-idele-cohomology`, `thm:idele-cohomology`, `thm:idele-h1`,
`thm:idele-h2-local-brauer`, `thm:local-components-inf-res`, `thm:idele-norm-image`). The
`S`-idèles `J_{L,S}` are the subgroup of idèles of `L` which are units at every place `w` with
`w|_K ∉ S`; like the local factors `J_L(v)`, `U_L(v)` (`IdeleGroup.localUnits`), they are stable
under the Galois action because `σ` preserves the fibres of `w ↦ w|_K` (`Place.comap_smul`) and
maps local units to local units (`IdeleGroup.component_smul_mem_units`). The restricted action is a
global instance on the subgroup, pinned by the `rfl` lemma `sIdelesOver.val_smul`, so that
`sIdelesRep` is a plain `Rep.ofMulDistribMulAction`; only `[L : K] < ∞` is needed, neither that
`L / K` is Galois nor that `L` is global. For each place `v` of `K` the local data are taken at
the chosen place `IsGlobalField.Place.over L v`; local components are defined for any `w ∣ v`.
The corestriction formula of NSW (8.1.4)(iii) is stated after the local invariant maps,
`inv_v((cor c)_v) = ∑_{v' ∣ v} inv_{v'}(c_{v'})` (the form in which it is used for (8.1.10)); its
component-level form needs local corestriction and the conjugation isomorphisms between
completions, which are not set up here. `galoisMap` and `cor` are change of group maps (and
CFT_clean's `TateCohomology.cor`), so `localComponent_inf` and `localComponent_res` are
`groupCohomology.map_comp` and `groupCohomology.map_congr`. `localComponent_cor` is proved without
local corestriction: CFT_clean's double coset formula `TateCohomology.res_cor_eq_sum_dcTerm` splits
`res^G_{G_w} ∘ cor^H_G` over `G_w \ G / H` (the places of `K'` over `v`); each term is a
corestriction of a restriction because local restriction is onto in degree two
(`Place.galoisUnitsMap_surjective`), so CFT_clean's `TateCohomology.cor_comp_res` evaluates it, and
the local invariants are compared across conjugate places by the conjugation isomorphisms of the
completions (`inv_localComponent_eq`), along which `inv` is invariant by local-cft's
`LocalField.inv_inf` (`Place.inv_galoisUnitsIso`).

`Ĥ^q(G, J_{L,S}) ≅ ∏_{v ∈ S} Ĥ^q(Gal(L_w/K_v), L_wˣ)` (`tateCohomologySIdelesIso`) is a composite
of explicit isomorphisms. First, `J_{L,S}` is the product in `Rep ℤ Gal(L/K)` of the subgroups
`J_{L,S} ∩ J_L(v)` over all places `v` of `K` (`sIdelesRepIsoPi`): the morphism is `Pi.lift` of the
projections `x ↦ x_v` (`localFactorProj`, the idèle with the components of `x` at the places over
`v` and `1` elsewhere: the finite product `∏_{w ∣ v} ι_w(x_w)` of the embeddings `ofCompletion`, so
that it is a monoid homomorphism by construction), and it is an isomorphism because it is bijective
(Mathlib's `ConcreteCategory.isIso_iff_bijective`; its elements are read through
`Concrete.productEquiv`, for which the forgetful functor of `Rep` is written as
`forget₂ (Rep ℤ G) (ModuleCat ℤ) ⋙ forget (ModuleCat ℤ)` to see that it preserves products; the
preimage of a family is glued with `RestrictedProduct.mkUnit`).
Taking one family `J_{L,S} ∩ J_L(v)` indexed by all places, instead of the factors `J_L(v)` for
`v ∈ S` and `U_L(v)` for `v ∉ S`, keeps the gluing argument uniform; the two descriptions of the
factor are equalities of subgroups (`sIdelesLocalFactor_eq_localFactor`,
`sIdelesLocalFactor_eq_localUnits`), turned into isomorphisms of representations by
`MulEquiv.subgroupCongr`. Then CFT_clean's `TateCohomology.tateCohomologyPiIso` commutes Tate
cohomology with the product; the factors `v ∉ S` have no Tate cohomology (`v` is finite and
unramified, `tateTrivial_localUnitsRep_of_isUnramifiedIn`, and CFT_clean's
`TateCohomology.isZero_tateCohomology_of_tateTrivial`, stated with `Fintype.ofFinite`, whence a
`tateCohomologyFintypeIso`) and are dropped by the general `Pi.isoSubtypeOfIsZero`; on the factors
`v ∈ S` Shapiro's lemma is `tateCohomologyLocalFactorIso`. The components of the composite are
pinned by `tateCohomologySIdelesIso_hom_comp_π`, so that consumers never unfold it.

`Ĥ^q(G, J_L) ≅ ⊕_v Ĥ^q(Gal(L_w/K_v), L_wˣ)` (`tateCohomologyIso`) is NSW's colimit argument, with
`S` running through the finite sets of places containing `S₀ = S_∞ ∪ Ram(L/K)`
(`infiniteOrRamifiedPlaces`, an interval `Set.Ici S₀` of finite sets, a filtered category). Every
idèle of `L` lies in some `J_{L,S}` (`exists_mem_sIdelesOver`, from `iSup_sIdeles_eq_top` for
`L`), so the inclusions `J_{L,S} ⊆ J_L` form a colimit cocone in `Rep ℤ Gal(L/K)`
(`isColimitSIdelesCocone`: the forgetful functors to `ModuleCat ℤ` and to types reflect filtered
colimits, and Mathlib's `Types.FilteredColimit.isColimitOf'` recognises a jointly surjective cocone
with injective legs), and Tate cohomology preserves it (CFT_clean's
`TateCohomology.isColimitTateCohomologyOfIsFiltered`). The coproduct `∐_v Ĥ^q(G_w, L_wˣ)` in
`ModuleCat ℤ` is the same colimit (`isColimitTateCohomologySigmaCocone`) through the maps
`tateCohomologySIdelesToSigma`, `c ↦ ∑_{v ∈ S} ι_v(Sh_v(c_v))`, a finite sum of morphisms of
`ModuleCat ℤ`: their components (Mathlib's `Sigma.π`) are those of `tateCohomologySIdelesIso`, so
they are injective (`Concrete.limit_ext`); they are compatible with the inclusions because the
components `v ∉ S` vanish (`tateCohomologyFunctor_map_sIdelesToLocalFactor_eq_zero`); and they are
jointly surjective, the elements of the coproduct being finite sums of elements of summands
(`ModuleCat.coprodIsoDirectSum`, `DirectSum.induction_on`), the `v`-th summand coming from
`J_L(v) ⊆ J_{L,S₀ ∪ {v}}` (`J_L(v) → J_L(u)`, `x ↦ x_u`, is `1` or `0`). `tateCohomologyIso` is
the comparison of the two colimits (`IsColimit.coconePointUniqueUpToIso`), so its hom is the map
out of the colimit determined by the `tateCohomologySIdelesToSigma`; it is pinned by its
components (`tateCohomologyIso_hom_comp_π`) and summands (`ι_comp_tateCohomologyIso_inv`), and
the consumers never unfold it.

`H¹(G, J_L) = 0` (`isZero_groupCohomology_one`) is `tateCohomologyIso` in degree `1`, read through
Mathlib's `TateCohomology.isoGroupCohomology` (`Ĥⁿ = Hⁿ` for `n ≥ 1`, natural in the module and
generic in the `Fintype` instance of the group, so no `Fintype.ofFinite` bridge is needed): every
summand `H¹(Gal(L_w/K_v), L_wˣ)` is a subsingleton by Hilbert's Satz 90 (Mathlib's instance
`groupCohomology.H1ofAutOnUnitsUnique`, for the finite extension `L_w / K_v`), and a coproduct of
zero objects is zero (`Sigma.hom_ext` on its identity).

`H²(G, J_L) ≅ ⊕_v H²(Gal(L_w/K_v), L_wˣ)` (`groupCohomologyTwoIso`) is `tateCohomologyIso` in
degree two, transported along Mathlib's natural isomorphisms `Ĥ² ≅ H²`
(`TateCohomology.isoGroupCohomology 2`) at `J_L` and at every summand (`Sigma.mapIso`). Its pin
`groupCohomologyTwoIso_hom_apply`, `c ↦ ∑_v ι_v(c_v)` with the local components
`c_v = π_w(res c)` (`localComponent`, NSW (8.1.4) preamble), is read off the components
(`groupCohomologyTwoIso_hom_comp_π`): the `v`-component of `tateCohomologyIso` is the projection
`x ↦ x_v` followed by Tate–Shapiro; under `Ĥⁿ ≅ Hⁿ` (`n ≥ 1`) Tate–Shapiro along the injective
`Place.restrictGal` is Mathlib's Shapiro
(`TateCohomology.tateCohomologyCoindIsoOfInjective_hom_comp_isoGroupCohomology`: naturality,
CFT_clean's `TateCohomology.tateSh_hom_comp_iso` and
`TateCohomology.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`, and the
`Fintype`-instance bridge `tateCohomologyFintypeIso_hom_comp_isoGroupCohomology`), which is
restriction followed by the projection onto the `w`-component (`groupCohomologyLocalFactorIso_hom`).
An element of a coproduct in `ModuleCat` is the finite sum of its components
(`ModuleCat.finsum_ι_π_apply`, through `ModuleCat.coprodIsoDirectSum`), whence the finite sum.

`mem_range_norm_iff_forall` (NSW (8.1.2) in degree `0`) is proved from the definition of the idèlic
norm, not as `Ĥ⁰` of `tateCohomologyIso`, which would need Shapiro's isomorphism made explicit in
degree `0` and the comparison of the norm of `G` on `J_L` with the idèlic norm. The `v`-component
of `N β` is a product of local norms from the places `w ∣ v` (`component_norm`), and these all
have the norm group of the chosen place `over L v` (`Place.range_unitsMap_norm_eq`: `Gal(L/K)` is
transitive on the places over `v`, and `σ_w : L_w ≃ L_{σ w}` is `K_v`-linear). Conversely, local
preimages `γ_v` of the components `α_v` at the places `over L v` glue to an idèle of `L` (Mathlib's
`RestrictedProduct.mkUnit`, with `1` at the other places over `v`), because they can be taken in
`𝒪_wˣ` at the almost all places where `α_v` is a unit and `v ∉ S_∞ ∪ Ram(L/K)`: there `L_w / K_v`
is unramified and local-cft's `LocalField.IsUnramified.norm_units_surjective` applies
(`Place.exists_mem_units_norm_eq_of_notMem_infiniteOrRamifiedPlaces`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.2)–(8.1.4)

## Tags

idèle group, Tate cohomology, local components, inflation, restriction, corestriction
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ClassFieldTheory

namespace IsGlobalField.IdeleGroup

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The `S`-idèles of `L` for a set `S` of places of `K`: the idèles which are units at every place
`w` of `L` with `w|_K ∉ S`, i.e. `J_{L,S} = ∏_{v ∈ S} J_L(v) × ∏_{v ∉ S} U_L(v) ≤ J_L`. (NSW (8.1.2)
proof: `I_K^S`, for the extension `L` and the places over `S`.) -/
-- blueprint: def:s-idele-rep
def sIdelesOver [FiniteDimensional K L] (S : Finset (Place K)) : Subgroup (IdeleGroup L) :=
  ⨅ (w : Place L) (_ : w.comap K ∉ S), (w.integers.toSubmonoid.units).comap (component L w)

variable {K L}

/-- An idèle lies in `J_{L,S}` iff its component at every place `w` of `L` with `w|_K ∉ S` is a
unit of `𝒪_w`. -/
-- blueprint: def:s-idele-rep
theorem mem_sIdelesOver_iff [FiniteDimensional K L] {S : Finset (Place K)} {x : IdeleGroup L} :
    x ∈ sIdelesOver K L S ↔
      ∀ w : Place L, w.comap K ∉ S → component L w x ∈ w.integers.toSubmonoid.units := by
  simp only [sIdelesOver, Subgroup.mem_iInf, Subgroup.mem_comap]

/-- `Gal(L/K)` preserves `J_{L,S}`: `σ` permutes the places of `L`, preserving those over the
places outside `S` (`Place.comap_smul`), and `σ_{σ⁻¹w}` maps `𝒪_{σ⁻¹w}ˣ` into `𝒪_wˣ`
(`component_smul_mem_units`). (NSW (8.1.2) proof: `I_K^S` is a `G`-submodule of `I_K`.) -/
-- blueprint: def:s-idele-rep
theorem smul_mem_sIdelesOver [FiniteDimensional K L] {S : Finset (Place K)} (σ : Gal(L/K))
    {x : IdeleGroup L} (hx : x ∈ sIdelesOver K L S) : σ • x ∈ sIdelesOver K L S := by
  rw [mem_sIdelesOver_iff] at hx ⊢
  exact fun w hw ↦ component_smul_mem_units σ (hx _ (by rwa [Place.comap_smul]))

variable (K L)

/-- `Gal(L/K)` acts on `J_{L,S}` by restricting its action on `J_L`, which preserves `J_{L,S}`
(`smul_mem_sIdelesOver`). Pinned by `sIdelesOver.val_smul` (`rfl`). A global instance: the
subgroup `sIdelesOver K L S` is a named type with no competing action. (NSW (8.1.2) proof.) -/
-- blueprint: def:s-idele-rep
instance sIdelesOver.instMulDistribMulAction [FiniteDimensional K L] (S : Finset (Place K)) :
    MulDistribMulAction Gal(L/K) (sIdelesOver K L S) where
  smul σ x := ⟨σ • (x : IdeleGroup L), smul_mem_sIdelesOver σ x.property⟩
  one_smul x := Subtype.ext (one_smul _ (x : IdeleGroup L))
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ (x : IdeleGroup L))
  smul_mul σ x y := Subtype.ext (smul_mul' σ (x : IdeleGroup L) y)
  smul_one σ := Subtype.ext (smul_one σ)

variable {K L} in
/-- The Galois action on `J_{L,S}` is the action on `J_L`: `↑(σ • x) = σ • ↑x`. -/
-- blueprint: def:s-idele-rep
@[simp, norm_cast]
theorem sIdelesOver.val_smul [FiniteDimensional K L] {S : Finset (Place K)} (σ : Gal(L/K))
    (x : sIdelesOver K L S) :
    ((σ • x : sIdelesOver K L S) : IdeleGroup L) = σ • (x : IdeleGroup L) :=
  rfl

/-- `J_{L,S} = ∏_{v ∈ S} J_L(v) × ∏_{v ∉ S} U_L(v)` as a `Gal(L/K)`-representation, for a finite set
`S` of places of `K` (a submodule of `J_L`, with the restricted action
`sIdelesOver.instMulDistribMulAction`). (NSW (8.1.2) proof: `I_K^S`.) -/
-- blueprint: def:s-idele-rep
def sIdelesRep [FiniteDimensional K L] (S : Finset (Place K)) : Rep ℤ Gal(L/K) :=
  Rep.ofMulDistribMulAction Gal(L/K) (sIdelesOver K L S)

/-! ### The `S`-idèles as a product of local factors

`J_{L,S} = ∏_{v ∈ S} J_L(v) × ∏_{v ∉ S} U_L(v)`. An idèle `x` is the product of its projections
`x_v ∈ J_L(v)` (`localFactorProj`: the components of `x` at the places over `v`, `1` elsewhere).
For `x ∈ J_{L,S}` the projection `x_v` lies in `J_{L,S} ∩ J_L(v)` (`sIdelesLocalFactor`), which is
`J_L(v)` for `v ∈ S` and `U_L(v)` for `v ∉ S`; conversely a family of elements of the
`J_{L,S} ∩ J_L(v)` glues to an idèle of `J_{L,S}`, since its components are units at the places
over `v ∉ S`, and there are finitely many places over `S`. So `J_{L,S}` is the product of the
`J_{L,S} ∩ J_L(v)` in `Rep ℤ Gal(L/K)` (`sIdelesRepIsoPi`). -/

variable {K L} in
/-- An idèle is determined by its components. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:s-idele-cohomology
theorem eq_of_forall_component_eq {x y : IdeleGroup L}
    (h : ∀ u : Place L, component L u x = component L u y) : x = y :=
  Units.ext (Subtype.ext (funext fun u ↦ congrArg Units.val (h u)))

/-- The projection `J_L → J_L(v)`, `x ↦ x_v = ∏_{w ∣ v} ι_w(x_w)`, onto the local factor at a
place `v` of `K`: the idèle with component `x_w` at every place `w ∣ v` of `L` and `1` elsewhere
(`component_localFactorProj`), the finite product (`Place.finite_comap_eq`) over the places
`w ∣ v` of the embeddings `ofCompletion` of the components. (NSW (8.1.2) proof: the projection of
`I_K^S = ∏_{𝔭 ∈ S} I_K(𝔭) × ∏_{𝔭 ∉ S} U_K(𝔭)` onto its factors.) -/
-- blueprint: thm:s-idele-cohomology
def localFactorProj [FiniteDimensional K L] (v : Place K) : IdeleGroup L →* IdeleGroup L :=
  ∏ w ∈ (Place.finite_comap_eq (L := L) v).toFinset, (ofCompletion L w).comp (component L w)

variable {K L}

open Classical in
/-- The components of `localFactorProj v x`: `x_w` at the places `w ∣ v`, `1` elsewhere
(`component_ofCompletion_self`, `component_ofCompletion_of_ne`). -/
-- blueprint: thm:s-idele-cohomology
theorem component_localFactorProj [FiniteDimensional K L] (v : Place K) (x : IdeleGroup L)
    (u : Place L) :
    component L u (localFactorProj K L v x) = if u.comap K = v then component L u x else 1 := by
  have hT (w : Place L) : w ∈ (Place.finite_comap_eq (L := L) v).toFinset ↔ w.comap K = v :=
    Set.Finite.mem_toFinset _
  rw [localFactorProj, MonoidHom.finsetProd_apply, map_prod]
  simp only [MonoidHom.comp_apply]
  split_ifs with hu
  · rw [Finset.prod_eq_single u (fun w _ hwu ↦ component_ofCompletion_of_ne (Ne.symm hwu) _)
      fun h ↦ (h ((hT u).2 hu)).elim, component_ofCompletion_self]
  · refine Finset.prod_eq_one fun w hw ↦ component_ofCompletion_of_ne (fun h ↦ hu ?_) _
    rw [h]
    exact (hT w).1 hw

/-- At a place `w ∣ v`, the component of `x_v` is `x_w`. -/
-- blueprint: thm:s-idele-cohomology
theorem component_localFactorProj_of_eq [FiniteDimensional K L] {v : Place K} (x : IdeleGroup L)
    {u : Place L} (hu : u.comap K = v) :
    component L u (localFactorProj K L v x) = component L u x := by
  rw [component_localFactorProj, ite_eq_left hu]

/-- At a place `w ∤ v`, the component of `x_v` is `1`. -/
-- blueprint: thm:s-idele-cohomology
theorem component_localFactorProj_of_ne [FiniteDimensional K L] {v : Place K} (x : IdeleGroup L)
    {u : Place L} (hu : u.comap K ≠ v) :
    component L u (localFactorProj K L v x) = 1 := by
  rw [component_localFactorProj, ite_eq_right hu]

/-- `x_v ∈ J_L(v)`. -/
-- blueprint: thm:s-idele-cohomology
theorem localFactorProj_mem_localFactor [FiniteDimensional K L] (v : Place K) (x : IdeleGroup L) :
    localFactorProj K L v x ∈ localFactor K L v :=
  mem_localFactor_iff.2 fun _ hu ↦ component_localFactorProj_of_ne x hu

/-- `x ∈ J_{L,S} → x_v ∈ J_{L,S}`: the components of `x_v` are those of `x` or `1`. -/
-- blueprint: thm:s-idele-cohomology
theorem localFactorProj_mem_sIdelesOver [FiniteDimensional K L] {S : Finset (Place K)}
    (v : Place K) {x : IdeleGroup L} (hx : x ∈ sIdelesOver K L S) :
    localFactorProj K L v x ∈ sIdelesOver K L S := by
  refine mem_sIdelesOver_iff.2 fun u hu ↦ ?_
  by_cases huv : u.comap K = v
  · rw [component_localFactorProj_of_eq x huv]
    exact mem_sIdelesOver_iff.1 hx u hu
  · rw [component_localFactorProj_of_ne x huv]
    exact one_mem _

/-- The projection `x ↦ x_v` is `Gal(L/K)`-equivariant: `σ` preserves the places over `v`
(`Place.comap_smul`), and `(σx)_w = σ_{σ⁻¹w}(x_{σ⁻¹w})` (`component_smul`). -/
-- blueprint: thm:s-idele-cohomology
theorem localFactorProj_smul [FiniteDimensional K L] (v : Place K) (σ : Gal(L/K))
    (x : IdeleGroup L) : localFactorProj K L v (σ • x) = σ • localFactorProj K L v x := by
  refine eq_of_forall_component_eq fun u ↦ Units.ext ?_
  rw [component_smul]
  by_cases hu : u.comap K = v
  · have hu' : (σ⁻¹ • u).comap K = v := (Place.comap_smul _ _).trans hu
    rw [component_localFactorProj_of_eq _ hu, component_localFactorProj_of_eq _ hu',
      component_smul]
  · have hu' : (σ⁻¹ • u).comap K ≠ v := fun h ↦ hu ((Place.comap_smul _ _).symm.trans h)
    rw [component_localFactorProj_of_ne _ hu, component_localFactorProj_of_ne _ hu',
      Units.val_one, Units.val_one, map_one]

/-- An idèle is determined by its projections to the local factors: its component at `w` is that
of its projection to `J_L(w|_K)`. -/
-- blueprint: thm:s-idele-cohomology
theorem eq_of_forall_localFactorProj_eq [FiniteDimensional K L] {x y : IdeleGroup L}
    (h : ∀ v : Place K, localFactorProj K L v x = localFactorProj K L v y) : x = y := by
  refine eq_of_forall_component_eq fun u ↦ ?_
  have := congrArg (component L u) (h (u.comap K))
  rwa [component_localFactorProj_of_eq _ rfl, component_localFactorProj_of_eq _ rfl] at this

variable (K L)

/-- `J_{L,S} ∩ J_L(v)`, the idèles of `J_{L,S}` concentrated at the places over `v`: `J_L(v)` if
`v ∈ S` (`sIdelesLocalFactor_eq_localFactor`), `U_L(v)` if `v ∉ S`
(`sIdelesLocalFactor_eq_localUnits`). (NSW (8.1.2) proof: the factors of `I_K^S`.) -/
-- blueprint: thm:s-idele-cohomology
def sIdelesLocalFactor [FiniteDimensional K L] (S : Finset (Place K)) (v : Place K) :
    Subgroup (IdeleGroup L) :=
  localFactor K L v ⊓ sIdelesOver K L S

variable {K L}

/-- `Gal(L/K)` preserves `J_{L,S} ∩ J_L(v)` (`smul_mem_localFactor`, `smul_mem_sIdelesOver`). -/
-- blueprint: thm:s-idele-cohomology
theorem smul_mem_sIdelesLocalFactor [FiniteDimensional K L] {S : Finset (Place K)} {v : Place K}
    (σ : Gal(L/K)) {x : IdeleGroup L} (hx : x ∈ sIdelesLocalFactor K L S v) :
    σ • x ∈ sIdelesLocalFactor K L S v :=
  ⟨smul_mem_localFactor σ hx.1, smul_mem_sIdelesOver σ hx.2⟩

variable (K L)

/-- `Gal(L/K)` acts on `J_{L,S} ∩ J_L(v)` by restricting its action on `J_L`
(`smul_mem_sIdelesLocalFactor`). Pinned by `sIdelesLocalFactor.val_smul` (`rfl`). A global
instance: the subgroup `sIdelesLocalFactor K L S v` is a named type with no competing action. -/
-- blueprint: thm:s-idele-cohomology
instance sIdelesLocalFactor.instMulDistribMulAction [FiniteDimensional K L]
    (S : Finset (Place K)) (v : Place K) :
    MulDistribMulAction Gal(L/K) (sIdelesLocalFactor K L S v) where
  smul σ x := ⟨σ • (x : IdeleGroup L), smul_mem_sIdelesLocalFactor σ x.property⟩
  one_smul x := Subtype.ext (one_smul _ (x : IdeleGroup L))
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ (x : IdeleGroup L))
  smul_mul σ x y := Subtype.ext (smul_mul' σ (x : IdeleGroup L) y)
  smul_one σ := Subtype.ext (smul_one σ)

variable {K L} in
/-- The Galois action on `J_{L,S} ∩ J_L(v)` is the action on `J_L`: `↑(σ • x) = σ • ↑x`. -/
-- blueprint: thm:s-idele-cohomology
@[simp, norm_cast]
theorem sIdelesLocalFactor.val_smul [FiniteDimensional K L] {S : Finset (Place K)} {v : Place K}
    (σ : Gal(L/K)) (x : sIdelesLocalFactor K L S v) :
    ((σ • x : sIdelesLocalFactor K L S v) : IdeleGroup L) = σ • (x : IdeleGroup L) :=
  rfl

/-- `J_{L,S} ∩ J_L(v)` as a `Gal(L/K)`-representation. -/
-- blueprint: thm:s-idele-cohomology
def sIdelesLocalFactorRep [FiniteDimensional K L] (S : Finset (Place K)) (v : Place K) :
    Rep ℤ Gal(L/K) :=
  Rep.ofMulDistribMulAction Gal(L/K) (sIdelesLocalFactor K L S v)

variable {K L} in
/-- For `v ∈ S`, `J_{L,S} ∩ J_L(v) = J_L(v)`: the elements of `J_L(v)` are `1` at the places not
over `v`, in particular at those not over `S`. -/
-- blueprint: thm:s-idele-cohomology
theorem sIdelesLocalFactor_eq_localFactor [FiniteDimensional K L] {S : Finset (Place K)}
    {v : Place K} (hv : v ∈ S) : sIdelesLocalFactor K L S v = localFactor K L v :=
  inf_eq_left.2 fun x hx ↦ mem_sIdelesOver_iff.2 fun u hu ↦ by
    rw [mem_localFactor_iff.1 hx u fun h ↦ hu (h ▸ hv)]
    exact one_mem _

variable {K L} in
/-- For `v ∉ S`, `J_{L,S} ∩ J_L(v) = U_L(v)`: at the places over `v` both ask for units of the
integers, elsewhere both ask for `1`. -/
-- blueprint: thm:s-idele-cohomology
theorem sIdelesLocalFactor_eq_localUnits [FiniteDimensional K L] {S : Finset (Place K)}
    {v : Place K} (hv : v ∉ S) : sIdelesLocalFactor K L S v = localUnits K L v := by
  ext x
  rw [sIdelesLocalFactor, Subgroup.mem_inf, mem_localUnits_iff, mem_sIdelesOver_iff]
  refine and_congr_right fun hx ↦ ⟨fun h u hu ↦ h u (hu ▸ hv), fun h u hu ↦ ?_⟩
  by_cases huv : u.comap K = v
  · exact h u huv
  · rw [mem_localFactor_iff.1 hx u huv]
    exact one_mem _

/-- The projection `J_{L,S} → J_{L,S} ∩ J_L(v)`, `x ↦ x_v`, as a map of `Gal(L/K)`-modules
(`localFactorProj_smul`). Pinned by `sIdelesProj_hom_apply`. -/
-- blueprint: thm:s-idele-cohomology
def sIdelesProj [FiniteDimensional K L] (S : Finset (Place K)) (v : Place K) :
    sIdelesRep K L S ⟶ sIdelesLocalFactorRep K L S v :=
  Rep.ofHom
    { toLinearMap := (((localFactorProj K L v).comp (sIdelesOver K L S).subtype).codRestrict _
        fun x ↦ Subgroup.mem_inf.2 ⟨localFactorProj_mem_localFactor v _,
          localFactorProj_mem_sIdelesOver v x.property⟩).toAdditive.toIntLinearMap
      isIntertwining' := fun σ ↦ LinearMap.ext fun _ ↦ congrArg Additive.ofMul <|
        Subtype.ext (localFactorProj_smul v σ _) }

/-- `sIdelesProj` is `x ↦ x_v`. -/
-- blueprint: thm:s-idele-cohomology
theorem sIdelesProj_hom_apply [FiniteDimensional K L] (S : Finset (Place K)) (v : Place K)
    (x : sIdelesRep K L S) :
    ((Additive.toMul ((sIdelesProj K L S v).hom x) : sIdelesLocalFactor K L S v) : IdeleGroup L) =
      localFactorProj K L v ((Additive.toMul x : sIdelesOver K L S) : IdeleGroup L) :=
  rfl

variable {K L} in
/-- A family `y_v ∈ J_{L,S} ∩ J_L(v)` is the family of projections of one idèle `x ∈ J_{L,S}`:
`x_w = (y_{w|_K})_w`, a unit idèle because `(y_v)_w ∈ 𝒪_wˣ` for `v ∉ S` and there are finitely many
places over `S` (`Place.finite_comap_eq`). (NSW (8.1.2) proof: `I_K^S` is the product of its
factors.) -/
-- blueprint: thm:s-idele-cohomology
theorem exists_mem_sIdelesOver_forall_localFactorProj_eq [FiniteDimensional K L]
    {S : Finset (Place K)} (y : ∀ v : Place K, sIdelesLocalFactor K L S v) :
    ∃ x ∈ sIdelesOver K L S, ∀ v, localFactorProj K L v x = y v := by
  -- the places over `S` are finitely many
  have hfin : {u : Place L | u.comap K ∈ S}.Finite :=
    S.finite_toSet.preimage' fun v _ ↦ Place.finite_comap_eq (L := L) v
  let z : ∀ u : Place L, (u.completion)ˣ := fun u ↦ component L u (y (u.comap K))
  have hz (u : Place L) (hu : u.comap K ∉ S) : z u ∈ u.integers.toSubmonoid.units :=
    mem_sIdelesOver_iff.1 (Subgroup.mem_inf.1 (y (u.comap K)).property).2 u hu
  let x : IdeleGroup L := RestrictedProduct.mkUnit z <| by
    filter_upwards [hfin.compl_mem_cofinite] with u hu
    exact hz u hu
  have hx (u : Place L) : component L u x = z u := Units.ext rfl
  refine ⟨x, mem_sIdelesOver_iff.2 fun u hu ↦ (hx u).symm ▸ hz u hu, fun v ↦ ?_⟩
  refine eq_of_forall_component_eq fun u ↦ ?_
  by_cases huv : u.comap K = v
  · subst huv
    rw [component_localFactorProj_of_eq _ rfl, hx]
  · rw [component_localFactorProj_of_ne _ huv,
      mem_localFactor_iff.1 (Subgroup.mem_inf.1 (y v).property).1 u huv]

/-- The map `J_{L,S} → ∏_v (J_{L,S} ∩ J_L(v))` into the product in `Rep ℤ Gal(L/K)`, with
components the projections `x ↦ x_v` (`sIdelesProj`). -/
-- blueprint: thm:s-idele-cohomology
def sIdelesRepToPi [FiniteDimensional K L] (S : Finset (Place K)) :
    sIdelesRep K L S ⟶ ∏ᶜ sIdelesLocalFactorRep K L S :=
  Pi.lift (sIdelesProj K L S)

/-- `J_{L,S} → ∏_v (J_{L,S} ∩ J_L(v))` is bijective: read through the elements of the product
(Mathlib's `Concrete.productEquiv`; the forgetful functor of `Rep` preserves products, being
`forget₂ (Rep ℤ G) (ModuleCat ℤ) ⋙ forget (ModuleCat ℤ)`), it is `x ↦ (x_v)_v`, injective by
`eq_of_forall_localFactorProj_eq` and surjective by
`exists_mem_sIdelesOver_forall_localFactorProj_eq`. -/
-- blueprint: thm:s-idele-cohomology
theorem sIdelesRepToPi_bijective [FiniteDimensional K L] (S : Finset (Place K)) :
    Function.Bijective (sIdelesRepToPi K L S).hom := by
  have : PreservesLimit (Discrete.functor (sIdelesLocalFactorRep K L S))
      (forget (Rep ℤ Gal(L/K))) :=
    preservesLimit_of_natIso _ (eqToIso (HasForget₂.forget_comp (D := ModuleCat ℤ)))
  rw [← (Concrete.productEquiv (sIdelesLocalFactorRep K L S)).comp_bijective]
  have h : ⇑(Concrete.productEquiv (sIdelesLocalFactorRep K L S)) ∘ ⇑(sIdelesRepToPi K L S).hom =
      fun x v ↦ (sIdelesProj K L S v).hom x := by
    funext x v
    rw [Function.comp_apply, Concrete.productEquiv_apply_apply, sIdelesRepToPi]
    exact Pi.lift_comp_π_apply _ v x
  rw [h]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · refine congrArg Additive.ofMul
      (Subtype.ext (eq_of_forall_localFactorProj_eq (K := K) fun v ↦ ?_))
    exact congrArg (fun z ↦ ((Additive.toMul z : sIdelesLocalFactor K L S v) : IdeleGroup L))
      (congrFun hxy v)
  · obtain ⟨x, hx, hxy⟩ := exists_mem_sIdelesOver_forall_localFactorProj_eq
      (fun v ↦ Additive.toMul (y v))
    exact ⟨Additive.ofMul ⟨x, hx⟩, funext fun v ↦ congrArg Additive.ofMul (Subtype.ext (hxy v))⟩

/-- **`J_{L,S}` is the product of its local factors**: `J_{L,S} ≅ ∏_v (J_{L,S} ∩ J_L(v))` in
`Rep ℤ Gal(L/K)`, the factors being `J_L(v)` for `v ∈ S` and `U_L(v)` for `v ∉ S`. The isomorphism
is the explicit `sIdelesRepToPi`, `x ↦ (x_v)_v`, an isomorphism because it is bijective
(`sIdelesRepToPi_bijective`; the forgetful functor of `Rep` reflects isomorphisms). (NSW (8.1.2)
proof: `I_K^S = ∏_{𝔭 ∈ S} I_K(𝔭) × ∏_{𝔭 ∉ S} U_K(𝔭)`.) -/
-- blueprint: thm:s-idele-cohomology
def sIdelesRepIsoPi [FiniteDimensional K L] (S : Finset (Place K)) :
    sIdelesRep K L S ≅ ∏ᶜ sIdelesLocalFactorRep K L S :=
  haveI : IsIso (sIdelesRepToPi K L S) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (sIdelesRepToPi_bijective K L S)
  asIso (sIdelesRepToPi K L S)

/-- For `v ∈ S`, `J_{L,S} ∩ J_L(v) ≅ J_L(v)` as representations: the identity on elements
(`sIdelesLocalFactor_eq_localFactor`). -/
-- blueprint: thm:s-idele-cohomology
def sIdelesLocalFactorRepIsoLocalFactorRep [FiniteDimensional K L] {S : Finset (Place K)}
    {v : Place K} (hv : v ∈ S) : sIdelesLocalFactorRep K L S v ≅ localFactorRep K L v :=
  Rep.mkIso <| .mk (MulEquiv.subgroupCongr
    (sIdelesLocalFactor_eq_localFactor hv)).toAdditive.toIntLinearEquiv fun _ ↦ rfl

/-- For `v ∉ S`, `J_{L,S} ∩ J_L(v) ≅ U_L(v)` as representations: the identity on elements
(`sIdelesLocalFactor_eq_localUnits`). -/
-- blueprint: thm:s-idele-cohomology
def sIdelesLocalFactorRepIsoLocalUnitsRep [FiniteDimensional K L] {S : Finset (Place K)}
    {v : Place K} (hv : v ∉ S) : sIdelesLocalFactorRep K L S v ≅ localUnitsRep K L v :=
  Rep.mkIso <| .mk (MulEquiv.subgroupCongr
    (sIdelesLocalFactor_eq_localUnits hv)).toAdditive.toIntLinearEquiv fun _ ↦ rfl

/-- **The factors outside `S` are cohomologically trivial**: for `v ∉ S ⊇ S_∞ ∪ Ram(L/K)`,
`Ĥⁿ(G, J_{L,S} ∩ J_L(v)) = Ĥⁿ(G, U_L(v)) = 0`: `v` is finite and unramified in `L`, so `U_L(v)` is
cohomologically trivial (`tateTrivial_localUnitsRep_of_isUnramifiedIn`), in particular for `G`
itself (CFT_clean's `TateCohomology.isZero_tateCohomology_of_tateTrivial`). (NSW VIII §1 before
(8.1.2), by (7.1.2)(i).) -/
-- blueprint: thm:s-idele-cohomology
theorem isZero_tateCohomology_sIdelesLocalFactorRep [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] {S : Finset (Place K)} (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S) {v : Place K}
    (hv : v ∉ S) (n : ℤ) : IsZero (tateCohomology (sIdelesLocalFactorRep K L S v) n) := by
  rcases v with v | v
  · have hT := tateTrivial_localUnitsRep_of_isUnramifiedIn K L v (not_not.1 (mt (hS₂ v) hv))
    exact ((TateCohomology.isZero_tateCohomology_of_tateTrivial hT n).of_iso
      (TateCohomology.tateCohomologyFintypeIso _ _ _ n)).of_iso
        ((tateCohomologyFunctor n).mapIso (sIdelesLocalFactorRepIsoLocalUnitsRep K L hv))
  · exact (hv (hS₁ ⟨v, rfl⟩)).elim

open Classical in
/-- **A product of objects that are zero outside `p` is the product over `p`**:
`∏ᶜ X ≅ ∏ᶜ_{i : {i // p i}} X i` when `X i` is a zero object for every `i` with `¬ p i`. The
morphism is the restriction to the factors in `p`, its inverse is `Pi.π` on the factors in `p` and
the unique morphism to the zero object elsewhere. (Not in NSW; category theory, used to drop the
cohomologically trivial factors of `J_{L,S}`.) -/
-- blueprint: thm:s-idele-cohomology
def _root_.CategoryTheory.Limits.Pi.isoSubtypeOfIsZero {C : Type*} [Category C] {ι : Type*}
    (X : ι → C) (p : ι → Prop) (h : ∀ i, ¬ p i → IsZero (X i)) [HasProduct X]
    [HasProduct fun i : Subtype p ↦ X i] :
    ∏ᶜ X ≅ ∏ᶜ fun i : Subtype p ↦ X i where
  hom := Pi.lift fun i ↦ Pi.π X i
  inv := Pi.lift fun i ↦ if hi : p i then Pi.π (fun j : Subtype p ↦ X j) ⟨i, hi⟩
    else (h i hi).from_ _
  hom_inv_id := Pi.hom_ext _ _ fun i ↦ by
    by_cases hi : p i
    · simp [hi]
    · exact (h i hi).eq_of_tgt _ _
  inv_hom_id := Pi.hom_ext _ _ fun i ↦ by simp [i.property]

/-- The components of `Pi.isoSubtypeOfIsZero` are the projections. -/
-- blueprint: thm:s-idele-cohomology
@[reassoc (attr := simp)]
theorem _root_.CategoryTheory.Limits.Pi.isoSubtypeOfIsZero_hom_comp_π {C : Type*} [Category C]
    {ι : Type*} (X : ι → C) (p : ι → Prop) (h : ∀ i, ¬ p i → IsZero (X i)) [HasProduct X]
    [HasProduct fun i : Subtype p ↦ X i] (i : Subtype p) :
    (Pi.isoSubtypeOfIsZero X p h).hom ≫ Pi.π _ i = Pi.π X i :=
  Pi.lift_comp_π _ i

/-- **Cohomology of `S`-idèles**: if `S ⊇ S_∞` contains the places ramified in `L`, then
`Ĥ^q(G, J_{L,S}) ≅ ⊕_{v ∈ S} Ĥ^q(Gal(L_w/K_v), L_wˣ)` for all `q ∈ ℤ`. (NSW (8.1.2) proof; hard node
2 (b).) The composite of `J_{L,S} ≅ ∏_v (J_{L,S} ∩ J_L(v))` (`sIdelesRepIsoPi`), CFT_clean's
`TateCohomology.tateCohomologyPiIso` (Tate cohomology of a finite group commutes with products), the
omission of the factors `v ∉ S`, whose cohomology vanishes
(`isZero_tateCohomology_sIdelesLocalFactorRep`, `Pi.isoSubtypeOfIsZero`), and, for `v ∈ S`,
`J_{L,S} ∩ J_L(v) = J_L(v)` followed by Shapiro (`tateCohomologyLocalFactorIso`). Pinned by
`tateCohomologySIdelesIso_hom_comp_π`. Deviation: NSW's direct sum over the finite set `S` is the
product `∏ᶜ`. -/
-- blueprint: thm:s-idele-cohomology
def tateCohomologySIdelesIso [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S) (n : ℤ) :
    tateCohomology (sIdelesRep K L S) n ≅
      ∏ᶜ fun v : S => tateCohomology
        (Rep.ofAlgebraAutOnUnits (v : Place K).completion (Place.over L (v : Place K)).completion)
        n :=
  (tateCohomologyFunctor n).mapIso (sIdelesRepIsoPi K L S) ≪≫
    TateCohomology.tateCohomologyPiIso (sIdelesLocalFactorRep K L S) n ≪≫
    Pi.isoSubtypeOfIsZero _ (· ∈ S)
      (fun _ hv ↦ isZero_tateCohomology_sIdelesLocalFactorRep K L hS₁ hS₂ hv n) ≪≫
    Pi.mapIso fun v : S ↦
      (tateCohomologyFunctor n).mapIso (sIdelesLocalFactorRepIsoLocalFactorRep K L v.property) ≪≫
        tateCohomologyLocalFactorIso K L v n

/-- The projection `J_{L,S} → J_L(v)`, `x ↦ x_v`, as a map of `Gal(L/K)`-modules
(`localFactorProj_smul`). Pinned by `sIdelesToLocalFactor_hom_apply`. -/
-- blueprint: thm:s-idele-cohomology
def sIdelesToLocalFactor [FiniteDimensional K L] (S : Finset (Place K)) (v : Place K) :
    sIdelesRep K L S ⟶ localFactorRep K L v :=
  Rep.ofHom
    { toLinearMap := (((localFactorProj K L v).comp (sIdelesOver K L S).subtype).codRestrict _
        fun _ ↦ localFactorProj_mem_localFactor v _).toAdditive.toIntLinearMap
      isIntertwining' := fun σ ↦ LinearMap.ext fun _ ↦ congrArg Additive.ofMul <|
        Subtype.ext (localFactorProj_smul v σ _) }

/-- `sIdelesToLocalFactor` is `x ↦ x_v`. -/
-- blueprint: thm:s-idele-cohomology
theorem sIdelesToLocalFactor_hom_apply [FiniteDimensional K L] (S : Finset (Place K))
    (v : Place K) (x : sIdelesRep K L S) :
    ((Additive.toMul ((sIdelesToLocalFactor K L S v).hom x) : localFactor K L v) : IdeleGroup L) =
      localFactorProj K L v ((Additive.toMul x : sIdelesOver K L S) : IdeleGroup L) :=
  rfl

/-- **The components of `tateCohomologySIdelesIso`**: the `v`-component, `v ∈ S`, is the map
`Ĥⁿ(G, J_{L,S}) → Ĥⁿ(G, J_L(v))` induced by the projection `x ↦ x_v` followed by Shapiro's
isomorphism `Ĥⁿ(G, J_L(v)) ≅ Ĥⁿ(Gal(L_w/K_v), L_wˣ)` (`tateCohomologyLocalFactorIso`). (NSW (8.1.2)
proof.) -/
-- blueprint: thm:s-idele-cohomology
theorem tateCohomologySIdelesIso_hom_comp_π [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S) (n : ℤ) (v : S) :
    (tateCohomologySIdelesIso K L S hS₁ hS₂ n).hom ≫ Pi.π _ v =
      (tateCohomologyFunctor n).map (sIdelesToLocalFactor K L S v) ≫
        (tateCohomologyLocalFactorIso K L v n).hom := by
  rw [show sIdelesToLocalFactor K L S v =
      sIdelesProj K L S v ≫ (sIdelesLocalFactorRepIsoLocalFactorRep K L v.property).hom from rfl]
  simp only [tateCohomologySIdelesIso, Iso.trans_hom, Category.assoc, Functor.mapIso_hom,
    Pi.mapIso_hom_π, Pi.isoSubtypeOfIsZero_hom_comp_π_assoc,
    TateCohomology.tateCohomologyPiIso_hom_comp_π_assoc, sIdelesRepIsoPi, asIso_hom,
    sIdelesRepToPi, Functor.map_comp]
  rw [← Functor.map_comp_assoc, Pi.lift_comp_π]

/-- **The places outside `S` contribute nothing**: for `v ∉ S ⊇ S_∞ ∪ Ram(L/K)`, the projection
`J_{L,S} → J_L(v)` induces `0` on Tate cohomology: it factors through `J_{L,S} ∩ J_L(v) = U_L(v)`,
whose Tate cohomology vanishes (`isZero_tateCohomology_sIdelesLocalFactorRep`). (NSW (8.1.2)
proof.) -/
-- blueprint: thm:s-idele-cohomology
theorem tateCohomologyFunctor_map_sIdelesToLocalFactor_eq_zero [IsGlobalField K]
    [FiniteDimensional K L] [IsGalois K L] {S : Finset (Place K)} (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S) {v : Place K}
    (hv : v ∉ S) (n : ℤ) : (tateCohomologyFunctor n).map (sIdelesToLocalFactor K L S v) = 0 := by
  let ι : sIdelesLocalFactorRep K L S v ⟶ localFactorRep K L v :=
    Rep.ofHom
      { toLinearMap := (Subgroup.inclusion inf_le_left).toAdditive.toIntLinearMap
        isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  rw [show sIdelesToLocalFactor K L S v = sIdelesProj K L S v ≫ ι from rfl, Functor.map_comp,
    (isZero_tateCohomology_sIdelesLocalFactorRep K L hS₁ hS₂ hv n).eq_zero_of_tgt
      ((tateCohomologyFunctor n).map (sIdelesProj K L S v)), zero_comp]

/-! ### The idèle group as the directed union of the `S`-idèles

`J_L = ⋃_S J_{L,S}` is a directed union of `Gal(L/K)`-submodules (`exists_mem_sIdelesOver`, from
`iSup_sIdeles_eq_top` for `L`), so `J_L` is the colimit in `Rep ℤ Gal(L/K)` of the diagram
`S ↦ J_{L,S}` over the finite sets `S` containing a fixed finite set `S₀`
(`isColimitSIdelesCocone`), and the Tate cohomology of the finite group `Gal(L/K)` commutes with
this filtered colimit (`isColimitTateCohomologySIdelesCocone`, CFT_clean's
`TateCohomology.isColimitTateCohomologyOfIsFiltered`). -/

variable {K L} in
/-- The `S`-idèles grow with `S`: `J_{L,S} ≤ J_{L,T}` for `S ⊆ T`. (NSW (8.1.2) proof: the
transition maps of `I_K = lim_S I_K^S` are the inclusions.) -/
-- blueprint: thm:idele-cohomology
theorem sIdelesOver_mono [FiniteDimensional K L] {S T : Finset (Place K)} (h : S ⊆ T) :
    sIdelesOver K L S ≤ sIdelesOver K L T :=
  fun _ hx ↦ mem_sIdelesOver_iff.2 fun w hw ↦ mem_sIdelesOver_iff.1 hx w fun hS ↦ hw (h hS)

variable {K L} in
/-- Every idèle of `L` is an `S`-idèle for a finite set `S` of places of `K` containing a given
finite set `S₀`: it lies in `J_{L,T}` for a finite set `T` of places of `L` (`iSup_sIdeles_eq_top`
for `L`, a directed union by `sIdeles_mono`), hence in `J_{L,S}` for `S = S₀ ∪ T|_K`. (NSW (8.1.2)
proof: `I_K = ⋃_S I_K^S`.) -/
-- blueprint: thm:idele-cohomology
theorem exists_mem_sIdelesOver [FiniteDimensional K L] (S₀ : Finset (Place K))
    (x : IdeleGroup L) : ∃ S : Finset (Place K), S₀ ⊆ S ∧ x ∈ sIdelesOver K L S := by
  obtain ⟨T, hT⟩ := (Subgroup.mem_iSup_of_directed (sIdeles_mono L).directed_le).1
    ((iSup_sIdeles_eq_top L).symm ▸ Subgroup.mem_top x : x ∈ ⨆ T, sIdeles L T)
  classical
  refine ⟨S₀ ∪ T.image (Place.comap K), Finset.subset_union_left,
    mem_sIdelesOver_iff.2 fun w hw ↦ ?_⟩
  exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hT w)
    fun h ↦ hw (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))

/-- The inclusion `J_{L,S} ⊆ J_{L,T}` for `S ⊆ T` (`sIdelesOver_mono`), as a map of
`Gal(L/K)`-modules. -/
-- blueprint: thm:idele-cohomology
def sIdelesInclusion [FiniteDimensional K L] {S T : Finset (Place K)} (h : S ⊆ T) :
    sIdelesRep K L S ⟶ sIdelesRep K L T :=
  Rep.ofHom
    { toLinearMap := (Subgroup.inclusion (sIdelesOver_mono h)).toAdditive.toIntLinearMap
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }

/-- The inclusion `J_{L,S} ⊆ J_L` as a map of `Gal(L/K)`-modules. -/
-- blueprint: thm:idele-cohomology
def sIdelesToIdeles [FiniteDimensional K L] (S : Finset (Place K)) :
    sIdelesRep K L S ⟶ galRep K L :=
  Rep.ofHom
    { toLinearMap := (sIdelesOver K L S).subtype.toAdditive.toIntLinearMap
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }

/-- The diagram `S ↦ J_{L,S}` in `Rep ℤ Gal(L/K)` over the finite sets `S ⊇ S₀` of places of `K`
(ordered by inclusion, a directed set), with the inclusions `sIdelesInclusion` as transition
maps. (NSW (8.1.2) proof: `I_K = lim_S I_K^S`.) -/
-- blueprint: thm:idele-cohomology
def sIdelesFunctor [FiniteDimensional K L] (S₀ : Finset (Place K)) :
    Set.Ici S₀ ⥤ Rep ℤ Gal(L/K) where
  obj S := sIdelesRep K L S
  map f := sIdelesInclusion K L (leOfHom f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cocone of the inclusions `J_{L,S} ⊆ J_L` (`sIdelesToIdeles`) on `sIdelesFunctor`. -/
-- blueprint: thm:idele-cohomology
def sIdelesCocone [FiniteDimensional K L] (S₀ : Finset (Place K)) :
    Cocone (sIdelesFunctor K L S₀) where
  pt := galRep K L
  ι := { app S := sIdelesToIdeles K L S, naturality _ _ _ := rfl }

/-- **`J_L` is the directed union of the `J_{L,S}`**, `S ⊇ S₀`: the inclusions `J_{L,S} ⊆ J_L`
form a colimit cocone in `Rep ℤ Gal(L/K)`. The forgetful functors `Rep ℤ G ⥤ ModuleCat ℤ` and
`ModuleCat ℤ ⥤ Type` reflect (filtered) colimits, and a cocone of types over a filtered diagram
is a colimit as soon as it is jointly surjective (`exists_mem_sIdelesOver`) and its legs are
injective (Mathlib's `Types.FilteredColimit.isColimitOf'`). (NSW (8.1.2) proof:
`I_K = lim_S I_K^S`.) -/
-- blueprint: thm:idele-cohomology
def isColimitSIdelesCocone [FiniteDimensional K L] (S₀ : Finset (Place K)) :
    IsColimit (sIdelesCocone K L S₀) := by
  classical
  refine isColimitOfReflects (forget₂ (Rep ℤ Gal(L/K)) (ModuleCat ℤ)) <|
    isColimitOfReflects (forget (ModuleCat ℤ)) <| Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro x
    obtain ⟨S, hS, hx⟩ := exists_mem_sIdelesOver S₀ (Additive.toMul x : IdeleGroup L)
    exact ⟨⟨S, hS⟩, Additive.ofMul ⟨_, hx⟩, rfl⟩
  · intro S x y h
    exact ⟨S, 𝟙 S, congrArg _ (congrArg Additive.ofMul
      (Subtype.ext (congrArg Additive.toMul h)))⟩

/-- **Tate cohomology commutes with the directed union `J_L = ⋃_S J_{L,S}`**:
`Ĥⁿ(G, J_L) = lim_S Ĥⁿ(G, J_{L,S})`, i.e. the maps induced by the inclusions `J_{L,S} ⊆ J_L` form
a colimit cocone in `ModuleCat ℤ` (CFT_clean's
`TateCohomology.isColimitTateCohomologyOfIsFiltered` applied to `isColimitSIdelesCocone`). (NSW
(8.1.2) proof: `Ĥ^q(G, I_K) = lim_S Ĥ^q(G, I_K^S)`.) -/
-- blueprint: thm:idele-cohomology
def isColimitTateCohomologySIdelesCocone [FiniteDimensional K L] (S₀ : Finset (Place K))
    (n : ℤ) : IsColimit ((tateCohomologyFunctor n).mapCocone (sIdelesCocone K L S₀)) :=
  open Classical in
  TateCohomology.isColimitTateCohomologyOfIsFiltered _ _ (isColimitSIdelesCocone K L S₀) n

/-! ### Local factors inside the `S`-idèles -/

variable {K L} in
/-- For `v ∈ S`, `J_L(v) ≤ J_{L,S}` (`sIdelesLocalFactor_eq_localFactor`). -/
-- blueprint: thm:idele-cohomology
theorem localFactor_le_sIdelesOver [FiniteDimensional K L] {S : Finset (Place K)} {v : Place K}
    (hv : v ∈ S) : localFactor K L v ≤ sIdelesOver K L S :=
  inf_eq_left.1 (sIdelesLocalFactor_eq_localFactor hv)

variable {K L} in
/-- The projection `x ↦ x_v` is the identity on `J_L(v)`. -/
-- blueprint: thm:idele-cohomology
theorem localFactorProj_eq_self [FiniteDimensional K L] {v : Place K} {x : IdeleGroup L}
    (hx : x ∈ localFactor K L v) : localFactorProj K L v x = x := by
  refine eq_of_forall_component_eq fun u ↦ ?_
  by_cases hu : u.comap K = v
  · rw [component_localFactorProj_of_eq x hu]
  · rw [component_localFactorProj_of_ne x hu, mem_localFactor_iff.1 hx u hu]

variable {K L} in
/-- The projection `x ↦ x_u` is trivial on `J_L(v)` for `u ≠ v`. -/
-- blueprint: thm:idele-cohomology
theorem localFactorProj_eq_one [FiniteDimensional K L] {u v : Place K} (huv : u ≠ v)
    {x : IdeleGroup L} (hx : x ∈ localFactor K L v) : localFactorProj K L u x = 1 := by
  refine eq_of_forall_component_eq fun w ↦ ?_
  by_cases hw : w.comap K = u
  · rw [component_localFactorProj_of_eq x hw, mem_localFactor_iff.1 hx w (hw ▸ huv), map_one]
  · rw [component_localFactorProj_of_ne x hw, map_one]

/-- The inclusion `J_L(v) ⊆ J_{L,S}` for `v ∈ S` (`localFactor_le_sIdelesOver`), as a map of
`Gal(L/K)`-modules. -/
-- blueprint: thm:idele-cohomology
def localFactorToSIdeles [FiniteDimensional K L] {S : Finset (Place K)} {v : Place K}
    (hv : v ∈ S) : localFactorRep K L v ⟶ sIdelesRep K L S :=
  Rep.ofHom
    { toLinearMap := (Subgroup.inclusion (localFactor_le_sIdelesOver hv)).toAdditive.toIntLinearMap
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }

/-- The inclusion `J_L(v) ⊆ J_L` as a map of `Gal(L/K)`-modules. -/
-- blueprint: thm:idele-cohomology
def localFactorToIdeles [FiniteDimensional K L] (v : Place K) :
    localFactorRep K L v ⟶ galRep K L :=
  Rep.ofHom
    { toLinearMap := (localFactor K L v).subtype.toAdditive.toIntLinearMap
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }

/-- The projection `J_L → J_L(v)`, `x ↦ x_v` (`localFactorProj`), as a map of `Gal(L/K)`-modules
(`localFactorProj_smul`). (NSW (8.1.2) proof: the projection of `I_K` onto `I_K(𝔭)`.) -/
-- blueprint: thm:idele-cohomology
def idelesToLocalFactor [FiniteDimensional K L] (v : Place K) :
    galRep K L ⟶ localFactorRep K L v :=
  Rep.ofHom
    { toLinearMap := ((localFactorProj K L v).codRestrict _
        fun x ↦ localFactorProj_mem_localFactor v x).toAdditive.toIntLinearMap
      isIntertwining' := fun σ ↦ LinearMap.ext fun _ ↦ congrArg Additive.ofMul <|
        Subtype.ext (localFactorProj_smul v σ _) }

variable {K L} in
/-- `J_L(v) ⊆ J_{L,S} → J_L(v)`, `x ↦ x_v`, is the identity (`localFactorProj_eq_self`). -/
-- blueprint: thm:idele-cohomology
theorem localFactorToSIdeles_comp_sIdelesToLocalFactor_self [FiniteDimensional K L]
    {S : Finset (Place K)} {v : Place K} (hv : v ∈ S) :
    localFactorToSIdeles K L hv ≫ sIdelesToLocalFactor K L S v = 𝟙 _ :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext
    fun x : Additive (localFactor K L v) ↦ congrArg Additive.ofMul <|
      Subtype.ext (localFactorProj_eq_self (Additive.toMul x).property)

variable {K L} in
/-- `J_L(v) ⊆ J_{L,S} → J_L(u)`, `x ↦ x_u`, is zero for `u ≠ v` (`localFactorProj_eq_one`). -/
-- blueprint: thm:idele-cohomology
theorem localFactorToSIdeles_comp_sIdelesToLocalFactor_of_ne [FiniteDimensional K L]
    {S : Finset (Place K)} {u v : Place K} (hv : v ∈ S) (huv : u ≠ v) :
    localFactorToSIdeles K L hv ≫ sIdelesToLocalFactor K L S u = 0 :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext
    fun x : Additive (localFactor K L v) ↦ congrArg Additive.ofMul <|
      Subtype.ext (localFactorProj_eq_one huv (Additive.toMul x).property)

/-! ### The cohomology of the idèle group as a direct sum

For `S ⊇ S_∞ ∪ Ram(L/K)`, `tateCohomologySIdelesToSigma` sends `Ĥⁿ(G, J_{L,S})` into
`⊕_v Ĥⁿ(Gal(L_w/K_v), L_wˣ)`, `c ↦ ∑_{v ∈ S} ι_v(Sh_v(c_v))`; its components are those of
`tateCohomologySIdelesIso` (`tateCohomologySIdelesToSigma_comp_π`), so it is injective, the maps
are compatible with the inclusions `J_{L,S} ⊆ J_{L,T}` (the components `v ∉ S` vanish), and every
element of the direct sum comes from some `S` (a finite sum of elements of summands). So the
direct sum is the colimit of the `Ĥⁿ(G, J_{L,S})` (`isColimitTateCohomologySigmaCocone`), as is
`Ĥⁿ(G, J_L)` (`isColimitTateCohomologySIdelesCocone`), and `tateCohomologyIso` compares the two
colimits. -/

/-- `Ĥⁿ(G, J_{L,S}) → ⊕_v Ĥⁿ(Gal(L_w/K_v), L_wˣ)`, `c ↦ ∑_{v ∈ S} ι_v(Sh_v(c_v))`: the sum over
`v ∈ S` of the map induced by the projection `x ↦ x_v` (`sIdelesToLocalFactor`), followed by
Shapiro's isomorphism (`tateCohomologyLocalFactorIso`) and the inclusion of the `v`-th summand.
For `S ⊇ S_∞ ∪ Ram(L/K)` its components are those of `tateCohomologySIdelesIso`
(`tateCohomologySIdelesToSigma_comp_π`, `tateCohomologySIdelesIso_hom_comp_π`). (NSW (8.1.2)
proof: `Ĥ^q(G, I_K^S) = ⊕_{𝔭 ∈ S} Ĥ^q(G_𝔓, K_𝔓ˣ)`, followed by the inclusion into the sum over
all places.) -/
-- blueprint: thm:idele-cohomology
def tateCohomologySIdelesToSigma [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (S : Finset (Place K)) (n : ℤ) :
    tateCohomology (sIdelesRep K L S) n ⟶
      ∐ fun v : Place K ↦
        tateCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n :=
  ∑ v ∈ S, (tateCohomologyFunctor n).map (sIdelesToLocalFactor K L S v) ≫
    (tateCohomologyLocalFactorIso K L v n).hom ≫ Sigma.ι (fun v : Place K ↦
      tateCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n) v

variable {K L} in
/-- The maps `tateCohomologySIdelesToSigma` are compatible with the inclusions
`J_{L,S} ⊆ J_{L,T}` for `S ⊆ T` and `S ⊇ S_∞ ∪ Ram(L/K)`: the terms `v ∈ T \ S` vanish, the
projection `J_{L,S} → J_L(v)` inducing `0` on Tate cohomology
(`tateCohomologyFunctor_map_sIdelesToLocalFactor_eq_zero`). (NSW (8.1.2) proof: compatibly with
the inclusions `⊕_{v ∈ S} ⊆ ⊕_{v ∈ T}`.) -/
-- blueprint: thm:idele-cohomology
theorem tateCohomologyFunctor_map_sIdelesInclusion_comp_tateCohomologySIdelesToSigma
    [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] {S T : Finset (Place K)}
    (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S) (h : S ⊆ T) (n : ℤ) :
    (tateCohomologyFunctor n).map (sIdelesInclusion K L h) ≫
        tateCohomologySIdelesToSigma K L T n =
      tateCohomologySIdelesToSigma K L S n := by
  rw [tateCohomologySIdelesToSigma, tateCohomologySIdelesToSigma, Preadditive.comp_sum]
  refine (Finset.sum_subset h fun v _ hv ↦ ?_).symm.trans (Finset.sum_congr rfl fun v _ ↦ ?_)
  · rw [← Functor.map_comp_assoc,
      show sIdelesInclusion K L h ≫ sIdelesToLocalFactor K L T v = sIdelesToLocalFactor K L S v
        from rfl, tateCohomologyFunctor_map_sIdelesToLocalFactor_eq_zero K L hS₁ hS₂ hv,
      zero_comp]
  · rw [← Functor.map_comp_assoc,
      show sIdelesInclusion K L h ≫ sIdelesToLocalFactor K L T v = sIdelesToLocalFactor K L S v
        from rfl]

variable {K L} in
/-- The `v`-component of `tateCohomologySIdelesToSigma`, `v ∈ S`, is the map induced by the
projection `x ↦ x_v` followed by Shapiro's isomorphism (`Sigma.π` is the projection of the direct
sum onto the `v`-th summand). -/
-- blueprint: thm:idele-cohomology
theorem tateCohomologySIdelesToSigma_comp_π [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] [DecidableEq (Place K)] {S : Finset (Place K)} {v : Place K} (hv : v ∈ S)
    (n : ℤ) :
    tateCohomologySIdelesToSigma K L S n ≫ Sigma.π (fun v : Place K ↦
        tateCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n) v =
      (tateCohomologyFunctor n).map (sIdelesToLocalFactor K L S v) ≫
        (tateCohomologyLocalFactorIso K L v n).hom := by
  rw [tateCohomologySIdelesToSigma, Preadditive.sum_comp, Finset.sum_eq_single v
    (fun u _ huv ↦ by
      rw [Category.assoc, Category.assoc, Sigma.ι_π_of_ne _ huv, comp_zero, comp_zero])
    (fun h ↦ (h hv).elim), Category.assoc, Category.assoc, Sigma.ι_π_eq_id, Category.comp_id]

variable {K L} in
/-- The `v`-component of `tateCohomologySIdelesToSigma` vanishes for `v ∉ S`. -/
-- blueprint: thm:idele-cohomology
theorem tateCohomologySIdelesToSigma_comp_π_of_notMem [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] [DecidableEq (Place K)] {S : Finset (Place K)} {v : Place K} (hv : v ∉ S)
    (n : ℤ) :
    tateCohomologySIdelesToSigma K L S n ≫ Sigma.π (fun v : Place K ↦
        tateCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n) v =
      0 := by
  rw [tateCohomologySIdelesToSigma, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun u hu ↦ by
    rw [Category.assoc, Category.assoc, Sigma.ι_π_of_ne _ (show u ≠ v from fun h ↦ hv (h ▸ hu)),
      comp_zero, comp_zero]

variable {K L} in
/-- On the `v`-th summand, `v ∈ S`: Shapiro's isomorphism backwards, the map induced by
`J_L(v) ⊆ J_{L,S}` and `tateCohomologySIdelesToSigma` compose to the inclusion of the summand, as
`J_L(v) ⊆ J_{L,S} → J_L(u)` is the identity for `u = v` and `0` for `u ≠ v`
(`localFactorToSIdeles_comp_sIdelesToLocalFactor_self`, `_of_ne`). -/
-- blueprint: thm:idele-cohomology
theorem tateCohomologyLocalFactorIso_inv_comp_tateCohomologySIdelesToSigma [IsGlobalField K]
    [FiniteDimensional K L] [IsGalois K L] {S : Finset (Place K)} {v : Place K} (hv : v ∈ S)
    (n : ℤ) :
    (tateCohomologyLocalFactorIso K L v n).inv ≫
        (tateCohomologyFunctor n).map (localFactorToSIdeles K L hv) ≫
          tateCohomologySIdelesToSigma K L S n =
      Sigma.ι (fun v : Place K ↦
        tateCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n) v := by
  have : (tateCohomologyFunctor (R := ℤ) (G := Gal(L/K)) n).Additive := by
    unfold tateCohomologyFunctor
    infer_instance
  rw [tateCohomologySIdelesToSigma, Preadditive.comp_sum, Preadditive.comp_sum,
    Finset.sum_eq_single v (fun u _ huv ↦ by
      rw [← Functor.map_comp_assoc, localFactorToSIdeles_comp_sIdelesToLocalFactor_of_ne hv huv,
        Functor.map_zero, zero_comp, comp_zero]) (fun h ↦ (h hv).elim),
    ← Functor.map_comp_assoc, localFactorToSIdeles_comp_sIdelesToLocalFactor_self,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]

variable {K L} in
/-- For `S ⊇ S_∞ ∪ Ram(L/K)`, `tateCohomologySIdelesToSigma` is injective: its components `v ∈ S`
are those of the isomorphism `tateCohomologySIdelesIso` (`tateCohomologySIdelesToSigma_comp_π`,
`tateCohomologySIdelesIso_hom_comp_π`), and an element of a product is determined by its
components (Mathlib's `Concrete.limit_ext`). -/
-- blueprint: thm:idele-cohomology
theorem tateCohomologySIdelesToSigma_injective [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] {S : Finset (Place K)} (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S) (n : ℤ) :
    Function.Injective (tateCohomologySIdelesToSigma K L S n) := by
  classical
  refine (injective_iff_map_eq_zero (tateCohomologySIdelesToSigma K L S n).hom).2 fun x hx ↦ ?_
  have h0 : (tateCohomologySIdelesIso K L S hS₁ hS₂ n).hom x = 0 := by
    refine Concrete.limit_ext _ _ _ fun ⟨v⟩ ↦ ?_
    have h := congrArg (Sigma.π (fun v : Place K ↦
      tateCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n) v.val)
      hx
    rw [← ModuleCat.comp_apply, tateCohomologySIdelesToSigma_comp_π v.property, map_zero] at h
    rw [map_zero, ← Pi.π, ← ModuleCat.comp_apply, tateCohomologySIdelesIso_hom_comp_π]
    exact h
  rw [← Iso.hom_inv_id_apply (tateCohomologySIdelesIso K L S hS₁ hS₂ n) x, h0, map_zero]

variable {K L} in
/-- Every element of `⊕_v Ĥⁿ(Gal(L_w/K_v), L_wˣ)` comes from `Ĥⁿ(G, J_{L,S})` for a finite set
`S ⊇ S₀ ⊇ S_∞ ∪ Ram(L/K)`: it is a finite sum of elements of summands (Mathlib's
`ModuleCat.coprodIsoDirectSum`, `DirectSum.induction_on`); the `v`-th summand comes from
`S₀ ∪ {v}` (`tateCohomologyLocalFactorIso_inv_comp_tateCohomologySIdelesToSigma`), and a sum
from the union of the sets of its terms
(`tateCohomologyFunctor_map_sIdelesInclusion_comp_tateCohomologySIdelesToSigma`). -/
-- blueprint: thm:idele-cohomology
theorem exists_tateCohomologySIdelesToSigma_eq [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] {S₀ : Finset (Place K)} (hS₁ : infinitePlaces K ⊆ S₀)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S₀) (n : ℤ)
    (z : ((∐ fun v : Place K ↦
      tateCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n :) :
        ModuleCat ℤ)) :
    ∃ S : Finset (Place K), S₀ ⊆ S ∧ ∃ y, tateCohomologySIdelesToSigma K L S n y = z := by
  classical
  let M := fun v : Place K ↦
    tateCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n
  let e := ModuleCat.coprodIsoDirectSum M
  rw [← Iso.hom_inv_id_apply e z]
  generalize e.hom z = z'
  induction z' using DirectSum.induction_on with
  | zero => exact ⟨S₀, subset_rfl, 0, by rw [map_zero, map_zero]⟩
  | of v m =>
    have hv : v ∈ insert v S₀ := Finset.mem_insert_self v S₀
    refine ⟨insert v S₀, Finset.subset_insert v S₀, (tateCohomologyFunctor n).map
      (localFactorToSIdeles K L hv) ((tateCohomologyLocalFactorIso K L v n).inv m), ?_⟩
    have key : e.inv (DirectSum.of (fun i ↦ M i) v m) = Sigma.ι M v m := by
      rw [← ModuleCat.lof_coprodIsoDirectSum_inv M v, ModuleCat.comp_apply]
      rfl
    rw [key, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      tateCohomologyLocalFactorIso_inv_comp_tateCohomologySIdelesToSigma]
  | add x y hx hy =>
    obtain ⟨S₁, h₁, y₁, hy₁⟩ := hx
    obtain ⟨S₂, h₂, y₂, hy₂⟩ := hy
    refine ⟨S₁ ∪ S₂, h₁.trans Finset.subset_union_left, (tateCohomologyFunctor n).map
      (sIdelesInclusion K L Finset.subset_union_left) y₁ + (tateCohomologyFunctor n).map
        (sIdelesInclusion K L Finset.subset_union_right) y₂, ?_⟩
    rw [map_add, map_add, ← hy₁, ← hy₂, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      tateCohomologyFunctor_map_sIdelesInclusion_comp_tateCohomologySIdelesToSigma
        (hS₁.trans (Finset.coe_subset.2 h₁)) (fun v hv ↦ h₁ (hS₂ v hv)),
      tateCohomologyFunctor_map_sIdelesInclusion_comp_tateCohomologySIdelesToSigma
        (hS₁.trans (Finset.coe_subset.2 h₂)) (fun v hv ↦ h₂ (hS₂ v hv))]

/-- The cocone on `S ↦ Ĥⁿ(G, J_{L,S})`, `S ⊇ S₀ ⊇ S_∞ ∪ Ram(L/K)`, with vertex
`⊕_v Ĥⁿ(Gal(L_w/K_v), L_wˣ)` and legs `tateCohomologySIdelesToSigma`
(`tateCohomologyFunctor_map_sIdelesInclusion_comp_tateCohomologySIdelesToSigma`). -/
-- blueprint: thm:idele-cohomology
def tateCohomologySigmaCocone [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (S₀ : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S₀)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S₀) (n : ℤ) :
    Cocone (sIdelesFunctor K L S₀ ⋙ tateCohomologyFunctor n) where
  pt := ∐ fun v : Place K ↦
    tateCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n
  ι :=
    { app S := tateCohomologySIdelesToSigma K L S n
      naturality S _ f :=
        (tateCohomologyFunctor_map_sIdelesInclusion_comp_tateCohomologySIdelesToSigma
          (hS₁.trans (Finset.coe_subset.2 S.property)) (fun v hv ↦ S.property (hS₂ v hv))
          (leOfHom f) n).trans (Category.comp_id _).symm }

/-- **`⊕_v Ĥⁿ(Gal(L_w/K_v), L_wˣ)` is the colimit of the `Ĥⁿ(G, J_{L,S})`**, `S ⊇ S₀ ⊇ S_∞ ∪
Ram(L/K)`: the legs of `tateCohomologySigmaCocone` are injective
(`tateCohomologySIdelesToSigma_injective`) and jointly surjective
(`exists_tateCohomologySIdelesToSigma_eq`), which characterises filtered colimits of types
(Mathlib's `Types.FilteredColimit.isColimitOf'`), and the forgetful functor of `ModuleCat ℤ`
reflects filtered colimits. (NSW (8.1.2) proof.) -/
-- blueprint: thm:idele-cohomology
def isColimitTateCohomologySigmaCocone [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (S₀ : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S₀)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S₀) (n : ℤ) :
    IsColimit (tateCohomologySigmaCocone K L S₀ hS₁ hS₂ n) := by
  classical
  refine isColimitOfReflects (forget (ModuleCat ℤ)) <|
    Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro z
    obtain ⟨S, hS, y, hy⟩ := exists_tateCohomologySIdelesToSigma_eq hS₁ hS₂ n z
    exact ⟨⟨S, hS⟩, y, hy.symm⟩
  · intro S x y hxy
    exact ⟨S, 𝟙 S, congrArg _ (tateCohomologySIdelesToSigma_injective
      (hS₁.trans (Finset.coe_subset.2 S.property)) (fun v hv ↦ S.property (hS₂ v hv)) n hxy)⟩

/-- The finite set `S_∞ ∪ Ram(L/K)` of the infinite places of `K` (finitely many:
`finite_infinitePlace`) and the finite places of `K` ramified in `L` (finitely many:
`FinitePlace.finite_setOf_not_isUnramifiedIn`). (NSW (8.1.2): the sets `S ⊇ S_∞ ∪ Ram(L|K)`.) -/
-- blueprint: thm:idele-cohomology
def _root_.IsGlobalField.infiniteOrRamifiedPlaces [IsGlobalField K] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] : Finset (Place K) :=
  haveI := finite_infinitePlace K
  Set.Finite.toFinset
    (s := infinitePlaces K ∪ Sum.inl '' {v : FinitePlace K | ¬ v.IsUnramifiedIn L})
    ((Set.finite_range _).union ((FinitePlace.finite_setOf_not_isUnramifiedIn K (L := L)).image _))

variable {K L} in
/-- `S ⊇ S_∞ ∪ Ram(L/K)` iff `S` contains the infinite places and the finite places ramified in
`L`. -/
-- blueprint: thm:idele-cohomology
theorem _root_.IsGlobalField.infiniteOrRamifiedPlaces_subset_iff [IsGlobalField K]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] {S : Finset (Place K)} :
    infiniteOrRamifiedPlaces K L ⊆ S ↔
      infinitePlaces K ⊆ S ∧ ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S := by
  refine ⟨fun h ↦ ⟨fun v hv ↦ h ((Set.Finite.mem_toFinset _).2 (.inl hv)),
    fun v hv ↦ h ((Set.Finite.mem_toFinset _).2 (.inr ⟨v, hv, rfl⟩))⟩, fun ⟨h₁, h₂⟩ v hv ↦ ?_⟩
  rcases (Set.Finite.mem_toFinset _).1 hv with hv | ⟨w, hw, rfl⟩
  · exact h₁ hv
  · exact h₂ w hw

/-- **Cohomology of the idèle group**: `Ĥ^q(G, J_L) ≅ ⊕_v Ĥ^q(Gal(L_w/K_v), L_wˣ)` for all `q ∈ ℤ`,
the sum over all places `v` of `K`. (NSW (8.1.2); hard node 2.) NSW's construction: `J_L` is the
directed union of the `J_{L,S}`, `S ⊇ S_∞ ∪ Ram(L/K)` (`infiniteOrRamifiedPlaces`), so
`Ĥ^q(G, J_L) = lim_S Ĥ^q(G, J_{L,S})` (`isColimitTateCohomologySIdelesCocone`, Tate cohomology of
a finite group commutes with filtered colimits), and `Ĥ^q(G, J_{L,S}) ≅ ⊕_{v ∈ S} Ĥ^q(G_w, L_wˣ)`
(`thm:s-idele-cohomology`) compatibly with the inclusions `⊕_{v ∈ S} ⊆ ⊕_{v ∈ T}`, which makes
`⊕_v Ĥ^q(G_w, L_wˣ)` the same colimit (`isColimitTateCohomologySigmaCocone`); the isomorphism is
the comparison of the two colimits (`IsColimit.coconePointUniqueUpToIso`). Pinned by
`tateCohomologyIso_hom_comp_π` (the `v`-component is the projection `x ↦ x_v` followed by Shapiro)
and `ι_comp_tateCohomologyIso_inv` (on the `v`-th summand the inverse is Shapiro backwards
followed by the inclusion `J_L(v) ⊆ J_L`). -/
-- blueprint: thm:idele-cohomology
def tateCohomologyIso [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (n : ℤ) :
    tateCohomology (galRep K L) n ≅
      ∐ fun v : Place K =>
        tateCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n :=
  IsColimit.coconePointUniqueUpToIso
    (isColimitTateCohomologySIdelesCocone K L (infiniteOrRamifiedPlaces K L) n)
    (isColimitTateCohomologySigmaCocone K L (infiniteOrRamifiedPlaces K L)
      (infiniteOrRamifiedPlaces_subset_iff.1 subset_rfl).1
      (infiniteOrRamifiedPlaces_subset_iff.1 subset_rfl).2 n)

variable {K L} in
/-- **`tateCohomologyIso` on the `S`-idèles**: for `S ⊇ S_∞ ∪ Ram(L/K)`, `tateCohomologyIso`
restricted along `Ĥⁿ(G, J_{L,S}) → Ĥⁿ(G, J_L)` is `tateCohomologySIdelesToSigma`, i.e.
`tateCohomologySIdelesIso` followed by the inclusion `⊕_{v ∈ S} ⊆ ⊕_v`. (NSW (8.1.2) proof.) -/
-- blueprint: thm:idele-cohomology
theorem tateCohomologyFunctor_map_sIdelesToIdeles_comp_tateCohomologyIso_hom
    [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] {S : Finset (Place K)}
    (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S) (n : ℤ) :
    (tateCohomologyFunctor n).map (sIdelesToIdeles K L S) ≫ (tateCohomologyIso K L n).hom =
      tateCohomologySIdelesToSigma K L S n :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitTateCohomologySIdelesCocone K L (infiniteOrRamifiedPlaces K L) n)
    (isColimitTateCohomologySigmaCocone K L (infiniteOrRamifiedPlaces K L) _ _ n)
    ⟨S, infiniteOrRamifiedPlaces_subset_iff.2 ⟨hS₁, hS₂⟩⟩

variable {K L} in
/-- The inverse of `tateCohomologyIso` after `tateCohomologySIdelesToSigma` is the map induced by
the inclusion `J_{L,S} ⊆ J_L`, for `S ⊇ S_∞ ∪ Ram(L/K)`. -/
-- blueprint: thm:idele-cohomology
theorem tateCohomologySIdelesToSigma_comp_tateCohomologyIso_inv
    [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] {S : Finset (Place K)}
    (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S) (n : ℤ) :
    tateCohomologySIdelesToSigma K L S n ≫ (tateCohomologyIso K L n).inv =
      (tateCohomologyFunctor n).map (sIdelesToIdeles K L S) :=
  IsColimit.comp_coconePointUniqueUpToIso_inv
    (isColimitTateCohomologySIdelesCocone K L (infiniteOrRamifiedPlaces K L) n)
    (isColimitTateCohomologySigmaCocone K L (infiniteOrRamifiedPlaces K L) _ _ n)
    ⟨S, infiniteOrRamifiedPlaces_subset_iff.2 ⟨hS₁, hS₂⟩⟩

variable {K L} in
/-- **The summands of `tateCohomologyIso`**: on the `v`-th summand `Ĥⁿ(Gal(L_w/K_v), L_wˣ)`, the
inverse of `tateCohomologyIso` is Shapiro's isomorphism backwards (`tateCohomologyLocalFactorIso`)
followed by the map induced by the inclusion `J_L(v) ⊆ J_L`. (NSW (8.1.2) proof.) -/
-- blueprint: thm:idele-cohomology
theorem ι_comp_tateCohomologyIso_inv [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (n : ℤ) (v : Place K) :
    Sigma.ι (fun v : Place K ↦
        tateCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n) v ≫
        (tateCohomologyIso K L n).inv =
      (tateCohomologyLocalFactorIso K L v n).inv ≫
        (tateCohomologyFunctor n).map (localFactorToIdeles K L v) := by
  classical
  have hv : v ∈ insert v (infiniteOrRamifiedPlaces K L) := Finset.mem_insert_self _ _
  have hS := infiniteOrRamifiedPlaces_subset_iff.1
    (Finset.subset_insert v (infiniteOrRamifiedPlaces K L))
  rw [← tateCohomologyLocalFactorIso_inv_comp_tateCohomologySIdelesToSigma hv, Category.assoc,
    Category.assoc, tateCohomologySIdelesToSigma_comp_tateCohomologyIso_inv hS.1 hS.2,
    ← Functor.map_comp, show localFactorToSIdeles K L hv ≫
      sIdelesToIdeles K L (insert v (infiniteOrRamifiedPlaces K L)) = localFactorToIdeles K L v
      from rfl]

variable {K L} in
/-- **Maps out of `Ĥⁿ(G, J_L)` are determined on the `S`-idèles**: two morphisms out of
`Ĥⁿ(G, J_L)` that agree after `Ĥⁿ(G, J_{L,S}) → Ĥⁿ(G, J_L)` for every `S ⊇ S_∞ ∪ Ram(L/K)` are
equal, `Ĥⁿ(G, J_L)` being the colimit of the `Ĥⁿ(G, J_{L,S})`
(`isColimitTateCohomologySIdelesCocone`). (NSW (8.1.2) proof.) -/
-- blueprint: thm:idele-cohomology
theorem tateCohomology_hom_ext [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] {n : ℤ}
    {X : ModuleCat ℤ} {f g : tateCohomology (galRep K L) n ⟶ X}
    (h : ∀ S : Finset (Place K), infinitePlaces K ⊆ S →
      (∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S) →
        (tateCohomologyFunctor n).map (sIdelesToIdeles K L S) ≫ f =
          (tateCohomologyFunctor n).map (sIdelesToIdeles K L S) ≫ g) :
    f = g :=
  (isColimitTateCohomologySIdelesCocone K L (infiniteOrRamifiedPlaces K L) n).hom_ext fun S ↦
    h S (infiniteOrRamifiedPlaces_subset_iff.1 S.property).1
      (infiniteOrRamifiedPlaces_subset_iff.1 S.property).2

variable {K L} in
/-- **The components of `tateCohomologyIso`**: the `v`-component is the map induced by the
projection `J_L → J_L(v)`, `x ↦ x_v` (`idelesToLocalFactor`), followed by Shapiro's isomorphism
`Ĥⁿ(G, J_L(v)) ≅ Ĥⁿ(Gal(L_w/K_v), L_wˣ)` (`tateCohomologyLocalFactorIso`). It suffices to check this
on every `Ĥⁿ(G, J_{L,S})` (`tateCohomology_hom_ext`), where it is
`tateCohomologySIdelesToSigma_comp_π` for `v ∈ S`, and both sides vanish for `v ∉ S`
(`tateCohomologyFunctor_map_sIdelesToLocalFactor_eq_zero`). (NSW (8.1.2) proof.) -/
-- blueprint: thm:idele-cohomology
theorem tateCohomologyIso_hom_comp_π [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    [DecidableEq (Place K)] (n : ℤ) (v : Place K) :
    (tateCohomologyIso K L n).hom ≫ Sigma.π (fun v : Place K ↦
        tateCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n) v =
      (tateCohomologyFunctor n).map (idelesToLocalFactor K L v) ≫
        (tateCohomologyLocalFactorIso K L v n).hom := by
  refine tateCohomology_hom_ext fun S hS₁ hS₂ ↦ ?_
  rw [← Category.assoc,
    tateCohomologyFunctor_map_sIdelesToIdeles_comp_tateCohomologyIso_hom hS₁ hS₂,
    ← Functor.map_comp_assoc,
    show sIdelesToIdeles K L S ≫ idelesToLocalFactor K L v = sIdelesToLocalFactor K L S v from rfl]
  by_cases hv : v ∈ S
  · exact tateCohomologySIdelesToSigma_comp_π hv n
  · rw [tateCohomologySIdelesToSigma_comp_π_of_notMem hv,
      tateCohomologyFunctor_map_sIdelesToLocalFactor_eq_zero K L hS₁ hS₂ hv, zero_comp]

/-- `H¹(G, J_L) = 0` (Hilbert 90 for each `L_w / K_v`). (NSW (8.1.3), first half.) In degree `1`,
`H¹(G, J_L) ≅ Ĥ¹(G, J_L) ≅ ⊕_v Ĥ¹(Gal(L_w/K_v), L_wˣ)` (Mathlib's
`TateCohomology.isoGroupCohomology`, `Ĥⁿ = Hⁿ` for `n ≥ 1`, and `tateCohomologyIso`), and every
summand `Ĥ¹(Gal(L_w/K_v), L_wˣ) ≅ H¹(Gal(L_w/K_v), L_wˣ)` vanishes by Hilbert's Satz 90 for the
finite extension `L_w / K_v` (`groupCohomology.H1ofAutOnUnitsUnique`); a coproduct of zero objects
is zero, its identity vanishing on every summand. -/
-- blueprint: thm:idele-h1
theorem isZero_groupCohomology_one [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] :
    IsZero (groupCohomology (galRep K L) 1) := by
  refine IsZero.of_iso ?_ (((TateCohomology.isoGroupCohomology 1).app (galRep K L)).symm ≪≫
    tateCohomologyIso K L 1)
  rw [IsZero.iff_id_eq_zero]
  refine Sigma.hom_ext _ _ fun v ↦ ?_
  -- `H¹(Gal(L_w/K_v), L_wˣ)` is a subsingleton by Hilbert's Satz 90 for `L_w / K_v`, `w` the
  -- chosen place over `v` (the instance `groupCohomology.H1ofAutOnUnitsUnique`)
  exact (IsZero.of_iso (ModuleCat.isZero_of_subsingleton (groupCohomology
      (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) 1))
    ((TateCohomology.isoGroupCohomology 1).app _)).eq_of_src _ _

/-- `H²(G, J_L) ≅ ⊕_v H²(Gal(L_w/K_v), L_wˣ)`. (NSW (8.1.2), (8.1.4) preamble.) Degree two of
`tateCohomologyIso`, transported along Mathlib's natural isomorphisms `Ĥ² ≅ H²`
(`TateCohomology.isoGroupCohomology 2`) at `J_L` and at every summand. Pinned by
`groupCohomologyTwoIso_hom_apply` (`c ↦ ∑_v ι_v(c_v)` with the local components
`localComponent`), through its components `groupCohomologyTwoIso_hom_comp_π`. -/
-- blueprint: thm:idele-h2-local-brauer
def groupCohomologyTwoIso [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] :
    groupCohomology (galRep K L) 2 ≅
      ∐ fun v : Place K =>
        groupCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) 2 :=
  ((TateCohomology.isoGroupCohomology 2).app (galRep K L)).symm ≪≫
    tateCohomologyIso K L (2 : ℕ) ≪≫
      Sigma.mapIso fun v ↦ (TateCohomology.isoGroupCohomology 2).app
        (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion)

/-- The **local component** `c ↦ c_v = π_w(res^G_{G_w} c) ∈ H²(Gal(L_w/K_v), L_wˣ)` at a place
`w ∣ v`: restriction along `Gal(L_w/K_v) → G` followed by the projection `J_L → L_wˣ`, which is
`Gal(L_w/K_v)`-equivariant: `(τ|_L • x)_w = τ(x_w)` (`component_restrictGal_smul`). (NSW (8.1.4)
preamble.) -/
-- blueprint: thm:idele-h2-local-brauer
def localComponent [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (v : Place K)
    (w : Place L) [w.LiesOver v] :
    groupCohomology (galRep K L) 2 ⟶
      groupCohomology (Rep.ofAlgebraAutOnUnits v.completion w.completion) 2 :=
  groupCohomology.map (Place.restrictGal v w)
    (Rep.ofHom
      { toLinearMap := (component L w).toAdditive.toIntLinearMap
        isIntertwining' := fun τ ↦ LinearMap.ext fun _ ↦
          congrArg Additive.ofMul (component_restrictGal_smul v w τ _) }) 2

/-! ### The components of `groupCohomologyTwoIso`

The `v`-component of `tateCohomologyIso` in degree two is the projection `x ↦ x_v` followed by
Tate–Shapiro (`tateCohomologyIso_hom_comp_π`). Under Mathlib's comparison isomorphisms `Ĥⁿ ≅ Hⁿ`
(`n ≥ 1`, natural in the module) Tate–Shapiro is ordinary Shapiro, by CFT_clean's comparisons of
`TateCohomology.tateSh` with `groupCohomology.coindIso` and of the relabellings of the group, and
ordinary Shapiro for `J_L(v)` is restriction followed by the projection onto the `w`-component
(`groupCohomologyLocalFactorIso_hom`). So the `v`-component of `groupCohomologyTwoIso` is the local
component at `w = over L v` (`groupCohomologyTwoIso_hom_comp_π`), and an element of a direct sum is
the finite sum of its components (`ModuleCat.finsum_ι_π_apply`). -/

/-- `tateCohomologyFintypeIso` is compatible with Mathlib's comparison isomorphisms `Ĥⁿ ≅ Hⁿ`
(`TateCohomology.isoGroupCohomology`, `n ≥ 1`) for the two `Fintype` instances: `Hⁿ(G, M)` does not
depend on the instance. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:idele-h2-local-brauer
@[reassoc]
theorem _root_.TateCohomology.tateCohomologyFintypeIso_hom_comp_isoGroupCohomology.{u}
    {k G : Type u} [CommRing k] [Group G] (i₁ i₂ : Fintype G) (M : Rep k G) (n : ℕ)
    [NeZero n] :
    (TateCohomology.tateCohomologyFintypeIso i₁ i₂ M n).hom ≫
        (@TateCohomology.isoGroupCohomology k G _ _ i₂ n _).hom.app M =
      (@TateCohomology.isoGroupCohomology k G _ _ i₁ n _).hom.app M := by
  obtain rfl := Subsingleton.elim i₁ i₂
  simp [TateCohomology.tateCohomologyFintypeIso]

/-- **Tate–Shapiro and Shapiro along an injective homomorphism agree in positive degrees**: under
Mathlib's comparison isomorphisms `Ĥⁿ ≅ Hⁿ` (`TateCohomology.isoGroupCohomology`, `n ≥ 1`),
`tateCohomologyCoindIsoOfInjective` is `groupCohomology.coindIsoOfInjective`. Factor by factor:
naturality of `Ĥⁿ ≅ Hⁿ` for `Rep.coindIsoCoindRange`, CFT_clean's comparisons of Tate–Shapiro with
Shapiro (`TateCohomology.tateSh_hom_comp_iso`) and of the relabellings of the group
(`TateCohomology.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`), and
`tateCohomologyFintypeIso_hom_comp_isoGroupCohomology` for the `Fintype` instances. (NSW (1.6.4)
and the remark after it.) -/
-- blueprint: thm:idele-h2-local-brauer
@[reassoc]
theorem _root_.TateCohomology.tateCohomologyCoindIsoOfInjective_hom_comp_isoGroupCohomology.{u}
    {k G S : Type u} [CommRing k] [Group G] [Group S] [Fintype G] [Fintype S] (φ : S →* G)
    (hφ : Function.Injective φ) (A : Rep k S) (n : ℕ) [NeZero n] :
    (TateCohomology.tateCohomologyCoindIsoOfInjective φ hφ A n).hom ≫
        (TateCohomology.isoGroupCohomology n).hom.app A =
      (TateCohomology.isoGroupCohomology n).hom.app (Rep.coind φ A) ≫
        (groupCohomology.coindIsoOfInjective φ hφ A n).hom := by
  simp only [TateCohomology.tateCohomologyCoindIsoOfInjective,
    groupCohomology.coindIsoOfInjective, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [TateCohomology.tateCohomologyFintypeIso_hom_comp_isoGroupCohomology]
  have h₁ := TateCohomology.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
    (MonoidHom.ofInjective hφ) (A := Rep.of A.ρ)
    (B := Rep.res (MonoidHom.ofInjective hφ).symm.toMonoidHom A)
    (Rep.mkIso <| .mk (LinearEquiv.refl k A) fun _ ↦ by simp) n
  simp only [TateCohomology.tateCohomologyIsoGroupCohomology, Iso.app_hom] at h₁
  have h₂ := TateCohomology.tateSh_hom_comp_iso φ.range
    (Rep.res (MonoidHom.ofInjective hφ).symm.toMonoidHom A) n
  simp only [TateCohomology.tateCohomologyIsoGroupCohomology, Iso.app_hom] at h₂
  rw [h₁, reassoc_of% h₂,
    TateCohomology.tateCohomologyFintypeIso_hom_comp_isoGroupCohomology_assoc,
    ← (TateCohomology.isoGroupCohomology n).hom.naturality_assoc]
  -- `sh = groupCohomology.coindIso`, and `(groupCohomology.mapIso e.symm 1 _ n).hom` is
  -- `groupCohomology.map e` with the identity on `A`: both by definition
  rfl

variable {K L} in
/-- **Shapiro for local factors, Tate and ordinary, agree in positive degrees** under Mathlib's
comparison isomorphisms `Ĥⁿ ≅ Hⁿ` (`TateCohomology.isoGroupCohomology`, `n ≥ 1`): naturality for
the coefficient isomorphism `localFactorRepIsoCoind`, and
`TateCohomology.tateCohomologyCoindIsoOfInjective_hom_comp_isoGroupCohomology` along
`Place.restrictGal`. (NSW VIII §1 before (8.1.2), by (1.6.4) and the remark after it.) -/
-- blueprint: thm:idele-h2-local-brauer
@[reassoc]
theorem tateCohomologyLocalFactorIso_hom_comp_isoGroupCohomology [IsGlobalField K]
    [FiniteDimensional K L] [IsGalois K L] (v : Place K) (n : ℕ) [NeZero n] :
    (tateCohomologyLocalFactorIso K L v n).hom ≫
        (TateCohomology.isoGroupCohomology n).hom.app
          (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) =
      (TateCohomology.isoGroupCohomology n).hom.app (localFactorRep K L v) ≫
        (groupCohomologyLocalFactorIso K L v n).hom := by
  rw [tateCohomologyLocalFactorIso, groupCohomologyLocalFactorIso, Iso.trans_hom, Iso.trans_hom,
    Functor.mapIso_hom, Functor.mapIso_hom, Category.assoc,
    TateCohomology.tateCohomologyCoindIsoOfInjective_hom_comp_isoGroupCohomology,
    (TateCohomology.isoGroupCohomology n).hom.naturality_assoc]

variable {K L} in
/-- The local component at the chosen place `w = over L v` is the map induced by the projection
`J_L → J_L(v)`, `x ↦ x_v` (`idelesToLocalFactor`), followed by Shapiro's isomorphism
`H²(G, J_L(v)) ≅ H²(Gal(L_w/K_v), L_wˣ)`: the latter is restriction followed by the projection
`J_L(v) → L_wˣ` (`groupCohomologyLocalFactorIso_hom`), and `(x_v)_w = x_w`
(`component_localFactorProj_of_eq`). (NSW (8.1.4) preamble.) -/
-- blueprint: thm:idele-h2-local-brauer
theorem groupCohomologyFunctor_map_idelesToLocalFactor_comp_groupCohomologyLocalFactorIso_hom
    [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (v : Place K) :
    (groupCohomology.functor ℤ Gal(L/K) 2).map (idelesToLocalFactor K L v) ≫
        (groupCohomologyLocalFactorIso K L v 2).hom =
      localComponent K L v (Place.over L v) := by
  rw [groupCohomologyLocalFactorIso_hom, groupCohomology.functor_map, localComponent,
    ← groupCohomology.map_comp]
  refine groupCohomology.map_congr (MonoidHom.id_comp _) ?_ 2
  exact LinearMap.ext fun x ↦ congrArg Additive.ofMul
    (component_localFactorProj_of_eq (Additive.toMul x) Place.LiesOver.comap_eq)

/-- The components of a map between coproducts built by `Sigma.mapIso`: `(Sigma.mapIso p).hom`
followed by the projection `Sigma.π` onto the `b`-th summand is the projection followed by `p b`.
(Not in NSW; the analogue, for the projections `Sigma.π` of a coproduct in a category with zero
morphisms, of Mathlib's `Pi.mapIso_hom_π`.) -/
-- blueprint: thm:idele-h2-local-brauer
@[reassoc]
theorem _root_.CategoryTheory.Limits.Sigma.mapIso_hom_comp_π {C : Type*} [Category C]
    [HasZeroMorphisms C] {β : Type*} [DecidableEq β] {f g : β → C} [HasCoproductsOfShape β C]
    (p : ∀ b, f b ≅ g b) (b : β) :
    (Sigma.mapIso p).hom ≫ Sigma.π g b = Sigma.π f b ≫ (p b).hom := by
  refine Sigma.hom_ext _ _ fun c ↦ ?_
  rw [Sigma.ι_mapIso_hom_assoc]
  by_cases h : c = b
  · subst h
    rw [Sigma.ι_π_eq_id, Sigma.ι_π_eq_id_assoc, Category.comp_id]
  · rw [Sigma.ι_π_of_ne _ h, Sigma.ι_π_of_ne_assoc _ h, comp_zero, zero_comp]

variable {K L} in
/-- **The components of `groupCohomologyTwoIso`**: the `v`-component of
`H²(G, J_L) ≅ ⊕_v H²(Gal(L_w/K_v), L_wˣ)` is the local component at the chosen place
`w = over L v`. On the Tate side it is the projection `x ↦ x_v` followed by Tate–Shapiro
(`tateCohomologyIso_hom_comp_π`); `Ĥ² ≅ H²` is natural in the module, the two Shapiro isomorphisms
agree under it (`tateCohomologyLocalFactorIso_hom_comp_isoGroupCohomology`), and ordinary Shapiro
after the projection `x ↦ x_v` is the local component
(`groupCohomologyFunctor_map_idelesToLocalFactor_comp_groupCohomologyLocalFactorIso_hom`). (NSW
(8.1.2), (8.1.4) preamble.) -/
-- blueprint: thm:idele-h2-local-brauer
theorem groupCohomologyTwoIso_hom_comp_π [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] [DecidableEq (Place K)] (v : Place K) :
    (groupCohomologyTwoIso K L).hom ≫ Sigma.π (fun v : Place K ↦
        groupCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) 2) v =
      localComponent K L v (Place.over L v) := by
  rw [← groupCohomologyFunctor_map_idelesToLocalFactor_comp_groupCohomologyLocalFactorIso_hom,
    groupCohomologyTwoIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc, Category.assoc, Sigma.mapIso_hom_comp_π,
    reassoc_of% (tateCohomologyIso_hom_comp_π (K := K) (L := L) (2 : ℕ) v), Iso.app_hom,
    tateCohomologyLocalFactorIso_hom_comp_isoGroupCohomology,
    (TateCohomology.isoGroupCohomology 2).hom.naturality_assoc, Iso.inv_hom_id_app_assoc]

/-- The projection `Sigma.π Z i : ⊕_i Z_i → Z_i` of a coproduct of `R`-modules, read on the direct
sum (`ModuleCat.coprodIsoDirectSum`), is `DirectSum.component`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:idele-h2-local-brauer
theorem _root_.ModuleCat.coprodIsoDirectSum_inv_comp_π.{u, v, w} {R : Type u} [Ring R]
    {ι : Type v} [DecidableEq ι] (Z : ι → ModuleCat.{max v w} R) [HasCoproduct Z] (i : ι) :
    (ModuleCat.coprodIsoDirectSum Z).inv ≫ Sigma.π Z i =
      ModuleCat.ofHom (DirectSum.component R ι (fun i ↦ Z i) i) := by
  ext1
  refine DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun m ↦ ?_
  have h := congrArg (fun f ↦ f.hom m) (ModuleCat.lof_coprodIsoDirectSum_inv Z j)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h ⊢
  rw [h, ← ModuleCat.comp_apply, Sigma.ι_π]
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji, DirectSum.component.of]

/-- **An element of a coproduct of modules is the finite sum of its components**:
`x = ∑ᶠ i, ι_i(π_i x)` in `⊕_i Z_i` (`Sigma.ι`, `Sigma.π`). On the direct sum
(`ModuleCat.coprodIsoDirectSum`) the components are `DirectSum.component`
(`ModuleCat.coprodIsoDirectSum_inv_comp_π`), finitely many of them nonzero, and an element of a
direct sum is the sum of its components over its support (`DirectSum.sum_support_of`). (Not in
NSW; bookkeeping.) -/
-- blueprint: thm:idele-h2-local-brauer
theorem _root_.ModuleCat.finsum_ι_π_apply.{u, v, w} {R : Type u} [Ring R] {ι : Type v}
    [DecidableEq ι] (Z : ι → ModuleCat.{max v w} R) [HasCoproduct Z] (x : ↑(∐ Z)) :
    ∑ᶠ i, (Sigma.ι Z i).hom ((Sigma.π Z i).hom x) = x := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, (ModuleCat.coprodIsoDirectSum Z).inv d = x :=
    ⟨(ModuleCat.coprodIsoDirectSum Z).hom x, Iso.hom_inv_id_apply _ x⟩
  have hπ (i : ι) : (Sigma.π Z i).hom ((ModuleCat.coprodIsoDirectSum Z).inv d) = d i := by
    rw [← ModuleCat.comp_apply, ModuleCat.coprodIsoDirectSum_inv_comp_π]
    rfl
  have hι (i : ι) (m : Z i) : (Sigma.ι Z i).hom m =
      (ModuleCat.coprodIsoDirectSum Z).inv (DirectSum.lof R ι (fun i ↦ Z i) i m) := by
    rw [← ModuleCat.lof_coprodIsoDirectSum_inv Z i]
    rfl
  simp_rw [hπ]
  rw [finsum_eq_sum_of_support_subset (s := d.support) _ fun i hi ↦ ?_]
  · simp_rw [hι, ← map_sum]
    exact congrArg _ (DirectSum.sum_support_of d)
  · rw [Function.mem_support] at hi
    rw [Finset.mem_coe, DFinsupp.mem_support_iff]
    rintro h
    exact hi (by rw [h, map_zero])

/-- The isomorphism `H²(G, J_L) ≅ ⊕_v H²(Gal(L_w/K_v), L_wˣ)` is `c ↦ ∑_v ι_v(c_v)` (a finite sum),
with the local components `c_v` at the chosen places `w = over L v`: the components of
`groupCohomologyTwoIso` are the local components (`groupCohomologyTwoIso_hom_comp_π`), and an
element of a direct sum is the finite sum of its components (`ModuleCat.finsum_ι_π_apply`). -/
-- blueprint: thm:idele-h2-local-brauer
theorem groupCohomologyTwoIso_hom_apply [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (c : groupCohomology (galRep K L) 2) :
    (groupCohomologyTwoIso K L).hom.hom c =
      ∑ᶠ v : Place K, (Sigma.ι (fun v : Place K =>
          groupCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) 2)
        v).hom ((localComponent K L v (Place.over L v)).hom c) := by
  classical
  simp_rw [← groupCohomologyTwoIso_hom_comp_π, ModuleCat.comp_apply]
  exact (ModuleCat.finsum_ι_π_apply _ _).symm

/-- The change-of-layer map `Hⁿ(Gal(M/K), J_M) → Hⁿ(Gal(N/L), J_N)` for compatible towers (the
analogue of local-cft's `groupCohomology.galoisUnitsMap`): inflation for `K = L`, restriction for
`M = N`. The pair (restriction `Gal(N/L) → Gal(M/K)`, `J_M → J_N`) is compatible because
`σ ∘ ι = ι ∘ σ|_M` on `M` (Mathlib's `AlgEquiv.restrictNormal_commutes`;
`IdeleGroup.smul_map_eq_map_smul`), exactly as for `IdeleClassGroup.galoisMap`. (NSW (8.1.4)
preamble: the inflation and restriction maps of the `G`-modules `I_K`.) -/
-- blueprint: thm:local-components-inf-res
def galoisMap (K L M N : Type) [Field K] [Field L] [Field M] [Field N] [Algebra K L]
    [Algebra K M] [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N]
    [IsScalarTower K M N] [Normal K M] [FiniteDimensional M N] (n : ℕ) :
    groupCohomology (galRep K M) n ⟶ groupCohomology (galRep L N) n :=
  groupCohomology.map (groupCohomology.galoisRestrictHom K L M N)
    (Rep.ofHom
      { toLinearMap := (IdeleGroup.map M N).toAdditive.toIntLinearMap
        isIntertwining' := fun σ => LinearMap.ext fun (x : Additive (IdeleGroup M)) =>
          congrArg Additive.ofMul (IdeleGroup.smul_map_eq_map_smul (σ := σ)
            (τ := groupCohomology.galoisRestrictHom K L M N σ)
            (fun a => (AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars K σ) M a).symm)
            x.toMul).symm }) n

/-- The corestriction `H²(Gal(L/K'), J_L) → H²(Gal(L/K), J_L)` for `K ⊆ K' ⊆ L`: CFT_clean's
`TateCohomology.cor` for the subgroup `Gal(L/K') ≤ Gal(L/K)`, the image of the injective
`AlgEquiv.restrictScalarsHom` (Mathlib's `AlgEquiv.restrictScalarsHom_injective`), after
relabelling the group along `Gal(L/K') ≃* Gal(L/K')|_{Gal(L/K)}`; the coefficient map is the
identity of `J_L`, as `σ ∈ Gal(L/K')` acts on `J_L` as its image in `Gal(L/K)`
(`IdeleGroup.restrictScalars_smul`). (NSW (8.1.4) preamble: the corestriction of the `G`-module
`I_K`.) -/
-- blueprint: thm:local-components-inf-res
def cor (K' : Type) [Field K'] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L]
    [FiniteDimensional K L] :
    groupCohomology (galRep K' L) 2 ⟶ groupCohomology (galRep K L) 2 :=
  let f : Gal(L/K') →* Gal(L/K) := AlgEquiv.restrictScalarsHom K
  let e : Gal(L/K') ≃* f.range :=
    MonoidHom.ofInjective (f := f) (AlgEquiv.restrictScalarsHom_injective K)
  letI : Fintype (Gal(L/K) ⧸ f.range) := Fintype.ofFinite _
  groupCohomology.map e.symm.toMonoidHom
      (Rep.ofHom
        { toLinearMap := LinearMap.id
          isIntertwining' := fun g ↦ LinearMap.ext fun (x : Additive (IdeleGroup L)) ↦
            congrArg Additive.ofMul
              ((IdeleGroup.restrictScalars_smul K (e.symm g) x.toMul).symm.trans
                (congrArg (· • x.toMul) (congrArg Subtype.val (e.apply_symm_apply g)))) }) 2 ≫
    TateCohomology.cor (galRep K L) f.range 2

/-- **Local components and inflation**: for places `w' ∣ w ∣ v` of `K ⊆ L ⊆ L'`,
`(inf c)_v = inf (c_v)`. (NSW (8.1.4)(i).) -/
-- blueprint: thm:local-components-inf-res
theorem localComponent_inf {L' : Type} [Field L'] [Algebra L L'] [Algebra K L']
    [IsScalarTower K L L'] [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional K L'] [IsGalois K L'] [FiniteDimensional L L'] (v : Place K) (w : Place L)
    (w' : Place L') [w.LiesOver v] [w'.LiesOver w] [w'.LiesOver v]
    (c : groupCohomology (galRep K L) 2) :
    localComponent K L' v w' ((galoisMap K K L L' 2).hom c) =
      (groupCohomology.galoisUnitsMap v.completion v.completion w.completion w'.completion 2).hom
        (localComponent K L v w c) := by
  -- both sides are `groupCohomology.map`s along composites (`groupCohomology.map_comp`)
  have key : galoisMap K K L L' 2 ≫ localComponent K L' v w' = localComponent K L v w ≫
      groupCohomology.galoisUnitsMap v.completion v.completion w.completion w'.completion 2 := by
    refine ((groupCohomology.map_comp _ _ _ _ 2).symm.trans ?_).trans
      (groupCohomology.map_comp _ _ _ _ 2)
    refine groupCohomology.map_congr ?_ ?_ 2
    · -- `(τ|_{L'})|_L = (τ|_{L_w})|_L` for `τ ∈ Gal(L'_{w'}/K_v)`, read in `L_w ⊆ L'_{w'}`
      ext τ a
      apply (algebraMap L w.completion).injective
      apply (algebraMap w.completion w'.completion).injective
      simp only [MonoidHom.comp_apply, groupCohomology.galoisRestrictHom,
        AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply]
      rw [Place.restrictGal_commutes v w, Place.algebraMap_completion_algebraMap w w',
        AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes,
        AlgEquiv.restrictScalars_apply, AlgEquiv.restrictScalars_apply,
        Place.restrictGal_commutes v w', Place.algebraMap_completion_algebraMap w w']
    · -- `(ι x)_{w'} = x_w` embedded in `L'_{w'}`, as `w'|_L = w`
      refine LinearMap.ext fun x ↦ congrArg Additive.ofMul (Units.ext ?_)
      exact Place.algebraMap_completion_apply_congr
        ⇑((Additive.toMul (show Additive (IdeleGroup L) from x)).val)
        Place.LiesOver.comap_eq w'
  exact congrArg (fun f ↦ f.hom c) key

variable {L} in
/-- The transition map `J_L → J_L` along the identity of `L` is the identity: it is idempotent
(`IdeleGroup.map_map` for `L ⊆ L ⊆ L`) and injective (`IdeleGroup.map_injective`). (Not in NSW;
bookkeeping.) -/
-- blueprint: thm:local-components-inf-res
theorem map_self_apply (x : IdeleGroup L) : IdeleGroup.map L L x = x :=
  IdeleGroup.map_injective L L (IdeleGroup.map_map L L (M := L) x)

/-- **Local components and restriction**: for places `w ∣ v' ∣ v` of `K ⊆ K' ⊆ L`,
`(res c)_{v'} = res (c_v)`. (NSW (8.1.4)(ii).) -/
-- blueprint: thm:local-components-inf-res
theorem localComponent_res {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] [IsGlobalField K] [IsGlobalField K'] [FiniteDimensional K K']
    [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K' L] [IsGalois K' L]
    (v : Place K) (v' : Place K') (w : Place L) [v'.LiesOver v] [w.LiesOver v'] [w.LiesOver v]
    (c : groupCohomology (galRep K L) 2) :
    localComponent K' L v' w ((galoisMap K K' L L 2).hom c) =
      (groupCohomology.galoisUnitsMap v.completion v'.completion w.completion w.completion 2).hom
        (localComponent K L v w c) := by
  -- both sides are `groupCohomology.map`s along composites (`groupCohomology.map_comp`)
  have key : galoisMap K K' L L 2 ≫ localComponent K' L v' w = localComponent K L v w ≫
      groupCohomology.galoisUnitsMap v.completion v'.completion w.completion w.completion 2 := by
    refine ((groupCohomology.map_comp _ _ _ _ 2).symm.trans ?_).trans
      (groupCohomology.map_comp _ _ _ _ 2)
    refine groupCohomology.map_congr ?_ ?_ 2
    · -- `τ|_L ∈ Gal(L/K')` and `τ ∈ Gal(L_w/K'_{v'})` viewed over `K`, resp. `K_v`, agree on `L`
      ext τ a
      apply (algebraMap L w.completion).injective
      simp only [MonoidHom.comp_apply, groupCohomology.galoisRestrictHom,
        AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply]
      have h₁ := AlgEquiv.restrictNormal_commutes
        (AlgEquiv.restrictScalars K (Place.restrictGal v' w τ)) L a
      have h₂ := AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars v.completion τ)
        w.completion (algebraMap L w.completion a)
      rw [Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at h₁ h₂
      rw [Place.restrictGal_commutes v w, h₁, h₂, AlgEquiv.restrictScalars_apply,
        AlgEquiv.restrictScalars_apply, Place.restrictGal_commutes v' w]
    · -- `J_L → J_L` along the identity of `L` is the identity (`map_self_apply`)
      refine LinearMap.ext fun x ↦ congrArg Additive.ofMul (Units.ext ?_)
      exact congrArg (fun y : IdeleGroup L ↦ (component L w y : w.completion))
        (map_self_apply (Additive.toMul (show Additive (IdeleGroup L) from x)))
  exact congrArg (fun f ↦ f.hom c) key

/-! ### Corestriction and local components

The proof of NSW (8.1.4)(iii) in its invariant form (`localComponent_cor`) runs through CFT_clean's
double coset formula `TateCohomology.res_cor_eq_sum_dcTerm` for `res^G_{G_w} ∘ cor^H_G`
(`H = Gal(L/K')`, `G_w` the decomposition group of `w`), whose terms are read as a change of group
map followed by corestriction (`TateCohomology.dcTerm_eq_map_comp_cor`). The double cosets
`G_w \ G / H` are the places `v'` of `K'` over `v` (`σ ↦ (σ⁻¹ w)|_{K'}`); the term of `σ`,
projected to `L_wˣ`, is the corestriction of a restriction, by the surjectivity of local restriction
(`Place.galoisUnitsMap_surjective`), so `cor ∘ res = [G_w : G_w ∩ σHσ⁻¹]` (CFT_clean's
`TateCohomology.cor_comp_res`) computes it. Its invariant is that of `c` at `σ⁻¹ w`
(`Place.inv_res`, the index being the local degree `[K'_{v'} : K_v]`), which does not depend on the
place over `v'` (`inv_localComponent_eq`: the local components at conjugate places correspond under
the conjugation isomorphisms of the completions, `localComponent_smul`, because inner automorphisms
act trivially on cohomology, `groupCohomology.map_conj_eq_id`, and the local invariant maps are
invariant under these isomorphisms, `Place.inv_galoisUnitsIso`). -/

/-- Restriction to a subgroup `S = ⊤` is an isomorphism `Hⁿ(G, A) ≅ Hⁿ(S, A)`: for `S = ⊤` it is
Mathlib's `groupCohomology.mapIso` along `G ≃* ⊤`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:local-components-inf-res
theorem _root_.groupCohomology.isIso_map_subtype_of_eq_top.{u} {k G : Type u} [CommRing k]
    [Group G] (A : Rep k G) {S : Subgroup G} (hS : S = ⊤) (n : ℕ) :
    IsIso (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) n) := by
  subst hS
  have h : groupCohomology.map (⊤ : Subgroup G).subtype (𝟙 _) n =
      (groupCohomology.mapIso (Subgroup.topEquiv (G := G)).symm (B := A)
        (A := Rep.res (⊤ : Subgroup G).subtype A) (LinearEquiv.refl k A) (fun _ ↦ rfl) n).hom :=
    groupCohomology.map_congr rfl rfl n
  rw [h]
  infer_instance

/-- **Inner automorphisms act trivially on cohomology**: conjugation `g ↦ σ g σ⁻¹` of `G`, paired
with `a ↦ σ⁻¹ a` on the coefficients, induces the identity of `Hⁿ(G, A)`. This is CFT_clean's
`TateCohomology.conj_top_eq_id` (`σ_* = id` on `Hⁿ(⊤, A)`), carried to `Hⁿ(G, A)` along the
restriction to `⊤`, an isomorphism (`groupCohomology.isIso_map_subtype_of_eq_top`). (NSW
Chapter I §5, conjugation; not stated separately.) -/
-- blueprint: thm:local-components-inf-res
theorem _root_.groupCohomology.map_conj_eq_id.{u} {k G : Type u} [CommRing k] [Group G]
    (A : Rep k G) (σ : G) (φ : Rep.res (MulAut.conj σ).toMonoidHom A ⟶ A)
    (hφ : ∀ x, φ.hom x = A.ρ σ⁻¹ x) (n : ℕ) :
    groupCohomology.map (MulAut.conj σ).toMonoidHom φ n = 𝟙 _ := by
  have hS : TateCohomology.conjSubgroup (⊤ : Subgroup G) σ⁻¹ = ⊤ :=
    TateCohomology.conjSubgroup_eq_self ⊤ σ⁻¹
  have := groupCohomology.isIso_map_subtype_of_eq_top A hS n
  -- restriction to equal subgroups commutes with the transport `eqToHom`
  have hR : ∀ (S₁ S₂ : Subgroup G) (_ : S₁ = S₂)
      (h : groupCohomology (Rep.res S₁.subtype A) n = groupCohomology (Rep.res S₂.subtype A) n),
      groupCohomology.map S₁.subtype (𝟙 _) n ≫ eqToHom h =
        groupCohomology.map S₂.subtype (𝟙 _) n := by
    rintro S₁ S₂ rfl h
    simp
  have h₁ := groupCohomology.map_comp (⊤ : Subgroup G).subtype (TateCohomology.conjHom ⊤ σ⁻¹)
    (𝟙 (Rep.res (⊤ : Subgroup G).subtype A)) (TateCohomology.conjCoeff A ⊤ σ⁻¹) n
  have h₂ := groupCohomology.map_comp (MulAut.conj σ).toMonoidHom
    (TateCohomology.conjSubgroup (⊤ : Subgroup G) σ⁻¹).subtype φ
    (𝟙 (Rep.res (TateCohomology.conjSubgroup (⊤ : Subgroup G) σ⁻¹).subtype A)) n
  have h₃ : groupCohomology.map (TateCohomology.conjHom ⊤ σ⁻¹)
      (TateCohomology.conjCoeff A ⊤ σ⁻¹) n = eqToHom (by rw [hS]) :=
    TateCohomology.conj_top_eq_id A σ⁻¹ n
  rw [← cancel_mono (groupCohomology.map
    (TateCohomology.conjSubgroup (⊤ : Subgroup G) σ⁻¹).subtype (𝟙 _) n), Category.id_comp, ← h₂,
    ← hR ⊤ _ hS.symm (by rw [hS]), ← h₃, ← h₁]
  refine groupCohomology.map_congr ?_ ?_ n
  · ext τ
    simp [MulEquiv.subgroupMap_symm_apply, MulAut.conj_apply]
  · exact LinearMap.ext fun x ↦ hφ x

/-- **The terms of the double coset formula** as change of group maps: CFT_clean's
`TateCohomology.dcTerm U V A σ n = cor ∘ σ_* ∘ res` (a term of `res^G_U ∘ cor^V_G`,
`TateCohomology.res_cor_eq_sum_dcTerm`) is the change of group map along any
`φ : U ∩ σVσ⁻¹ → V`, `ℓ ↦ σ⁻¹ ℓ σ`, with coefficients `a ↦ σ a`, followed by the corestriction from
`U ∩ σVσ⁻¹` to `U`: its three change of group maps compose (`groupCohomology.map_comp`, the
transport along `σ (V ∩ σ⁻¹Uσ) σ⁻¹ = U ∩ σVσ⁻¹` being CFT_clean's
`TateCohomology.map_inclusion_eqToHom`). (Not in NSW; bookkeeping for the double coset formula.) -/
-- blueprint: thm:local-components-inf-res
theorem _root_.TateCohomology.dcTerm_eq_map_comp_cor.{u} {k G : Type u} [CommRing k] [Group G]
    (U V : Subgroup G) (A : Rep k G) [Fintype (G ⧸ V)] (σ : G) (n : ℕ)
    (φ : (TateCohomology.Lsub U V σ).subgroupOf U →* V)
    (ψ : Rep.res φ (Rep.res V.subtype A) ⟶
      Rep.res ((TateCohomology.Lsub U V σ).subgroupOf U).subtype (Rep.res U.subtype A))
    (hφ : ∀ ℓ, (φ ℓ : G) = σ⁻¹ * ((ℓ : U) : G) * σ) (hψ : ∀ x, ψ.hom x = A.ρ σ x) :
    TateCohomology.dcTerm U V A σ n = groupCohomology.map φ ψ n ≫
      TateCohomology.cor (Rep.res U.subtype A) ((TateCohomology.Lsub U V σ).subgroupOf U) n := by
  have h₁ := TateCohomology.map_inclusion_eqToHom (TateCohomology.conjSubgroup_Ksub U V σ).symm A n
  rw [TateCohomology.dcTerm, TateCohomology.dcTransport, ← h₁, ← groupCohomology.map_comp_assoc,
    ← groupCohomology.map_comp_assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ((groupCohomology.map_comp _ _ _ _ n).symm.trans
    (groupCohomology.map_congr ?_ ?_ n))
  · ext ℓ
    rw [hφ]
    simp
  · -- the coefficient maps are `a ↦ σ a` (the transports are identities)
    refine LinearMap.ext fun x ↦ (Eq.trans ?_ (hψ x).symm)
    rfl

variable {K L} in
/-- **The local invariant maps are invariant under isomorphisms of completions**: for places
`u, u'` of `L` over `v` and a ring isomorphism `f : L_u ≃ L_{u'}` over `K_v`, the transport
`H²(Gal(L_u/K_v), L_uˣ) ≅ H²(Gal(L_{u'}/K_v), L_{u'}ˣ)` along `f` (`groupCohomology.galoisUnitsIso`)
preserves `inv_v`, at finite places. The transport is the inflation along `f` for the algebra
`L_u → L_{u'}` that `f` defines, so local-cft's `LocalField.inv_inf` applies. (NSW VIII §1,
implicit: `inv_{K_𝔓|k_𝔭}` does not depend on the choice of `𝔓 ∣ 𝔭`.) -/
-- blueprint: thm:local-components-inf-res
theorem _root_.IsGlobalField.Place.inv_galoisUnitsIso_inl [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (v : FinitePlace K) (u u' : FinitePlace L) [Place.LiesOver (.inl u) (.inl v)]
    [Place.LiesOver (.inl u') (.inl v)] (f : u.completion ≃+* u'.completion) :
    letI : Algebra v.completion u.completion := Place.algebraOfLiesOver (.inl v) (.inl u)
    letI : Algebra v.completion u'.completion := Place.algebraOfLiesOver (.inl v) (.inl u')
    ∀ (hf : ∀ r, f (algebraMap v.completion u.completion r) =
      algebraMap v.completion u'.completion (RingEquiv.refl v.completion r))
      (x : groupCohomology (Rep.ofAlgebraAutOnUnits v.completion u.completion) 2),
      (Place.inv (.inl v) (.inl u')
        ((groupCohomology.galoisUnitsIso (RingEquiv.refl v.completion) f hf 2).hom x) : QModZ) =
        Place.inv (.inl v) (.inl u) x := by
  intro hf x
  let : Algebra v.completion u.completion := Place.algebraOfLiesOver (.inl v) (.inl u)
  let : Algebra v.completion u'.completion := Place.algebraOfLiesOver (.inl v) (.inl u')
  let : Algebra u.completion u'.completion := f.toRingHom.toAlgebra
  have : FiniteDimensional v.completion u.completion :=
    Place.finiteDimensional_completion (.inl v) (.inl u)
  have : FiniteDimensional v.completion u'.completion :=
    Place.finiteDimensional_completion (.inl v) (.inl u')
  have : IsGalois v.completion u.completion := Place.isGalois_completion K (.inl v) (.inl u)
  have : IsGalois v.completion u'.completion := Place.isGalois_completion K (.inl v) (.inl u')
  have : IsScalarTower v.completion u.completion u'.completion :=
    .of_algebraMap_eq fun r ↦ (hf r).symm
  -- the transport along `f` is the inflation along `f`
  have hT : (groupCohomology.galoisUnitsIso (RingEquiv.refl v.completion) f hf 2).hom =
      groupCohomology.galoisUnitsMap v.completion v.completion u.completion u'.completion 2 := by
    refine groupCohomology.map_congr ?_ ?_ 2
    swap
    · rfl
    refine MonoidHom.ext fun ρ ↦ AlgEquiv.ext fun y ↦ ?_
    apply f.injective
    exact (f.apply_symm_apply (ρ (f y))).trans
      (AlgEquiv.restrictNormal_commutes (ρ.restrictScalars v.completion) u.completion y).symm
  rw [hT, Place.inv_inl v u', Place.inv_inl v u]
  exact (LocalField.inv_inf v.completion u.completion u'.completion :) x

variable {K L} in
/-- **The local invariant maps are invariant under isomorphisms of completions**: for places
`u, u'` of `L` over `v` and a ring isomorphism `f : L_u ≃ L_{u'}` over `K_v`,
`inv_v(f_* x) = inv_v(x)` for the transport `f_*` along `f` (`groupCohomology.galoisUnitsIso`).
At finite places this is `Place.inv_galoisUnitsIso_inl`; at infinite places a nonzero class forces
`[L_u : K_v] = 2`, its transport is nonzero, and both invariants are `1/2`
(`ClassFieldTheory.coe_cyclicTarget_eq_qmod_half_of_ne_zero`). (NSW VIII §1, implicit:
`inv_{K_𝔓|k_𝔭}` does not depend on the choice of `𝔓 ∣ 𝔭`; (7.2.17) at infinite places.) -/
-- blueprint: thm:local-components-inf-res
theorem _root_.IsGlobalField.Place.inv_galoisUnitsIso [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (v : Place K) (u u' : Place L) [u.LiesOver v] [u'.LiesOver v]
    (f : u.completion ≃+* u'.completion)
    (hf : ∀ r, f (algebraMap v.completion u.completion r) =
      algebraMap v.completion u'.completion (RingEquiv.refl v.completion r))
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits v.completion u.completion) 2) :
    (Place.inv v u' ((groupCohomology.galoisUnitsIso (RingEquiv.refl v.completion) f hf 2).hom x) :
      QModZ) = Place.inv v u x := by
  by_cases hu : u ∈ infinitePlaces L
  · -- infinite places: a nonzero class and its (nonzero) transport both have invariant `1/2`
    have hu' : u' ∈ infinitePlaces L := by
      obtain ⟨v₀, rfl⟩ := Place.mem_infinitePlaces_of_liesOver v u hu
      rcases u' with u' | u'
      · exact (Sum.inl_ne_inr ‹Place.LiesOver (Sum.inl u') (Sum.inr v₀)›.comap_eq).elim
      · exact ⟨u', rfl⟩
    by_cases hx : x = 0
    · rw [hx, map_zero, map_zero, map_zero, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
    rw [coe_cyclicTarget_eq_qmod_half_of_ne_zero
      (Place.finrank_completion_le_two_of_mem_infinitePlaces v u hu)
      ((Place.inv _ _).map_ne_zero_iff.2 hx)]
    exact coe_cyclicTarget_eq_qmod_half_of_ne_zero
      (Place.finrank_completion_le_two_of_mem_infinitePlaces v u' hu')
      ((Place.inv _ _).map_ne_zero_iff.2
        ((groupCohomology.galoisUnitsIso (RingEquiv.refl _) f hf 2).toLinearEquiv.map_ne_zero_iff.2
          hx))
  · -- finite places: `Place.inv_galoisUnitsIso_inl`
    rcases v with v | v <;> rcases u with u | u <;> rcases u' with u' | u'
    · exact Place.inv_galoisUnitsIso_inl v u u' f hf x
    all_goals first
      | exact (hu ⟨_, rfl⟩).elim
      | exact (Sum.inl_ne_inr ‹Place.LiesOver (Sum.inl _) (Sum.inr _)›.comap_eq).elim
      | exact (Sum.inr_ne_inl ‹Place.LiesOver (Sum.inr _) (Sum.inl _)›.comap_eq).elim

variable {K L} in
/-- **Local restriction is surjective in degree two**: for places `w ∣ v' ∣ v` of `K ⊆ K' ⊆ L`,
`res : H²(Gal(L_w/K_v), L_wˣ) → H²(Gal(L_w/K'_{v'}), L_wˣ)` is onto. On invariants it is
multiplication by `m = [K'_{v'} : K_v]` (`Place.inv_res`), which maps
`(1/[L_w:K_v])ℤ/ℤ = (1/(m·[L_w:K'_{v'}]))ℤ/ℤ` onto `(1/[L_w:K'_{v'}])ℤ/ℤ`
(`ClassFieldTheory.nsmul_cyclicGen_mul`), and the invariant maps are isomorphisms. (NSW (7.1.4),
implicit.) -/
-- blueprint: thm:local-components-inf-res
theorem _root_.IsGlobalField.Place.galoisUnitsMap_surjective {K' : Type} [Field K'] [Algebra K K']
    [Algebra K' L] [IsScalarTower K K' L] [IsGlobalField K] [IsGlobalField K']
    [FiniteDimensional K K'] [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K' L]
    [IsGalois K' L] (v : Place K) (v' : Place K') (w : Place L) [v'.LiesOver v] [w.LiesOver v']
    [w.LiesOver v] :
    Function.Surjective (groupCohomology.galoisUnitsMap v.completion v'.completion w.completion
      w.completion 2).hom := by
  intro y
  have hmul := Module.finrank_mul_finrank v.completion v'.completion w.completion
  have ha : Module.finrank v.completion v'.completion ≠ 0 := Module.finrank_pos.ne'
  have hq : Module.finrank v'.completion w.completion ≠ 0 := Module.finrank_pos.ne'
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (Place.inv v' w y).property
  refine ⟨(Place.inv v w).symm ⟨k • cyclicGen (Module.finrank v.completion w.completion),
    zsmul_mem (AddSubgroup.mem_zmultiples _) k⟩, (Place.inv v' w).injective (Subtype.ext ?_)⟩
  rw [Place.inv_res v v' w, AddEquiv.apply_symm_apply, ← hk, AddSubgroup.coe_mk, smul_comm, ← hmul,
    nsmul_cyclicGen_mul ha hq]

variable {L} in
/-- For `K ⊆ K' ⊆ L` and `σ ∈ Gal(L/K')`, `σ` acts on the places of `L` as its image in
`Gal(L/K)` (both act through the same automorphism of `L`). (Not in NSW; the base-independence of
`σ𝔓`.) -/
-- blueprint: thm:local-components-inf-res
theorem _root_.IsGlobalField.Place.restrictScalars_smul {K' : Type} [Field K'] [Algebra K K']
    [Algebra K' L] [IsScalarTower K K' L] (σ : Gal(L/K')) (w : Place L) :
    AlgEquiv.restrictScalars K σ • w = σ • w := by
  rcases w with w | w <;> rfl

variable {K L} in
/-- `Place.completionEquivOfSMulEq_algebraMap_of_liesOver` in the shape of the compatibility
hypothesis of `groupCohomology.galoisUnitsIso` along `RingEquiv.refl K_v`: for places `u` and
`w = σ u` over `v`, `σ_u : L_u ≃ L_w` is the identity on `K_v`. The two statements are
definitionally equal; given as the `hf` argument of the transport
`galoisUnitsIso (RingEquiv.refl K_v) σ_u hf` (`localComponent_smul`), this one keeps the motive of a
rewrite through the transport type-correct, so its `simp` lemmas
(`AlgEquiv.autCongrOfRingEquiv_symm_apply`) apply; a type ascription would be erased by the
elaborator. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:local-components-inf-res
theorem _root_.IsGlobalField.Place.completionEquivOfSMulEq_algebraMap_of_liesOver_refl
    [Algebra.IsAlgebraic K L] (σ : Gal(L/K)) {u w : Place L} (h : σ • u = w) (v : Place K)
    [u.LiesOver v] [w.LiesOver v] (x : v.completion) :
    Place.completionEquivOfSMulEq σ h (algebraMap v.completion u.completion x) =
      algebraMap v.completion w.completion (RingEquiv.refl v.completion x) :=
  Place.completionEquivOfSMulEq_algebraMap_of_liesOver σ h v x

variable {K L} in
/-- **Local components at conjugate places**: for `τ ∈ Gal(L/K)` and a place `u ∣ v`, the local
component at `τ u` is the transport of the local component at `u` along the conjugation
isomorphism `τ_u : L_u ≃ L_{τu}` over `K_v` (`groupCohomology.galoisUnitsIso`). Both are change of
group maps (`groupCohomology.map_comp`): `(τ_u⁻¹ ρ τ_u)|_L = τ⁻¹ ρ|_L τ`
(`Place.restrictGal_commutes`) and `(τ x)_{τu} = τ_u(x_u)` (`component_smul`), after inserting the
action of the inner automorphism `g ↦ τ⁻¹ g τ`, trivial on cohomology
(`groupCohomology.map_conj_eq_id`). (NSW VIII §1, implicit.) -/
-- blueprint: thm:local-components-inf-res
theorem localComponent_smul [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (u : Place L) [u.LiesOver v] (τ : Gal(L/K)) [(τ • u).LiesOver v]
    (d : groupCohomology (galRep K L) 2) :
    localComponent K L v (τ • u) d =
      (groupCohomology.galoisUnitsIso (RingEquiv.refl v.completion)
        (Place.completionEquivOfSMulEq τ rfl)
        (Place.completionEquivOfSMulEq_algebraMap_of_liesOver_refl τ rfl v) 2).hom
        (localComponent K L v u d) := by
  -- the inner automorphism `g ↦ τ⁻¹ g τ`, with coefficients `x ↦ τ x` (CFT_clean's
  -- `TateCohomology.conjWholeCoeff`), acts trivially
  have hd : groupCohomology.map (MulAut.conj τ⁻¹).toMonoidHom
      (TateCohomology.conjWholeCoeff (galRep K L) τ) 2 = 𝟙 _ :=
    groupCohomology.map_conj_eq_id _ τ⁻¹ _ (fun x ↦ by rw [inv_inv]; rfl) 2
  have key : localComponent K L v (τ • u) = localComponent K L v u ≫
      (groupCohomology.galoisUnitsIso (RingEquiv.refl v.completion)
        (Place.completionEquivOfSMulEq τ rfl)
        (Place.completionEquivOfSMulEq_algebraMap_of_liesOver_refl τ rfl v) 2).hom := by
    rw [← Category.id_comp (localComponent K L v (τ • u)), ← hd]
    refine ((groupCohomology.map_comp _ _ _ _ 2).symm.trans ?_).trans
      (groupCohomology.map_comp _ _ _ _ 2)
    refine groupCohomology.map_congr ?_ ?_ 2
    · -- `(τ_u⁻¹ ∘ ρ ∘ τ_u)|_L = τ⁻¹ ∘ ρ|_L ∘ τ`, read in `L_u`
      refine MonoidHom.ext fun ρ ↦ AlgEquiv.ext fun a ↦ ?_
      apply (algebraMap L u.completion).injective
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Place.restrictGal_commutes v u]
      -- unfold `(τ_u⁻¹ ∘ ρ ∘ τ_u)`
      simp only [MonoidHom.coe_ofClass, MulEquiv.coe_toMonoidHom,
        AlgEquiv.autCongrOfRingEquiv_symm_apply]
      rw [Place.completionEquivOfSMulEq_algebraMap, ← Place.restrictGal_commutes v (τ • u),
        eq_comm, RingEquiv.symm_apply_eq, Place.completionEquivOfSMulEq_algebraMap]
      simp [AlgEquiv.mul_apply]
    · -- `(τ x)_{τu} = τ_u(x_u)` (`component_smul`)
      have h (y : IdeleGroup L) : (component L (τ • u) (τ • y) : (τ • u).completion) =
          Place.completionEquivOfSMulEq τ rfl (component L u y) :=
        (component_smul τ y (τ • u)).trans (Place.completionEquivOfSMulEq_apply_congr
          (fun w ↦ (component L w y : w.completion)) τ (inv_smul_smul τ u) _ rfl)
      exact LinearMap.ext fun x ↦ congrArg Additive.ofMul (Units.ext (h _))
  exact congrArg (fun f ↦ f.hom d) key

variable {K L} in
/-- **The invariant of a local component does not depend on the place**: for `d ∈ H²(G, J_L)` and
places `u, u'` of `L` over `v`, `inv_v(d_u) = inv_v(d_{u'})`. The place `u'` is `τ u` for some
`τ ∈ G` (`Place.exists_smul_eq_of_comap_eq`), `d_{τu}` is the transport of `d_u` along
`τ_u : L_u ≃ L_{τu}` (`localComponent_smul`), and `inv_v` is invariant under the transport
(`Place.inv_galoisUnitsIso`). (NSW VIII §1, before (8.1.10): `inv_{K_𝔓|k_𝔭}(c_𝔓)` does not depend on
the choice of `𝔓 ∣ 𝔭`.) -/
-- blueprint: thm:local-components-inf-res
theorem inv_localComponent_eq [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (u u' : Place L) [u.LiesOver v] [u'.LiesOver v]
    (d : groupCohomology (galRep K L) 2) :
    (Place.inv v u' (localComponent K L v u' d) : QModZ) =
      Place.inv v u (localComponent K L v u d) := by
  obtain ⟨τ, rfl⟩ := Place.exists_smul_eq_of_comap_eq u u'
    (‹u.LiesOver v›.comap_eq.trans ‹u'.LiesOver v›.comap_eq.symm)
  rw [localComponent_smul]
  exact Place.inv_galoisUnitsIso v u (τ • u) _ _ _

variable {K L} in
/-- Helper for `localComponent_cor`: the `σ`-term of the double-coset formula equals the
local invariant at the place `(σ⁻¹ w)|_{K'}`. Extracted to keep `localComponent_cor` within
the declaration-length limit; see that theorem for the mathematical content. -/
private theorem localComponent_cor_term {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] [IsGlobalField K] [IsGlobalField K'] [FiniteDimensional K K']
    [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K' L] [IsGalois K' L]
    (v : Place K) (w : Place L) [w.LiesOver v] (c : groupCohomology (galRep K' L) 2)
    (σ : Gal(L/K)) :
    let f : Gal(L/K') →* Gal(L/K) := AlgEquiv.restrictScalarsHom K
    let e : Gal(L/K') ≃* f.range :=
      MonoidHom.ofInjective (f := f) (AlgEquiv.restrictScalarsHom_injective K)
    let _instFin : Fintype (Gal(L/K) ⧸ f.range) := Fintype.ofFinite _
    let ι : Rep.res e.symm.toMonoidHom (galRep K' L) ⟶ Rep.res f.range.subtype (galRep K L) :=
      Rep.ofHom
        { toLinearMap := LinearMap.id
          isIntertwining' := fun g ↦ LinearMap.ext fun (x : Additive (IdeleGroup L)) ↦
            congrArg Additive.ofMul
              ((IdeleGroup.restrictScalars_smul K (e.symm g) x.toMul).symm.trans
                (congrArg (· • x.toMul) (congrArg Subtype.val (e.apply_symm_apply g)))) }
    let D := (Place.restrictGal v w).range
    let r : Gal(w.completion/v.completion) ≃* D :=
      MonoidHom.ofInjective (Place.restrictGal_injective v w)
    let π' : Rep.res r.toMonoidHom (Rep.res D.subtype (galRep K L)) ⟶
        Rep.ofAlgebraAutOnUnits v.completion w.completion :=
      Rep.ofHom
        { toLinearMap := (component L w).toAdditive.toIntLinearMap
          isIntertwining' := fun τ ↦ LinearMap.ext fun _ ↦
            congrArg Additive.ofMul (component_restrictGal_smul v w τ _) }
    let F : Place K' → QModZ := fun v' ↦
      (Place.inv v' (Place.over L v') (localComponent K' L v' (Place.over L v') c) : QModZ)
    (Place.inv v w ((groupCohomology.map r.toMonoidHom π' 2).hom
      ((TateCohomology.dcTerm D f.range (galRep K L) σ 2).hom
        ((groupCohomology.map e.symm.toMonoidHom ι 2).hom c))) : QModZ) =
      F ((σ⁻¹ • w).comap K') := by
  intro f e _instFin ι D r π' F
  classical
  have hD (g : Gal(L/K)) : g ∈ D ↔ g • w = w := by
    rw [show D = Place.decompositionGroup K w from Place.range_restrictGal v w]
    exact MulAction.mem_stabilizer_iff
  have hfs (h : Gal(L/K')) (u : Place L) : f h • u = h • u := Place.restrictScalars_smul K h u
  -- the place `u = σ⁻¹ w` of `L`, over `v' = u|_{K'}`, over `v`
  set u := σ⁻¹ • w with hu
  set v' := u.comap K' with hv'
  have : u.LiesOver v := ⟨by rw [hu, Place.comap_smul, ‹w.LiesOver v›.comap_eq]⟩
  have : v'.LiesOver v := ⟨by rw [hv', Place.comap_comap, ‹u.LiesOver v›.comap_eq]⟩
  -- `σ_u : L_u ≃ L_w` over `K_v`
  let σu : u.completion ≃+* w.completion := Place.completionEquivOfSMulEq σ (smul_inv_smul σ w)
  have hσu : ∀ r', σu (algebraMap v.completion u.completion r') =
      algebraMap v.completion w.completion (RingEquiv.refl v.completion r') :=
    Place.completionEquivOfSMulEq_algebraMap_of_liesOver σ _ v
  -- `F v' = inv_{v'}(c_u)`, and `c_u` is the restriction of a local class `x`
  have hF : F v' = Place.inv v' u (localComponent K' L v' u c) :=
    inv_localComponent_eq v' u (Place.over L v') c
  obtain ⟨x, hx⟩ := Place.galoisUnitsMap_surjective v v' u (localComponent K' L v' u c)
  -- the double coset term as a change of group map followed by corestriction
  let Lsub' := (TateCohomology.Lsub D f.range σ).subgroupOf D
  have hmemφ (ℓ : Lsub') : σ⁻¹ * ((ℓ : D) : Gal(L/K)) * σ ∈ f.range := by
    obtain ⟨h, hh, he⟩ := (Subgroup.mem_inf.1 (Subgroup.mem_subgroupOf.1 ℓ.property)).2
    rw [← he]
    simpa [MulAut.conj_apply, mul_assoc] using hh
  let φ : Lsub' →* f.range :=
    ((MulAut.conj σ⁻¹).toMonoidHom.comp (D.subtype.comp Lsub'.subtype)).codRestrict f.range
      fun ℓ ↦ by simpa [MulAut.conj_apply] using hmemφ ℓ
  have hφ (ℓ : Lsub') : ((φ ℓ : f.range) : Gal(L/K)) = σ⁻¹ * ((ℓ : D) : Gal(L/K)) * σ := by simp [φ]
  let ψ : Rep.res φ (Rep.res f.range.subtype (galRep K L)) ⟶
      Rep.res Lsub'.subtype (Rep.res D.subtype (galRep K L)) :=
    Rep.ofHom ⟨(galRep K L).ρ σ, fun ℓ ↦ by
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
      rw [hφ, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul]
      congr 1
      group⟩
  have hdc := TateCohomology.dcTerm_eq_map_comp_cor D f.range (galRep K L) σ 2 φ ψ hφ fun _ ↦ rfl
  -- `L_wˣ` as a `D`-module, and the projection `J_L → L_wˣ`
  let M : Rep ℤ D :=
    Rep.res r.symm.toMonoidHom (Rep.ofAlgebraAutOnUnits v.completion w.completion)
  let πD : Rep.res D.subtype (galRep K L) ⟶ M :=
    Rep.ofHom
      { toLinearMap := (component L w).toAdditive.toIntLinearMap
        isIntertwining' := fun d ↦ LinearMap.ext fun x ↦ congrArg Additive.ofMul
          ((congrArg (fun g : Gal(L/K) ↦
              component L w (g • Additive.toMul (show Additive (IdeleGroup L) from x)))
            (MonoidHom.apply_ofInjective_symm (Place.restrictGal_injective v w) d).symm).trans
            (component_restrictGal_smul v w (r.symm d) _)) }
  let j : Rep.res r.toMonoidHom M ⟶ Rep.ofAlgebraAutOnUnits v.completion w.completion :=
    Rep.ofHom ⟨LinearMap.id, fun τ ↦ congrArg (fun g ↦ LinearMap.id ∘ₗ
      (Rep.ofAlgebraAutOnUnits v.completion w.completion).ρ g) (r.symm_apply_apply τ)⟩
  have hπ : groupCohomology.map r.toMonoidHom π' 2 =
      groupCohomology.map (MonoidHom.id D) πD 2 ≫ groupCohomology.map r.toMonoidHom j 2 := by
    rw [← groupCohomology.map_comp]
    exact groupCohomology.map_congr (MonoidHom.id_comp _).symm (LinearMap.ext fun _ ↦ rfl) 2
  -- `θ : Lsub' → Gal(L_u/K'_{v'})`, `ℓ ↦ (σ⁻¹ ℓ σ)_u`
  have hφu (ℓ : Lsub') : f (e.symm (φ ℓ)) • u = u := by
    rw [show f (e.symm (φ ℓ)) = (φ ℓ : Gal(L/K)) from
      congrArg Subtype.val (e.apply_symm_apply (φ ℓ)), hφ, hu, mul_smul, mul_smul,
      smul_inv_smul, (hD _).1 (ℓ : D).property]
  have hmemθ (ℓ : Lsub') : e.symm (φ ℓ) ∈ (Place.restrictGal v' u).range :=
    Place.range_restrictGal v' u ▸ MulAction.mem_stabilizer_iff.2 ((hfs _ _).symm.trans (hφu ℓ))
  let θ : Lsub' →* Gal(u.completion/v'.completion) :=
    (MonoidHom.ofInjective (Place.restrictGal_injective v' u)).symm.toMonoidHom.comp
      ((e.symm.toMonoidHom.comp φ).codRestrict _ hmemθ)
  have hθ (ℓ : Lsub') : Place.restrictGal v' u (θ ℓ) = e.symm (φ ℓ) :=
    MonoidHom.apply_ofInjective_symm (Place.restrictGal_injective v' u) _
  -- `σ_u ∘ θ(ℓ) = ℓ_w ∘ σ_u`: both continuous, equal on the dense subfield `L`
  have hstar (ℓ : Lsub') (y : u.completion) : σu (θ ℓ y) = r.symm ℓ (σu y) := by
    refine congrFun ((Place.denseRange_algebraMap u).equalizer
      ((Place.continuous_completionEquivOfSMulEq σ _).comp
        (Place.continuous_algEquiv_completion v' u (θ ℓ)))
      ((Place.continuous_algEquiv_completion v w (r.symm ℓ)).comp
        (Place.continuous_completionEquivOfSMulEq σ _)) (funext fun a ↦ ?_)) y
    simp only [Function.comp_apply]
    rw [← Place.restrictGal_commutes v' u, hθ, Place.completionEquivOfSMulEq_algebraMap,
      Place.completionEquivOfSMulEq_algebraMap, ← Place.restrictGal_commutes v w,
      MonoidHom.apply_ofInjective_symm]
    congr 1
    have h1 : (e.symm (φ ℓ)) a = (σ⁻¹ * ((ℓ : D) : Gal(L/K)) * σ) a := by
      rw [← hφ ℓ, ← congrArg Subtype.val (e.apply_symm_apply (φ ℓ))]
      rfl
    rw [h1]
    simp [AlgEquiv.mul_apply]
  -- `σ_u : L_uˣ → L_wˣ` is a map of `Lsub'`-modules along `θ`
  let ρ : Rep.res θ (Rep.ofAlgebraAutOnUnits v'.completion u.completion) ⟶
      Rep.res Lsub'.subtype M :=
    Rep.ofHom
      { toLinearMap := (Units.map (σu : u.completion →* w.completion)).toAdditive.toIntLinearMap
        isIntertwining' := fun ℓ ↦ LinearMap.ext fun y ↦
          congrArg Additive.ofMul (Units.ext (hstar ℓ _)) }
  -- (I): the global side, read at `u`
  have hI : groupCohomology.map e.symm.toMonoidHom ι 2 ≫ groupCohomology.map φ ψ 2 ≫
      groupCohomology.map (MonoidHom.id Lsub') ((Rep.resFunctor Lsub'.subtype).map πD) 2 =
        localComponent K' L v' u ≫ groupCohomology.map θ ρ 2 := by
    rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
    refine (groupCohomology.map_congr ?_ ?_ 2).trans (groupCohomology.map_comp _ _ _ _ 2)
    · exact MonoidHom.ext fun ℓ ↦ (hθ ℓ).symm
    · exact LinearMap.ext fun _ ↦ rfl
  -- (II): the local side
  have hII : groupCohomology.galoisUnitsMap v.completion v'.completion u.completion
      u.completion 2 ≫ groupCohomology.map θ ρ 2 =
        (groupCohomology.galoisUnitsIso (RingEquiv.refl v.completion) σu hσu 2).hom ≫
          groupCohomology.map r.symm.toMonoidHom (𝟙 M) 2 ≫ TateCohomology.res M Lsub' 2 := by
    refine ((groupCohomology.map_comp _ _ _ _ 2).symm.trans ?_).trans
      ((groupCohomology.map_comp _ _ _ _ 2).trans
        (congrArg (_ ≫ ·) (groupCohomology.map_comp _ _ _ _ 2)))
    refine groupCohomology.map_congr ?_ ?_ 2
    · refine MonoidHom.ext fun ℓ ↦ AlgEquiv.ext fun y ↦ ?_
      have h := AlgEquiv.restrictNormal_commutes
        ((θ ℓ).restrictScalars v.completion) u.completion y
      rw [Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at h
      refine h.trans ((RingEquiv.eq_symm_apply σu).2 (hstar ℓ y))
    · exact LinearMap.ext fun _ ↦ rfl
  -- the class `z'` of the double coset term is the restriction of `y' = T x` to `Lsub'`
  have hkey : (groupCohomology.map (MonoidHom.id Lsub')
      ((Rep.resFunctor Lsub'.subtype).map πD) 2).hom ((groupCohomology.map φ ψ 2).hom
        ((groupCohomology.map e.symm.toMonoidHom ι 2).hom c)) =
      (TateCohomology.res M Lsub' 2).hom ((groupCohomology.map r.symm.toMonoidHom (𝟙 M) 2).hom
        ((groupCohomology.galoisUnitsIso (RingEquiv.refl v.completion) σu hσu 2).hom x)) := by
    have h1 := congrArg (fun g ↦ g.hom c) hI
    have h2 := congrArg (fun g ↦ g.hom x) hII
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
    rw [h1, ← hx, h2]
  -- `map r j ∘ map r⁻¹ 𝟙 = 𝟙`
  have hrj : groupCohomology.map r.symm.toMonoidHom (𝟙 M) 2 ≫
      groupCohomology.map r.toMonoidHom j 2 = 𝟙 _ := by
    rw [← groupCohomology.map_comp, ← groupCohomology.map_id]
    refine groupCohomology.map_congr ?_ ?_ 2
    · exact MonoidHom.ext fun τ ↦ r.symm_apply_apply τ
    · exact LinearMap.ext fun _ ↦ rfl
  -- the index of `Lsub'` in `D` is the local degree `[K'_{v'} : K_v]`
  have hindex : Lsub'.index = Module.finrank v.completion v'.completion := by
    -- `θ : Lsub' → Gal(L_u/K'_{v'})` is bijective
    have hinj : Function.Injective θ := fun ℓ₁ ℓ₂ h ↦ by
      have h' : φ ℓ₁ = φ ℓ₂ := e.symm.injective
        ((hθ ℓ₁).symm.trans ((congrArg (Place.restrictGal v' u) h).trans (hθ ℓ₂)))
      have h'' := congrArg (fun g : f.range ↦ (g : Gal(L/K))) h'
      simp only [hφ, mul_left_inj, mul_right_inj] at h''
      exact Subtype.ext (Subtype.ext h'')
    have hsurj : Function.Surjective θ := by
      intro ρ'
      have hhu : Place.restrictGal v' u ρ' • u = u := Place.restrictGal_smul v' u ρ'
      have hgD : σ * f (Place.restrictGal v' u ρ') * σ⁻¹ ∈ D := by
        rw [hD, mul_smul, mul_smul, ← hu, hfs, hhu, hu, smul_inv_smul]
      have hgc : σ * f (Place.restrictGal v' u ρ') * σ⁻¹ ∈
          TateCohomology.conjSubgroup f.range σ :=
        ⟨f (Place.restrictGal v' u ρ'), ⟨_, rfl⟩, by simp [MulAut.conj_apply]⟩
      refine ⟨⟨⟨_, hgD⟩, Subgroup.mem_subgroupOf.2 (Subgroup.mem_inf.2 ⟨hgD, hgc⟩)⟩,
        Place.restrictGal_injective v' u ?_⟩
      rw [hθ, show φ _ = e (Place.restrictGal v' u ρ') from
        Subtype.ext (by rw [hφ, MonoidHom.ofInjective_apply]; group), e.symm_apply_apply]
    have h₁ : Nat.card Lsub' = Module.finrank v'.completion u.completion :=
      (Nat.card_congr (Equiv.ofBijective θ ⟨hinj, hsurj⟩)).trans
        (IsGalois.card_aut_eq_finrank _ _)
    have h₂ : Nat.card D = Module.finrank v.completion w.completion :=
      (Nat.card_congr r.toEquiv.symm).trans (IsGalois.card_aut_eq_finrank _ _)
    have h₃ : Module.finrank v.completion u.completion =
        Module.finrank v.completion w.completion :=
      (AlgEquiv.ofCommutes σu hσu).toLinearEquiv.finrank_eq
    have h₄ := Lsub'.index_mul_card
    rw [h₁, h₂, ← h₃, ← Module.finrank_mul_finrank v.completion v'.completion u.completion]
      at h₄
    exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos h₄
  -- assemble
  have hcorD := congrArg (fun g ↦ g.hom ((groupCohomology.map φ ψ 2).hom
    ((groupCohomology.map e.symm.toMonoidHom ι 2).hom c)))
    (TateCohomology.cor_naturality πD Lsub' 2)
  have hcr := congrArg (fun g ↦ g.hom ((groupCohomology.map r.symm.toMonoidHom (𝟙 M) 2).hom
    ((groupCohomology.galoisUnitsIso (RingEquiv.refl v.completion) σu hσu 2).hom x)))
    (TateCohomology.cor_comp_res M Lsub' 2)
  have hrj' := congrArg (fun g ↦ g.hom
    ((groupCohomology.galoisUnitsIso (RingEquiv.refl v.completion) σu hσu 2).hom x)) hrj
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcorD hcr
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
    at hrj'
  rw [hdc, hπ, hF, ← hx, Place.inv_res v v' u x, ← hindex]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [hcorD, hkey, hcr, ModuleCat.hom_nsmul, LinearMap.smul_apply, ModuleCat.hom_id,
    LinearMap.id_apply, map_nsmul, hrj', map_nsmul, AddSubgroup.coe_nsmul,
    Place.inv_galoisUnitsIso v u w σu hσu x]

/-- **Local components and corestriction**, after the local invariant maps: for `K ⊆ K' ⊆ L` and a
place `w ∣ v`, `inv_v((cor c)_v) = ∑_{v' ∣ v} inv_{v'}(c_{v'})`, the sum over the places `v'` of
`K'` above `v`. (NSW (8.1.4)(iii) combined with `inv ∘ cor = inv` locally, (7.1.4).)

The local component is restriction to the decomposition group `D = G_w` followed by the projection
to `L_wˣ`, and CFT_clean's double coset formula (`TateCohomology.res_cor_eq_sum_dcTerm`) writes
`res^G_D ∘ cor^H_G` (`H = Gal(L/K')`) as a sum over `D \ G / H`, whose classes are the places
`v' = (σ⁻¹ w)|_{K'}` of `K'` over `v`. The term of `σ` is `cor^{D ∩ σHσ⁻¹}_D` of the class `z` read
off `c` at `u = σ⁻¹ w` and moved to `L_w` by `σ_u` (`TateCohomology.dcTerm_eq_map_comp_cor`,
CFT_clean's `TateCohomology.cor_naturality`); `c_u` is the restriction of a local class `x`
(`Place.galoisUnitsMap_surjective`), so `z` is the restriction to `D ∩ σHσ⁻¹` of the transport of
`x`, and `cor ∘ res` is multiplication by the index (CFT_clean's `TateCohomology.cor_comp_res`),
the local degree `[K'_{v'} : K_v]`. So the term has invariant `[K'_{v'} : K_v] • inv_v(x)`
(`Place.inv_galoisUnitsIso`), which is `inv_{v'}(c_u)` (`Place.inv_res`), and `inv_{v'}(c_u)` does
not depend on the place `u ∣ v'` (`inv_localComponent_eq`). -/
-- blueprint: thm:local-components-inf-res
theorem localComponent_cor {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] [IsGlobalField K] [IsGlobalField K'] [FiniteDimensional K K']
    [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K' L] [IsGalois K' L]
    (v : Place K) (w : Place L) [w.LiesOver v] (c : groupCohomology (galRep K' L) 2) :
    (Place.inv v w (localComponent K L v w ((cor K L K').hom c)) : QModZ) =
      ∑ᶠ (v' : Place K') (_ : v'.comap K = v),
        (Place.inv v' (Place.over L v') (localComponent K' L v' (Place.over L v') c) : QModZ) := by
  classical
  -- the subgroup `H = Gal(L/K') ≤ G = Gal(L/K)` and the decomposition group `D = G_w`
  let f : Gal(L/K') →* Gal(L/K) := AlgEquiv.restrictScalarsHom K
  let e : Gal(L/K') ≃* f.range :=
    MonoidHom.ofInjective (f := f) (AlgEquiv.restrictScalarsHom_injective K)
  let : Fintype (Gal(L/K) ⧸ f.range) := Fintype.ofFinite _
  let ι : Rep.res e.symm.toMonoidHom (galRep K' L) ⟶ Rep.res f.range.subtype (galRep K L) :=
    Rep.ofHom
      { toLinearMap := LinearMap.id
        isIntertwining' := fun g ↦ LinearMap.ext fun (x : Additive (IdeleGroup L)) ↦
          congrArg Additive.ofMul
            ((IdeleGroup.restrictScalars_smul K (e.symm g) x.toMul).symm.trans
              (congrArg (· • x.toMul) (congrArg Subtype.val (e.apply_symm_apply g)))) }
  have hcor : cor K L K' = groupCohomology.map e.symm.toMonoidHom ι 2 ≫
      TateCohomology.cor (galRep K L) f.range 2 := rfl
  let D := (Place.restrictGal v w).range
  let r : Gal(w.completion/v.completion) ≃* D :=
    MonoidHom.ofInjective (Place.restrictGal_injective v w)
  -- the projection `J_L → L_wˣ`, `D`-equivariant through `r`
  let π' : Rep.res r.toMonoidHom (Rep.res D.subtype (galRep K L)) ⟶
      Rep.ofAlgebraAutOnUnits v.completion w.completion :=
    Rep.ofHom
      { toLinearMap := (component L w).toAdditive.toIntLinearMap
        isIntertwining' := fun τ ↦ LinearMap.ext fun _ ↦
          congrArg Additive.ofMul (component_restrictGal_smul v w τ _) }
  have hfac : localComponent K L v w =
      TateCohomology.res (galRep K L) D 2 ≫ groupCohomology.map r.toMonoidHom π' 2 := by
    rw [← groupCohomology.map_comp]
    exact groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl) 2
  -- `D` is the stabilizer of `w`; `Gal(L/K')` acts on places through `Gal(L/K)`
  have hD (g : Gal(L/K)) : g ∈ D ↔ g • w = w := by
    rw [show D = Place.decompositionGroup K w from Place.range_restrictGal v w]
    exact MulAction.mem_stabilizer_iff
  have hfs (h : Gal(L/K')) (u : Place L) : f h • u = h • u := Place.restrictScalars_smul K h u
  -- the double coset formula: the left side is a sum over `D \ G / H`
  let F : Place K' → QModZ := fun v' ↦
    (Place.inv v' (Place.over L v') (localComponent K' L v' (Place.over L v') c) : QModZ)
  have hterm : ∀ σ : Gal(L/K),
      (Place.inv v w ((groupCohomology.map r.toMonoidHom π' 2).hom
        ((TateCohomology.dcTerm D f.range (galRep K L) σ 2).hom
          ((groupCohomology.map e.symm.toMonoidHom ι 2).hom c))) : QModZ) =
        F ((σ⁻¹ • w).comap K') := fun σ ↦ localComponent_cor_term v w c σ
  have hsum : (Place.inv v w (localComponent K L v w ((cor K L K').hom c)) : QModZ) =
      ∑ q : DoubleCoset.Quotient (D : Set Gal(L/K)) f.range,
        F (((TateCohomology.dcRep D f.range q)⁻¹ • w).comap K') := by
    rw [← ModuleCat.comp_apply, hcor, hfac, Category.assoc,
      ← Category.assoc _ (TateCohomology.res _ _ 2), TateCohomology.res_cor_eq_sum_dcTerm,
      Preadditive.sum_comp, Preadditive.comp_sum]
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum,
      AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact hterm _
  rw [hsum, ← finsum_eq_sum_of_fintype, ← finsum_mem_univ]
  -- `q ↦ ((dcRep q)⁻¹ w)|_{K'}` is a bijection of `D \ G / H` onto the places of `K'` over `v`
  refine finsum_mem_eq_of_bijOn (t := {v' : Place K' | v'.comap K = v}) (g := F)
    (fun q ↦ ((TateCohomology.dcRep D f.range q)⁻¹ • w).comap K')
    ⟨fun q _ ↦ ?_, fun q₁ _ q₂ _ hq ↦ ?_, fun v' hv' ↦ ?_⟩ fun _ _ ↦ rfl
  · -- maps to the places over `v`
    rw [Set.mem_ofPred_eq, Place.comap_comap, Place.comap_smul, ‹w.LiesOver v›.comap_eq]
  · -- injective: two representatives whose places over `w` lie over the same place of `K'`
    -- differ by `D` on the left and `H` on the right
    obtain ⟨h, hh⟩ := Place.exists_smul_eq_of_comap_eq _ _ hq
    rw [← hfs] at hh
    have hd : TateCohomology.dcRep D f.range q₂ * f h * (TateCohomology.dcRep D f.range q₁)⁻¹ ∈
        D := by
      rw [hD, mul_smul, mul_smul, hh, smul_inv_smul]
    rw [← DoubleCoset.out_eq' q₁, ← DoubleCoset.out_eq' q₂]
    refine DoubleCoset.eq.2 ⟨_, hd, (f h)⁻¹, f.range.inv_mem ⟨h, rfl⟩, ?_⟩
    simp only [TateCohomology.dcRep]
    group
  · -- surjective: a place `u ∣ v'` is `g⁻¹ w` for some `g ∈ G`
    rw [Set.mem_ofPred_eq] at hv'
    obtain ⟨u, hu⟩ := Place.exists_comap_eq (L := L) v'
    obtain ⟨g, hg⟩ := Place.exists_smul_eq_of_comap_eq u w (by
      rw [← Place.comap_comap (K := K) (L := K') u, hu, hv', ‹w.LiesOver v›.comap_eq])
    obtain ⟨d, hd, k, ⟨k', rfl⟩, hk⟩ := DoubleCoset.mk_out_eq_mul D f.range g
    refine ⟨DoubleCoset.mk D f.range g, Set.mem_univ _, ?_⟩
    dsimp only
    rw [TateCohomology.dcRep, hk, mul_inv_rev, mul_inv_rev, mul_smul, mul_smul,
      inv_smul_eq_iff.2 ((hD d).1 hd).symm, ← hg, inv_smul_smul, ← map_inv, hfs, Place.comap_smul,
      hu]

/-! ### Idèlic norms are local norms

`α ∈ J_K` is a norm from `J_L` iff every component `α_v` is a local norm (NSW (8.1.2) in degree
`0`), proved from the definition of the idèlic norm. The `v`-component of `N β` is
`∏_{w ∣ v} N_{L_w/K_v}(β_w)` (`component_norm`), and the local norm groups of the places `w ∣ v`
coincide, `Gal(L/K)` being transitive on them (`Place.range_unitsMap_norm_eq`). Conversely, local
preimages `γ_v ∈ L_wˣ` of the `α_v` at the chosen places `w = over L v`, taken in `𝒪_wˣ` at the
almost all places `v` where `α_v` is a unit and `v` is finite and unramified in `L`
(`Place.exists_mem_units_norm_eq_of_notMem_infiniteOrRamifiedPlaces`), glue to an idèle `β` of `L`
(`1` at the other places) with `N β = α`. -/

variable {K L} in
/-- The `v`-component of the idèlic norm in `K_vˣ`: `(Nα)_v = ∏_{w ∣ v} N_{L_w/K_v}(α_w)` (the form
of `IdeleGroup.norm_apply` in the unit groups). (NSW VIII §1: the norm map
`N_{K|k} : I_K → I_k`.) -/
-- blueprint: thm:idele-norm-image
theorem component_norm [FiniteDimensional K L] (α : IdeleGroup L) (v : Place K) :
    component K v (IdeleGroup.norm K L α) =
      ∏ᶠ w : {w : Place L // w.comap K = v},
        haveI : w.val.LiesOver v := ⟨w.property⟩
        Units.map (Algebra.norm v.completion : w.val.completion →* v.completion)
          (component L w.val α) :=
  Units.ext rfl

variable {K L} in
/-- For places `u` and `w = σ u` of `L` over a place `v` of `K`, the extension `σ_u : L_u → L_w` of
`σ ∈ Gal(L/K)` preserves the local norms, `N_{L_w/K_v}(σ_u x) = N_{L_u/K_v}(x)`: `σ_u` is an
isomorphism of `K_v`-algebras (`Place.completionEquivOfSMulEq_algebraMap_of_liesOver`), and norms
are invariant under algebra isomorphisms (Mathlib's `Algebra.norm_eq_of_algEquiv`). (NSW VIII §1,
implicit: `σ : K_𝔓 → K_{σ𝔓}` is an isomorphism over `k_𝔭`.) -/
-- blueprint: thm:idele-norm-image
theorem _root_.IsGlobalField.Place.norm_completionEquivOfSMulEq [Algebra.IsAlgebraic K L]
    (σ : Gal(L/K)) {u w : Place L} (h : σ • u = w) (v : Place K) [u.LiesOver v] [w.LiesOver v]
    (x : u.completion) :
    Algebra.norm v.completion (Place.completionEquivOfSMulEq σ h x) =
      Algebra.norm v.completion x :=
  Algebra.norm_eq_of_algEquiv (AlgEquiv.ofCommutes (Place.completionEquivOfSMulEq σ h)
    (Place.completionEquivOfSMulEq_algebraMap_of_liesOver σ h v)) x

variable {K L} in
/-- **The local norm groups at the places over `v` coincide**: for `L / K` finite Galois and places
`w`, `w'` of `L` over a place `v` of `K`, `N_{L_w/K_v}(L_wˣ) = N_{L_{w'}/K_v}(L_{w'}ˣ)`. `Gal(L/K)`
is transitive on the places over `v` (`Place.exists_smul_eq_of_comap_eq`), and for `σ u = u'` the
two local norms are intertwined by `σ_u : L_u ≃ L_{u'}` (`Place.norm_completionEquivOfSMulEq`).
(NSW VIII §1, implicit in (8.1.2): `K_𝔭ˣ / N K_𝔓ˣ` does not depend on the choice of `𝔓 ∣ 𝔭`.) -/
-- blueprint: thm:idele-norm-image
theorem _root_.IsGlobalField.Place.range_unitsMap_norm_eq [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (w w' : Place L) [w.LiesOver v] [w'.LiesOver v] :
    (Units.map (Algebra.norm v.completion : w.completion →* v.completion)).range =
      (Units.map (Algebra.norm v.completion : w'.completion →* v.completion)).range := by
  suffices h : ∀ (u u' : Place L) [u.LiesOver v] [u'.LiesOver v],
      (Units.map (Algebra.norm v.completion : u.completion →* v.completion)).range ≤
        (Units.map (Algebra.norm v.completion : u'.completion →* v.completion)).range from
    le_antisymm (h w w') (h w' w)
  intro u u' _ _
  obtain ⟨σ, hσ⟩ := Place.exists_smul_eq_of_comap_eq u u'
    ((Place.LiesOver.comap_eq (v := v)).trans (Place.LiesOver.comap_eq (v := v)).symm)
  rintro _ ⟨y, rfl⟩
  exact ⟨Units.map (Place.completionEquivOfSMulEq σ hσ : u.completion →* u'.completion) y,
    Units.ext (Place.norm_completionEquivOfSMulEq σ hσ v _)⟩

variable {K L} in
open scoped ValuativeRel in
/-- **Unramified local units are norms**: for a place `v ∉ S_∞ ∪ Ram(L/K)` of `K` and a place
`w ∣ v` of `L`, every unit of `𝒪_v` is the norm of a unit of `𝒪_w`. Such a `v` is finite and
`L_w / K_v` is unramified (`FinitePlace.isUnramified_completion_iff`), so this is local-cft's
`LocalField.IsUnramified.norm_units_surjective`, read through the identification of the integers
`𝒪[K_v]`, `𝒪[L_w]` of the valuative relations with the valuation rings `𝒪_v`, `𝒪_w`
(`HeightOneSpectrum.mem_integer_adicCompletion_iff`, `FinitePlace.integerUnitOfMemUnits`). (NSW
VIII §1, the primes unramified in the extension: `N_{K_𝔓|k_𝔭} U_𝔓 = U_𝔭`, the units of an unramified
extension being cohomologically trivial, (7.1.2)(i).) -/
-- blueprint: thm:idele-norm-image
theorem _root_.IsGlobalField.Place.exists_mem_units_norm_eq_of_notMem_infiniteOrRamifiedPlaces
    [IsGlobalField K] [FiniteDimensional K L] [Algebra.IsSeparable K L] {v : Place K}
    (hv : v ∉ infiniteOrRamifiedPlaces K L) (w : Place L) [w.LiesOver v] {x : (v.completion)ˣ}
    (hx : x ∈ v.integers.toSubmonoid.units) :
    ∃ y ∈ w.integers.toSubmonoid.units,
      Units.map (Algebra.norm v.completion : w.completion →* v.completion) y = x := by
  obtain ⟨hS₁, hS₂⟩ := infiniteOrRamifiedPlaces_subset_iff.1
    (subset_refl (infiniteOrRamifiedPlaces K L))
  obtain ⟨rfl⟩ := ‹w.LiesOver v›
  rcases w with w | w
  · -- `L_w / K_v` is unramified, so local-cft gives a unit `y` of `𝒪[L_w]` of norm `x`
    have hw : w.ramificationIdx K = 1 := not_not.1 (mt (hS₂ (w.comap K)) hv) w rfl
    have hunr : LocalField.IsUnramified (w.comap K).completion w.completion :=
      (FinitePlace.isUnramified_completion_iff K w).1 hw
    have := IsGlobalField.of_finiteDimensional K L
    obtain ⟨y, hy⟩ := LocalField.IsUnramified.norm_units_surjective (w.comap K).completion
      w.completion hunr (FinitePlace.integerUnitOfMemUnits (w.comap K) hx)
    let y' : (w.completion)ˣ :=
      Units.map (𝒪[w.completion].subtype : 𝒪[w.completion] →* w.completion) y
    have h₁ : (y' : w.completion) ∈ w.integers :=
      IsDedekindDomain.HeightOneSpectrum.mem_integer_adicCompletion_iff.1
        (y : 𝒪[w.completion]).property
    have h₂ : ((y'⁻¹ : (w.completion)ˣ) : w.completion) ∈ w.integers :=
      IsDedekindDomain.HeightOneSpectrum.mem_integer_adicCompletion_iff.1
        ((y⁻¹ : 𝒪[w.completion]ˣ) : 𝒪[w.completion]).property
    exact ⟨y', (Submonoid.mem_units_iff (M := w.completion) _ _).2 ⟨h₁, h₂⟩, Units.ext hy⟩
  · -- the infinite places lie in `S_∞ ∪ Ram(L/K)`
    exact absurd (hS₁ ⟨w.comap (algebraMap K L), rfl⟩) hv

variable {K L} in
/-- **The components of an idèlic norm are local norms**: for `L / K` finite Galois and `β ∈ J_L`,
`(N β)_v = ∏_{w ∣ v} N_{L_w/K_v}(β_w)` (`component_norm`) lies in the norm group
`N_{L_{w₀}/K_v}(L_{w₀}ˣ)` of the chosen place `w₀ = over L v`, which contains every factor
(`Place.range_unitsMap_norm_eq`). (NSW (8.1.2) in degree `0`, the easy inclusion.) -/
-- blueprint: thm:idele-norm-image
theorem component_norm_mem_range_unitsMap_norm [FiniteDimensional K L] [IsGalois K L]
    (β : IdeleGroup L) (v : Place K) :
    component K v (IdeleGroup.norm K L β) ∈ (Units.map
      (Algebra.norm v.completion : (Place.over L v).completion →* v.completion)).range := by
  rw [component_norm]
  refine finprod_induction (· ∈ _) (one_mem _) (fun _ _ ↦ mul_mem) fun w ↦ ?_
  have : w.val.LiesOver v := ⟨w.property⟩
  exact (Place.range_unitsMap_norm_eq v w.val (Place.over L v)).le ⟨_, rfl⟩

variable {K L} in
/-- **Local norms everywhere make an idèlic norm**: for `L / K` finite Galois, if every component
`α_v` of `α ∈ J_K` is a norm from `L_wˣ`, `w = over L v`, then `α` is the norm of an idèle of `L`.
Choose `γ_v ∈ L_wˣ` with `N_{L_w/K_v}(γ_v) = α_v`, in `𝒪_wˣ` when `v` lies outside the finite set
`S` of the places where `α_v` is not a unit, the infinite places and the places ramified in `L`
(`Place.exists_mem_units_norm_eq_of_notMem_infiniteOrRamifiedPlaces`). The idèle `β` with
component `γ_v` at `over L v` and `1` at the other places over `v` is a unit outside the finitely
many places over `S` (`Place.finite_comap_eq`; glued by Mathlib's `RestrictedProduct.mkUnit`), and
`(N β)_v = N_{L_w/K_v}(γ_v) = α_v` (`component_norm`). (NSW (8.1.2) in degree `0`, the inclusion
that needs "at almost all `v`, units are norms".) -/
-- blueprint: thm:idele-norm-image
theorem mem_range_norm_of_forall [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    {α : IdeleGroup K} (h : ∀ v : Place K, component K v α ∈
      (Units.map (Algebra.norm v.completion : (Place.over L v).completion →* v.completion)).range) :
    α ∈ (IdeleGroup.norm K L).range := by
  classical
  -- the places where `α` is not a unit: finitely many (restricted product)
  have hfin : {v : Place K | ¬((α : AdeleRing K) v ∈ v.integers ∧
      ((α⁻¹ : IdeleGroup K) : AdeleRing K) v ∈ v.integers)}.Finite :=
    Filter.eventually_cofinite.1 <|
      (α : AdeleRing K).property.and ((α⁻¹ : IdeleGroup K) : AdeleRing K).property
  let S : Finset (Place K) := hfin.toFinset ∪ infiniteOrRamifiedPlaces K L
  -- local preimages `γ_v` of the `α_v`, units outside `S`
  have hγ (v : Place K) : ∃ γ : ((Place.over L v).completion)ˣ,
      Units.map (Algebra.norm v.completion) γ = component K v α ∧
        (v ∉ S → γ ∈ (Place.over L v).integers.toSubmonoid.units) := by
    by_cases hv : v ∈ S
    · obtain ⟨γ, hγ⟩ := h v
      exact ⟨γ, hγ, fun h' ↦ (h' hv).elim⟩
    · have hαv : component K v α ∈ v.integers.toSubmonoid.units :=
        (Submonoid.mem_units_iff _ _).2
          (not_not.1 fun h' ↦ hv (Finset.mem_union_left _ (hfin.mem_toFinset.2 h')))
      obtain ⟨γ, hγ, hγ'⟩ := Place.exists_mem_units_norm_eq_of_notMem_infiniteOrRamifiedPlaces
        (fun h' ↦ hv (Finset.mem_union_right _ h')) (Place.over L v) hαv
      exact ⟨γ, hγ', fun _ ↦ hγ⟩
  choose γ hγ hγS using hγ
  -- the idèle `β` with component `γ_v` at `over L v` and `1` at the other places over `v`
  have hz (v : Place K) (u : Place L) (hu : u.comap K = v) (hv : v ∉ S) :
      component L u (ofCompletion L (Place.over L v) (γ v)) ∈ u.integers.toSubmonoid.units := by
    by_cases hu' : u = Place.over L v
    · subst hu'
      rw [component_ofCompletion_self]
      exact hγS v hv
    · rw [component_ofCompletion_of_ne hu']
      exact one_mem _
  have hfinS : {u : Place L | u.comap K ∈ S}.Finite :=
    S.finite_toSet.preimage' fun v _ ↦ Place.finite_comap_eq (L := L) v
  let β : IdeleGroup L := RestrictedProduct.mkUnit
    (fun u ↦ component L u (ofCompletion L (Place.over L (u.comap K)) (γ (u.comap K)))) <| by
      filter_upwards [hfinS.compl_mem_cofinite] with u hu
      exact hz _ u rfl hu
  have hβ (v : Place K) (u : Place L) (hu : u.comap K = v) :
      component L u β = component L u (ofCompletion L (Place.over L v) (γ v)) := by
    subst hu
    exact Units.ext rfl
  -- `(N β)_v = N(γ_v) · ∏_{w ≠ over L v} N(1) = α_v`
  refine ⟨β, eq_of_forall_component_eq fun v ↦ ?_⟩
  rw [component_norm, finprod_eq_single _ ⟨Place.over L v, Place.LiesOver.comap_eq⟩]
  · rw [hβ v _ Place.LiesOver.comap_eq, component_ofCompletion_self]
    exact hγ v
  · rintro ⟨w, hw⟩ hne
    rw [hβ v w hw, component_ofCompletion_of_ne (fun hw' ↦ hne (Subtype.ext hw')), map_one]

/-- **Idèlic norms are local norms**: for `L / K` Galois, `α ∈ J_K` is a norm from `J_L` iff every
component `α_v` is a norm from `L_wˣ` (`J_K / N J_L ≅ ⊕_v K_vˣ / N L_wˣ`). (NSW (8.1.2) in degree
`0`.) Proved from the definition of the idèlic norm: `component_norm_mem_range_unitsMap_norm` and
`mem_range_norm_of_forall`. -/
-- blueprint: thm:idele-norm-image
theorem mem_range_norm_iff_forall [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (α : IdeleGroup K) :
    α ∈ (IdeleGroup.norm K L).range ↔ ∀ v : Place K, component K v α ∈
      (Units.map (Algebra.norm v.completion : (Place.over L v).completion →* v.completion)).range :=
  ⟨fun ⟨β, hβ⟩ v ↦ hβ ▸ component_norm_mem_range_unitsMap_norm β v, mem_range_norm_of_forall⟩

end IsGlobalField.IdeleGroup
