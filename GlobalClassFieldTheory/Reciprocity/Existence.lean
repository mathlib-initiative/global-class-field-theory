/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.IdealTheoretic.CongruenceSubgroup
public import GlobalClassFieldTheory.Reciprocity.NormGroups
public import GlobalClassFieldTheory.SecondInequality.Basic

import GlobalClassFieldTheory.FunctionField.DegreeSurjective
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
import Mathlib.Algebra.Group.Int.TypeTags

/-!
# The existence theorem

For a global field `K`, the norm groups `N_{L/K} C_L` (`L / K` finite separable) are exactly the
open subgroups of finite index of `C_K`, and `L ↦ N_{L/K} C_L` is an inclusion-reversing bijection
from the finite abelian extensions of `K` inside `Kˢᵉᵖ` onto them (NSW (8.1.24)). The proof reduces
to subgroups of prime index `p` with `μ_p ⊆ K` (Kummer: the norm group of `K((K_Sˣ)^{1/p})`) or
`p = char K` (Artin–Schreier). As a consequence the universal norms form the connected component
`D_K` of `C_K`, so the Artin map is onto for number fields and injective for function fields.

## Main definitions

* `IsGlobalField.IdeleClassGroup.ContainsNormSubgroup`: `H` contains some norm group.
* `IsGlobalField.IdeleClassGroup.normGroupOrderIso`: the existence theorem as an order isomorphism.
* `IsGlobalField.IdeleClassGroup.degree`: the degree `deg : C_K →ₜ* ℤ` of a global function field.

## Main statements

* `IsGlobalField.IdeleClassGroup.ContainsNormSubgroup.of_comap_norm`: descent along the norm of a
  finite separable `K' / K`.
* `IsGlobalField.IdeleClassGroup.containsNormSubgroup_of_forall_index_prime`,
  `IsGlobalField.IdeleClassGroup.containsNormSubgroup_of_index_prime_of_hasEnoughRootsOfUnity`,
  `IsGlobalField.IdeleClassGroup.containsNormSubgroup_of_index_eq_charP`: the steps.
* `IsGlobalField.IdeleGroup.continuous_norm`, `IsGlobalField.IdeleClassGroup.continuous_norm`: on
  the way to the reduction to prime index, the norms `J_L → J_K` and `C_L → C_K` are continuous.
* `IsGlobalField.IdeleGroup.exists_artinSchreierSubgroup_le`,
  `IsGlobalField.IdeleGroup.range_norm_le_ker_artinSchreierSymbol`: on the way to the
  Artin–Schreier step, an open subgroup of `J_K` containing the `p`-th powers contains the subgroup
  `E` of the Artin–Schreier case of the second inequality for `S`, `n` large, and the idèlic
  Artin–Schreier symbol of a class split by `L` kills `N_{L/K} J_L`.
* `IsGlobalField.IdeleClassGroup.exists_range_norm_eq`: the existence theorem. On the way:
  `IsGlobalField.IdeleClassGroup.map_galoisRestrictHom_normResidueMulEquiv` (finite reciprocity in
  towers, with `IsGlobalField.IdeleClassGroup.galoisMap_map_intHomOfInvariant`: inflation of cup
  classes of idèle classes),
  `IsGlobalField.IdeleClassGroup.mem_range_norm_iff_normResidueMulEquiv_mem` (the norm group of an
  abelian subextension `F ⊆ M` corresponds to the image of `Gal(M/F)` in `Gal(M/K)ᵃᵇ`),
  `IsGlobalField.IdeleClassGroup.exists_range_norm_eq_of_range_norm_le` (a subgroup containing
  `N_{M/K} C_M` is the norm group of an abelian subextension of `M`) and
  `IsGlobalField.IdeleClassGroup.range_norm_eq_of_algEquiv` (isomorphic extensions have the same
  norm group).
* `IsGlobalField.IdeleClassGroup.range_norm_le_range_norm_iff`: norm groups of abelian extensions
  reverse inclusions; on the way, `IsGlobalField.IdeleClassGroup.le_of_range_norm_le` (the same for
  abelian subextensions of a finite Galois `M / K`).
* `IsGlobalField.universalNormSubgroup_eq_connectedComponent`: NSW (8.2.1)(iii), the universal
  norms are the connected component `D_K` of `1`. On the way:
  `IsGlobalField.IdeleClassGroup.connectedComponent_one_eq_iInter_finiteIndex` (NSW (8.2.1)(ii):
  `D_K` is the intersection of the open subgroups of finite index), from the general
  `IsTopologicalGroup.connectedComponent_one_eq_iInter_openSubgroup` (in a compact Hausdorff group,
  NSW (1.1.9)(i)) and `ContinuousMonoidHom.mem_connectedComponent_one_of_rightInverse` (splitting
  off a compact kernel); for function fields
  `IsGlobalField.IdeleGroup.coe_absValue_eq_zpow_neg_degree` (`|α| = q^{-deg α}`),
  `IsGlobalField.IdeleGroup.continuous_degree`,
  `IsGlobalField.IdeleClassGroup.degree_mk` and
  `IsGlobalField.IdeleClassGroup.mem_absValueOne_iff_degree_eq_one` (`C_K^0` is the kernel of the
  degree).
* `IsGlobalField.surjective_artinMap_of_charZero`, `IsGlobalField.injective_artinMap_of_charP`:
  NSW (8.1.25), (8.1.26), (8.2.2). On the way: `IsGlobalField.abelianizedProj_artinMap_eq_one_iff`
  (the Artin map on a finite layer `(G_K/U)ᵃᵇ` has kernel `N_{F_U/K} C_{F_U}`),
  `IsGlobalField.continuous_artinMap`, and for function fields
  `IsGlobalField.IdeleGroup.nonarchimedeanGroup_of_charP` (every neighbourhood of `1` in `J_K`
  contains an open subgroup) and `IsGlobalField.IdeleClassGroup.totallyDisconnectedSpace_of_charP`
  (`C_K` is totally disconnected), from the general
  `IsValuativeTopology.instNonarchimedeanGroupUnits`, `RestrictedProduct.instNonarchimedeanGroup`
  and `QuotientGroup.instNonarchimedeanGroup`.

## Implementation notes

This file formalises the nodes `def:contains-norm-subgroup`, `thm:existence-reduction-prime`,
`thm:existence-kummer`, `thm:existence-artin-schreier`, `thm:existence`,
`thm:norm-group-connected-component` and `thm:artin-map-injective-mod-D` of blueprint chapter
`chap:reciprocity`, mirroring local-cft's `LocalField.ContainsNormSubgroup` and its existence
theorem. Number fields are singled out by characteristic zero, function fields by a positive
characteristic. NSW's refinement of (8.1.26), `coker(C_K → G_Kᵃᵇ) = Ẑ/ℤ` for function fields, is
prose only (`thm:ff-hilbert-class-field`).

The descent `ContainsNormSubgroup.of_comap_norm` is local-cft's argument: a finite extension `L`
of `K'` inside `K'ˢᵉᵖ` is finite separable over `K`, so it embeds into `Kˢᵉᵖ` (Mathlib's
`IsSepClosed.lift`), and the norm group of the normal closure of its image lies in
`N_{K'/K}(N_{L/K'} C_L)` by transitivity of the norm (`IsGlobalField.IdeleClassGroup.norm_norm`).

The reduction to prime index `containsNormSubgroup_of_forall_index_prime` is local-cft's induction
on the index (`LocalField.containsNormSubgroup_of_forall_index_prime`), with one more step: the
hypothesis at prime index `ℓ ≠ char K` is only available over fields containing `μ_ℓ`, so the
extension `L` given by the induction is first enlarged to `M = L(μ_ℓ) ⊆ Kˢᵉᵖ`; the index of
`N_{M/K}⁻¹(H)` still divides `ℓ`, whatever the degree `[M : L]`. The preimage is open because the
norm `C_M → C_K` is continuous (`IsGlobalField.IdeleClassGroup.continuous_norm`, from the
continuity of the idèlic norm on the open subgroup `∏_w 𝒪_wˣ` of `J_M`,
`IsGlobalField.IdeleGroup.continuous_norm`), the global analogue of local-cft's
`LocalField.continuous_units_map_norm`.

The Kummer step `containsNormSubgroup_of_index_prime_of_hasEnoughRootsOfUnity` is the argument of
the proof of NSW (8.2.1)(vi) (`(C_K)^ℓ Ū_K^S` is the norm group of `K((𝒪_Sˣ)^{1/ℓ})`): the
preimage of `H` in `J_K` contains Chevalley's subgroup `E_S = ∏_{v ∈ S} K_vˣᵖ × ∏_{v ∉ S} 𝒪_vˣ`
for `S` large (`IsGlobalField.IdeleGroup.exists_finset_forall_mem_of_isOpen`), and
`N_{T/K} C_T = Kˣ E_S / Kˣ` for `T = K((K_Sˣ)^{1/p})`: `⊇` and `[C_K : Kˣ E_S / Kˣ] ∣ p^s` are
the count of the Kummer case of the second inequality
(`IsGlobalField.IdeleClassGroup.index_le_of_kummer`,
`IsGlobalField.IdeleGroup.index_sup_mul_index_range_powMonoidHom_dvd_relIndex`), and
`[C_K : N_{T/K} C_T] = [T : K] = p^s` is finite reciprocity for the abelian `T / K`
(`IsGlobalField.IdeleClassGroup.normResidueMulEquiv`).

The Artin–Schreier step `containsNormSubgroup_of_index_eq_charP` is the global form of local-cft's
`LocalField.containsNormSubgroup_of_index_eq_charP`, with the duality of the count of the
Artin–Schreier case of the second inequality
(`IsGlobalField.IdeleGroup.exists_artinSchreierSymbol_eq`) in place of the local count: the
preimage of `H` in `J_K` contains `Kˣ E` for `S`, `n` large, so the character `J_K → 𝔽_p` with this
kernel is an idèlic symbol `[b, ·)`, which kills the norms from `K(℘⁻¹ b)`; finite reciprocity is
not used. The components at the finite places are read through
`IsGlobalField.IdeleGroup.finiteComponent`, with values typed in `K_v`, where instance search sees
the valued field (`GlobalClassFieldTheory.IdealTheoretic.CongruenceSubgroup` is imported for it and
for `IsGlobalField.IdeleGroup.exists_finset_forall_mem_of_isOpen`: an open subgroup of `J_K` is cut
out, on the unit idèles, by finitely many components).

The existence theorem `exists_range_norm_eq` assembles the steps: by the reduction to prime index,
with the Kummer step at the primes `p ≠ char K` and the Artin–Schreier step at `p = char K`, an
open subgroup `H` of finite index contains a norm group, hence the norm group `N_{M/K} C_M` of a
finite Galois `M ⊆ Kˢᵉᵖ` (`IsGlobalField.IdeleClassGroup.exists_isGalois_range_norm_le`). The
subgroups containing `N_{M/K} C_M` are the norm groups of the abelian subextensions of `M`
(`exists_range_norm_eq_of_range_norm_le`), by finite reciprocity `C_K / N_{M/K} C_M ≃ Gal(M/K)ᵃᵇ`
(`IsGlobalField.IdeleClassGroup.normResidueMulEquiv`) and its functoriality in towers
(`map_galoisRestrictHom_normResidueMulEquiv`): `x ∈ C_K` is a norm from an abelian `F ⊆ M` iff
`(x, M/K)` lies in the image of `Gal(M/F)` (`mem_range_norm_iff_normResidueMulEquiv_mem`). The
functoriality is the character argument of the in-repo
`LocalField.map_galoisRestrictHom_normResidueMulEquiv`, with the global cup-product formula
(`IsGlobalField.IdeleClassGroup.char_normResidueMulEquiv_eq_inv_cup`) and the inflation
compatibility of the global invariant map (`IsGlobalField.IdeleClassGroup.inv_inf`); CFT_clean's
abstract inflation square `ClassFieldTheory.finrec_rec_inflation` would need the class module
`C_M^{Gal(M/F)}` of `Gal(M/K) / Gal(M/F)` identified with the `Gal(F/K)`-module `C_F`, which is not
available. The same correspondence, in the compositum of two finite abelian extensions, shows that
`L ↦ N_{L/K} C_L` reverses inclusions both ways (`range_norm_le_range_norm_iff`), so
`normGroupOrderIso` is an order isomorphism onto the order dual. Subfields of `M` are read in
`Kˢᵉᵖ` by Mathlib's `IntermediateField.lift` and `IntermediateField.restrict`, the norm group being
unchanged (`range_norm_eq_of_algEquiv`).

The universal norms (`universalNormSubgroup_eq_connectedComponent`) follow NSW's proof of
(8.2.1)(iii): by the existence theorem and `IdeleClassGroup.isOpen_range_norm` /
`IdeleClassGroup.finiteIndex_range_norm`, the norm groups of the finite Galois `L ⊆ Kˢᵉᵖ` are
exactly the open subgroups of finite index, whose intersection is `D_K`
(`IdeleClassGroup.connectedComponent_one_eq_iInter_finiteIndex`). For that intersection `C_K` is
split off the compact group `C_K^0` (`IdeleClassGroup.compactSpace_absValueOne`): by the absolute
value `C_K → ℝ_{>0}` and its section at an infinite place for number fields (`ℝ_{>0}` connected),
by the degree `C_K → ℤ` and the section `n ↦ πⁿ` at a class `π` of degree `1` for function fields
(F. K. Schmidt's `IdeleClassGroup.degree_surjective`, for which
`GlobalClassFieldTheory.FunctionField.DegreeSurjective` is imported, in a proof only), the
subgroups of finite index of `ℤ` having trivial intersection. The connected component of `1` of the
compact group `C_K^0` is the intersection of its open subgroups, whose preimages in `C_K` are open
of finite index (`ContinuousMonoidHom.mem_connectedComponent_one_of_rightInverse`). Deviation from
NSW, whose proof of (ii) applies (1.1.9)(i) to the compact totally disconnected group
`C_k / D_k = C_k^0 / D_k^0`: the argument runs in `C_K^0` itself, uniformly for number fields and
function fields, and does not use (or prove) that `D_K = 1` for function fields. The degree of
idèle classes is NSW's `deg : C_k → ℤ` (VIII §1, before (8.1.26)); `|α| = q^{-deg α}` is read off
the local identity `|α_v|_v = q^{-v(α_v) deg v}`
(`IsGlobalField.FinitePlace.normalizedAbs_eq_constantFieldCard_zpow`), and it makes the degree
continuous (it is `0` on `q⁻¹ < |β| < q`) with kernel `C_K^0`.

The reciprocity sequences follow NSW's proofs of (8.1.25) and (8.1.26). The Artin map is continuous
(`continuous_artinMap`): `G_Kᵃᵇ` is homeomorphic to `lim_U (G_K/U)ᵃᵇ` (CFT_clean's cone map, a
continuous bijection from a compact space onto a Hausdorff one, as in CFT_clean's proof of
`rec_denseRange`), and each coordinate `C_K → (G_K/U)ᵃᵇ` is locally constant, its kernel being the
open norm group `N_{F_U/K} C_{F_U}`. For a number field, the image of the section `ℝ_{>0} → C_K` of
the absolute value is connected, so it dies in the totally disconnected `G_Kᵃᵇ` (NSW: "`ℝ_+ˣ` has no
nontrivial finite quotient"), and the image of `C_K` is the compact, hence closed, image of `C_K^0`,
which is dense. For a function field, every place is finite and `C_K` is totally disconnected, so
the universal norms `D_K` are trivial. NSW deduces the total disconnectedness of `C_k` from that of
`I_k` by (1.1.9)(iii); here the open subgroups of `J_K` form a basis of neighbourhoods of `1`
(`J_K` is the restricted product of the nonarchimedean groups `K_vˣ` along the open `𝒪_vˣ`), so
do their images in the Hausdorff quotient `C_K`, and Mathlib's
`NonarchimedeanGroup.instTotallySeparated` applies
(`Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected` is imported for it, in a proof only).
The three general facts on nonarchimedean groups are Mathlib-shaped gaps, stated in the namespaces
Mathlib would use and recorded in `dashboard/upstream-suggestions.md`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.1.9), (1.5.3),
  (3.1.8), (8.1.21)–(8.1.26), Chapter VIII §1 before (8.1.26) (the degree), (8.2.1), (8.2.2); the
  proof of (8.1.24) is not in NSW

## Tags

existence theorem, norm group, abelian extension, Kummer theory, Artin–Schreier
-/

@[expose] public noncomputable section

open ClassFieldTheory

namespace IsGlobalField

variable (K : Type) [Field K] [IsGlobalField K]

namespace IdeleClassGroup

/-- `H ≤ C_K` **contains a norm subgroup** if `N_{L/K} C_L ≤ H` for some finite (separable)
extension `L ⊆ Kˢᵉᵖ` of `K`. (Mirrors local-cft's `LocalField.ContainsNormSubgroup`.) -/
-- blueprint: def:contains-norm-subgroup
def ContainsNormSubgroup (H : Subgroup (IdeleClassGroup K)) : Prop :=
  ∃ (L : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K L),
    haveI := IsGlobalField.of_finiteDimensional K L
    (IdeleClassGroup.norm K L).range ≤ H

variable {K}

/-- Containing a norm subgroup is upward closed. -/
-- blueprint: def:contains-norm-subgroup
theorem ContainsNormSubgroup.mono {H H' : Subgroup (IdeleClassGroup K)}
    (h : ContainsNormSubgroup K H) (hle : H ≤ H') : ContainsNormSubgroup K H' :=
  let ⟨L, hL, hN⟩ := h
  ⟨L, hL, hN.trans hle⟩

/-- `C_K` contains a norm subgroup. -/
-- blueprint: def:contains-norm-subgroup
theorem ContainsNormSubgroup.top : ContainsNormSubgroup K ⊤ :=
  ⟨⊥, inferInstance, le_top⟩

/-- Containing a norm subgroup descends along norms: if `H.comap N_{K'/K}` contains a norm subgroup
of `C_{K'}` for a finite separable `K' / K`, then `H` contains a norm subgroup of `C_K`. (A step of
the proof of NSW (8.1.24), not in NSW; mirrors local-cft's
`LocalField.ContainsNormSubgroup.of_comap_norm`.)

If `N_{L/K'} C_L ≤ N_{K'/K}⁻¹(H)` for `L ⊆ K'ˢᵉᵖ` finite over `K'`, then `L / K` is finite
separable, so it embeds into `Kˢᵉᵖ` over `K` (Mathlib's `IsSepClosed.lift`); for the normal
closure `M ⊆ Kˢᵉᵖ` of its image, transitivity of the norm (`IdeleClassGroup.norm_norm`) gives
`N_{M/K} C_M = N_{K'/K}(N_{L/K'}(N_{M/L} C_M)) ≤ N_{K'/K}(N_{L/K'} C_L) ≤ H`. -/
-- blueprint: def:contains-norm-subgroup
theorem ContainsNormSubgroup.of_comap_norm {K' : Type} [Field K'] [Algebra K K']
    [IsGlobalField K'] [FiniteDimensional K K'] [Algebra.IsSeparable K K']
    {H : Subgroup (IdeleClassGroup K)}
    (h : ContainsNormSubgroup K' (H.comap (IdeleClassGroup.norm K K'))) :
    ContainsNormSubgroup K H := by
  obtain ⟨L, hL, hN⟩ := h
  have := IsGlobalField.of_finiteDimensional K' L
  -- `L / K` is finite separable, through the tower `K ⊆ K' ⊆ L`
  have : FiniteDimensional K L := Module.Finite.trans K' L
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.trans K K' L
  -- embed `L` into `Kˢᵉᵖ` over `K`, and take the normal closure `M` of its image
  let : Algebra L (SeparableClosure K) :=
    (IsSepClosed.lift : L →ₐ[K] SeparableClosure K).toAlgebra
  have : IsScalarTower K L (SeparableClosure K) := IsScalarTower.of_algHom _
  refine ⟨IntermediateField.normalClosure K L (SeparableClosure K), inferInstance, ?_⟩
  let : Algebra L (IntermediateField.normalClosure K L (SeparableClosure K)) :=
    normalClosure.algebra K L (SeparableClosure K)
  have : FiniteDimensional L (IntermediateField.normalClosure K L (SeparableClosure K)) :=
    Module.Finite.of_restrictScalars_finite K L _
  have := IsGlobalField.of_finiteDimensional K
    (IntermediateField.normalClosure K L (SeparableClosure K))
  -- `N_{M/K} = N_{K'/K} ∘ N_{L/K'} ∘ N_{M/L}`
  rintro _ ⟨x, rfl⟩
  rw [← IdeleClassGroup.norm_norm K _ L, ← IdeleClassGroup.norm_norm K L K']
  exact hN ⟨_, rfl⟩

variable (K)

omit [IsGlobalField K] in
/-- **The idèlic norm is continuous**: for `L / K` finite, `N_{L/K} : J_L → J_K` is continuous. A
homomorphism of topological groups is continuous as soon as it is continuous at `1`, and near `1`
the group `J_L` is the product `∏_w 𝒪_wˣ`, embedded as the idèles which are units at every place
(an open embedding: `IdeleGroup.homeomorphRestrictedProduct` and Mathlib's
`RestrictedProduct.isOpenEmbedding_structureMap`, the `𝒪_wˣ` being open). There the norm is the
product map `(x_w)_w ↦ (∏_{w ∣ v} N_{L_w/K_v}(x_w))_v` into `∏_v 𝒪_vˣ` (`IdeleGroup.component_norm`;
the local norms preserve the integers, `Place.norm_mem_integers`), whose components are finite
products (`Place.finite_comap_eq`) of continuous local norms (`Place.continuous_algebraNorm`).
(Not in NSW; standard: the norm map `N_{K|k} : I_K → I_k` of NSW VIII §1 is continuous.) -/
-- blueprint: thm:existence-reduction-prime
theorem _root_.IsGlobalField.IdeleGroup.continuous_norm (L : Type) [Field L] [Algebra K L]
    [FiniteDimensional K L] : Continuous (IdeleGroup.norm K L) := by
  classical
  -- the open subgroups `𝒪_wˣ ≤ L_wˣ`, `𝒪_vˣ ≤ K_vˣ` of the restricted products of `J_L`, `J_K`
  let BL (w : Place L) : Set (w.completion)ˣ := (Submonoid.ofClass w.integers).units
  let BK (v : Place K) : Set (v.completion)ˣ := (Submonoid.ofClass v.integers).units
  have hBL (w : Place L) : IsOpen (BL w) := Submonoid.isOpen_units (Place.isOpen_integers.out w)
  -- `∏_w 𝒪_wˣ → J_L` and `∏_v 𝒪_vˣ → J_K`: the unit idèles with prescribed components
  let ιL : (∀ w, BL w) → IdeleGroup L := fun x ↦ (IdeleGroup.homeomorphRestrictedProduct L).symm
    (RestrictedProduct.structureMap _ BL Filter.cofinite x)
  let ιK : (∀ v, BK v) → IdeleGroup K := fun y ↦ (IdeleGroup.homeomorphRestrictedProduct K).symm
    (RestrictedProduct.structureMap _ BK Filter.cofinite y)
  have hιL : Topology.IsOpenEmbedding ιL :=
    (IdeleGroup.homeomorphRestrictedProduct L).symm.toHomeomorph.isOpenEmbedding.comp
      (RestrictedProduct.isOpenEmbedding_structureMap hBL)
  have hιK : Continuous ιK := (IdeleGroup.homeomorphRestrictedProduct K).symm.continuous.comp
    RestrictedProduct.isEmbedding_structureMap.continuous
  -- the product of the local norms `∏_w 𝒪_wˣ → ∏_v 𝒪_vˣ`, continuous
  have (v : Place K) : Finite {w : Place L // w.comap K = v} :=
    (Place.finite_comap_eq (L := L) v).to_subtype
  let n (x : ∀ w, BL w) (v : Place K) : (v.completion)ˣ :=
    ∏ᶠ w : {w : Place L // w.comap K = v},
      haveI : w.val.LiesOver v := ⟨w.property⟩
      Units.map (Algebra.norm v.completion : w.val.completion →* v.completion) (x w.val)
  have hn (x : ∀ w, BL w) (v : Place K) : n x v ∈ BK v := by
    refine finprod_induction (fun u ↦ u ∈ BK v) (one_mem (Submonoid.ofClass v.integers).units)
      (fun _ _ ↦ mul_mem) fun w ↦ ?_
    have : w.val.LiesOver v := ⟨w.property⟩
    have hx := (Submonoid.mem_units_iff _ _).1 (x w.val).property
    refine (Submonoid.mem_units_iff _ _).2 ⟨Place.norm_mem_integers hx.1, ?_⟩
    rw [← map_inv]
    exact Place.norm_mem_integers hx.2
  let N : (∀ w, BL w) → ∀ v, BK v := fun x v ↦ ⟨n x v, hn x v⟩
  have hN : Continuous N := by
    refine continuous_pi fun v ↦ Continuous.subtype_mk ?_ _
    refine continuous_finprod (fun w ↦ ?_) (locallyFinite_of_finite _)
    have : w.val.LiesOver v := ⟨w.property⟩
    exact (Continuous.units_map _ (Place.continuous_algebraNorm v)).comp
      (continuous_subtypeVal.comp (continuous_apply w.val))
  -- on the unit idèles, the idèlic norm is the product of the local norms
  have heq : IdeleGroup.norm K L ∘ ιL = ιK ∘ N := by
    funext x
    refine Units.ext (DFunLike.ext _ _ fun v ↦ ?_)
    exact congrArg Units.val (IdeleGroup.component_norm (ιL x) v)
  refine continuous_of_continuousAt_one _ ?_
  have h1 : ιL 1 = 1 := by
    rw [MulEquivClass.map_eq_one_iff]
    rfl
  rw [← h1, ← hιL.continuousAt_iff, heq]
  exact (hιK.comp hN).continuousAt

/-- **The norm on idèle classes is continuous**: for `L / K` finite, `N_{L/K} : C_L → C_K` is
continuous, as `C_L` carries the quotient topology and `N_{L/K}` is induced by the continuous
idèlic norm (`IdeleGroup.continuous_norm`). (Not in NSW; standard.) -/
-- blueprint: thm:existence-reduction-prime
theorem continuous_norm (L : Type) [Field L] [Algebra K L] [IsGlobalField L]
    [FiniteDimensional K L] : Continuous (IdeleClassGroup.norm K L) := by
  rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
  exact QuotientGroup.continuous_mk.comp (IdeleGroup.continuous_norm K L)

/-- **Reduction to prime index**: if, for every finite separable `K' / K`, every open subgroup of
`C_{K'}` of prime index `p` contains a norm subgroup, where moreover `μ_p ⊆ K'` when `p ≠ char K`,
then every open subgroup of finite index of `C_K` contains one. (Proof of NSW (8.1.24), not in NSW;
mirrors local-cft's `LocalField.containsNormSubgroup_of_forall_index_prime`.)

Strong induction on the index `[C_K : H]`. For `H ≠ C_K`, Cauchy's theorem in the finite group
`C_K / H` gives `H < H₁` with `[H₁ : H] = ℓ` prime, and by induction `N_{L/K} C_L ≤ H₁` for a
finite `L ⊆ Kˢᵉᵖ`. Let `M ⊆ Kˢᵉᵖ` be `L(μ_ℓ)` if `ℓ ≠ char K` (Mathlib's
`SeparableClosure.hasEnoughRootsOfUnity`) and `L` otherwise. As
`N_{M/K} C_M ≤ N_{L/K} C_L ≤ H₁` (`IdeleClassGroup.range_norm_le_of_algHom`), the open subgroup
`H' = N_{M/K}⁻¹(H)` of `C_M` (`IdeleClassGroup.continuous_norm`) has index dividing `ℓ`, as
`C_M / H'` embeds into `H₁ / H`. If the index is `1`, then `N_{M/K} C_M ≤ H`; if it is `ℓ`, then
`H'` contains a norm subgroup of `C_M` by hypothesis, and so `H` contains one of `C_K`
(`ContainsNormSubgroup.of_comap_norm`). -/
-- blueprint: thm:existence-reduction-prime
theorem containsNormSubgroup_of_forall_index_prime
    (h : ∀ (K' : IntermediateField K (SeparableClosure K)) [FiniteDimensional K K']
      [IsGlobalField K'] (p : ℕ) [Fact p.Prime], ((p : K) ≠ 0 → HasEnoughRootsOfUnity K' p) →
        ∀ H : Subgroup (IdeleClassGroup K'), IsOpen (H : Set (IdeleClassGroup K')) →
          H.index = p → ContainsNormSubgroup K' H)
    (H : Subgroup (IdeleClassGroup K)) (hH : IsOpen (H : Set (IdeleClassGroup K)))
    (hfin : H.FiniteIndex) : ContainsNormSubgroup K H := by
  -- strong induction on the index `[C_K : H]`
  suffices ∀ n, ∀ H : Subgroup (IdeleClassGroup K), IsOpen (H : Set (IdeleClassGroup K)) →
      H.FiniteIndex → H.index = n → ContainsNormSubgroup K H from this _ H hH hfin rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro H hH _ hn
  rcases eq_or_ne H ⊤ with rfl | hne
  · exact ContainsNormSubgroup.top
  have : H.Normal := ⟨fun x hx g ↦ by rwa [mul_comm g x, mul_inv_cancel_right]⟩
  -- a subgroup `H₁ ≥ H` with `[H₁ : H] = ℓ` prime (Cauchy's theorem in `C_K / H`)
  obtain ⟨H₁, hHH₁, hℓ⟩ :
      ∃ H₁ : Subgroup (IdeleClassGroup K), H < H₁ ∧ (H.relIndex H₁).Prime := by
    have hQ : Nat.card (IdeleClassGroup K ⧸ H) ≠ 1 := fun h1 ↦ hne (Subgroup.index_eq_one.1 h1)
    obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hQ
    have := Fact.mk hℓ
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' ℓ hℓdvd
    have hrel := Subgroup.relIndex_ker ((Subgroup.zpowers g).comap (QuotientGroup.mk' H))
      (QuotientGroup.mk' H)
    rw [QuotientGroup.ker_mk', Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective H), Nat.card_zpowers, hg] at hrel
    have hle : H ≤ (Subgroup.zpowers g).comap (QuotientGroup.mk' H) := fun x hx ↦ by
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
      exact one_mem _
    refine ⟨_, lt_of_le_of_ne hle fun heq ↦ ?_, hrel ▸ hℓ⟩
    rw [← heq, Subgroup.relIndex_self] at hrel
    exact hℓ.one_lt.ne hrel
  have := Subgroup.finiteIndex_of_le hHH₁.le
  -- by induction, `N_{L/K} C_L ≤ H₁` for a finite `L ⊆ Kˢᵉᵖ`
  obtain ⟨L, hL, hle⟩ := ih H₁.index ((Subgroup.index_strictAnti hHH₁).trans_eq hn)
    H₁ (Subgroup.isOpen_mono hHH₁.le hH) this rfl
  set ℓ := H.relIndex H₁
  have := Fact.mk hℓ
  -- `M ⊇ L` finite, with `μ_ℓ ⊆ M` if `ℓ ≠ char K`: `M = L(ζ)` for a primitive `ℓ`-th root `ζ`
  obtain ⟨M, hLM, hM, hμ⟩ : ∃ M : IntermediateField K (SeparableClosure K), L ≤ M ∧
      FiniteDimensional K M ∧ ((ℓ : K) ≠ 0 → HasEnoughRootsOfUnity M ℓ) := by
    by_cases hℓK : (ℓ : K) = 0
    · exact ⟨L, le_rfl, hL, fun h ↦ (h hℓK).elim⟩
    have : NeZero (ℓ : K) := ⟨hℓK⟩
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure K) ℓ
    have : FiniteDimensional K (IntermediateField.adjoin K {ζ}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
    refine ⟨L ⊔ IntermediateField.adjoin K {ζ}, le_sup_left, inferInstance, fun _ ↦ ?_⟩
    have hζM : ζ ∈ L ⊔ IntermediateField.adjoin K {ζ} :=
      le_sup_right (a := L) (IntermediateField.mem_adjoin_simple_self K ζ)
    exact ⟨⟨⟨ζ, hζM⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ⟩, rootsOfUnity.isCyclic _ _⟩
  have := IsGlobalField.of_finiteDimensional K L
  have := IsGlobalField.of_finiteDimensional K M
  -- `N_{M/K} C_M ≤ N_{L/K} C_L ≤ H₁`
  have hMH₁ : (IdeleClassGroup.norm K M).range ≤ H₁ :=
    le_trans (IdeleClassGroup.range_norm_le_of_algHom (IntermediateField.inclusion hLM)) hle
  -- `H' = N_{M/K}⁻¹(H)` is open, of index dividing `[H₁ : H] = ℓ`: `C_M / H' ↪ H₁ / H`
  set H' := H.comap (IdeleClassGroup.norm K M)
  have hH' : IsOpen (H' : Set (IdeleClassGroup M)) :=
    hH.preimage (IdeleClassGroup.continuous_norm K M)
  have hdvd : H'.index ∣ ℓ := by
    let ψ : IdeleClassGroup M →* H₁ ⧸ H.subgroupOf H₁ := (QuotientGroup.mk' _).comp
      ((IdeleClassGroup.norm K M).codRestrict H₁ fun x ↦ hMH₁ ⟨x, rfl⟩)
    have hker : ψ.ker = H' := by
      ext x
      simp [ψ, H', QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    rw [← hker, Subgroup.index_ker]
    exact Subgroup.card_subgroup_dvd_card _
  rcases (Nat.dvd_prime hℓ).1 hdvd with h1 | hp
  · -- `H' = C_M`, i.e. `N_{M/K} C_M ≤ H`
    refine ⟨M, hM, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact eq_top_iff.1 (Subgroup.index_eq_one.1 h1) (Subgroup.mem_top x)
  · -- `H'` has prime index `ℓ`: it contains a norm subgroup of `C_M`, which descends to `K`
    exact ContainsNormSubgroup.of_comap_norm (h M ℓ hμ H' hH' hp)

/-- **Existence, Kummer step**: for `p ≠ char K` prime with `μ_p ⊆ K`, an open subgroup `H ≤ C_K` of
index `p` contains the norm group of a Kummer extension `K(Δ^{1/p})` (the norm group of
`K((K_Sˣ)^{1/p})` is `Kˣ E_S / Kˣ`). (Proof of NSW (8.1.24), not in NSW; NSW (8.2.1)(vi) proof.)

The preimage `H'` of `H` in `J_K` is an open subgroup of index `p` containing `Kˣ` and the `p`-th
powers; it is cut out, on the idèles which are units at every place, by the components at a finite
set `I` of places (`IdeleGroup.exists_finset_forall_mem_of_isOpen`). Take `S ⊇ I` as in
Chevalley's setting (`IsChevalleySet`: a set given by `exists_isChevalleySet`, enlarged by `I`).
Then `E_S = ∏_{v ∈ S} K_vˣᵖ × ∏_{v ∉ S} 𝒪_vˣ ≤ H'` (`IdeleGroup.chevalleySubgroup`): for `x ∈ E_S`
write `x_v = z_vᵖ` at the places `v ∈ S` and let `y` be the idèle with components `z_v` at `S` and
`1` elsewhere; `x y⁻ᵖ` is a unit idèle whose components at the places of `I ⊆ S` are `1`, so
`x = (x y⁻ᵖ) yᵖ ∈ H'`. For `T = K((K_Sˣ)^{1/p})` (`chevalleyField`), finite abelian over `K` by
Kummer theory (`Field.isAbelianGalois_kummerExtension`), `E_S ⊆ N_{T/K} J_T`
(`IdeleClassGroup.index_le_of_kummer`), so `M = Kˣ E_S / Kˣ ≤ N_{T/K} C_T`. Its index
`[C_K : M] = [J_K : Kˣ E_S]` divides `p^s`, as `[J_K : Kˣ E_S] · [K_Sˣ : K_Sˣᵖ]` divides
`[J_{K,S} : E_S]` (`IdeleGroup.index_sup_mul_index_range_powMonoidHom_dvd_relIndex`, with
`K_Sˣ ∩ E_S = K_Sˣᵖ` by `sUnits_inf_chevalleySubgroup`), where `[J_{K,S} : E_S] = p^{2s}`
(`IdeleGroup.index_chevalleySubgroup`) and `[K_Sˣ : K_Sˣᵖ] = p^s`
(`index_range_powMonoidHom_sUnits`), while `[C_K : N_{T/K} C_T] = #Gal(T/K)ᵃᵇ = [T : K] = p^s` by
finite reciprocity (`IdeleClassGroup.normResidueMulEquiv`, `Gal(T/K)` being abelian;
`finrank_chevalleyField`). So `N_{T/K} C_T = M ≤ H`. Of the index of `M` only its divisibility into
`p^s` is used. -/
-- blueprint: thm:existence-kummer
theorem containsNormSubgroup_of_index_prime_of_hasEnoughRootsOfUnity (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (H : Subgroup (IdeleClassGroup K))
    (hH : IsOpen (H : Set (IdeleClassGroup K))) (hHp : H.index = p) :
    ContainsNormSubgroup K H := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  -- `H'`: the preimage of `H` in `J_K`, an open subgroup of index `p` containing `Kˣ`
  set A := IdeleGroup.principalSubgroup K
  set H' := H.comap (QuotientGroup.mk' A)
  have hH' : IsOpen (H' : Set (IdeleGroup K)) := hH.preimage QuotientGroup.continuous_mk
  have hH'p : H'.index = p := by
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective A), hHp]
  have hAH' : A ≤ H' := fun x hx ↦ by
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
    exact one_mem H
  -- `H'` contains the `p`-th powers, and is cut out on the unit idèles by the components at a
  -- finite set `I` of places
  have hpow (x : IdeleGroup K) : x ^ p ∈ H' := hH'p ▸ H'.pow_index_mem x
  obtain ⟨I, hI⟩ := IdeleGroup.exists_finset_forall_mem_of_isOpen hH'
  -- a set `S ⊇ I` of places as in Chevalley's setting
  obtain ⟨S₀, hS₀, -⟩ := exists_isChevalleySet hp 1
  set S := S₀ ∪ I
  have hS : IsChevalleySet K S p :=
    ⟨hS₀.infinitePlaces_subset.trans (Finset.coe_subset.2 Finset.subset_union_left),
      hS₀.nonempty.mono Finset.subset_union_left,
      fun v hv ↦ Finset.mem_union_left (α := Place K) _ (hS₀.mem_of_valuation_lt_one v hv),
      eq_top_iff.2 (hS₀.sup_sIdeles_eq_top ▸
        sup_le_sup_left (IdeleGroup.sIdeles_mono K Finset.subset_union_left) _)⟩
  -- `E_S = ∏_{v ∈ S} K_vˣᵖ × ∏_{v ∉ S} 𝒪_vˣ ≤ H'`
  set E := IdeleGroup.chevalleySubgroup K S p
  have hEH' : E ≤ H' := by
    intro x hx
    obtain ⟨hxp, hxS⟩ := Subgroup.mem_inf.1 hx
    -- `x_v = z_vᵖ` at the places `v ∈ S`
    have hz (v : Place K) : ∃ z : (v.completion)ˣ, v ∈ S → IdeleGroup.component K v x = z ^ p := by
      by_cases hv : v ∈ S
      · obtain ⟨z, hz⟩ := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hxp v) hv
        exact ⟨z, fun _ ↦ hz.symm⟩
      · exact ⟨1, fun h ↦ absurd h hv⟩
    choose z hz using hz
    -- `y`: the idèle with components `z_v` at the places `v ∈ S` and `1` elsewhere
    set y : IdeleGroup K := ∏ v ∈ S, IdeleGroup.ofCompletion K v (z v)
    have hy (u : Place K) : IdeleGroup.component K u y = if u ∈ S then z u else 1 := by
      rw [map_prod]
      split_ifs with hu
      · rw [Finset.prod_eq_single_of_mem u hu fun v _ hvu ↦
          IdeleGroup.component_ofCompletion_of_ne (Ne.symm hvu) _,
          IdeleGroup.component_ofCompletion_self]
      · exact Finset.prod_eq_one fun v hv ↦
          IdeleGroup.component_ofCompletion_of_ne (fun h : u = v ↦ hu (h ▸ hv)) _
    -- `x y⁻ᵖ` has component `1` at the places of `S` and `x_v` elsewhere
    have hcomp (u : Place K) : IdeleGroup.component K u (x * (y ^ p)⁻¹) =
        if u ∈ S then 1 else IdeleGroup.component K u x := by
      rw [map_mul, map_inv, map_pow, hy]
      split_ifs with hu
      · rw [hz u hu, mul_inv_cancel]
      · rw [one_pow, inv_one, mul_one]
    -- so it is a unit idèle with trivial components at the places of `I ⊆ S`: it lies in `H'`
    have h1 : x * (y ^ p)⁻¹ ∈ H' := by
      refine hI _ (Subgroup.mem_iInf.2 fun u ↦ Subgroup.mem_iInf.2 fun _ ↦ ?_) fun v hv ↦ ?_
      · rw [Subgroup.mem_comap, hcomp]
        split_ifs with hu
        · exact one_mem _
        · exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hxS u) hu
      · have hvS : v ∈ S := Finset.subset_union_right hv
        simp only [hcomp, hvS, ↓reduceIte, map_one, one_mem]
    simpa using mul_mem h1 (hpow y)
  -- `T = K((K_Sˣ)^{1/p})` is finite abelian over `K`
  have hfin : ((powMonoidHom p : Kˣ →* Kˣ).range.subgroupOf
      (sUnits K S ⊔ (powMonoidHom p).range)).FiniteIndex := ⟨by
    rw [index_range_powMonoidHom_subgroupOf_sUnits_sup K p S hS.infinitePlaces_subset hS.nonempty]
    exact pow_ne_zero _ (NeZero.ne p)⟩
  obtain ⟨hTfd, hTgal⟩ := Field.isGalois_kummerExtension K (SeparableClosure K)
    (sUnits K S ⊔ (powMonoidHom p : Kˣ →* Kˣ).range) p hp le_sup_right hfin
  set T := chevalleyField K S p
  have : FiniteDimensional K T := hTfd
  have : IsGalois K T := hTgal
  have : IsAbelianGalois K T :=
    (Field.isAbelianGalois_kummerExtension K (SeparableClosure K) _ p hp le_sup_right hfin).1
  have := IsGlobalField.of_finiteDimensional K T
  -- `[C_K : N_{T/K} C_T] = [T : K] = p^s`: finite reciprocity, `Gal(T/K)` being abelian
  set N := (IdeleClassGroup.norm K T).range
  have hN : N.index = p ^ S.card := by
    rw [← finrank_chevalleyField K p hp S hS, ← IsGalois.card_aut_eq_finrank, Subgroup.index,
      Nat.card_congr (IdeleClassGroup.normResidueMulEquiv (K := K) T).toEquiv]
    open scoped IsMulCommutative in
    exact (Nat.card_congr (Group.Abelianization.equivOfComm (H := Gal(T/K))).toEquiv).symm
  have : N.FiniteIndex := ⟨hN ▸ pow_ne_zero _ (NeZero.ne p)⟩
  -- `M = Kˣ E_S / Kˣ` lies in `N_{T/K} C_T`, as `E_S ⊆ N_{T/K} J_T`
  set M := (A ⊔ E).map (QuotientGroup.mk' A)
  have hMN : M ≤ N := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, e, he, rfl⟩ := Subgroup.mem_sup.1 hx
    obtain ⟨γ, hγ⟩ := (IdeleClassGroup.index_le_of_kummer K p hp S hS).1 he
    refine ⟨QuotientGroup.mk γ, ?_⟩
    rw [IdeleClassGroup.norm, QuotientGroup.map_mk, hγ, QuotientGroup.mk'_apply, mul_comm,
      QuotientGroup.mk_mul_of_mem e ha]
  -- `[C_K : M] = [J_K : Kˣ E_S]` divides `p^s`: `[J_K : Kˣ E_S] · p^s ∣ [J_{K,S} : E_S] = p^{2s}`
  have hM : M.index ∣ p ^ S.card := by
    have h := IdeleGroup.index_sup_mul_index_range_powMonoidHom_dvd_relIndex K p S
      hS.sup_sIdeles_eq_top (E := E) inf_le_right (sUnits_inf_chevalleySubgroup K p hp S hS)
    rw [index_range_powMonoidHom_sUnits K p S hS.infinitePlaces_subset hS.nonempty,
      Subgroup.relIndex, IdeleGroup.index_chevalleySubgroup K p hp S hS, two_mul, pow_add] at h
    rw [Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective A)
      (by rw [QuotientGroup.ker_mk']; exact le_sup_left)]
    exact Nat.dvd_of_mul_dvd_mul_right (pow_pos (NeZero.pos p) _) h
  -- so `N_{T/K} C_T = M ≤ H`
  have hNH : N ≤ H := by
    rw [← Subgroup.eq_of_index_dvd_index hMN (hN ▸ hM)]
    exact Subgroup.map_le_iff_le_comap.2 (sup_le hAH' hEH')
  exact ⟨T, inferInstance, hNH⟩

variable {K} in
/-- **An open subgroup of `J_K` containing the `p`-th powers contains `E`**: for a global field `K`
of characteristic `p` and an open subgroup `U ≤ J_K` containing every `x ^ p`, there are a finite
set `I` of finite places and `m : FinitePlace K → ℕ` such that
`E = IsGlobalField.IdeleGroup.artinSchreierSubgroup S n p ≤ U` whenever `S` contains the places of
`I` and `n ≥ m` on `I`. The subgroup `U` is cut out, on the idèles which are units at every place,
by the components at finitely many places (`IdeleGroup.exists_finset_forall_mem_of_isOpen`), and at
a finite place `v` the open subgroup `U ∩ K_vˣ` contains a higher unit group `U_v^{(m(v)+1)}`
(local-cft's `LocalField.exists_higherUnitGroup_le`). For `x ∈ E` write `x_v = u_v z_vᵖ` with
`u_v ∈ U_v^{(n(v)+1)}` at the places `v ∈ S`, and let `y` be the idèle with components `z_v` at
`S` and `1` elsewhere: `x y⁻ᵖ` is a unit idèle whose components at the places of `I` lie in
`U_v^{(m(v)+1)}`, so `x = (x y⁻ᵖ) yᵖ ∈ U`. There are no infinite places in characteristic `p`.
(Proof of NSW (8.1.24), not in NSW: the Artin–Schreier analogue of "an open subgroup of index `p`
contains `C_K^p` and the image of `∏_{v ∉ S} 𝒪_vˣ`".) -/
-- blueprint: thm:existence-artin-schreier
theorem _root_.IsGlobalField.IdeleGroup.exists_artinSchreierSubgroup_le (p : ℕ) [Fact p.Prime]
    [CharP K p] {U : Subgroup (IdeleGroup K)} (hU : IsOpen (U : Set (IdeleGroup K)))
    (hpow : ∀ x : IdeleGroup K, x ^ p ∈ U) :
    ∃ (I : Finset (FinitePlace K)) (m : FinitePlace K → ℕ), ∀ (S : Finset (Place K))
      (n : FinitePlace K → ℕ), (∀ v ∈ I, Sum.inl v ∈ S ∧ m v ≤ n v) →
        IdeleGroup.artinSchreierSubgroup S n p ≤ U := by
  classical
  have := NumberField.InfinitePlace.isEmpty_of_charP K p
  -- `U` is cut out on the unit idèles by the components at a finite set `I` of places
  obtain ⟨I, hI⟩ := IdeleGroup.exists_finset_forall_mem_of_isOpen hU
  -- at a finite place `v`, the open subgroup `U ∩ K_vˣ` contains a higher unit group
  have hc (v : FinitePlace K) :
      Continuous fun u : (v.completion)ˣ ↦ IdeleGroup.ofCompletion K (Sum.inl v) u :=
    IdeleGroup.continuous_ofCompletion K (Sum.inl v)
  choose m hm using fun v : FinitePlace K ↦ LocalField.exists_higherUnitGroup_le v.completion
    (H := U.comap (IdeleGroup.ofCompletion K (Sum.inl v))) (hU.preimage (hc v))
  refine ⟨I.preimage Sum.inl Sum.inl_injective.injOn, m, fun S n hSn x hx ↦ ?_⟩
  -- the higher unit groups consist of units of `𝒪_v`
  have hunits (v : FinitePlace K) (k : ℕ) (u : (v.completion)ˣ)
      (hu : u ∈ LocalField.higherUnitGroup v.completion k) : u ∈ v.integers.toSubmonoid.units := by
    refine (Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩
    · exact IsDedekindDomain.HeightOneSpectrum.mem_integer_adicCompletion_iff.1
        ((Valuation.mem_integer_iff _ _).2 hu.1.le)
    · refine IsDedekindDomain.HeightOneSpectrum.mem_integer_adicCompletion_iff.1
        ((Valuation.mem_integer_iff _ _).2 ?_)
      rw [Units.val_inv_eq_inv_val, map_inv₀, hu.1, inv_one]
  -- `x_v = u_v z_vᵖ` with `u_v ∈ U_v^{(n(v)+1)}` at the places `v ∈ S`
  have hdec (v : FinitePlace K) : ∃ z : (v.completion)ˣ, Sum.inl v ∈ S →
      IdeleGroup.finiteComponent K v x * (z ^ p)⁻¹ ∈
        LocalField.higherUnitGroup v.completion (n v + 1) := by
    by_cases hv : Sum.inl v ∈ S
    · obtain ⟨u, hu, _, ⟨z, rfl⟩, huz⟩ := Subgroup.mem_sup.1
        (IdeleGroup.component_mem_of_mem_artinSchreierSubgroup hx hv)
      refine ⟨z, fun _ ↦ ?_⟩
      have h : IdeleGroup.finiteComponent K v x = u * z ^ p := huz.symm
      rw [h, mul_inv_cancel_right]
      exact hu
    · exact ⟨1, fun h ↦ absurd h hv⟩
  choose z hz using hdec
  -- `y`: the idèle with components `z_v` at the places `v ∈ S` and `1` elsewhere
  set T := S.preimage Sum.inl Sum.inl_injective.injOn
  set y : IdeleGroup K := ∏ v ∈ T, IdeleGroup.ofCompletion K (Sum.inl v) (z v)
  have hyT (v : FinitePlace K) (hv : v ∈ T) : IdeleGroup.finiteComponent K v y = z v := by
    rw [map_prod, Finset.prod_eq_single_of_mem v hv fun u _ huv ↦
      IdeleGroup.finiteComponent_ofCompletion_of_ne (Ne.symm huv) _]
    exact IdeleGroup.finiteComponent_ofCompletion_self _ _
  have hyT' (v : FinitePlace K) (hv : v ∉ T) : IdeleGroup.finiteComponent K v y = 1 := by
    rw [map_prod]
    exact Finset.prod_eq_one fun u hu ↦
      IdeleGroup.finiteComponent_ofCompletion_of_ne (fun h : v = u ↦ hv (h ▸ hu)) _
  -- `x y⁻ᵖ` has component `u_v` at the places `v ∈ S` and is a unit idèle
  have hcompS (v : FinitePlace K) (hv : Sum.inl v ∈ S) :
      IdeleGroup.finiteComponent K v (x * (y ^ p)⁻¹) ∈
        LocalField.higherUnitGroup v.completion (n v + 1) := by
    rw [map_mul, map_inv, map_pow, hyT v (Finset.mem_preimage.2 hv)]
    exact hz v hv
  have hxy : x * (y ^ p)⁻¹ ∈ IdeleGroup.sIdeles K ∅ := by
    refine Subgroup.mem_iInf.2 fun u ↦ Subgroup.mem_iInf.2 fun _ ↦ ?_
    rcases u with v | w
    · have h : IdeleGroup.finiteComponent K v (x * (y ^ p)⁻¹) ∈ v.integers.toSubmonoid.units := by
        by_cases hv : Sum.inl v ∈ S
        · exact hunits v _ _ (hcompS v hv)
        · rw [map_mul, map_inv, map_pow, hyT' v fun h ↦ hv (Finset.mem_preimage.1 h), one_pow,
            inv_one, mul_one]
          exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hx).2 (Sum.inl v)) hv
      exact h
    · exact isEmptyElim w
  -- its components at the places of `I` lie in `U_v^{(m(v)+1)}`
  have h1 : x * (y ^ p)⁻¹ ∈ U := by
    refine hI _ hxy fun u hu ↦ ?_
    rcases u with v | w
    · obtain ⟨hvS, hmn⟩ := hSn v (Finset.mem_preimage.2 hu)
      exact hm v (LocalField.higherUnitGroup_antitone v.completion (by omega) (hcompS v hvS))
    · exact isEmptyElim w
  simpa using mul_mem h1 (hpow y)

variable {K} in
/-- **The idèlic symbol of a class split by `L` kills the idèlic norms from `L`**: if `L / K` is
finite Galois and `b ∈ ℘(L)`, then the idèlic symbol `[b, ·)` is trivial on `N_{L/K} J_L`. At a
finite place `v` of `K`, the component `(N β)_v` is a local norm `N_{L_w/K_v}(z)` for any place
`w ∣ v` of `L` (`IdeleGroup.component_norm_mem_range_unitsMap_norm`, the local norm groups at the
places over `v` agreeing, `Place.range_unitsMap_norm_eq`), and `[b, N_{L_w/K_v} z)_v = [b, z)_w`
by norm functoriality (`FinitePlace.unitsArtinSchreierSymbol_norm`), which vanishes as `b` is a `℘`
in `L ⊆ L_w`. The converse of `IsGlobalField.IdeleGroup.exists_pow_sub_eq_of_range_norm_le_ker`.
(Proof of NSW (8.1.24), not in NSW; the idèlic form of local-cft's
`LocalField.artinSchreierSymbol_apply_eq_one_of_mem_range_norm`.) -/
-- blueprint: thm:existence-artin-schreier
theorem _root_.IsGlobalField.IdeleGroup.range_norm_le_ker_artinSchreierSymbol {L : Type} [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (p : ℕ) [Fact p.Prime] [CharP K p]
    {b : K} {e : L} (he : e ^ p - e = algebraMap K L b) :
    (IdeleGroup.norm K L).range ≤ (IdeleGroup.artinSchreierSymbol p b).ker := by
  have := IsGlobalField.of_finiteDimensional K L
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  rintro _ ⟨β, rfl⟩
  rw [MonoidHom.mem_ker, IdeleGroup.artinSchreierSymbol_apply, ← ofAdd_zero]
  refine congrArg _ (finsum_eq_zero_of_forall_eq_zero fun v ↦ ?_)
  -- `(N β)_v = N_{L_w/K_v}(z)` for a place `w ∣ v` of `L`
  obtain ⟨w, rfl⟩ := FinitePlace.exists_comap_eq (L := L) v
  have : Place.LiesOver (Sum.inl w : Place L) (Sum.inl (w.comap K) : Place K) := ⟨rfl⟩
  have := Place.liesOver_over (L := L) (Sum.inl (w.comap K) : Place K)
  obtain ⟨z, hz⟩ := (Place.range_unitsMap_norm_eq (Sum.inl (w.comap K))
    (Place.over L (Sum.inl (w.comap K))) (Sum.inl w)).le
    (IdeleGroup.component_norm_mem_range_unitsMap_norm β (Sum.inl (w.comap K)))
  -- `[b, N_{L_w/K_v} z)_v = [eᵖ - e, z)_w = 0`
  have h := FinitePlace.unitsArtinSchreierSymbol_norm p w b z
  rw [← he] at h
  rw [← hz]
  exact h.trans (w.unitsArtinSchreierSymbol_pow_sub p e z)

open IntermediateField in
/-- **Existence, Artin–Schreier step**: if `K` has characteristic `p` and `H ≤ C_K` is open of index
`p`, then `H` contains a norm subgroup. (Proof of NSW (8.1.24), not in NSW.)

The preimage `H'` of `H` in `J_K` is an open subgroup of index `p` containing `Kˣ`; it contains the
`p`-th powers, hence the subgroup `E = IsGlobalField.IdeleGroup.artinSchreierSubgroup S n p` for
`S` and `n` large (`IsGlobalField.IdeleGroup.exists_artinSchreierSubgroup_le`), chosen as in the
Artin–Schreier case of the second inequality: `J_K = Kˣ J_{K,S}`, `K + 𝔸(⌊n/p⌋) = 𝔸_K` and (Δ)
`K_Sˣ ∩ E = K_Sˣᵖ`. The character `χ : J_K → J_K / H' ≃ 𝔽_p` is trivial on `Kˣ E`, so it is an
idèlic symbol `[b, ·)` (`IsGlobalField.IdeleGroup.exists_artinSchreierSymbol_eq`, the duality of
the count). For `L = K(℘⁻¹ b) ⊆ Kˢᵉᵖ`, finite Galois, `[b, ·)` kills `N_{L/K} J_L`
(`IsGlobalField.IdeleGroup.range_norm_le_ker_artinSchreierSymbol`), so `N_{L/K} C_L ≤ H`. As in
local-cft's `LocalField.containsNormSubgroup_of_index_eq_charP`, which this mirrors, neither
`b ∉ ℘(K)` nor finite reciprocity is used. -/
-- blueprint: thm:existence-artin-schreier
theorem containsNormSubgroup_of_index_eq_charP (p : ℕ) [Fact p.Prime] [CharP K p]
    (H : Subgroup (IdeleClassGroup K)) (hH : IsOpen (H : Set (IdeleClassGroup K)))
    (hHp : H.index = p) : ContainsNormSubgroup K H := by
  classical
  have hp := (Fact.out : p.Prime)
  have hinf := NumberField.InfinitePlace.isEmpty_of_charP K p
  -- `H'`: the preimage of `H` in `J_K`, an open subgroup of index `p` containing `Kˣ`
  set A := IdeleGroup.principalSubgroup K
  set H' := H.comap (QuotientGroup.mk' A)
  have hH' : IsOpen (H' : Set (IdeleGroup K)) := hH.preimage QuotientGroup.continuous_mk
  have hH'p : H'.index = p := by
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective A), hHp]
  have hAH' : A ≤ H' := fun x hx ↦ by
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
    exact one_mem H
  -- `H' ⊇ E` for `S`, `n` large
  obtain ⟨I, m, hIm⟩ := IdeleGroup.exists_artinSchreierSubgroup_le p hH'
    fun x ↦ hH'p ▸ H'.pow_index_mem x
  -- the places: `J_K = Kˣ J_{K,S}`, the support of `n₀`, and `I`
  obtain ⟨S₀, -, hS₀ne, hS₀⟩ := IdeleGroup.exists_finset_mul_sIdeles_eq_top K
  obtain ⟨n₀, hn₀fin, hn₀⟩ := AdeleRing.exists_sup_poleSubgroup_eq_top K
  set ι : FinitePlace K ↪ Place K := ⟨Sum.inl, Sum.inl_injective⟩
  set T : Finset (FinitePlace K) := S₀.preimage Sum.inl Sum.inl_injective.injOn ∪
    hn₀fin.toFinset ∪ I
  set S := T.map ι
  have hS₀S : S₀ ⊆ S := by
    intro v hv
    rcases v with v | w
    · exact Finset.mem_map_of_mem ι (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_preimage.2 hv)))
    · exact isEmptyElim w
  have hS : IdeleGroup.principalSubgroup K ⊔ IdeleGroup.sIdeles K S = ⊤ := hS₀ S hS₀S
  have hS₁ : infinitePlaces K ⊆ S := by
    rintro _ ⟨w, rfl⟩
    exact isEmptyElim w
  have hT : T.Nonempty := by
    obtain ⟨v, hv⟩ := hS₀ne
    obtain ⟨u, hu, -⟩ := Finset.mem_map.1 (hS₀S hv)
    exact ⟨u, hu⟩
  have hS₂ : S.Nonempty := hT.map
  obtain ⟨v₁, hv₁⟩ := hT
  -- the precision `N` of (Δ) at `v₁`, and `n = p (n₀ + m + N)` on `T`
  obtain ⟨N, hN⟩ := IdeleGroup.exists_sUnits_inf_comap_artinSchreierSubgroup_eq p S hS₁ hS₂
    (Finset.mem_map_of_mem ι hv₁)
  set n : FinitePlace K → ℕ := fun v ↦ if v ∈ T then p * (n₀ v + m v + N) else 0
  have hnT : ∀ v ∉ T, n v = 0 := fun v hv ↦ by simp only [n, hv, ↓reduceIte]
  have hnp : n₀ ≤ fun v ↦ n v / p := by
    intro v
    by_cases hv : v ∈ T
    · simp only [n, hv, ↓reduceIte, Nat.mul_div_cancel_left _ hp.pos]
      omega
    · have : n₀ v = 0 := by
        by_contra h
        exact hv (Finset.mem_union_left _ (Finset.mem_union_right _ (hn₀fin.mem_toFinset.2 h)))
      rw [this]
      exact Nat.zero_le _
  have hn := hn₀ _ hnp
  have hnN : N ≤ n v₁ := by
    simp only [n, hv₁, ↓reduceIte]
    nlinarith [hp.one_lt]
  have hΔ := hN n hnN
  have hEH' : IdeleGroup.artinSchreierSubgroup S n p ≤ H' := by
    refine hIm S n fun v hv ↦ ?_
    have hvT : v ∈ T := Finset.mem_union_right _ hv
    refine ⟨Finset.mem_map_of_mem ι hvT, ?_⟩
    simp only [n, hvT, ↓reduceIte]
    nlinarith [hp.one_lt]
  -- the character `χ : J_K → J_K / H' ≃ 𝔽_p`, trivial on `Kˣ E`, is an idèlic symbol `[b, ·)`
  let e : IdeleGroup K ⧸ H' ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hH'p
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  set χ := e.toMonoidHom.comp (QuotientGroup.mk' H')
  have hχ : χ.ker = H' := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  obtain ⟨b, -, hb⟩ := IdeleGroup.exists_artinSchreierSymbol_eq p T ⟨v₁, hv₁⟩ hnT hS hn hΔ χ
    (hχ ▸ sup_le hAH' hEH')
  -- `N_{L/K} C_L ≤ H` for `L = K(℘⁻¹ b)`: `[b, ·)` kills `N_{L/K} J_L`
  set β := SeparableClosure.artinSchreierRoot K p b
  have hβ := SeparableClosure.artinSchreierRoot_pow_sub K p b
  have := finiteDimensional_adjoin_simple_of_pow_sub_eq p hβ
  have := isGalois_adjoin_simple_of_pow_sub_eq p hβ
  have := IsGlobalField.of_finiteDimensional K K⟮β⟯
  refine ⟨K⟮β⟯, inferInstance, ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  have hβ' : AdjoinSimple.gen K β ^ p - AdjoinSimple.gen K β = algebraMap K K⟮β⟯ b :=
    Subtype.ext (by simpa using hβ)
  have h1 : IdeleGroup.norm K K⟮β⟯ y ∈ H' := by
    rw [← hχ, ← hb]
    exact IdeleGroup.range_norm_le_ker_artinSchreierSymbol p hβ' ⟨y, rfl⟩
  rw [IdeleClassGroup.norm, QuotientGroup.map_mk]
  exact h1

omit [IsGlobalField K] in
open CategoryTheory in
/-- **Inflation of a cup class of idèle classes**: for `K ⊆ E ⊆ E'` with `E / K` normal, the
inflation to `Gal(E'/K)` of `a ∪ y`, the image of `y ∈ H²(Gal(E/K), ℤ)` under `ℤ → C_E`,
`m ↦ aᵐ`, is `b ∪ inf(y)` for the image `b ∈ C_{E'}` of `a`: both are `groupCohomology.map` along
the restriction `Gal(E'/K) → Gal(E/K)` of the coefficient map `m ↦ bᵐ ∈ C_{E'}`
(`groupCohomology.map_comp`, `groupCohomology.map_congr`). (NSW (1.5.3) for the cup product with
`H⁰`; the idèle-class form of `groupCohomology.galoisUnitsMap_map_intHomOfInvariant`.) -/
-- blueprint: thm:existence
theorem galoisMap_map_intHomOfInvariant (E E' : Type) [Field E] [Field E'] [Algebra K E]
    [Algebra K E'] [Algebra E E'] [IsScalarTower K E E'] [IsGlobalField E] [IsGlobalField E']
    [Normal K E] [FiniteDimensional E E'] (a : (IdeleClassGroup.galRep K E).ρ.invariants)
    (b : (IdeleClassGroup.galRep K E').ρ.invariants)
    (hab : (b : IdeleClassGroup.galRep K E') = Additive.ofMul (IdeleClassGroup.map E E'
      (Additive.toMul (a : IdeleClassGroup.galRep K E))))
    (y : groupCohomology (Rep.trivial ℤ Gal(E/K) ℤ) 2) :
    (IdeleClassGroup.galoisMap K K E E' 2).hom ((groupCohomology.map (MonoidHom.id _)
      (Rep.intHomOfInvariant _ a) 2).hom y) =
      (groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ b) 2).hom
        ((TateCohomology.hTwoZInduced (groupCohomology.galoisRestrictHom K K E E')).hom y) := by
  have key : groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2 ≫
      IdeleClassGroup.galoisMap K K E E' 2 =
        TateCohomology.hTwoZInduced (groupCohomology.galoisRestrictHom K K E E') ≫
          groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ b) 2 := by
    refine (groupCohomology.map_comp (MonoidHom.id _)
      (groupCohomology.galoisRestrictHom K K E E') _ _ 2).symm.trans
      ((groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl) (LinearMap.ext_ring ?_) 2).trans
        (groupCohomology.map_comp (groupCohomology.galoisRestrictHom K K E E')
          (MonoidHom.id _) _ _ 2))
    -- both coefficient maps send `1 ∈ ℤ` to `b ∈ C_{E'}`
    exact ((congrArg (fun x ↦ Additive.ofMul (IdeleClassGroup.map E E' (Additive.toMul x)))
      (one_smul ℤ (a : IdeleClassGroup.galRep K E))).trans hab.symm).trans (one_smul ℤ _).symm
  exact congrArg (fun f ↦ f.hom y) key

open CategoryTheory TateCohomology in
/-- **Finite global reciprocity in towers**: for finite Galois extensions `E / K` and `E' / K` with
`K ⊆ E ⊆ E'`, the norm residue symbol `(x, E/K)` of `x ∈ C_K` is the image of `(x, E'/K)` under
the restriction `Gal(E'/K)ᵃᵇ → Gal(E/K)ᵃᵇ`. (NSW (3.1.8), Remark 5, for the global class formation
of (8.1.22): `rec_{G/U}` is `rec_{G/V}` followed by `(G/V)ᵃᵇ → (G/U)ᵃᵇ`.)

The characters of `Gal(E/K)` separate the points of `Gal(E/K)ᵃᵇ` (local-cft's
`TateCohomology.eq_of_hOneQModZIsoHom_apply_eq`). On a character `χ` both sides are
`inv_{E/K}(x ∪ δχ)`: by the cup-product formula of finite reciprocity
(`IdeleClassGroup.char_normResidueMulEquiv_eq_inv_cup`) the left side is `inv_{E'/K}(x ∪ δ(inf χ))`,
where `δ(inf χ) = inf(δχ)` (CFT_clean's `TateCohomology.hTwoZIsoHOneQModZ_naturality`),
`x ∪ inf(δχ) = inf(x ∪ δχ)` (`IdeleClassGroup.galoisMap_map_intHomOfInvariant`) and
`inv_{E'/K} ∘ inf = inv_{E/K}` (`IdeleClassGroup.inv_inf`, NSW (8.1.21)). (The global analogue of
`LocalField.map_galoisRestrictHom_normResidueMulEquiv`.) -/
-- blueprint: thm:existence
theorem map_galoisRestrictHom_normResidueMulEquiv (E E' : Type) [Field E] [Field E']
    [Algebra K E] [Algebra K E'] [Algebra E E'] [IsScalarTower K E E'] [IsGlobalField E]
    [IsGlobalField E'] [FiniteDimensional K E] [IsGalois K E] [FiniteDimensional K E']
    [IsGalois K E'] (x : IdeleClassGroup K) :
    Group.Abelianization.map (groupCohomology.galoisRestrictHom K K E E')
        (IdeleClassGroup.normResidueMulEquiv E' (QuotientGroup.mk x)) =
      IdeleClassGroup.normResidueMulEquiv E (QuotientGroup.mk x) := by
  have : FiniteDimensional E E' := FiniteDimensional.right K E E'
  -- `x`, read in `C_E^{Gal(E/K)}` and in `C_{E'}^{Gal(E'/K)}`
  set a := (IdeleClassGroup.galRepInvariantsEquiv K E).symm (Additive.ofMul x)
  set b := (IdeleClassGroup.galRepInvariantsEquiv K E').symm (Additive.ofMul x)
  have hab : (b : IdeleClassGroup.galRep K E') = Additive.ofMul (IdeleClassGroup.map E E'
      (Additive.toMul (a : IdeleClassGroup.galRep K E))) :=
    congrArg Additive.ofMul (DFunLike.congr_fun (IdeleClassGroup.map_comp K E (M := E')) x).symm
  refine Additive.ofMul.injective (eq_of_hOneQModZIsoHom_apply_eq fun χ ↦ ?_)
  -- `χ`, read on `Gal(E'/K)ᵃᵇ` through the restriction, is its inflation `inf χ`
  have hres := congrArg (fun f ↦ f.hom χ (Additive.ofMul
    (IdeleClassGroup.normResidueMulEquiv E' (QuotientGroup.mk x))))
    (hOneQModZIsoHom_naturality (groupCohomology.galoisRestrictHom K K E E'))
  -- `inf(δχ) = δ(inf χ)`
  have hδ : (hTwoZIsoHOneQModZ Gal(E/K)).inv ≫
      hTwoZInduced (groupCohomology.galoisRestrictHom K K E E') =
      hOneQZInduced (groupCohomology.galoisRestrictHom K K E E') ≫
        (hTwoZIsoHOneQModZ Gal(E'/K)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (hTwoZIsoHOneQModZ_naturality _).symm
  have hδχ : (hTwoZInduced (groupCohomology.galoisRestrictHom K K E E')).hom
      ((hTwoZIsoHOneQModZ Gal(E/K)).inv.hom χ) =
      (hTwoZIsoHOneQModZ Gal(E'/K)).inv.hom
        ((hOneQZInduced (groupCohomology.galoisRestrictHom K K E E')).hom χ) :=
    congrArg (fun f ↦ f.hom χ) hδ
  -- the cup-product formula for `E' / K` and `E / K`, inflation of the cup class, `inv ∘ inf = inv`
  refine hres.trans ((IdeleClassGroup.char_normResidueMulEquiv_eq_inv_cup E' x b rfl _).trans ?_)
  rw [IdeleClassGroup.char_normResidueMulEquiv_eq_inv_cup E x a rfl χ,
    ← IdeleClassGroup.inv_inf K E E', galoisMap_map_intHomOfInvariant K E E' a b hab, hδχ]
  rfl

/-- **Norm groups of abelian subextensions through finite reciprocity**: for `M / K` finite Galois
and an abelian subextension `F ⊆ M`, `x ∈ C_K` is a norm from `C_F` iff its symbol `(x, M/K)` lies
in the image of `Gal(M/F)` in `Gal(M/K)ᵃᵇ`. Indeed `x ∈ N_{F/K} C_F` iff `(x, F/K) = 1`
(`IdeleClassGroup.normResidueMulEquiv` is injective), iff `(x, M/K)` maps to `1` in `Gal(F/K)ᵃᵇ`
(`IdeleClassGroup.map_galoisRestrictHom_normResidueMulEquiv`); as `Gal(F/K)` is abelian, the
kernel of `Gal(M/K)ᵃᵇ → Gal(F/K)ᵃᵇ` is the image of the kernel `Gal(M/F)` of
`Gal(M/K) → Gal(F/K)` (Mathlib's `Group.Abelianization.ker_map`,
`IntermediateField.restrictNormalHom_ker`). (Proof of NSW (8.1.24), not in NSW: the subgroups of
`C_K` containing `N_{M/K} C_M` correspond to the subgroups of `Gal(M/K)ᵃᵇ`.) -/
-- blueprint: thm:existence
theorem mem_range_norm_iff_normResidueMulEquiv_mem (M : Type) [Field M] [Algebra K M]
    [IsGlobalField M] [FiniteDimensional K M] [IsGalois K M] (F : IntermediateField K M)
    [IsAbelianGalois K F] (x : IdeleClassGroup K) :
    haveI := IsGlobalField.of_finiteDimensional K F
    x ∈ (IdeleClassGroup.norm K F).range ↔
      IdeleClassGroup.normResidueMulEquiv M (QuotientGroup.mk x) ∈
        F.fixingSubgroup.map Group.Abelianization.of := by
  have := IsGlobalField.of_finiteDimensional K F
  -- `Gal(M/K)ᵃᵇ → Gal(F/K)ᵃᵇ` has kernel the image of `Gal(M/F)`, `Gal(F/K)` being abelian
  have hker : (Group.Abelianization.map (groupCohomology.galoisRestrictHom K K F M)).ker =
      F.fixingSubgroup.map Group.Abelianization.of := by
    rw [Group.Abelianization.ker_map, commutator_eq_bot, MonoidHom.comap_bot]
    congr 1
    ext σ
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
      IntermediateField.restrictNormalHom_ker]
    rfl
  refine (QuotientGroup.eq_one_iff (N := (IdeleClassGroup.norm K F).range) x).symm.trans ?_
  rw [← MulEquiv.map_eq_one_iff (IdeleClassGroup.normResidueMulEquiv (K := K) F),
    ← map_galoisRestrictHom_normResidueMulEquiv K F M, ← MonoidHom.mem_ker, hker]

/-- **The existence theorem below a Galois extension**: for `M / K` finite Galois, every subgroup
`H ≤ C_K` containing `N_{M/K} C_M` is the norm group of an abelian subextension `F ⊆ M`. Under
`C_K / N_{M/K} C_M ≃ Gal(M/K)ᵃᵇ` (`IdeleClassGroup.normResidueMulEquiv`), `H` corresponds to a
subgroup `Q` of `Gal(M/K)ᵃᵇ`; its preimage `Hg ≤ Gal(M/K)` contains the commutator subgroup, so it
is normal, and `F = M^{Hg}` is Galois over `K` with `Gal(M/F) = Hg` (Mathlib's
`IntermediateField.fixingSubgroup_fixedField`) and abelian: the restrictions to `F` of `σ τ` and
`τ σ` agree, `σ τ (τ σ)⁻¹` lying in `Hg`. As the image of `Hg` in `Gal(M/K)ᵃᵇ` is `Q`,
`x ∈ N_{F/K} C_F` iff `(x, M/K) ∈ Q` (`mem_range_norm_iff_normResidueMulEquiv_mem`), iff `x ∈ H`,
`H` containing `N_{M/K} C_M`. (Proof of NSW (8.1.24), not in NSW.) -/
-- blueprint: thm:existence
theorem exists_range_norm_eq_of_range_norm_le (M : Type) [Field M] [Algebra K M]
    [IsGlobalField M] [FiniteDimensional K M] [IsGalois K M] (H : Subgroup (IdeleClassGroup K))
    (hMH : (IdeleClassGroup.norm K M).range ≤ H) :
    ∃ (F : IntermediateField K M) (_ : IsAbelianGalois K F),
      haveI := IsGlobalField.of_finiteDimensional K F
      (IdeleClassGroup.norm K F).range = H := by
  set N := (IdeleClassGroup.norm K M).range
  -- `Q`: the image of `H` in `Gal(M/K)ᵃᵇ ≃ C_K / N_{M/K} C_M`; `Hg`: its preimage in `Gal(M/K)`
  set Q : Subgroup (Group.Abelianization Gal(M/K)) :=
    (H.map (QuotientGroup.mk' N)).map (IdeleClassGroup.normResidueMulEquiv (K := K) M).toMonoidHom
  set Hg := Q.comap Group.Abelianization.of with hHg
  have : Hg.Normal := Subgroup.Normal.of_commutator_le _
    ((Group.Abelianization.ker_of Gal(M/K)).symm.le.trans (Subgroup.ker_le_comap _ _))
  -- `F = M^{Hg}` is abelian over `K`
  set F := IntermediateField.fixedField Hg
  have hfix : F.fixingSubgroup = Hg := IntermediateField.fixingSubgroup_fixedField Hg
  have : IsGalois K F := IsGalois.of_fixedField_normal_subgroup Hg
  have : IsMulCommutative Gal(F/K) := .of_comm fun σ τ ↦ by
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := F) M σ
    obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := F) M τ
    rw [← map_mul, ← map_mul, ← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker,
      IntermediateField.restrictNormalHom_ker, hfix]
    rw [hHg, Subgroup.mem_comap]
    rw [map_mul, map_inv, map_mul, map_mul, mul_comm (Group.Abelianization.of σ), mul_inv_cancel]
    exact one_mem Q
  have : IsAbelianGalois K F := { }
  refine ⟨F, inferInstance, ?_⟩
  have := IsGlobalField.of_finiteDimensional K F
  -- `x ∈ N_{F/K} C_F` iff `(x, M/K) ∈ Q`, iff `x ∈ H`
  ext x
  rw [mem_range_norm_iff_normResidueMulEquiv_mem K M F x, hfix,
    Subgroup.map_comap_eq_self_of_surjective (Group.Abelianization.surjective_of _),
    Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, ← QuotientGroup.mk'_apply,
    ← Subgroup.mem_comap, QuotientGroup.comap_map_mk', sup_eq_right.2 hMH]

/-- **Isomorphic extensions have the same norm group**: for `L ≃ₐ[K] L'`,
`N_{L/K} C_L = N_{L'/K} C_{L'}` (`IdeleClassGroup.range_norm_le_of_algHom` both ways). (Not in
NSW; bookkeeping.) -/
-- blueprint: thm:existence
theorem range_norm_eq_of_algEquiv {L L' : Type} [Field L] [Field L'] [Algebra K L] [Algebra K L']
    [IsGlobalField L] [IsGlobalField L'] [FiniteDimensional K L] [FiniteDimensional K L']
    (e : L ≃ₐ[K] L') :
    (IdeleClassGroup.norm K L).range = (IdeleClassGroup.norm K L').range :=
  le_antisymm (IdeleClassGroup.range_norm_le_of_algHom e.symm.toAlgHom)
    (IdeleClassGroup.range_norm_le_of_algHom e.toAlgHom)

/-- **The existence theorem**: every open subgroup of finite index of `C_K` is the norm group
`N_{L/K} C_L` of a finite abelian extension `L ⊆ Kˢᵉᵖ`. (NSW (8.1.24); proof not in NSW.)

`H` contains a norm group `N_{L/K} C_L`, `L ⊆ Kˢᵉᵖ` finite: by the reduction to prime index
(`containsNormSubgroup_of_forall_index_prime`) it suffices that, over every finite `K' ⊆ Kˢᵉᵖ`, an
open subgroup of prime index `p` contains one, which is the Kummer step
(`containsNormSubgroup_of_index_prime_of_hasEnoughRootsOfUnity`) if `p ≠ char K`, `μ_p ⊆ K'`
being given, and the Artin–Schreier step (`containsNormSubgroup_of_index_eq_charP`) if
`p = char K`. Then `N_{M/K} C_M ≤ N_{L/K} C_L ≤ H` for a finite Galois `M ⊆ Kˢᵉᵖ`
(`IdeleClassGroup.exists_isGalois_range_norm_le`), so `H` is the norm group of an abelian
subextension `F ⊆ M` (`exists_range_norm_eq_of_range_norm_le`, by finite reciprocity for `M / K`),
read as a subfield of `Kˢᵉᵖ` (Mathlib's `IntermediateField.lift`; `range_norm_eq_of_algEquiv`). -/
-- blueprint: thm:existence
theorem exists_range_norm_eq (H : Subgroup (IdeleClassGroup K))
    (hH : IsOpen (H : Set (IdeleClassGroup K))) (hfin : H.FiniteIndex) :
    ∃ (L : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K L),
      IsAbelianGalois K L ∧
        haveI := IsGlobalField.of_finiteDimensional K L
        (IdeleClassGroup.norm K L).range = H := by
  -- `H` contains a norm group: the reduction to prime index, with the Kummer and Artin–Schreier
  -- steps at the prime indices
  obtain ⟨L, _, hLH⟩ := containsNormSubgroup_of_forall_index_prime K
    (fun K' _ _ p _ hμ H' hH' hp ↦ by
      by_cases hpK : (p : K) = 0
      · have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hpK
        have : CharP K' p := charP_of_injective_algebraMap (algebraMap K K').injective p
        exact containsNormSubgroup_of_index_eq_charP K' p H' hH' hp
      · have := hμ hpK
        refine containsNormSubgroup_of_index_prime_of_hasEnoughRootsOfUnity K' p ?_ H' hH' hp
        rw [← map_natCast (algebraMap K K')]
        exact (map_ne_zero _).2 hpK)
    H hH hfin
  have := IsGlobalField.of_finiteDimensional K L
  -- so does the norm group of a finite Galois `M ⊆ Kˢᵉᵖ`, and `H` is the norm group of an abelian
  -- `F ⊆ M`
  obtain ⟨M, _, _, hML⟩ := IdeleClassGroup.exists_isGalois_range_norm_le K L
  have := IsGlobalField.of_finiteDimensional K M
  obtain ⟨F, _, hF⟩ := exists_range_norm_eq_of_range_norm_le K M H (hML.trans hLH)
  -- `F`, read in `Kˢᵉᵖ`
  let e := IntermediateField.liftAlgEquiv F
  have : FiniteDimensional K (IntermediateField.lift F) := e.toLinearEquiv.finiteDimensional
  refine ⟨IntermediateField.lift F, inferInstance, IsAbelianGalois.of_algHom e.symm.toAlgHom, ?_⟩
  have := IsGlobalField.of_finiteDimensional K F
  have := IsGlobalField.of_finiteDimensional K (IntermediateField.lift F)
  rw [← hF]
  exact (range_norm_eq_of_algEquiv K e).symm

/-- **Norm groups of abelian subextensions reverse inclusions**: for `M / K` finite Galois and
abelian subextensions `F₁, F₂ ⊆ M`, `N_{F₂/K} C_{F₂} ≤ N_{F₁/K} C_{F₁}` implies `F₁ ≤ F₂`. For
`g ∈ Gal(M/F₂)` write `of g = (x, M/K)` (`IdeleClassGroup.normResidueMulEquiv` is onto): `x` is a
norm from `F₂` (`mem_range_norm_iff_normResidueMulEquiv_mem`), hence from `F₁`, so `of g` lies in
the image of `Gal(M/F₁)`, which contains the commutator subgroup of `Gal(M/K)` (`F₁ / K` is
abelian): `g ∈ Gal(M/F₁)`. So `Gal(M/F₂) ≤ Gal(M/F₁)`, and `F₁ ≤ F₂` by the Galois correspondence
(Mathlib's `IsGalois.fixedField_fixingSubgroup`). (Proof of NSW (8.1.24), not in NSW: the
bijection `L ↦ N_{L/K} C_L` is inclusion-reversing.) -/
-- blueprint: thm:existence
theorem le_of_range_norm_le (M : Type) [Field M] [Algebra K M] [IsGlobalField M]
    [FiniteDimensional K M] [IsGalois K M] {F₁ F₂ : IntermediateField K M} [IsAbelianGalois K F₁]
    [IsAbelianGalois K F₂]
    (h : haveI := IsGlobalField.of_finiteDimensional K F₁
      haveI := IsGlobalField.of_finiteDimensional K F₂
      (IdeleClassGroup.norm K F₂).range ≤ (IdeleClassGroup.norm K F₁).range) :
    F₁ ≤ F₂ := by
  have := IsGlobalField.of_finiteDimensional K F₁
  have := IsGlobalField.of_finiteDimensional K F₂
  -- `Gal(M/F₁)` contains the commutator subgroup of `Gal(M/K)`, `F₁` being abelian
  have hc : commutator Gal(M/K) ≤ F₁.fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker, commutator_def, Subgroup.commutator_le]
    intro σ _ τ _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm' _ _
  -- `Gal(M/F₂) ≤ Gal(M/F₁)`: for `g ∈ Gal(M/F₂)`, `of g = (x, M/K)` with `x` a norm from `F₂`,
  -- hence from `F₁`
  have hfix : F₂.fixingSubgroup ≤ F₁.fixingSubgroup := by
    intro g hg
    obtain ⟨y, hy⟩ := (IdeleClassGroup.normResidueMulEquiv (K := K) M).surjective
      (Group.Abelianization.of g)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    have hx₂ : x ∈ (IdeleClassGroup.norm K F₂).range := by
      rw [mem_range_norm_iff_normResidueMulEquiv_mem K M, hy]
      exact Subgroup.mem_map_of_mem _ hg
    have hx₁ := h hx₂
    rw [mem_range_norm_iff_normResidueMulEquiv_mem K M, hy, ← Subgroup.mem_comap,
      Subgroup.comap_map_eq, Group.Abelianization.ker_of, sup_eq_left.2 hc] at hx₁
    exact hx₁
  -- the Galois correspondence in `M`
  rw [← IsGalois.fixedField_fixingSubgroup F₂]
  exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).2 hfix

/-- **Norm groups of abelian extensions reverse inclusions**: for finite abelian `L₁, L₂ ⊆ Kˢᵉᵖ`,
`N_{L₂/K} C_{L₂} ≤ N_{L₁/K} C_{L₁}` iff `L₁ ≤ L₂`. (NSW (8.1.24): the bijection
`L ↦ N_{L/K} C_L` is inclusion-reversing; proof not in NSW.) `⇐` is the transitivity of the norm
(`IdeleClassGroup.range_norm_le_of_algHom`); `⇒` is `le_of_range_norm_le` in the compositum
`M = L₁ L₂`, finite Galois over `K`, with `L₁` and `L₂` read as subextensions of `M` (Mathlib's
`IntermediateField.restrict`; the same norm groups, `range_norm_eq_of_algEquiv`). -/
-- blueprint: thm:existence
theorem range_norm_le_range_norm_iff (L₁ L₂ : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L₁] [FiniteDimensional K L₂] [IsAbelianGalois K L₁]
    [IsAbelianGalois K L₂] :
    haveI := IsGlobalField.of_finiteDimensional K L₁
    haveI := IsGlobalField.of_finiteDimensional K L₂
    (IdeleClassGroup.norm K L₂).range ≤ (IdeleClassGroup.norm K L₁).range ↔ L₁ ≤ L₂ := by
  have := IsGlobalField.of_finiteDimensional K L₁
  have := IsGlobalField.of_finiteDimensional K L₂
  refine ⟨fun hle ↦ ?_, fun h ↦
    IdeleClassGroup.range_norm_le_of_algHom (IntermediateField.inclusion h)⟩
  -- `L₁, L₂`, read inside the compositum `L₁ L₂`, finite Galois over `K`
  have h₁ : L₁ ≤ L₁ ⊔ L₂ := le_sup_left
  have h₂ : L₂ ≤ L₁ ⊔ L₂ := le_sup_right
  have := IsGlobalField.of_finiteDimensional K ↥(L₁ ⊔ L₂)
  have : IsAbelianGalois K (IntermediateField.restrict h₁) :=
    IsAbelianGalois.of_algHom (IntermediateField.restrictAlgEquiv h₁).symm.toAlgHom
  have : IsAbelianGalois K (IntermediateField.restrict h₂) :=
    IsAbelianGalois.of_algHom (IntermediateField.restrictAlgEquiv h₂).symm.toAlgHom
  have := IsGlobalField.of_finiteDimensional K (IntermediateField.restrict h₁)
  have := IsGlobalField.of_finiteDimensional K (IntermediateField.restrict h₂)
  have h := le_of_range_norm_le K ↥(L₁ ⊔ L₂)
    ((range_norm_eq_of_algEquiv K (IntermediateField.restrictAlgEquiv h₂)).ge.trans
      (hle.trans (range_norm_eq_of_algEquiv K (IntermediateField.restrictAlgEquiv h₁)).le))
  calc L₁ = IntermediateField.lift (IntermediateField.restrict h₁) :=
        (IntermediateField.lift_restrict h₁).symm
    _ ≤ IntermediateField.lift (IntermediateField.restrict h₂) := IntermediateField.map_mono _ h
    _ = L₂ := IntermediateField.lift_restrict h₂

/-- **The existence theorem**, as an order isomorphism: `L ↦ N_{L/K} C_L` is an inclusion-reversing
bijection from the finite abelian extensions of `K` inside `Kˢᵉᵖ` onto the open subgroups of finite
index of `C_K`. (NSW (8.1.24).)

Norm groups are open of finite index (`IdeleClassGroup.isOpen_range_norm`,
`IdeleClassGroup.finiteIndex_range_norm`); every open subgroup of finite index is one
(`exists_range_norm_eq`); and `L ↦ N_{L/K} C_L` reverses inclusions both ways
(`range_norm_le_range_norm_iff`), so it is injective. -/
-- blueprint: thm:existence
def normGroupOrderIso :
    {L : IntermediateField K (SeparableClosure K) // FiniteDimensional K L ∧ IsAbelianGalois K L} ≃o
      {H : Subgroup (IdeleClassGroup K) //
        IsOpen (H : Set (IdeleClassGroup K)) ∧ H.FiniteIndex}ᵒᵈ where
  toEquiv := Equiv.ofBijective
    (fun L =>
      haveI := L.property.1
      haveI := IsGlobalField.of_finiteDimensional K L.val
      OrderDual.toDual ⟨(IdeleClassGroup.norm K L.val).range,
        IdeleClassGroup.isOpen_range_norm K L.val, IdeleClassGroup.finiteIndex_range_norm K L.val⟩)
    ⟨fun L₁ L₂ h ↦ by
      have := L₁.property.1
      have := L₂.property.1
      have := L₁.property.2
      have := L₂.property.2
      have hN := congrArg Subtype.val (OrderDual.toDual.injective h)
      exact Subtype.ext (le_antisymm ((range_norm_le_range_norm_iff K _ _).1 hN.ge)
        ((range_norm_le_range_norm_iff K _ _).1 hN.le)),
    fun H ↦ by
      obtain ⟨L, hL, hab, hN⟩ := exists_range_norm_eq K (OrderDual.ofDual H).val
        (OrderDual.ofDual H).property.1 (OrderDual.ofDual H).property.2
      exact ⟨⟨L, hL, hab⟩, congrArg OrderDual.toDual (Subtype.ext hN)⟩⟩
  map_rel_iff' {L₁ L₂} := by
    have := L₁.property.1
    have := L₂.property.1
    have := L₁.property.2
    have := L₂.property.2
    exact (range_norm_le_range_norm_iff K _ _).trans Subtype.coe_le_coe

end IdeleClassGroup

/-- In a compact Hausdorff topological group, the **connected component of `1` is the intersection
of the open subgroups**: it is the intersection of the clopen neighbourhoods of `1` (Mathlib's
`connectedComponent_eq_iInter_isClopen`), each of which contains an open subgroup
(`IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one`), and an open subgroup is clopen.
(NSW (1.1.9)(i), there for locally compact groups and with a reference for the proof; stated in the
namespace Mathlib would use.) -/
-- blueprint: thm:norm-group-connected-component
theorem _root_.IsTopologicalGroup.connectedComponent_one_eq_iInter_openSubgroup {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    connectedComponent (1 : G) = ⋂ H : OpenSubgroup G, (H : Set G) := by
  refine Set.Subset.antisymm (Set.subset_iInter fun H ↦
    H.isClopen.connectedComponent_subset H.one_mem) ?_
  rw [connectedComponent_eq_iInter_isClopen]
  refine Set.subset_iInter fun W ↦ ?_
  obtain ⟨H, hH⟩ :=
    IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one W.property.1 W.property.2
  exact (Set.iInter_subset _ H).trans hH

/-- **Splitting off a compact kernel.** Let `f : G →ₜ* A` be a continuous homomorphism from a
commutative Hausdorff topological group, with a continuous homomorphic section `s` and compact
kernel `N` (any subgroup with `x ∈ N ↔ f x = 1`). If every element of `A` lying in all open
subgroups of finite index of `A` lies in the connected component of `1`, then so does every element
`x` of `G` lying in all open subgroups of finite index of `G`.

Write `x = r(x) s(f x)` with `r(x) = x s(f x)⁻¹ ∈ N`, the first component of
`G ≅ N × A` (`ContinuousMulEquiv.kerProdOfRightInverse`). The preimage in `G` of an open subgroup
of `N` (of finite index, `N` being compact) under the continuous surjection `r`, and that of an open
subgroup of finite index of `A` under `f`, are open of finite index; so `r(x)` lies in every open
subgroup of `N`, hence in its connected component of `1`
(`IsTopologicalGroup.connectedComponent_one_eq_iInter_openSubgroup`), and `f(x)` in that of `A`.
Their images in `G` lie in the connected component of `1`, a subgroup. (The argument of NSW
(8.2.1)(ii) for `C_k ≅ C_k^0 × ℝ_{>0}`, without the quotient `C_k / D_k`; not in NSW in this
generality, stated in the namespace Mathlib would use.) -/
-- blueprint: thm:norm-group-connected-component
theorem _root_.ContinuousMonoidHom.mem_connectedComponent_one_of_rightInverse {G A : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Group A]
    [TopologicalSpace A] (f : G →ₜ* A) (s : A →ₜ* G) (hs : Function.RightInverse s f)
    (N : Subgroup G) (hN : ∀ x, x ∈ N ↔ f x = 1) [CompactSpace N]
    (hA : ∀ a : A, (∀ H : Subgroup A, IsOpen (H : Set A) → H.FiniteIndex → a ∈ H) →
      a ∈ connectedComponent (1 : A))
    {x : G} (hx : ∀ H : Subgroup G, IsOpen (H : Set G) → H.FiniteIndex → x ∈ H) :
    x ∈ connectedComponent (1 : G) := by
  set e := ContinuousMulEquiv.kerProdOfRightInverse f s hs N hN
  -- `r : G → N`, `y ↦ y s(f y)⁻¹`, the first component of `e`: continuous and surjective
  let r : G →* N := (MonoidHom.fst N A).comp (e : G →* N × A)
  have hr : Continuous r := continuous_fst.comp e.continuous
  have hrs : Function.Surjective r := fun n ↦ ⟨n, by
    simp [r, e, ContinuousMulEquiv.kerProdOfRightInverse_apply_coe]⟩
  have hfs : Function.Surjective (f : G →* A) := hs.surjective
  -- `r(x)` lies in every open subgroup `V` of the compact `N`: `r⁻¹ V` is open of finite index
  have h1 : r x ∈ connectedComponent (1 : N) := by
    rw [IsTopologicalGroup.connectedComponent_one_eq_iInter_openSubgroup, Set.mem_iInter]
    intro V
    have : (V : Subgroup N).FiniteIndex :=
      have := Subgroup.quotient_finite_of_isOpen (V : Subgroup N) V.isOpen
      Subgroup.finiteIndex_of_finite_quotient
    exact hx ((V : Subgroup N).comap r) (V.isOpen.preimage hr)
      ⟨by rw [Subgroup.index_comap_of_surjective _ hrs]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  -- `f(x)` lies in every open subgroup of finite index of `A`
  have h2 : f x ∈ connectedComponent (1 : A) := hA _ fun H hHo hHf ↦
    hx (H.comap (f : G →* A)) (hHo.preimage (map_continuous f))
      ⟨by rw [Subgroup.index_comap_of_surjective _ hfs]; exact hHf.index_ne_zero⟩
  -- `x = r(x) s(f x)`, a product of two elements of the connected component of `1`
  have hr1 : (r x : G) = x * (s (f x))⁻¹ :=
    ContinuousMulEquiv.coe_fst_kerProdOfRightInverse f s hs N hN x
  have hx' : x = (r x : G) * s (f x) := by rw [hr1, inv_mul_cancel_right]
  rw [hx']
  refine mul_mem_connectedComponent_one ?_ ?_
  · simpa using continuous_subtypeVal.image_connectedComponent_subset (1 : N) ⟨r x, h1, rfl⟩
  · simpa using (map_continuous s).image_connectedComponent_subset (1 : A) ⟨f x, h2, rfl⟩

open scoped NNReal in
/-- **`|α| = q^{-deg α}`**: for a global function field `K` (characteristic `p`) with constant field
of order `q` (`constantFieldCard K`), the absolute value of an idèle is `q` to the power minus its
degree. `K` has no archimedean place (`NumberField.InfinitePlace.isEmpty_of_charP`), and at a
finite place `|α_v|_v = q^{-v(α_v) deg v}` (`FinitePlace.normalizedAbs_eq_constantFieldCard_zpow`),
so `|α| = ∏_v q^{-v(α_v) deg v} = q^{-∑_v v(α_v) deg v}` (`finprod_zpow_eq_zpow_finsum`). (NSW
VIII §1, before (8.1.26): `|α| = q^{-deg(α)}`.) -/
-- blueprint: thm:norm-group-connected-component
theorem IdeleGroup.coe_absValue_eq_zpow_neg_degree (p : ℕ) [Fact p.Prime] [CharP K p]
    (α : IdeleGroup K) :
    (IdeleGroup.absValue K α : ℝ≥0) =
      (constantFieldCard K : ℝ≥0) ^ (-Multiplicative.toAdd (IdeleGroup.degree K α)) := by
  have := NumberField.InfinitePlace.isEmpty_of_charP K p
  obtain ⟨k, -, hq⟩ := exists_constantFieldCard_eq_pow K p
  have hq0 : (constantFieldCard K : ℝ≥0) ≠ 0 := by
    rw [hq]
    exact_mod_cast pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  -- `|α_v|_v = (q⁻¹) ^ (v(α_v) deg v)`, read in `ℝ≥0ˣ`
  have hv (v : FinitePlace K) :
      Place.normalizedAbs (Sum.inl v) ((α : AdeleRing K) (Sum.inl v)) =
        (((Units.mk0 _ hq0)⁻¹ ^ (v.ord (IdeleGroup.component K (Sum.inl v) α) * v.degree) :
          ℝ≥0ˣ) : ℝ≥0) := by
    refine (FinitePlace.normalizedAbs_eq_constantFieldCard_zpow p v
      (IdeleGroup.component K (Sum.inl v) α)).trans ?_
    rw [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_zpow']
  have hc : ((∏ᶠ v : FinitePlace K, (Units.mk0 _ hq0)⁻¹ ^
      (v.ord (IdeleGroup.component K (Sum.inl v) α) * v.degree) : ℝ≥0ˣ) : ℝ≥0) =
      ∏ᶠ v : FinitePlace K, (((Units.mk0 _ hq0)⁻¹ ^
        (v.ord (IdeleGroup.component K (Sum.inl v) α) * v.degree) : ℝ≥0ˣ) : ℝ≥0) :=
    (Units.coeHom ℝ≥0).map_finprod_of_injective Units.val_injective _
  -- `|α| = ∏_v |α_v|_v`, a product over the finite places
  refine (finprod_sum_type (α := FinitePlace K) (β := NumberField.InfinitePlace K)
    (IdeleGroup.hasFiniteMulSupport_normalizedAbs α)).trans ?_
  rw [finprod_of_isEmpty (α := NumberField.InfinitePlace K), mul_one, finprod_congr hv, ← hc,
    finprod_zpow_eq_zpow_finsum _ (IdeleGroup.hasFiniteSupport_ord_mul_degree α),
    ← IdeleGroup.toAdd_degree_apply, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
    Units.val_mk0, inv_zpow']

open scoped NNReal in
/-- The **degree of idèles of a global function field is continuous** (locally constant): it is `0`
on the open neighbourhood `q⁻¹ < |β| < q` of `1`, as `|β| = q^{-deg β}`
(`IdeleGroup.coe_absValue_eq_zpow_neg_degree`) and `q > 1`, and a homomorphism of topological
groups continuous at `1` is continuous. (NSW VIII §1, before (8.1.26): `0 → C_k^0 → C_k → ℤ → 0`
is an exact sequence of topological groups.) -/
-- blueprint: thm:norm-group-connected-component
theorem IdeleGroup.continuous_degree (p : ℕ) [Fact p.Prime] [CharP K p] :
    Continuous (IdeleGroup.degree K) := by
  obtain ⟨k, hk, hq⟩ := exists_constantFieldCard_eq_pow K p
  have hq1 : (1 : ℝ≥0) < constantFieldCard K := by
    exact_mod_cast hq ▸ Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
  -- the open neighbourhood `W = {q⁻¹ < |β| < q}` of `1`, on which the degree is `0`
  set W : Set (IdeleGroup K) := (fun β ↦ (IdeleGroup.absValue K β : ℝ≥0)) ⁻¹'
    Set.Ioo (constantFieldCard K : ℝ≥0)⁻¹ (constantFieldCard K)
  have hW : IsOpen W := isOpen_Ioo.preimage (Units.continuous_val.comp
    (map_continuous (IdeleGroup.absValue K)))
  have h1 : (1 : IdeleGroup K) ∈ W :=
    ⟨by simpa using inv_lt_one_of_one_lt₀ hq1, by simpa using hq1⟩
  have hdeg (β : IdeleGroup K) (hβ : β ∈ W) : IdeleGroup.degree K β = 1 := by
    obtain ⟨h₁, h₂⟩ := hβ
    dsimp only at h₁ h₂
    rw [IdeleGroup.coe_absValue_eq_zpow_neg_degree K p, ← zpow_neg_one,
      zpow_lt_zpow_iff_right₀ hq1] at h₁
    rw [IdeleGroup.coe_absValue_eq_zpow_neg_degree K p] at h₂
    nth_rw 2 [← zpow_one (constantFieldCard K : ℝ≥0)] at h₂
    rw [zpow_lt_zpow_iff_right₀ hq1] at h₂
    have h0 : Multiplicative.toAdd (IdeleGroup.degree K β) = 0 := by omega
    rw [← ofAdd_toAdd (IdeleGroup.degree K β), h0, ofAdd_zero]
  exact continuous_of_continuousAt_one (IdeleGroup.degree K)
    ((continuousAt_const : ContinuousAt (fun _ : IdeleGroup K ↦ (1 : Multiplicative ℤ)) 1).congr
      (Filter.eventuallyEq_of_mem (hW.mem_nhds h1) fun β hβ ↦ (hdeg β hβ).symm))

/-- The **degree** `deg : C_K →ₜ* ℤ` of idèle classes of a global function field (characteristic
`p`), induced by `IdeleGroup.degree`, which is trivial on `Kˣ` (`IdeleGroup.degree_unitEmbedding`,
the product formula); it is continuous, `C_K` carrying the quotient topology
(`IdeleGroup.continuous_degree`). (NSW VIII §1, before (8.1.26): the degree map `deg : C_k → ℤ`,
`deg(α mod kˣ) = ∑_𝔭 v_𝔭(α_𝔭) [κ(𝔭) : κ]`.) -/
-- blueprint: thm:norm-group-connected-component
def IdeleClassGroup.degree (p : ℕ) [Fact p.Prime] [CharP K p] :
    IdeleClassGroup K →ₜ* Multiplicative ℤ where
  toMonoidHom := QuotientGroup.lift _ (IdeleGroup.degree K) (by
    rintro _ ⟨x, rfl⟩
    exact IdeleGroup.degree_unitEmbedding K p x)
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (IdeleGroup.continuous_degree K p)

/-- The degree of the class of an idèle `α` is `deg α`. -/
-- blueprint: thm:norm-group-connected-component
@[simp]
theorem IdeleClassGroup.degree_mk (p : ℕ) [Fact p.Prime] [CharP K p] (α : IdeleGroup K) :
    IdeleClassGroup.degree K p α = IdeleGroup.degree K α :=
  rfl

variable {K} in
open scoped NNReal in
/-- For a global function field, **`C_K^0` is the kernel of the degree**: `|x| = q^{-deg x}`
(`IdeleGroup.coe_absValue_eq_zpow_neg_degree`) with `q > 1`. (NSW VIII §1, before (8.1.26):
`0 → C_k^0 → C_k → ℤ → 0` is exact.) -/
-- blueprint: thm:norm-group-connected-component
theorem IdeleClassGroup.mem_absValueOne_iff_degree_eq_one (p : ℕ) [Fact p.Prime] [CharP K p]
    {x : IdeleClassGroup K} :
    x ∈ IdeleClassGroup.absValueOne K ↔ IdeleClassGroup.degree K p x = 1 := by
  obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨k, hk, hq⟩ := exists_constantFieldCard_eq_pow K p
  have hq1 : (1 : ℝ≥0) < constantFieldCard K := by
    exact_mod_cast hq ▸ Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
  rw [IdeleClassGroup.mem_absValueOne_iff, IdeleClassGroup.absValue_mk,
    IdeleClassGroup.degree_mk, ← Units.val_eq_one, IdeleGroup.coe_absValue_eq_zpow_neg_degree K p,
    zpow_eq_one_iff_right₀ zero_le hq1.ne', neg_eq_zero]
  exact ⟨fun h ↦ by rw [← ofAdd_toAdd (IdeleGroup.degree K α), h, ofAdd_zero],
    fun h ↦ by rw [h, toAdd_one]⟩

/-- **The connected component `D_K` of `1` is the intersection of the open subgroups of finite
index of `C_K`.** (NSW (8.2.1)(ii) for number fields; for function fields NSW VIII §1, before
(8.1.26): the intersection is trivial, as is `D_K`, NSW VIII §2.)

An open subgroup is clopen, so it contains `D_K`. Conversely, `C_K` splits off the compact group
`C_K^0` (`IdeleClassGroup.compactSpace_absValueOne`) along a continuous homomorphism with a
continuous section, and `ContinuousMonoidHom.mem_connectedComponent_one_of_rightInverse` applies:
for a number field, the absolute value `|·| : C_K → ℝ_{>0}`, with its section at an infinite
place (`IdeleClassGroup.absValueSection`, NSW VIII §2), `ℝ_{>0}` being connected
(`NNReal.instConnectedSpaceUnits`); for a function field, the degree `deg : C_K → ℤ`
(`IdeleClassGroup.degree`) with kernel `C_K^0` (`IdeleClassGroup.mem_absValueOne_iff_degree_eq_one`)
and the section `n ↦ πⁿ` for the class `π` of an idèle of degree `1` (F. K. Schmidt,
`IdeleClassGroup.degree_surjective`), the subgroups `(|n| + 1) ℤ` of finite index of `ℤ`
separating `n ≠ 0` from `0`. Deviation from NSW's proof of (ii), which applies (1.1.9)(i) to the
compact totally disconnected group `C_k / D_k = C_k^0 / D_k^0`: the argument runs in `C_K^0`
itself, without the quotient by `D_K`, and for function fields it does not use `D_K = 1`. -/
-- blueprint: thm:norm-group-connected-component
theorem IdeleClassGroup.connectedComponent_one_eq_iInter_finiteIndex :
    connectedComponent (1 : IdeleClassGroup K) =
      ⋂ (H : Subgroup (IdeleClassGroup K)) (_ : IsOpen (H : Set (IdeleClassGroup K)))
        (_ : H.FiniteIndex), (H : Set (IdeleClassGroup K)) := by
  refine Set.Subset.antisymm (Set.subset_iInter₂ fun H hH ↦ Set.subset_iInter fun _ ↦
    IsClopen.connectedComponent_subset ⟨H.isClosed_of_isOpen hH, hH⟩ H.one_mem) fun x hx ↦ ?_
  simp only [Set.mem_iInter, SetLike.mem_coe] at hx
  have := IdeleClassGroup.compactSpace_absValueOne K
  obtain h | ⟨p, hp, _, _⟩ := IsGlobalField.out (K := K)
  · -- a number field: `C_K ≅ C_K^0 × ℝ_{>0}`, `ℝ_{>0}` connected
    exact ContinuousMonoidHom.mem_connectedComponent_one_of_rightInverse
      (IdeleClassGroup.absValue K) (IdeleClassGroup.absValueSection K (Classical.arbitrary _))
      (IdeleClassGroup.absValue_absValueSection K _) _ (IdeleClassGroup.mem_absValueOne_iff K)
      (fun a _ ↦ by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial) hx
  · -- a function field: `C_K ≅ C_K^0 × ℤ` by the degree
    have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) K).injective p
    obtain ⟨α, hα⟩ := IdeleClassGroup.degree_surjective K p (Multiplicative.ofAdd 1)
    let s : Multiplicative ℤ →ₜ* IdeleClassGroup K :=
      { toMonoidHom := zpowersHom (IdeleClassGroup K) (QuotientGroup.mk α)
        continuous_toFun := continuous_of_discreteTopology }
    have hs : Function.RightInverse s (IdeleClassGroup.degree K p) := fun n ↦
      (map_zpow (IdeleClassGroup.degree K p) (QuotientGroup.mk α) (Multiplicative.toAdd n)).trans
        (by rw [IdeleClassGroup.degree_mk, hα, ← Int.ofAdd_mul, one_mul, ofAdd_toAdd])
    refine ContinuousMonoidHom.mem_connectedComponent_one_of_rightInverse
      (IdeleClassGroup.degree K p) s hs _
      (fun _ ↦ IdeleClassGroup.mem_absValueOne_iff_degree_eq_one p) (fun a ha ↦ ?_) hx
    -- `a ∈ ℤ` lies in the subgroup `m ℤ` of finite index for `m = |a| + 1`, so `a = 0`
    have h := ha (AddMonoidHom.toMultiplicative
      (Int.castAddHom (ZMod ((Multiplicative.toAdd a).natAbs + 1)))).ker (isOpen_discrete _)
      (Subgroup.finiteIndex_ker _)
    rw [MonoidHom.mem_ker, AddMonoidHom.toMultiplicative_apply_apply, ofAdd_eq_one,
      Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    rw [← ofAdd_toAdd a, Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
      (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _), ofAdd_zero]
    exact mem_connectedComponent

/-- **Universal norms and the connected component**: `⋂_L N_{L/K} C_L = D_K`, the connected
component of `1` in `C_K` (trivial for function fields). (NSW (8.2.1)(ii), (iii).)

NSW's proof of (iii): by the existence theorem (`IdeleClassGroup.exists_range_norm_eq`, NSW
(8.1.24)) every open subgroup of finite index of `C_K` is the norm group of a finite abelian, hence
Galois, extension `L ⊆ Kˢᵉᵖ`, and the norm group of a finite Galois `L ⊆ Kˢᵉᵖ` is open of finite
index (`IdeleClassGroup.isOpen_range_norm`, `IdeleClassGroup.finiteIndex_range_norm`). So
`⋂_L N_{L/K} C_L` is the intersection of the open subgroups of finite index, which is `D_K`
(`IdeleClassGroup.connectedComponent_one_eq_iInter_finiteIndex`, NSW (8.2.1)(ii)). -/
-- blueprint: thm:norm-group-connected-component
theorem universalNormSubgroup_eq_connectedComponent :
    (universalNormSubgroup K : Set (IdeleClassGroup K)) = connectedComponent 1 := by
  rw [IdeleClassGroup.connectedComponent_one_eq_iInter_finiteIndex]
  ext x
  simp only [SetLike.mem_coe, universalNormSubgroup, Subgroup.mem_iInf, Set.mem_iInter]
  refine ⟨fun hx H hH hfin ↦ ?_, fun hx L hL hgal ↦ ?_⟩
  · obtain ⟨L, hL, hab, hN⟩ := IdeleClassGroup.exists_range_norm_eq K H hH hfin
    rw [← hN]
    exact hx L hL hab.toIsGalois
  · have := IsGlobalField.of_finiteDimensional K L
    exact hx _ (IdeleClassGroup.isOpen_range_norm K L) (IdeleClassGroup.finiteIndex_range_norm K L)

open ContinuousCohomology in
/-- **The Artin map on a finite layer**: for an open normal `U ⊴ G_K`, the image of `artinMap K x`
in `(G_K/U)ᵃᵇ` is `1` iff `x ∈ N_{F_U/K} C_{F_U}`. That image is CFT_clean's finite-layer
reciprocity map `ClassFieldTheory.recLayerHom` at `x` (the `U`-coordinate of the cone
`G_Kᵃᵇ → lim_U (G_K/U)ᵃᵇ`, `ClassFieldTheory.toAbelianizedLimit_recMul`), whose kernel is the
group `N_{G_K/U} C^U` of the norms from the layer (`ClassFieldTheory.recLayerHom_eq_zero_iff`),
the idèlic norm group of the fixed field `F_U` (`SeparableClosure.mem_normImage_ideleClassRep_iff`).
(NSW (8.1.23) and III §1, Remark 5 after (3.1.8): `rec` is assembled from the finite layers
`C_k / N_{K|k} C_K ≅ G(K|k)ᵃᵇ`; the global analogue of local-cft's
`LocalField.abelianizedProj_localReciprocityMap_eq_one_iff`.) -/
-- blueprint: thm:artin-map-injective-mod-D
theorem abelianizedProj_artinMap_eq_one_iff (U : OpenNormalSubgroup Gal(SeparableClosure K/K))
    (x : IdeleClassGroup K) :
    profiniteAbelianization.abelianizedProj _ U (artinMap K x) = 1 ↔
      x ∈ (IdeleClassGroup.norm K
        (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)))).range := by
  rw [artinMap_apply, ← profiniteAbelianization.toAbelianizedLimit_val_apply,
    toAbelianizedLimit_recMul, recToLimit_apply_val, toMul_eq_one, recLayerHom_eq_zero_iff,
    SeparableClosure.mem_normImage_ideleClassRep_iff, AddEquiv.apply_symm_apply, toMul_ofMul]

open ContinuousCohomology in
/-- **The Artin map is continuous.** `G_Kᵃᵇ` is homeomorphic to the projective limit
`lim_U (G_K/U)ᵃᵇ` of its finite layers over the open normal `U ⊴ G_K` (CFT_clean's cone map
`toAbelianizedLimit`, a continuous bijection from a compact space onto a Hausdorff one), so it
suffices that each coordinate `x ↦ (artinMap K x mod U)` is continuous. It is a homomorphism into
a finite discrete group whose kernel is the norm group `N_{F_U/K} C_{F_U}`
(`abelianizedProj_artinMap_eq_one_iff`), open in `C_K` (`IdeleClassGroup.isOpen_range_norm`), so
it is locally constant. (NSW (8.1.25), (8.1.26): `( , k)` enters exact sequences of topological
groups; the norm groups are open by NSW (8.1.24).) -/
-- blueprint: thm:artin-map-injective-mod-D
theorem continuous_artinMap : Continuous (artinMap K) := by
  let G := Gal(SeparableClosure K/K)
  -- `Gᵃᵇ ≅ lim_U (G/U)ᵃᵇ` as topological spaces
  let h : profiniteAbelianization G ≃ₜ
      ProfiniteGrp.limit (profiniteAbelianization.abelianizedDiagram G) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
      ⟨profiniteAbelianization.toAbelianizedLimit_injective G,
        profiniteAbelianization.toAbelianizedLimit_surjective G⟩)
      (profiniteAbelianization.toAbelianizedLimit_continuous G)
  rw [← h.comp_continuous_iff]
  refine continuous_induced_rng.2 (continuous_pi fun U ↦ IsLocallyConstant.continuous ?_)
  -- the `U`-coordinate is constant on the cosets of the open subgroup `N_{F_U/K} C_{F_U}`
  have := SeparableClosure.finiteDimensional_fixedField K U.toOpenSubgroup
  have := SeparableClosure.isGalois_fixedField K U
  set N := (IdeleClassGroup.norm K (IntermediateField.fixedField (U : Subgroup G))).range
  have hN : IsOpen (N : Set (IdeleClassGroup K)) := IdeleClassGroup.isOpen_range_norm K _
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  filter_upwards [(hN.preimage (continuous_const_mul x⁻¹)).mem_nhds
    (by rw [Set.mem_preimage, inv_mul_cancel]; exact N.one_mem)] with y hy
  have hy' : profiniteAbelianization.abelianizedProj G U (artinMap K (x⁻¹ * y)) = 1 :=
    (abelianizedProj_artinMap_eq_one_iff K U _).2 hy
  -- the `U`-coordinate of `h (artinMap K y)` is `artinMap K y mod U`
  have hxy : profiniteAbelianization.abelianizedProj G U (artinMap K y) =
      profiniteAbelianization.abelianizedProj G U (artinMap K x) := by
    rw [← mul_inv_cancel_left x y, map_mul, map_mul, hy', mul_one]
  exact hxy

open scoped NNReal in
/-- For a number field, `0 → D_K → C_K → G_Kᵃᵇ → 0` is exact: the Artin map is surjective. (NSW
(8.1.25), (8.2.2).)

NSW's proof of (8.1.25): `C_K` and `C_K^0` have the same image under the reciprocity map, which is
all of `G_Kᵃᵇ` since `C_K^0` is compact and the image of `C_K` is dense. The section
`s : ℝ_{>0} → C_K` of the absolute value at an infinite place (`IdeleClassGroup.absValueSection`)
is continuous, so `artinMap ∘ s` (`continuous_artinMap`) has connected range
(`NNReal.instConnectedSpaceUnits`) through `1` in the totally disconnected `G_Kᵃᵇ`, hence trivial
(NSW: "`ℝ_+ˣ` has no nontrivial finite quotient"). Every `x ∈ C_K` is `(x s(|x|)⁻¹) s(|x|)` with
`x s(|x|)⁻¹ ∈ C_K^0` (`IdeleClassGroup.absValue_absValueSection`), so the range of the Artin map
is the image of the compact `C_K^0` (`IdeleClassGroup.compactSpace_absValueOne`), compact, hence
closed in the Hausdorff `G_Kᵃᵇ`; it is dense (`denseRange_artinMap`), so it is everything. The
kernel half of the exact sequence is `artinMap_eq_one_iff` with
`universalNormSubgroup_eq_connectedComponent` (NSW (8.2.2)). -/
-- blueprint: thm:artin-map-injective-mod-D
theorem surjective_artinMap_of_charZero [CharZero K] : Function.Surjective (artinMap K) := by
  have := numberField_of_charZero K
  let w : NumberField.InfinitePlace K := Classical.arbitrary _
  -- `artinMap ∘ s` is trivial: its range is connected, through `1`, in the totally disconnected
  -- `G_Kᵃᵇ`
  have hs (r : ℝ≥0ˣ) : artinMap K (IdeleClassGroup.absValueSection K w r) = 1 :=
    (isPreconnected_range ((continuous_artinMap K).comp
      (map_continuous (IdeleClassGroup.absValueSection K w)))).subsingleton ⟨r, rfl⟩
        ⟨1, by rw [Function.comp_apply, map_one, map_one]⟩
  -- so the range of the Artin map is the image of `C_K^0`: `x = (x s(|x|)⁻¹) s(|x|)`
  have hrange : Set.range (artinMap K) =
      Set.range fun x : IdeleClassGroup.absValueOne K ↦ artinMap K x := by
    refine Set.Subset.antisymm ?_ (Set.range_comp_subset_range Subtype.val (artinMap K))
    rintro _ ⟨x, rfl⟩
    set y := IdeleClassGroup.absValueSection K w (IdeleClassGroup.absValue K x)
    have hy : x * y⁻¹ ∈ IdeleClassGroup.absValueOne K := by
      rw [IdeleClassGroup.mem_absValueOne_iff, map_mul, map_inv,
        IdeleClassGroup.absValue_absValueSection, mul_inv_cancel]
    exact ⟨⟨_, hy⟩, (map_mul (artinMap K) x y⁻¹).trans (by rw [map_inv, hs, inv_one, mul_one])⟩
  -- the image of the compact `C_K^0` is closed, and it is dense
  have := IdeleClassGroup.compactSpace_absValueOne K
  have hc : IsClosed (Set.range (artinMap K)) := by
    rw [hrange]
    exact (isCompact_range ((continuous_artinMap K).comp continuous_subtypeVal)).isClosed
  rw [← Set.range_eq_univ, ← hc.closure_eq, (denseRange_artinMap K).closure_range]

/-- **The units of a field with a valuative topology form a nonarchimedean group**: a neighbourhood
of `1` in `Fˣ` (whose topology is induced by `F`, inversion being continuous) contains a ball
`{u | v(u - 1) < γ}` (`IsValuativeTopology.hasBasis_nhds'`), and for `δ = min γ 1` the ball
`{u | v(u - 1) < δ}` is an open subgroup, its elements having `v(u) = 1`. (Not in NSW; standard:
for a nonarchimedean local field these are the groups of principal units of level `m`. Stated in
the namespace Mathlib would use.) -/
-- blueprint: thm:artin-map-injective-mod-D
instance _root_.IsValuativeTopology.instNonarchimedeanGroupUnits {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsValuativeTopology F] : NonarchimedeanGroup Fˣ where
  is_nonarchimedean U hU := by
    -- `U` contains the units in a ball `{x | v(x - 1) < γ}` of `F`
    rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, Filter.mem_comap, Units.val_one] at hU
    obtain ⟨s, hs, hsU⟩ := hU
    obtain ⟨γ, hγ, hγs⟩ := (IsValuativeTopology.hasBasis_nhds' (1 : F)).mem_iff.1 hs
    set v := ValuativeRel.valuation F
    -- the open subgroup `{u | v(u - 1) < δ}`, `δ = min γ 1`
    set δ := min γ 1
    have hδ : 0 < δ := lt_min (pos_iff_ne_zero.2 hγ) zero_lt_one
    -- an element `u` with `v(u - 1) < δ ≤ 1` has `v(u) = 1`
    have hv1 {u : F} (hu : v (u - 1) < δ) : v u = 1 := by
      have := v.map_add_eq_of_lt_left (hu.trans_le ((min_le_right γ 1).trans_eq (map_one v).symm))
      rwa [add_sub_cancel, map_one] at this
    have hopen : IsOpen {x : F | v (x - 1) < δ} := by
      refine isOpen_iff_mem_nhds.2 fun x hx ↦ (IsValuativeTopology.hasBasis_nhds' x).mem_iff.2
        ⟨δ, hδ.ne', fun y hy ↦ ?_⟩
      rw [Set.mem_ofPred_eq, ← sub_add_sub_cancel y x 1]
      exact v.map_add_lt hy hx
    refine ⟨{ carrier := {u : Fˣ | v ((u : F) - 1) < δ}
              mul_mem' := fun {a b} (ha : v ((a : F) - 1) < δ) (hb : v ((b : F) - 1) < δ) ↦ ?_
              one_mem' := ?_
              inv_mem' := fun {a} (ha : v ((a : F) - 1) < δ) ↦ ?_
              isOpen' := hopen.preimage Units.continuous_val },
      fun u (hu : v ((u : F) - 1) < δ) ↦ hsU (hγs (hu.trans_le (min_le_left _ _)))⟩
    · -- `ab - 1 = a (b - 1) + (a - 1)`
      have : ((a * b : Fˣ) : F) - 1 = a * ((b : F) - 1) + ((a : F) - 1) := by
        rw [Units.val_mul]
        ring
      rw [Set.mem_ofPred_eq, this]
      refine v.map_add_lt ?_ ha
      rwa [map_mul, hv1 ha, one_mul]
    · rw [Set.mem_ofPred_eq, Units.val_one, sub_self, map_zero]
      exact hδ
    · -- `a⁻¹ - 1 = -((a - 1) a⁻¹)`
      have : ((a⁻¹ : Fˣ) : F) - 1 = -(((a : F) - 1) * (a⁻¹ : Fˣ)) := by
        rw [sub_mul, Units.mul_inv, one_mul, neg_sub]
      rwa [Set.mem_ofPred_eq, this, v.map_neg, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hv1 ha,
        inv_one, mul_one]

open Filter in
open scoped RestrictedProduct in
/-- **A restricted product of nonarchimedean groups along open subgroups is nonarchimedean**: a
neighbourhood of `1` in `Πʳ i, [G i, B i]` contains a box `∏_{i ∈ I} t_i × ∏_{i ∉ I} B_i` of the
product topology of `∏_i B_i` (Mathlib's `RestrictedProduct.nhds_eq_map_structureMap`, the `B_i`
being open), and for open subgroups `V_i ⊆ t_i` of the `G_i` the elements `x` with `x_i ∈ B_i` for
every `i` and `x_i ∈ V_i` for `i ∈ I` form an open subgroup inside the box. (NSW (1.1.12): the
`∏_{j ∈ J} U_j × ∏_{i ∉ J} Y_i`, `U_j` running over a basis of neighbourhoods of `1` of `X_j`, form
a basis of neighbourhoods of `1` of `∏'(X_i, Y_i)`; for open subgroups `U_j` they are open
subgroups. Stated in the namespace Mathlib would use.) -/
-- blueprint: thm:artin-map-injective-mod-D
@[to_additive /-- A restricted product of nonarchimedean additive groups along open subgroups is
nonarchimedean. -/]
instance _root_.RestrictedProduct.instNonarchimedeanGroup {ι : Type*} {G : ι → Type*}
    [Π i, Group (G i)] [Π i, TopologicalSpace (G i)] [∀ i, NonarchimedeanGroup (G i)]
    {B : Π i, Subgroup (G i)} [hB : Fact (∀ i, IsOpen (B i : Set (G i)))] :
    NonarchimedeanGroup (Πʳ i, [G i, B i]) where
  is_nonarchimedean U hU := by
    -- `U` contains a box `∏_{i ∈ I} t_i × ∏_{i ∉ I} B_i` of the product topology
    have h1 : (1 : Πʳ i, [G i, B i]) = RestrictedProduct.structureMap G
        (fun i ↦ (B i : Set (G i))) cofinite (fun i ↦ ⟨1, (B i).one_mem⟩) := rfl
    rw [h1, RestrictedProduct.nhds_eq_map_structureMap hB.out, Filter.mem_map, nhds_pi,
      Filter.mem_pi'] at hU
    obtain ⟨I, t, ht, hIt⟩ := hU
    -- open subgroups `V_i ⊆ t_i` of the factors
    have hV (i : ι) : ∃ V : OpenSubgroup (G i), (V : Set (G i)) ⊆ Subtype.val '' t i :=
      NonarchimedeanGroup.is_nonarchimedean _
        ((hB.out i).isOpenEmbedding_subtypeVal.image_mem_nhds.2 (ht i))
    choose V hV using hV
    -- the subgroup of the `x` with `x_i ∈ B_i` for every `i` and `x_i ∈ V_i` for `i ∈ I`
    let W : Subgroup (Πʳ i, [G i, B i]) :=
      (⨅ i, (B i).comap (RestrictedProduct.evalMonoidHom G i)) ⊓
        ⨅ i ∈ I, (V i : Subgroup (G i)).comap (RestrictedProduct.evalMonoidHom G i)
    have hW : IsOpen (W : Set (Πʳ i, [G i, B i])) := by
      simp only [W, Subgroup.coe_inf, Subgroup.coe_iInf, Subgroup.coe_comap]
      refine IsOpen.inter ?_ (isOpen_biInter_finset fun i _ ↦
        (V i).isOpen.preimage (RestrictedProduct.continuous_eval i))
      have : (⋂ i, RestrictedProduct.evalMonoidHom G i ⁻¹' (B i : Set (G i))) =
          {f : Πʳ i, [G i, B i] | ∀ i, f.val i ∈ (B i : Set (G i))} := by
        ext f
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
        rfl
      rw [this]
      exact RestrictedProduct.isOpen_forall_mem hB.out
    refine ⟨⟨W, hW⟩, fun x hx ↦ ?_⟩
    obtain ⟨hx₁, hx₂⟩ := Subgroup.mem_inf.1 hx
    -- `x` is the image of the family of its components, which lies in the box
    let y : Π i, (B i : Set (G i)) := fun i ↦ ⟨x i, Subgroup.mem_iInf.1 hx₁ i⟩
    have hy : y ∈ (I : Set ι).pi t := fun i hi ↦ by
      obtain ⟨z, hz, hzx⟩ := hV i (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hx₂ i) hi)
      exact (Subtype.ext hzx.symm : y i = z) ▸ hz
    exact hIt hy

/-- **A quotient of a nonarchimedean group is nonarchimedean**: the quotient map `G → G ⧸ N` is
continuous and open, so a neighbourhood of `1` in `G ⧸ N` contains the image of an open subgroup
of `G`, an open subgroup of `G ⧸ N`. (Not in NSW; standard. Stated in the namespace Mathlib would
use.) -/
-- blueprint: thm:artin-map-injective-mod-D
@[to_additive /-- A quotient of a nonarchimedean additive group is nonarchimedean. -/]
instance _root_.QuotientGroup.instNonarchimedeanGroup {G : Type*} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] (N : Subgroup G) [N.Normal] : NonarchimedeanGroup (G ⧸ N) where
  is_nonarchimedean U hU := by
    obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean _
      (QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds (QuotientGroup.mk_one N ▸ hU))
    exact ⟨⟨(V : Subgroup G).map (QuotientGroup.mk' N), QuotientGroup.isOpenMap_coe _ V.isOpen⟩,
      Set.image_subset_iff.2 hV⟩

omit [IsGlobalField K] in
/-- **The idèle group of a global function field is a nonarchimedean group**: every neighbourhood
of `1` in `J_K` contains an open subgroup. All places of `K` are finite
(`NumberField.InfinitePlace.isEmpty_of_charP`), where `K_vˣ` is nonarchimedean
(`IsValuativeTopology.instNonarchimedeanGroupUnits`), and `J_K` is the restricted product of the
`K_vˣ` along the open subgroups `𝒪_vˣ` (`IdeleGroup.homeomorphRestrictedProduct`), nonarchimedean
by `RestrictedProduct.instNonarchimedeanGroup`. (NSW VIII §1, before (8.1.26): for a function
field `I_k` is totally disconnected.) -/
-- blueprint: thm:artin-map-injective-mod-D
theorem IdeleGroup.nonarchimedeanGroup_of_charP (p : ℕ) [Fact p.Prime] [CharP K p] :
    NonarchimedeanGroup (IdeleGroup K) := by
  have := NumberField.InfinitePlace.isEmpty_of_charP K p
  -- every place is finite, where `K_vˣ` is nonarchimedean
  have (v : Place K) : NonarchimedeanGroup (v.completion)ˣ := by
    rcases v with v | w
    · exact (inferInstance : NonarchimedeanGroup (v.completion)ˣ)
    · exact isEmptyElim w
  have : Fact (∀ v : Place K,
      IsOpen ((Submonoid.ofClass v.integers).units : Set (v.completion)ˣ)) :=
    ⟨fun v ↦ Submonoid.isOpen_units (Place.isOpen_integers.out v)⟩
  exact NonarchimedeanGroup.nonarchimedean_of_emb
    (IdeleGroup.homeomorphRestrictedProduct K).symm.toMulEquiv.toMonoidHom
    (IdeleGroup.homeomorphRestrictedProduct K).symm.isOpenEmbedding

/-- **The idèle class group of a global function field is totally disconnected**: `J_K`, hence its
quotient `C_K = J_K / Kˣ`, is a nonarchimedean group (`IdeleGroup.nonarchimedeanGroup_of_charP`,
`QuotientGroup.instNonarchimedeanGroup`), and `C_K` is Hausdorff (`IdeleClassGroup.instT2Space`),
so it is totally separated (Mathlib's `NonarchimedeanGroup.instTotallySeparated`). (NSW VIII §1,
before (8.1.26), and VIII §2: for a function field `I_k`, and hence `C_k`, is totally
disconnected, so that `D_k = 1`. Deviation from NSW, which deduces the total disconnectedness of
`C_k` from that of `I_k` by (1.1.9)(iii): the open subgroups of `I_k` form a basis of
neighbourhoods of `1`, and so do their images in `C_k`.) -/
-- blueprint: thm:artin-map-injective-mod-D
theorem IdeleClassGroup.totallyDisconnectedSpace_of_charP (p : ℕ) [Fact p.Prime] [CharP K p] :
    TotallyDisconnectedSpace (IdeleClassGroup K) :=
  have := IdeleGroup.nonarchimedeanGroup_of_charP (K := K) p
  inferInstance

/-- For a global function field, the Artin map `C_K → G_Kᵃᵇ` is injective. (NSW (8.1.26).)

NSW's proof: the kernel of the Artin map is the group of universal norms (`artinMap_eq_one_iff`,
NSW (8.1.23)), which is the intersection of the open subgroups of finite index of `C_K` by the
existence theorem, i.e. the connected component `D_K` of `1`
(`universalNormSubgroup_eq_connectedComponent`, NSW (8.2.1)(ii), (iii)), and `D_K = 1` as `C_K`
is totally disconnected (`IdeleClassGroup.totallyDisconnectedSpace_of_charP`). -/
-- blueprint: thm:artin-map-injective-mod-D
theorem injective_artinMap_of_charP (p : ℕ) [Fact p.Prime] [CharP K p] :
    Function.Injective (artinMap K) := by
  have := IdeleClassGroup.totallyDisconnectedSpace_of_charP K p
  refine (injective_iff_map_eq_one (artinMap K)).2 fun x hx ↦ ?_
  have h : x ∈ connectedComponent (1 : IdeleClassGroup K) := by
    rw [← universalNormSubgroup_eq_connectedComponent]
    exact (artinMap_eq_one_iff K x).1 hx
  rwa [connectedComponent_eq_singleton, Set.mem_singleton_iff] at h

end IsGlobalField
