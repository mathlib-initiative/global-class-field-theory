/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.FirstInequality.Basic
public import GlobalClassFieldTheory.SecondInequality.LocalIndices
public import GlobalClassFieldTheory.Foundations.WeakApproximation

import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

/-!
# Chevalley's algebraic proof of the second inequality (Kummer case)

Let `p ≠ char K` be prime with `μ_p ⊆ K`, and `S ⊇ S_∞` a finite nonempty set of places containing
the places above `p` with `J_K = Kˣ J_{K,S}`, `s = #S`. The full Kummer extension
`T = K((K_Sˣ)^{1/p})` has degree `p^s`. For `L ⊆ T` cyclic of degree `p`, Chevalley's choice of
`s - 1` auxiliary places `S'` (split in `L`, with Frobenius elements a basis of `Gal(T/L)`, obtained
from the fact that Frobenius elements generate abelian Galois groups rather than from Čebotarev)
and the subgroup `D = ∏_S K_vˣᵖ × ∏_{S'} K_vˣ × ∏ 𝒪_vˣ` give
`[C_K : N_{L/K} C_L] ≤ [J_K : Kˣ D] = p^{2s} / p^{2s-1} = p`.

## Main definitions

* `IsGlobalField.IsChevalleySet`: the standing hypotheses on `S`.
* `IsGlobalField.chevalleyField`: `T = K((K_Sˣ)^{1/p})`.
* `IsGlobalField.IsChevalleyPlaces`: the properties of Chevalley's auxiliary places `S'`.
* `IsGlobalField.IdeleGroup.chevalleySubgroup`: `E_S = ∏_S K_vˣᵖ × ∏_{v ∉ S} 𝒪_vˣ`.
* `IsGlobalField.IdeleGroup.chevalleyCoreSubgroup`: `D`.

## Main statements

* `IsGlobalField.closure_frobenius_eq_top`: Frobenius elements generate abelian Galois groups.
* `LocalField.isOpen_range_units_map_norm` (with `LocalField.norm_mem_integer_iff`),
  `NumberField.InfinitePlace.isOpen_range_unitsMap_norm`,
  `IsGlobalField.Place.isOpen_range_unitsMap_norm`: local norm groups are open.
* `IsGlobalField.IdeleClassGroup.range_norm_eq_top_of_forall_notMem`: local norms outside a finite
  set of places give `N_{E/L} C_E = C_L`.
* `IsGlobalField.FinitePlace.localDegree_comap_eq_one_of_frobenius_mem_fixingSubgroup`: a place
  whose Frobenius fixes a subextension splits in it; through
  `IsGlobalField.Place.localDegree_comap_eq_one_of_forall_algEquiv_apply_eq`: a place whose local
  Galois group fixes a subextension splits in it.
* `Algebra.range_unitsMap_norm_eq_top_of_finrank_eq_one` (in degree one every unit is a norm),
  `IsGlobalField.Place.isOpenEmbedding_unitsVal` (`K_vˣ` is an open subspace of `K_v`).
* `AddSubgroup.index_range_nsmul_eq_pow_finrank_mul_card_ker`,
  `Subgroup.index_range_powMonoidHom_eq_pow_finrank_mul_card_ker`: `[M : nM] = n ^ rank M · #M[n]`
  for a finitely generated abelian group `M`.
* `IsGlobalField.index_range_powMonoidHom_sUnits`: `[K_Sˣ : K_Sˣⁿ] = n ^ #S` if `μ_n ⊆ K`; and
  `IsGlobalField.index_range_powMonoidHom_subgroupOf_sUnits_sup`: `[K_Sˣ Kˣⁿ : Kˣⁿ] = n ^ #S`.
* `IsGlobalField.finrank_chevalleyField`, `IsGlobalField.exists_chevalley_places`.
* `IsGlobalField.exists_finset_closure_frobenius_eq_fixingSubgroup`: Chevalley's places in an
  abelian extension of exponent `p` (the content of `exists_chevalley_places`).
* `Subgroup.exists_finset_card_eq_closure_image_eq`: a generating set of an elementary abelian
  `p`-group of order `p ^ n` contains `n` generators.
* `IsGlobalField.FinitePlace.zpowers_frobenius` (with
  `IsGlobalField.FinitePlace.frobenius_mem_decompositionGroup`): `G_w = ⟨Frob_w⟩` at an unramified
  place; `IsGlobalField.FinitePlace.decompositionGroup_le_fixingSubgroup`,
  `IsGlobalField.FinitePlace.decompositionGroup_eq_bot_of_localDegree_eq`: decomposition groups in
  towers; `IsGlobalField.FinitePlace.ramificationIdx_mul_inertiaDeg`: `e f = [L_w : K_v]`.
* `IsGlobalField.IdeleGroup.relIndex_iInf_comap_component_sIdeles`: for places `T ⊆ S` and
  subgroups `H_v ≤ K_vˣ`, the `S`-idèles with `α_v ∈ H_v` for `v ∈ T` have index
  `∏_{v ∈ T} [K_vˣ : H_v]` in `J_{K,S}`.
* `IsGlobalField.IdeleGroup.index_chevalleySubgroup`, `IsGlobalField.sUnits_inf_chevalleySubgroup`,
  `IsGlobalField.IdeleClassGroup.index_le_of_kummer`, through the index computation
  `IsGlobalField.IdeleClassGroup.index_range_norm_mul_pow_dvd_relIndex`:
  `[C_K : N_{L/K} C_L] · n^{#S}` divides `[J_{K,S} : E]` for a subgroup `E ≤ J_{K,S}` of norms from
  `L` with `K_Sˣ ∩ E = K_Sˣⁿ`; its form without the norms,
  `IsGlobalField.IdeleGroup.index_sup_mul_index_range_powMonoidHom_dvd_relIndex`
  (`[J_K : Kˣ E] · [K_Sˣ : K_Sˣⁿ]` divides `[J_{K,S} : E]`), is shared with the Artin–Schreier case
  (`thm:second-inequality-artin-schreier`).
* `IsGlobalField.IsChevalleySet.mem_range_powMonoidHom`: Chevalley's criterion for global `p`-th
  powers (an `S₁`-unit which is a `p`-th power at `S`, such that every `S`-idèle can be made a
  `p`-th power at `S₁ ∖ S` by an `S`-unit, is a `p`-th power).
* `IsGlobalField.Place.adjoin_algebraMap_eq_top`: `L_w = K_v(α)` for `L = K(α)` and `w ∣ v`.
* `IsGlobalField.Place.finrank_completion_eq_one_of_pow_eq`,
  `IsGlobalField.FinitePlace.isUnramifiedIn_of_pow_eq`: `K(a^{1/n})` is split at the places where
  `a` is an `n`-th power, and unramified at the finite places not above `n` where `a` is a unit;
  with the bookkeeping lemma `IsGlobalField.FinitePlace.unitsMap_algebraMap_mem_units_iff`.
* `IsGlobalField.FinitePlace.isUnramifiedIn_kummerExtension`: `K(Δ^{1/n})` is unramified at the
  finite places not above `n` at which `Δ` consists of units up to `n`-th powers. On the way:
  `LocalField.isUnramified_of_forall_pow_eq_of_adjoin_eq_top` (the unramified Kummer criterion for
  several generators) with `LocalField.isUnramified_of_galResidueHom_injective`,
  `IsGlobalField.Place.adjoin_image_algebraMap_eq_top` (`L_w = K_v(s)` for `L = K(s)`) and the
  bookkeeping lemma `IsGlobalField.FinitePlace.unitsMap_algebraMap_mem_sup_range_powMonoidHom`.
* `IsGlobalField.Place.range_powMonoidHom_le_range_unitsMap_norm`: in a Galois extension of
  exponent dividing `n`, the `n`-th powers of `K_v` are local norms.
* `IsGlobalField.IdeleGroup.chevalleyCoreSubgroup_le_range_norm`,
  `IsGlobalField.exists_mem_sUnits_forall_exists_pow_eq_mul`,
  `IsGlobalField.inf_chevalleyCoreSubgroup_eq_pow`.
* `IsGlobalField.FinitePlace.index_range_powMonoidHom_integerUnits`: `[𝒪_vˣ : 𝒪_vˣⁿ] = #μ_n(K_v)`
  at a finite place `v` not above `n`;
  `IsGlobalField.IsChevalleyPlaces.kummerExtension_le_lift`: the Kummer extension `K(Δ^{1/p})` of a
  group `Δ ≤ K_Sˣ Kˣᵖ` of `p`-th powers at the places of `S'` lies in `L`.
* `IsGlobalField.IdeleClassGroup.index_norm_le_of_isCyclic_prime_of_hasEnoughRootsOfUnity`: the
  second inequality in the Kummer case. On the way: `IsGlobalField.exists_isChevalleySet` (a set
  `S` as in `IsChevalleySet` making a given element an `S`-unit),
  `IsGlobalField.IdeleClassGroup.index_norm_le_of_isChevalleyPlaces` (the inequality for a cyclic
  subextension of `T` of degree `p`) and `IsGlobalField.IdeleClassGroup.range_norm_le_of_algHom`
  (`N_{M/K} C_M ⊆ N_{L/K} C_L` for a `K`-embedding `L → M`).

## Implementation notes

This file formalises the Chevalley part of blueprint chapter `chap:second-inequality` (nodes
`thm:frobenius-generate`, `def:second-inequality-setup`, `thm:chevalley-places`,
`thm:s-ideles-pow-index`, `thm:chevalley-units-intersection`, `thm:kummer-norm-group`,
`thm:chevalley-intersection`, `thm:second-inequality-kummer`; hard node 5). The cyclic subextension
`L` of `T` is an intermediate field of `T / K`, so that `Gal(T/L)` is `L.fixingSubgroup`. The
predicates `IsChevalleySet` and `IsChevalleyPlaces` only bundle hypotheses.

Frobenius elements generate (`thm:frobenius-generate`) by the blueprint's argument, with the cyclic
subextension `E = M^{H'}` of a maximal subgroup `H'` containing the subgroup they generate: the
places outside the finite set `S` of the places in `T`, the infinite places and the ramified places
split completely in `E` (the local Galois group is generated by the Frobenius, local-cft's
`LocalField.IsUnramified.zpowers_frobenius`, which fixes `E`), and weak approximation at `S` makes
every idèle class a norm, the local norm groups being open. At a finite place a norm group has
finite index (local-cft's `LocalField.normResidueMulEquiv`) and meets `𝒪_vˣ` in the compact group
`N(𝒪_wˣ)`; `LocalField.norm_mem_integer_iff` and `LocalField.isOpen_range_units_map_norm` are
dependency-change candidates for local-cft (recorded in `dashboard/upstream-suggestions.md`; nothing
is sorried on them).

The degree `[T : K] = [K_Sˣ Kˣᵖ : Kˣᵖ] = [K_Sˣ : K_Sˣᵖ]` (`Field.finrank_kummerExtension`) is
computed from the `S`-unit theorem by the index formula `[G : Gⁿ] = n ^ rank G · #G[n]` for a
finitely generated abelian group `G` (an upstream suggestion in `dashboard/upstream-suggestions.md`,
`Subgroup.index_range_powMonoidHom_eq_pow_finrank_mul_card_ker`; Mathlib's
`AddSubgroup.index_range_nsmul` is the free case), the `p`-torsion of `K_Sˣ` being `μ_p(K)`.

Chevalley's places (`thm:chevalley-places`) only use that `T / K` is abelian of exponent `p`
(`Field.isAbelianGalois_kummerExtension`) of degree `p ^ s`
(`IsGlobalField.exists_finset_closure_frobenius_eq_fixingSubgroup`). The Frobenius elements
`Frob_w(T/L)` generate `Gal(T/L)` (`closure_frobenius_eq_top`); instead of comparing `Frob_w(T/L)`
with `Frob_w(T/K)`, the decomposition groups are counted: at a place `w` with `v = w|_K` unramified
in `T`, `G_w(T/K) = ⟨Frob_w(T/K)⟩` has order dividing `p`, so if `v` is inert in `L` the
decomposition group of `w` in `Gal(T/L)` is trivial, and if `v` splits in `L` then
`Frob_w(T/L) ∈ G_w(T/K)`, which is generated by the Frobenius of a chosen place over `v` (the
decomposition groups of conjugate places coincide, `Gal(T/K)` being abelian) and lies in `Gal(T/L)`.
A basis of the `𝔽_p`-vector space `Gal(T/L)` among these generators
(`Subgroup.exists_finset_card_eq_closure_image_eq`, an upstream suggestion in
`dashboard/upstream-suggestions.md`) comes from `s - 1` distinct places.

The index `[J_{K,S} : E_S] = p^{2s}` is `∏_{v ∈ S} [K_vˣ : K_vˣᵖ]`
(`IsGlobalField.IdeleGroup.relIndex_iInf_comap_component_sIdeles`: the components at the places of
`S` map `J_{K,S}` onto `∏_{v ∈ S} K_vˣ / K_vˣᵖ` with kernel `E_S`), each factor being
`p² / |p|_v` (`IsGlobalField.Place.index_range_powMonoidHom`, with `#μ_p(K_v) = p`), and
`∏_{v ∈ S} |p|_v = 1` by the product formula, `p` being an `S`-unit. An idèle with prescribed
components at finitely many places is a product of idèles `IdeleGroup.ofCompletion K v x_v`
(`IsGlobalField.IdeleGroup.component_ofCompletion_self`,
`IsGlobalField.IdeleGroup.component_ofCompletion_of_ne`).

`K_Sˣ ∩ E_S = K_Sˣᵖ` follows the blueprint: for `x ∈ K_Sˣ ∩ E_S` not a `p`-th power, the Kummer
extension `M = K(x^{1/p})` (`Field.kummerExtension` of `⟨x⟩ Kˣᵖ`, generated by one root,
`Field.kummerExtension_closure_singleton_sup_eq_adjoin`) is cyclic of degree `p`, and every
`S`-idèle is a norm from `J_M` because its components are local norms
(`IsGlobalField.IdeleGroup.mem_range_norm_iff_forall`), so `N_{M/K} C_M = C_K`, against the first
inequality. The argument is stated once, as Chevalley's criterion
`IsGlobalField.IsChevalleySet.mem_range_powMonoidHom`, for an `S₁`-unit `b` which is a `p`-th power
at the places of `S` and such that every `S`-idèle `β` can be corrected by some `c ∈ K_Sˣ` into a
`p`-th power at the places of `S₁ ∖ S`; there `c β` is a local norm because the local degree
divides `[M : K] = p` (`Place.restrictGal_injective`). `K_Sˣ ∩ E_S = K_Sˣᵖ` is the case `S₁ = S`,
`c = 1`, and Chevalley (c) below the case `S₁ = S ∪ S'`. The local statements are read off
`M_w = K_v(α)` (`Place.adjoin_algebraMap_eq_top`) with the generator form of local-cft's Kummer
tools (node `def:local-kummer`: `IntermediateField.adjoin_simple_eq_bot_iff_mem_range_powMonoidHom`
and `LocalField.isUnramified_iff_of_pow_eq_of_adjoin_eq_top`), which apply to `M_w / K_v` directly;
the forms `LocalField.isUnramified_kummer_iff`, `LocalField.finrank_kummer_eq_one_iff` of node
`thm:kummer-unramified-criterion` concern the Kummer extension inside `K_vˢᵉᵖ` and would need an
identification of it with `M_w`.

`[C_K : N_{T/K} C_T] ≤ p^s` (`IdeleClassGroup.index_le_of_kummer`) follows the blueprint. The
components of `β ∈ E_S` are local norms: at `v ∈ S` by local reciprocity, `Gal(T_w/K_v)` embedding
into `Gal(T/K)`, which has exponent dividing `p`
(`Place.range_powMonoidHom_le_range_unitsMap_norm`); at `v ∉ S` because `v` is unramified in `T`
(`FinitePlace.isUnramifiedIn_kummerExtension`). The latter is read off `T_w / K_v` directly: `T_w`
is generated over `K_v` by the images of the `p`-th roots of the elements of `K_Sˣ Kˣᵖ`
(`Place.adjoin_image_algebraMap_eq_top`), and an automorphism acting trivially on the residue
field fixes each of them (`LocalField.isUnramified_of_forall_pow_eq_of_adjoin_eq_top`, the
several-generator form of local-cft's `LocalField.isUnramified_of_pow_eq_of_adjoin_eq_top`; it and
`LocalField.isUnramified_of_galResidueHom_injective` are local-cft dependency-change candidates).
The index: `[J_K : E_S Kˣ] = [J_{K,S} : J_{K,S} ∩ E_S Kˣ]`, as `J_K = Kˣ J_{K,S}`, which divides
`[J_{K,S} : E_S K_Sˣ] = [J_{K,S} : E_S] / [K_Sˣ : K_Sˣ ∩ E_S] = p^{2s} / p^s`; this count, for any
subgroup `E ≤ J_{K,S}` of norms with `K_Sˣ ∩ E = K_Sˣⁿ`, is
`IdeleClassGroup.index_range_norm_mul_pow_dvd_relIndex`, shared with the Kummer case below.

`D ⊆ N_{L/K} J_L` (`IdeleGroup.chevalleyCoreSubgroup_le_range_norm`) is checked componentwise
(`IsGlobalField.IdeleGroup.mem_range_norm_iff_forall`). At the places of `S'`, split completely in
`L`, the local degree is one. At the other places the local norms are read off the full Kummer
extension `T ⊇ L` rather than off a Kummer generator of `L`: the idèle with component `β_v` at `v`
and `1` elsewhere lies in `E_S ⊆ N_{T/K} J_T` (`IdeleClassGroup.index_le_of_kummer`), and
`N_{T/K} = N_{L/K} ∘ N_{T/L}` (`IsGlobalField.IdeleGroup.norm_norm`).

Chevalley's surjectivity `K_Sˣ ↠ ∏_{v ∈ S'} 𝒪_vˣ/𝒪_vˣᵖ`
(`exists_mem_sUnits_forall_exists_pow_eq_mul`) is a count. The target has order `p^{s-1}`:
`[𝒪_vˣ : 𝒪_vˣᵖ] = #μ_p(K_v) = p` at `v ∈ S'`, which is not above `p`
(`FinitePlace.index_range_powMonoidHom_integerUnits`, local-cft's
`LocalField.index_range_powMonoidHom_integerUnits` at `K_v`). The kernel `B` contains `K_Sˣᵖ`, and
`[B : K_Sˣᵖ] = [B Kˣᵖ : Kˣᵖ] = [K((B Kˣᵖ)^{1/p}) : K] ≤ [L : K] = p`
(`Field.finrank_kummerExtension`), because `K((B Kˣᵖ)^{1/p}) ⊆ L`
(`IsChevalleyPlaces.kummerExtension_le_lift`): the `p`-th roots of local `p`-th powers at
`v ∈ S'` generate extensions split at `v` (`Place.finrank_completion_eq_one_of_pow_eq`), which are
fixed by the decomposition groups, hence by the Frobenius elements generating `Gal(T/L)`. So the
image has order `[K_Sˣ : B] ≥ p^s / p`. Of the Kummer duality of the blueprint's sketch only this
half is used, through the Kummer degree formula rather than the perfect pairing.

Chevalley (c), `Kˣ ∩ D = (K_{S ∪ S'}ˣ)ᵖ` (`inf_chevalleyCoreSubgroup_eq_pow`), is Chevalley's
criterion for `S₁ = S ∪ S'`: an element `b` of `Kˣ ∩ D` is an `S ∪ S'`-unit and a `p`-th power at
the places of `S`, and (b) supplies, for every `S`-idèle `β`, an `S`-unit `c` with `c β_v ∈ 𝒪_vˣᵖ`
at the places `v ∈ S'`, where `b` need not be a unit. So unless `b ∈ Kˣᵖ`, every idèle class would
be a norm from the Kummer extension `K(b^{1/p})`, against the first inequality; the blueprint's
"`M` of degree `1` or `p`, hence `M = K`" becomes a contradiction from `b ∉ Kˣᵖ`.

The second inequality in the Kummer case
(`index_norm_le_of_isCyclic_prime_of_hasEnoughRootsOfUnity`) follows the blueprint. `L = K(α)` with
`αᵖ = a ∈ Kˣ` (Mathlib's `exists_root_adjoin_eq_top_of_isCyclic`); `S = S₀ ∪ S₁`
(`exists_isChevalleySet`), with `S₀` from `IdeleGroup.exists_finset_mul_sIdeles_eq_top` and `S₁` the
finite places at which `p⁻¹`, `a` or `a⁻¹` is not integral. As `L` is an abstract extension of `K`,
it is first moved into `T = chevalleyField K S p` by a `K`-embedding `L → Kˢᵉᵖ` (Mathlib's
`IsSepClosed.lift`), whose image `K(ι α)` lies in `T` because `(ι α)ᵖ = a ∈ K_Sˣ`; the norm groups
of `L` and of its image agree (`IdeleClassGroup.range_norm_le_of_algHom` both ways:
`N_{M/K} = N_{L/K} ∘ N_{M/L}` for `M` an `L`-algebra through the embedding). For the image
`L' ⊆ T` and Chevalley's places `S'` (`exists_chevalley_places`),
`IdeleClassGroup.index_norm_le_of_isChevalleyPlaces` is the blueprint's count, through the index
computation shared with `IdeleClassGroup.index_le_of_kummer`
(`IdeleClassGroup.index_range_norm_mul_pow_dvd_relIndex` for `E = D` and the `2s - 1` places of
`S ∪ S'`: `D` consists of norms by Chevalley (a), its global elements are `(K_{S ∪ S'}ˣ)ᵖ` by
Chevalley (c)): `[C_K : N_{L'/K} C_{L'}] · p^{2s - 1}` divides `[J_{K,S ∪ S'} : D] = p^{2s}`, by
`relIndex_iInf_comap_component_sIdeles` for `S ⊆ S ∪ S'`, the product of the local indices being
that of `index_chevalleySubgroup`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.1); the proof
  is not in NSW; (7.2.11), (7.2.17) and (8.1.24) for the local norm groups

## Tags

second inequality, Chevalley, Kummer theory, Frobenius, `S`-units
-/

@[expose] public noncomputable section

/-! ### Local norm groups are open

The norm group `N(L_wˣ)` of a finite Galois extension of completions is open in `K_vˣ`: at a
finite place it is a subgroup of finite index (local reciprocity) whose intersection with the
compact open group `𝒪_vˣ` is the compact group `N(𝒪_wˣ)`, at an infinite place it is `K_vˣ` or
the positive reals. With weak approximation this turns "local norms almost everywhere" into
"`N C_E = C_L`", the step of `IsGlobalField.closure_frobenius_eq_top`. -/

namespace LocalField

open ValuativeRel

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (L : Type) [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L]

/-- An element of a finite extension `L` of a nonarchimedean local field `K` is integral iff its
norm is: the valuative relation of `L` is `x ≤ᵥ y ↔ N_{L/K}(x) ≤ᵥ N_{L/K}(y)`
(`LocalField.valuativeRel_eq_valuativeRelOfFinite`), so `y ≤ᵥ 1 ↔ N_{L/K}(y) ≤ᵥ 1`. (Not in NSW;
standard. Dependency-change candidate: belongs in local-cft next to
`LocalField.vle_valuativeRelOfFinite_iff`.) -/
-- blueprint: thm:frobenius-generate
theorem norm_mem_integer_iff (y : L) : Algebra.norm K y ∈ 𝒪[K] ↔ y ∈ 𝒪[L] := by
  have h := valuativeRel_eq_valuativeRelOfFinite K L ‹ValuativeRel L› ‹ValuativeExtension K L›
  subst h
  let := valuativeRelOfFinite K L
  rw [Valuation.mem_integer_iff, ← Valuation.vle_one_iff, Valuation.mem_integer_iff,
    ← Valuation.vle_one_iff, vle_valuativeRelOfFinite_iff, map_one]

variable [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- **Norm groups are open**: for a finite Galois extension `L / K` of nonarchimedean local fields,
`N_{L/K}(Lˣ)` is open in `Kˣ`. It has finite index, `Kˣ / N_{L/K}(Lˣ) ≅ Gal(L/K)ᵃᵇ`
(local-cft's `LocalField.normResidueMulEquiv`); its intersection with the open group `𝒪_Kˣ` is
`N_{L/K}(𝒪_Lˣ)` (a unit is integral iff its norm is, `LocalField.norm_mem_integer_iff`), which is
compact (`𝒪_L` is compact and the norm is continuous, `LocalField.continuous_units_map_norm`),
hence closed; a closed subgroup of finite index of `𝒪_Kˣ` is open
(`Subgroup.isOpen_of_isClosed_of_finiteIndex`), so `N_{L/K}(Lˣ)` contains an open neighbourhood
of `1`. (NSW (7.2.11) gives the finite index; the openness, the easy half of the local existence
theorem, is used in NSW (8.1.24). Dependency-change candidate: belongs in local-cft next to
`LocalField.continuous_units_map_norm` and the other half,
`LocalField.exists_range_units_map_norm_le` (an open subgroup of finite index contains a norm
group).) -/
-- blueprint: thm:frobenius-generate
theorem isOpen_range_units_map_norm [IsGalois K L] :
    IsOpen ((Units.map (Algebra.norm K : L →* K)).range : Set Kˣ) := by
  set N := Units.map (Algebra.norm K : L →* K) with hN
  -- `[Kˣ : N(Lˣ)] = #Gal(L/K)ᵃᵇ` is finite (local reciprocity)
  have : Finite (Kˣ ⧸ N.range) := Finite.of_equiv _ (normResidueMulEquiv K L).symm.toEquiv
  have : N.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  set UK := (𝒪[K]).toSubmonoid.units with hUK
  set UL := (𝒪[L]).toSubmonoid.units with hUL
  -- a unit of `L` is an integral unit iff its norm is
  have hmem (y : Lˣ) : N y ∈ UK ↔ y ∈ UL := by
    simp only [hUK, hUL, Submonoid.mem_units_iff, ← map_inv, hN, Units.coe_map,
      Subring.mem_toSubmonoid, norm_mem_integer_iff]
  -- `N(Lˣ) ∩ 𝒪_Kˣ = N(𝒪_Lˣ)` is compact
  have hset : N '' UL = (N.range : Set Kˣ) ∩ UK := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, rfl⟩, (hmem y).2 hy⟩
    · rintro ⟨⟨y, rfl⟩, hy⟩
      exact ⟨y, (hmem y).1 hy, rfl⟩
  have hcL : IsCompact (((𝒪[L]).toSubmonoid : Submonoid L) : Set L) :=
    isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace 𝒪[L]))
  have hcpt : IsCompact ((N.range : Set Kˣ) ∩ UK) :=
    hset ▸ (Submonoid.units_isCompact hcL).image (continuous_units_map_norm K L)
  -- `𝒪_Kˣ` is open in `Kˣ`
  have hUKo : IsOpen (UK : Set Kˣ) := Submonoid.isOpen_units Valuation.isOpen_integer
  -- a closed subgroup of finite index of `𝒪_Kˣ`, hence open in `𝒪_Kˣ`, hence in `Kˣ`
  have hHc : IsClosed (N.range.subgroupOf UK : Set UK) := by
    have h : (N.range.subgroupOf UK : Set UK) = Subtype.val ⁻¹' ((N.range : Set Kˣ) ∩ UK) := by
      ext x
      simp [Subgroup.coe_subgroupOf]
    rw [h]
    exact hcpt.isClosed.preimage continuous_subtypeVal
  have hHo := hUKo.isOpenMap_subtypeVal _
    (Subgroup.isOpen_of_isClosed_of_finiteIndex (N.range.subgroupOf UK) hHc)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (Filter.mem_of_superset (hHo.mem_nhds ⟨1, one_mem _, rfl⟩) ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact hx

end LocalField

/-- In an extension of degree one every unit is a norm: `N_{E/F}(x) = x ^ [E : F] = x` for
`x ∈ F`. (Not in NSW; standard.) -/
-- blueprint: thm:frobenius-generate
theorem Algebra.range_unitsMap_norm_eq_top_of_finrank_eq_one {F E : Type*} [Field F] [Field E]
    [Algebra F E] (h : Module.finrank F E = 1) :
    (Units.map (Algebra.norm F : E →* F)).range = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun c ↦ ⟨Units.map (algebraMap F E : F →* E) c, Units.ext ?_⟩
  rw [Units.coe_map, Units.coe_map, MonoidHom.coe_ofClass, Algebra.norm_algebraMap, h, pow_one]

namespace NumberField.InfinitePlace

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- At infinite places `w ∣ v` the norm group `N(L_wˣ)` is open in `K_vˣ`: it is `K_vˣ` if `w` is
unramified over `K` (`[L_w : K_v] = 1`), and the positive elements of `K_v ≅ ℝ` if `w` is ramified
(`IsRamified.mem_range_norm_iff`), an open set as `K_v → ℝ` is an isometry. (NSW (7.2.17).) -/
-- blueprint: thm:frobenius-generate
theorem isOpen_range_unitsMap_norm (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    IsOpen ((Units.map (Algebra.norm v.Completion : w.Completion →* v.Completion)).range :
      Set (v.Completion)ˣ) := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  rcases w.isUnramified_or_isRamified K with h | h
  · rw [Algebra.range_unitsMap_norm_eq_top_of_finrank_eq_one (h.finrank_eq_one v),
      Subgroup.coe_top]
    exact isOpen_univ
  · have hv := h.liesOver_isReal_under w v
    have : ((Units.map (Algebra.norm v.Completion : w.Completion →* v.Completion)).range :
        Set (v.Completion)ˣ) =
        (fun x : (v.Completion)ˣ ↦ Completion.extensionEmbeddingOfIsReal hv x) ⁻¹' Set.Ioi 0 := by
      ext x
      exact h.mem_range_norm_iff x
    rw [this]
    exact isOpen_Ioi.preimage
      ((Completion.isometry_extensionEmbeddingOfIsReal hv).continuous.comp Units.continuous_val)

end NumberField.InfinitePlace

namespace IsGlobalField

variable (K : Type) [Field K]

variable {K} in
/-- The units of a completion `K_v` form an open subspace: `K_v` is a Hausdorff topological field,
so `K_vˣ ≅ K_v ∖ {0}` (`Units.isEmbedding_val₀`). (Not in NSW; standard: Mathlib's `IsOpenUnits`
for the completions at all places.) -/
-- blueprint: thm:frobenius-generate
theorem Place.isOpenEmbedding_unitsVal (v : Place K) :
    Topology.IsOpenEmbedding (Units.val : (v.completion)ˣ → v.completion) := by
  have : ContinuousInv₀ v.completion := by
    rcases v with v | w
    · exact inferInstanceAs (ContinuousInv₀ v.completion)
    · exact inferInstanceAs (ContinuousInv₀ w.Completion)
  have h : Set.range (Units.val : (v.completion)ˣ → v.completion) = {0}ᶜ := by
    ext x
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.ne_zero, fun hx ↦ ⟨Units.mk0 x hx, rfl⟩⟩
  exact ⟨Units.isEmbedding_val₀, h ▸ isClosed_singleton.isOpen_compl⟩

variable {K} in
/-- **Local norm groups are open**: for `L / K` finite Galois and places `w ∣ v`, the norm group
`N_{L_w/K_v}(L_wˣ)` is open in `K_vˣ`. After substituting `v := w|_K`, this is
`LocalField.isOpen_range_units_map_norm` at finite places (`L_w / K_v` is a finite Galois extension
of local fields, `FinitePlace.isGalois_completion`) and
`NumberField.InfinitePlace.isOpen_range_unitsMap_norm` at infinite places. (Used in NSW (8.1.24);
not stated in NSW.) -/
-- blueprint: thm:frobenius-generate
theorem Place.isOpen_range_unitsMap_norm {L : Type} [Field L] [Algebra K L] [IsGlobalField K]
    [FiniteDimensional K L] [IsGalois K L] (v : Place K) (w : Place L) [w.LiesOver v] :
    IsOpen ((Units.map (Algebra.norm v.completion : w.completion →* v.completion)).range :
      Set (v.completion)ˣ) := by
  obtain ⟨rfl⟩ := ‹w.LiesOver v›
  rcases w with w | w
  · have := FinitePlace.isGalois_completion K w
    have := IsGlobalField.of_finiteDimensional K L
    exact LocalField.isOpen_range_units_map_norm (w.comap K).completion w.completion
  · exact NumberField.InfinitePlace.isOpen_range_unitsMap_norm (w.comap (algebraMap K L)) w

/-- **Local norms outside a finite set of places make the norm group everything**: for `E / L`
finite Galois and a finite set `S` of places of `L` outside which every unit of `L_v` is a local
norm from `E`, `N_{E/L} C_E = C_L`. For `α ∈ J_L`, weak approximation
(`denseRange_algebraMap_pi_completion`) gives `a ∈ L` with `a α_v` in the open
(`Place.isOpen_range_unitsMap_norm`, `Place.isOpenEmbedding_unitsVal`) norm group `N_v` for every
`v ∈ S`, hence `a ≠ 0` (unless `S = ∅`); then `a α` is a local norm at every place, hence an idèlic
norm (`IdeleGroup.mem_range_norm_iff_forall`), and `α ≡ a α` modulo `Lˣ`. (Proof of NSW (8.1.1),
not in NSW.) -/
-- blueprint: thm:frobenius-generate
theorem IdeleClassGroup.range_norm_eq_top_of_forall_notMem {L E : Type} [Field L] [Field E]
    [Algebra L E] [IsGlobalField L] [IsGlobalField E] [FiniteDimensional L E] [IsGalois L E]
    (S : Finset (Place L))
    (hS : ∀ v ∉ S, (Units.map (Algebra.norm v.completion :
      (Place.over E v).completion →* v.completion)).range = ⊤) :
    (IdeleClassGroup.norm L E).range = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun c ↦ ?_
  obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective c
  -- the local norm groups
  let N (v : Place L) : Subgroup (v.completion)ˣ :=
    (Units.map (Algebra.norm v.completion : (Place.over E v).completion →* v.completion)).range
  -- weak approximation: some `a ∈ L` has `a α_v ∈ N_v` at the places `v ∈ S`
  let U : Set ((v : S) → (v : Place L).completion) := ⋂ v : S,
    (fun y ↦ y v * (IdeleGroup.component L v α : (v : Place L).completion)) ⁻¹'
      (Units.val '' (N v : Set ((v : Place L).completion)ˣ))
  have hU : IsOpen U := by
    have h1 (v : Place L) : IsOpen (Units.val '' (N v : Set (v.completion)ˣ)) :=
      (Place.isOpenEmbedding_unitsVal v).isOpenMap _
        (Place.isOpen_range_unitsMap_norm v (Place.over E v))
    refine isOpen_iInter_of_finite fun v ↦ (h1 v).preimage ?_
    exact (continuous_apply v).mul continuous_const
  have hne : U.Nonempty :=
    ⟨fun v ↦ ((IdeleGroup.component L v α)⁻¹ : ((v : Place L).completion)ˣ),
      Set.mem_iInter.2 fun v ↦ ⟨1, one_mem _, by simp⟩⟩
  obtain ⟨a, ha⟩ := (denseRange_algebraMap_pi_completion L S).exists_mem_open hU hne
  have ha' (v : Place L) (hv : v ∈ S) : ∃ u ∈ N v,
      (u : v.completion) = algebraMap L v.completion a * IdeleGroup.component L v α :=
    Set.mem_iInter.1 ha ⟨v, hv⟩
  -- `a ≠ 0`, unless `S = ∅`
  obtain ⟨x, hx⟩ : ∃ x : Lˣ, ∀ v ∈ S, (x : L) = a := by
    by_cases ha0 : a = 0
    · refine ⟨1, fun v hv ↦ ?_⟩
      obtain ⟨u, -, hu⟩ := ha' v hv
      rw [ha0, map_zero, zero_mul] at hu
      exact (u.ne_zero hu).elim
    · exact ⟨Units.mk0 a ha0, fun _ _ ↦ rfl⟩
  -- `x α` is a local norm everywhere, hence an idèlic norm
  have hmem : IdeleGroup.unitEmbedding L x * α ∈ (IdeleGroup.norm L E).range := by
    refine (IdeleGroup.mem_range_norm_iff_forall L E _).2 fun v ↦ ?_
    by_cases hv : v ∈ S
    · obtain ⟨u, hu, hu'⟩ := ha' v hv
      have h : IdeleGroup.component L v (IdeleGroup.unitEmbedding L x * α) = u := by
        refine Units.ext ?_
        rw [map_mul, Units.val_mul, hu']
        exact congrArg (· * _) (congrArg (algebraMap L v.completion) (hx v hv))
      exact h ▸ hu
    · rw [hS v hv]
      exact Subgroup.mem_top _
  obtain ⟨β, hβ⟩ := hmem
  -- so the class of `α` is the norm of the class of `β`
  have h1 : (QuotientGroup.mk (IdeleGroup.unitEmbedding L x) : IdeleClassGroup L) = 1 :=
    (QuotientGroup.eq_one_iff _).2 ⟨x, rfl⟩
  refine ⟨QuotientGroup.mk β, ?_⟩
  calc IdeleClassGroup.norm L E (QuotientGroup.mk β)
      = QuotientGroup.mk (IdeleGroup.unitEmbedding L x * α) := by rw [← hβ]; rfl
    _ = QuotientGroup.mk α := by
      rw [QuotientGroup.mk_mul, h1]
      exact one_mul (QuotientGroup.mk α : IdeleClassGroup L)

variable {K} in
/-- **A subextension fixed by the local Galois group splits**: for `L / K` finite Galois, a
subextension `E` and a place `w` of `L` such that every `τ ∈ Gal(L_w/K_v)`, `v = w|_K`, fixes the
image of `E` in `L_w`, the local degree `[E_{w|_E} : K_v]` is `1`. By continuity
(`Place.continuous_algEquiv_completion`) and density of `E` in `E_{w|_E}`
(`Place.denseRange_algebraMap`), `Gal(L_w/K_v)` fixes the image of `E_{w|_E}` in `L_w`, which
therefore lies in `K_v` (`L_w / K_v` is Galois, `Place.isGalois_completion`); so `K_v → E_{w|_E}` is
onto (`Place.isScalarTower_completion`). (Not in NSW; standard. The common step of
`FinitePlace.localDegree_comap_eq_one_of_frobenius_mem_fixingSubgroup` and
`Place.localDegree_comap_eq_one_of_decompositionGroup_le_fixingSubgroup`.) -/
-- blueprint: thm:frobenius-generate
theorem Place.localDegree_comap_eq_one_of_forall_algEquiv_apply_eq {L : Type} [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (E : IntermediateField K L) (w : Place L)
    (h : ∀ τ : Gal(w.completion/(w.comap K).completion), ∀ z ∈ E,
      τ (algebraMap L w.completion z) = algebraMap L w.completion z) :
    (w.comap E).localDegree K = 1 := by
  rw [Place.localDegree_eq_finrank (w.comap E) (w.comap K)]
  -- `Gal(L_w/K_v)` fixes the image of `E_{w|_E}`, in which `E` is dense
  have hfix' (τ : Gal(w.completion/(w.comap K).completion)) (y : (w.comap E).completion) :
      τ (algebraMap (w.comap E).completion w.completion y) =
        algebraMap (w.comap E).completion w.completion y := by
    have hτ : Continuous τ := Place.continuous_algEquiv_completion (w.comap K) w τ
    refine congrFun ((Place.denseRange_algebraMap (w.comap E)).equalizer
      (hτ.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _) (funext fun z ↦ ?_)) y
    simp only [Function.comp_apply]
    rw [Place.algebraMap_completion_algebraMap (w.comap E) w z]
    exact h τ _ z.property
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

/-- **Places whose Frobenius fixes a subextension split in it**: for `M / L` finite Galois, a finite
place `w` of `M` with `w|_L` unramified in `M`, and a subextension `E` fixed by `Frob_w`, the local
degree `[E_{w|_E} : L_{w|_L}]` is `1`. The Galois group of the unramified extension `M_w / L_v` is
generated by its Frobenius (local-cft's `LocalField.IsUnramified.zpowers_frobenius`), which is
`Frob_w` on `M ⊆ M_w` (`FinitePlace.decompositionGroupMulEquivGal_apply`) and so fixes `E`; so
`Gal(M_w/L_v)` fixes the image of `E` in `M_w`, and
`Place.localDegree_comap_eq_one_of_forall_algEquiv_apply_eq` applies. (Proof of NSW (8.1.1), not in
NSW: `w|_L` splits completely in `E`.) -/
-- blueprint: thm:frobenius-generate
theorem FinitePlace.localDegree_comap_eq_one_of_frobenius_mem_fixingSubgroup {L M : Type}
    [Field L] [Field M] [Algebra L M] [IsGlobalField L] [IsGlobalField M] [FiniteDimensional L M]
    [IsGalois L M] (E : IntermediateField L M) (w : FinitePlace M)
    (hw : (w.comap L).IsUnramifiedIn M) (hE : w.frobenius L ∈ E.fixingSubgroup) :
    (Place.comap E (Sum.inl w : Place M)).localDegree L = 1 := by
  -- `Gal(M_w/L_v)` is generated by the local Frobenius, which is `Frob_w` on `M`
  have hunr : LocalField.IsUnramified (w.comap L).completion w.completion :=
    (isUnramified_completion_iff L w).1 (hw w rfl)
  have := isGalois_completion L w
  have hfix (τ : Gal(w.completion/(w.comap L).completion)) (z : M) (hz : z ∈ E) :
      τ (algebraMap M w.completion z) = algebraMap M w.completion z := by
    have h0 : LocalField.frobenius (w.comap L).completion w.completion ∈
        MulAction.stabilizer Gal(w.completion/(w.comap L).completion)
          (algebraMap M w.completion z) := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
      have h := decompositionGroupMulEquivGal_apply L w
        ((decompositionGroupMulEquivGal L w).symm
          (LocalField.frobenius (w.comap L).completion w.completion)) z
      rw [MulEquiv.apply_symm_apply] at h
      rw [h]
      exact congrArg _ ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hE z hz)
    have hτ : τ ∈ Subgroup.zpowers (LocalField.frobenius (w.comap L).completion w.completion) := by
      rw [LocalField.IsUnramified.zpowers_frobenius _ _ hunr]
      exact Subgroup.mem_top τ
    exact MulAction.mem_stabilizer_iff.1 (Subgroup.zpowers_le.2 h0 hτ)
  -- so `Gal(M_w/L_v)` fixes the image of `E`, and `w|_L` splits in `E`
  exact Place.localDegree_comap_eq_one_of_forall_algEquiv_apply_eq E (Sum.inl w) hfix

/-- **Frobenius elements generate abelian Galois groups**: for `M / L` finite abelian and a finite
set `T` of places of `L`, the Frobenius elements of the finite places `v ∉ T` of `L` unramified in
`M` generate `Gal(M/L)`. (Proof of NSW (8.1.1), not in NSW; this replaces Čebotarev in Chevalley's
argument.)

If they generated a proper subgroup `H`, take a maximal subgroup `H' ≥ H`; `Gal(M/L) / H'` is
cyclic (generated by any `g ∉ H'`, as `H' ⊔ ⟨g⟩ = Gal(M/L)`), so `E = M^{H'}` is a cyclic extension
of `L` with `E ≠ L` (`IsGalois.normalAutEquivQuotient`). Let `S` be the finite set of the places in
`T`, the infinite places and the places ramified in `M`. Every place `v ∉ S` splits completely in
`E`: for `w ∣ v` in `M`, `Frob_w ∈ H ≤ H' = Gal(M/E)` fixes `E`, so the places of `E` over `v`
have local degree `1` (`FinitePlace.localDegree_comap_eq_one_of_frobenius_mem_fixingSubgroup`), and
the local norms of `E / L` are onto outside `S` (`Place.range_unitsMap_norm_eq` makes the place of
`E` over `v` irrelevant). Then `N_{E/L} C_E = C_L`
(`IdeleClassGroup.range_norm_eq_top_of_forall_notMem`: weak approximation at `S`, local norm groups
being open), contradicting the first inequality
(`IdeleClassGroup.range_norm_ne_top_of_isCyclic`). -/
-- blueprint: thm:frobenius-generate
theorem closure_frobenius_eq_top {L M : Type} [Field L] [Field M] [Algebra L M] [IsGlobalField L]
    [IsGlobalField M] [FiniteDimensional L M] [IsGalois L M] [IsMulCommutative Gal(M/L)]
    (T : Set (Place L)) (hT : T.Finite) :
    Subgroup.closure {σ : Gal(M/L) | ∃ w : FinitePlace M, Sum.inl (w.comap L) ∉ T ∧
      (w.comap L).IsUnramifiedIn M ∧ σ = w.frobenius L} = ⊤ := by
  by_contra hH
  -- a maximal subgroup `H' ≥ H`; `Gal(M/L) / H'` is cyclic, generated by any `g ∉ H'`
  obtain ⟨H', hH', hHH'⟩ := (eq_top_or_exists_le_coatom _).resolve_left hH
  obtain ⟨g, -, hg⟩ := IsConcreteLE.exists_of_lt hH'.lt_top
  have hsup : H' ⊔ Subgroup.zpowers g = ⊤ := hH'.2 _ (lt_of_le_of_ne le_sup_left fun h ↦
    hg (h ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers g)))
  have hcyc : IsCyclic (Gal(M/L) ⧸ H') := by
    refine isCyclic_iff_exists_zpowers_eq_top.2 ⟨QuotientGroup.mk' H' g, ?_⟩
    rw [← MonoidHom.map_zpowers, ← bot_sup_eq (Subgroup.map _ _), ← QuotientGroup.map_mk'_self H',
      ← Subgroup.map_sup, hsup, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective H')]
  -- its fixed field `E`: cyclic over `L`, and `E ≠ L`
  set E := IntermediateField.fixedField H'
  have : IsGalois L E := IsGalois.of_fixedField_normal_subgroup H'
  have : IsCyclic Gal(E/L) := (IsGalois.normalAutEquivQuotient H').isCyclic.1 hcyc
  have : IsGlobalField E := IsGlobalField.of_finiteDimensional L E
  have hE1 : Module.finrank L E ≠ 1 := fun h ↦ hH'.1 <|
    (IntermediateField.fixingSubgroup_fixedField H').symm.trans <|
      (congrArg IntermediateField.fixingSubgroup (IntermediateField.finrank_eq_one_iff.1 h)).trans
        IntermediateField.fixingSubgroup_bot
  refine IdeleClassGroup.range_norm_ne_top_of_isCyclic L E hE1 ?_
  -- the places in `T`, the infinite places and the places ramified in `M`: finitely many
  have hram : {v : FinitePlace L | ¬ v.IsUnramifiedIn M}.Finite :=
    FinitePlace.finite_setOf_not_isUnramifiedIn L
  have := finite_infinitePlace L
  have hS : (T ∪ (Set.range Sum.inr ∪
      Sum.inl '' {v : FinitePlace L | ¬ v.IsUnramifiedIn M})).Finite :=
    hT.union ((Set.finite_range _).union (hram.image _))
  refine IdeleClassGroup.range_norm_eq_top_of_forall_notMem hS.toFinset fun v hv ↦ ?_
  rw [Set.Finite.mem_toFinset] at hv
  -- a place `x` of `M` over the place `over E v` of `E` over `v`
  obtain ⟨x, hx⟩ := Place.exists_comap_eq (L := M) (Place.over E v)
  have hxv : x.comap L = v := by
    rw [← Place.comap_comap (K := L) (L := E) x, hx]
    exact (Place.liesOver_over (L := E) v).comap_eq
  subst hxv
  rw [Place.range_unitsMap_norm_eq (x.comap L) (Place.over E (x.comap L)) (x.comap E)]
  rcases x with w | w
  · -- `v = w|_L` is finite, outside `T` and unramified in `M`, so `Frob_w ∈ H ≤ H'` fixes `E`
    have hwT : Sum.inl (w.comap L) ∉ T := fun h ↦ hv (Or.inl h)
    have hwu : (w.comap L).IsUnramifiedIn M :=
      not_not.1 fun h ↦ hv (Or.inr (Or.inr ⟨_, h, rfl⟩))
    have hfrob : w.frobenius L ∈ E.fixingSubgroup := by
      rw [IntermediateField.fixingSubgroup_fixedField]
      exact hHH' (Subgroup.subset_closure ⟨w, hwT, hwu, rfl⟩)
    have hdeg :=
      FinitePlace.localDegree_comap_eq_one_of_frobenius_mem_fixingSubgroup E w hwu hfrob
    have := Place.liesOver_comap_comap (K := L) (L := E) (Sum.inl w : Place M)
    rw [Place.localDegree_eq_finrank (Place.comap E (Sum.inl w : Place M))
      (Place.comap L (Sum.inl w : Place M))] at hdeg
    exact Algebra.range_unitsMap_norm_eq_top_of_finrank_eq_one hdeg
  · -- the infinite places lie in `S`
    exact (hv (Or.inr (Or.inl ⟨_, rfl⟩))).elim

/-- The standing hypotheses on the finite set `S` of places in Chevalley's argument for the prime
`p`: `S ⊇ S_∞`, `S ≠ ∅`, `S` contains the places above `p`, and `J_K = Kˣ J_{K,S}`. (Proof of NSW
(8.1.1); hard node 5.) -/
-- blueprint: def:second-inequality-setup
structure IsChevalleySet [IsGlobalField K] (S : Finset (Place K)) (p : ℕ) : Prop where
  /-- `S` contains the archimedean places. -/
  infinitePlaces_subset : infinitePlaces K ⊆ S
  /-- `S` is nonempty. -/
  nonempty : S.Nonempty
  /-- `S` contains the places above `p`. -/
  mem_of_valuation_lt_one : ∀ v : FinitePlace K, v.val.valuation (p : K) < 1 → Sum.inl v ∈ S
  /-- `J_K = Kˣ J_{K,S}`. -/
  sup_sIdeles_eq_top : IdeleGroup.principalSubgroup K ⊔ IdeleGroup.sIdeles K S = ⊤

/-- **The full Kummer extension of the `S`-units**, `T = K((K_Sˣ)^{1/p}) ⊆ Kˢᵉᵖ`. (Proof of NSW
(8.1.1); hard node 5.) -/
-- blueprint: def:second-inequality-setup
def chevalleyField (S : Finset (Place K)) (p : ℕ) : IntermediateField K (SeparableClosure K) :=
  Field.kummerExtension K (SeparableClosure K) (sUnits K S ⊔ (powMonoidHom p).range) p

/-- **The index of the `n`-multiples in a finitely generated abelian group**: for a finitely
generated additive commutative group `M` and `n : ℕ`, `[M : nM] = n ^ rank M · #M[n]`, where
`M[n]` is the `n`-torsion of `M` and the rank is `Module.finrank ℤ M`. Mathlib's
`AddSubgroup.index_range_nsmul` is the case of a free `M`. (Not in NSW; standard. Upstream
suggestion in `dashboard/upstream-suggestions.md`.)

For `n ≠ 0` let `T` be the torsion submodule of `M`, which is finite
(`Module.finite_of_fg_torsion`). Then `[M : nM + T] = [M/T : n(M/T)] = n ^ rank M`, the quotient
`M/T` being free of the same rank (`finrank_quotient_eq_of_le_torsion`), and
`[nM + T : nM] = [T : T ∩ nM] = [T : nT] = #T[n]`: `T ∩ nM = nT`, as `ny` torsion forces `y`
torsion, and in the finite group `T` the image of multiplication by `n` has index the order of its
kernel. Finally `T[n] = M[n]`. For `n = 0` both sides are `#M`, which is `0` (`M` infinite) if
`rank M ≠ 0`. -/
-- blueprint: def:second-inequality-setup
theorem _root_.AddSubgroup.index_range_nsmul_eq_pow_finrank_mul_card_ker {M : Type*}
    [AddCommGroup M] [Module.Finite ℤ M] (n : ℕ) :
    (nsmulAddMonoidHom (α := M) n).range.index =
      n ^ Module.finrank ℤ M * Nat.card (nsmulAddMonoidHom (α := M) n).ker := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- `n = 0`: both sides are `#M`, which is infinite (`0`) if `finrank ℤ M ≠ 0`
    have h0 : nsmulAddMonoidHom (α := M) 0 = 0 := by ext; simp
    rw [h0, AddMonoidHom.range_zero, AddMonoidHom.ker_zero, AddSubgroup.index_bot,
      AddSubgroup.card_top]
    rcases eq_or_ne (Module.finrank ℤ M) 0 with h | h
    · rw [h, pow_zero, one_mul]
    rw [zero_pow h, zero_mul]
    have : Infinite M := by
      refine not_finite_iff_infinite.1 fun hM ↦ h (Module.finrank_eq_zero_iff.2 fun x ↦ ?_)
      have := Fintype.ofFinite M
      exact ⟨Fintype.card M, by exact_mod_cast Fintype.card_ne_zero, by simp⟩
    exact Nat.card_eq_zero_of_infinite
  set T := Submodule.torsion ℤ M
  set P := (nsmulAddMonoidHom (α := M) n).range
  have hmemT {x : M} : x ∈ T ↔ IsOfFinAddOrder x := by
    rw [← Submodule.mem_toAddSubgroup, Submodule.torsion_int]
    rfl
  rw [← AddSubgroup.relIndex_mul_index (le_sup_left : P ≤ P ⊔ T.toAddSubgroup), mul_comm]
  congr 1
  · -- `[M : nM + T] = [M/T : n(M/T)] = n ^ finrank ℤ (M/T)`, `M/T` being free
    have hsup : P ⊔ T.toAddSubgroup =
        (nsmulAddMonoidHom (α := M ⧸ T) n).range.comap T.mkQ.toAddMonoidHom := by
      ext x
      simp only [AddSubgroup.mem_sup, AddSubgroup.mem_comap, AddMonoidHom.mem_range,
        nsmulAddMonoidHom_apply, Submodule.mem_toAddSubgroup, P]
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩
        exact ⟨T.mkQ y, by simp [(Submodule.Quotient.mk_eq_zero T).2 hz]⟩
      · rintro ⟨q, hq⟩
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective T q
        refine ⟨n • y, ⟨y, rfl⟩, x - n • y, ?_, add_sub_cancel _ _⟩
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
        simpa [sub_eq_zero] using hq.symm
    rw [hsup, AddSubgroup.index_comap_of_surjective _ (Submodule.mkQ_surjective T),
      AddSubgroup.index_range_nsmul, finrank_quotient_eq_of_le_torsion le_rfl]
  · -- `[nM + T : nM] = [T : nT] = #T[n] = #M[n]`, `T` being finite
    rw [AddSubgroup.relIndex_sup_left, AddSubgroup.relIndex]
    -- `T ∩ nM = nT`
    have hP : P.addSubgroupOf T.toAddSubgroup =
        (nsmulAddMonoidHom (α := T.toAddSubgroup) n).range := by
      ext ⟨x, hx⟩
      simp only [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply,
        P]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨⟨y, hmemT.2 ((hmemT.1 hx).of_nsmul hn)⟩, rfl⟩
      · rintro ⟨⟨y, hy⟩, h⟩
        exact ⟨y, congrArg Subtype.val h⟩
    -- the `n`-torsion of `M` lies in `T`
    have hker : (nsmulAddMonoidHom (α := M) n).ker ≤ T.toAddSubgroup := fun x hx ↦
      hmemT.2 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, hx⟩)
    have hker' : (nsmulAddMonoidHom (α := M) n).ker.addSubgroupOf T.toAddSubgroup =
        (nsmulAddMonoidHom (α := T.toAddSubgroup) n).ker := by
      ext ⟨x, hx⟩
      simp [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
    have hT : Finite T := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
    have : Finite T.toAddSubgroup := hT
    -- in the finite group `T`, `[T : nT] = #T[n]`
    have h := (AddSubgroup.card_mul_index (nsmulAddMonoidHom (α := T.toAddSubgroup) n).ker).trans
      (AddSubgroup.card_mul_index (nsmulAddMonoidHom (α := T.toAddSubgroup) n).range).symm
    rw [AddSubgroup.index_ker, mul_comm] at h
    rw [hP, Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hker).toEquiv.symm, hker']
    exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos h).symm

/-- **The index of the `n`-th powers in a finitely generated abelian group**: for a finitely
generated commutative group `G` and `n : ℕ`, `[G : Gⁿ] = n ^ rank G · #G[n]`, where `G[n]` is
the kernel of `g ↦ gⁿ` and the rank is `Module.finrank ℤ (Additive G)`; the multiplicative form
of `AddSubgroup.index_range_nsmul_eq_pow_finrank_mul_card_ker`. (Not in NSW; standard. Upstream
suggestion in `dashboard/upstream-suggestions.md`.) -/
-- blueprint: def:second-inequality-setup
theorem _root_.Subgroup.index_range_powMonoidHom_eq_pow_finrank_mul_card_ker {G : Type*}
    [CommGroup G] [Group.FG G] (n : ℕ) :
    (powMonoidHom n : G →* G).range.index =
      n ^ Module.finrank ℤ (Additive G) * Nat.card (powMonoidHom n : G →* G).ker := by
  have hr : (powMonoidHom n : G →* G).range.toAddSubgroup =
      (nsmulAddMonoidHom (α := Additive G) n).range := by
    ext x
    simp only [Additive.mem_toAddSubgroup, MonoidHom.mem_range, powMonoidHom_apply,
      AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨.ofMul y, by rw [← ofMul_pow, hy, ofMul_toMul]⟩,
      fun ⟨y, hy⟩ ↦ ⟨y.toMul, by rw [← toMul_nsmul, hy]⟩⟩
  have hk : (powMonoidHom n : G →* G).ker.toAddSubgroup =
      (nsmulAddMonoidHom (α := Additive G) n).ker := by
    ext x
    simp [← toMul_nsmul]
  rw [← Subgroup.index_toAddSubgroup, hr,
    AddSubgroup.index_range_nsmul_eq_pow_finrank_mul_card_ker, ← hk]
  rfl

/-- For `n ≠ 0`, `xⁿ` lies in the unit group of a valuation subring `A` of a field `F` iff `x`
does: the value group of `A` is linearly ordered, so `v(x)ⁿ = 1` forces `v(x) = 1`
(`pow_eq_one_iff_of_nonneg`). (Not in NSW; standard. Upstream suggestion in
`dashboard/upstream-suggestions.md`.) -/
-- blueprint: def:second-inequality-setup
theorem _root_.ValuationSubring.pow_mem_unitGroup_iff {F : Type*} [Field F]
    (A : ValuationSubring F) {x : Fˣ} {n : ℕ} (hn : n ≠ 0) :
    x ^ n ∈ A.unitGroup ↔ x ∈ A.unitGroup := by
  refine ⟨fun h ↦ ?_, fun h ↦ pow_mem h n⟩
  rw [A.mem_unitGroup_iff] at h ⊢
  rw [Units.val_pow_eq_pow_val, map_pow] at h
  exact (pow_eq_one_iff_of_nonneg zero_le hn).1 h

variable {K} in
/-- For `n ≠ 0`, `xⁿ ∈ Kˣ` is an `S`-unit iff `x` is (`ValuationSubring.pow_mem_unitGroup_iff` at
every finite place outside `S`). So the roots of unity of `K` are `S`-units, and an `S`-unit
which is an `n`-th power in `Kˣ` is the `n`-th power of an `S`-unit: `K_Sˣ ∩ Kˣⁿ = K_Sˣⁿ`. (Proof
of NSW (8.1.1); hard node 5.) -/
-- blueprint: def:second-inequality-setup
theorem pow_mem_sUnits_iff {S : Set (Place K)} {x : Kˣ} {n : ℕ} (hn : n ≠ 0) :
    x ^ n ∈ sUnits K S ↔ x ∈ sUnits K S := by
  simp only [sUnits, Subgroup.mem_iInf, ValuationSubring.pow_mem_unitGroup_iff _ hn]

/-- `[K_Sˣ : K_Sˣⁿ] = n ^ #S` for `μ_n ⊆ K` and a finite nonempty set `S ⊇ S_∞` of places. By the
`S`-unit theorem `K_Sˣ` is finitely generated of rank `#S - 1` (`sUnits_fg`, `rank_sUnits`), so
`[K_Sˣ : K_Sˣⁿ] = n ^ (#S - 1) · #K_Sˣ[n]`
(`Subgroup.index_range_powMonoidHom_eq_pow_finrank_mul_card_ker`), and the `n`-torsion of `K_Sˣ`
is `μ_n(K)`, of order `n`, the roots of unity being `S`-units (`pow_mem_sUnits_iff`). (Proof of
NSW (8.1.1); hard node 5.) -/
-- blueprint: def:second-inequality-setup
theorem index_range_powMonoidHom_sUnits [IsGlobalField K] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : S.Nonempty) :
    (powMonoidHom n : sUnits K S →* sUnits K S).range.index = n ^ S.card := by
  have := sUnits_fg K S hS₁ hS₂
  -- the `n`-torsion of `K_Sˣ` is `μ_n(K)`
  have hμ : rootsOfUnity n K ≤ sUnits K S := fun ζ hζ ↦
    (pow_mem_sUnits_iff (NeZero.ne n)).1 (((mem_rootsOfUnity n ζ).1 hζ).symm ▸ one_mem _)
  have hker : (powMonoidHom n : sUnits K S →* sUnits K S).ker =
      (rootsOfUnity n K).subgroupOf (sUnits K S) := by
    ext u
    simp [Subgroup.mem_subgroupOf, mem_rootsOfUnity, Subtype.ext_iff]
  rw [Subgroup.index_range_powMonoidHom_eq_pow_finrank_mul_card_ker, rank_sUnits K S hS₁ hS₂,
    hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hμ).toEquiv,
    HasEnoughRootsOfUnity.natCard_rootsOfUnity, ← pow_succ,
    Nat.sub_add_cancel (Finset.card_pos.2 hS₂)]

/-- `[K_Sˣ Kˣⁿ : Kˣⁿ] = n ^ #S` for `μ_n ⊆ K` and a finite nonempty set `S ⊇ S_∞` of places: the
index of the Kummer subgroup `Kˣⁿ` in the group `Δ = K_Sˣ Kˣⁿ` defining
`T = K(Δ^{1/n})` (`chevalleyField`). It is `[K_Sˣ : K_Sˣ ∩ Kˣⁿ] = [K_Sˣ : K_Sˣⁿ]`
(`pow_mem_sUnits_iff`), which is `n ^ #S` (`index_range_powMonoidHom_sUnits`). In particular
`Δ / Kˣⁿ` is finite, the hypothesis of the Kummer theory of `T / K`. (Proof of NSW (8.1.1); hard
node 5.) -/
-- blueprint: def:second-inequality-setup
theorem index_range_powMonoidHom_subgroupOf_sUnits_sup [IsGlobalField K] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : S.Nonempty) :
    ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf (sUnits K S ⊔ (powMonoidHom n).range)).index =
      n ^ S.card := by
  have h : (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf (sUnits K S) =
      (powMonoidHom n : sUnits K S →* sUnits K S).range := by
    ext ⟨u, hu⟩
    simp only [Subgroup.mem_subgroupOf, MonoidHom.mem_range, powMonoidHom_apply]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y, (pow_mem_sUnits_iff (NeZero.ne n)).1 (hy ▸ hu)⟩, Subtype.ext hy⟩,
      fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩⟩
  rw [← Subgroup.relIndex, Subgroup.relIndex_sup_right, Subgroup.relIndex, h,
    index_range_powMonoidHom_sUnits K n S hS₁ hS₂]

/-- `[T : K] = p^s` (`[K_Sˣ : K_Sˣᵖ] = p^s` by the `S`-unit theorem; Kummer theory). (Proof of NSW
(8.1.1); hard node 5.)

By Kummer theory (`Field.finrank_kummerExtension`), `[T : K] = [K_Sˣ Kˣᵖ : Kˣᵖ]`, which is
`[K_Sˣ : K_Sˣ ∩ Kˣᵖ] = [K_Sˣ : K_Sˣᵖ]` (`pow_mem_sUnits_iff`), and that is `p^s`
(`index_range_powMonoidHom_sUnits`; together `index_range_powMonoidHom_subgroupOf_sUnits_sup`).
Of the hypotheses on `S` only `S ⊇ S_∞` and `S ≠ ∅` are used, and of the primality of `p` only
`p ≠ 0`. -/
-- blueprint: def:second-inequality-setup
theorem finrank_chevalleyField [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) :
    Module.finrank K (chevalleyField K S p) = p ^ S.card := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  -- `[K_Sˣ Kˣᵖ : Kˣᵖ] = [K_Sˣ : K_Sˣ ∩ Kˣᵖ] = [K_Sˣ : K_Sˣᵖ] = p^s`
  have hidx := index_range_powMonoidHom_subgroupOf_sUnits_sup K p S hS.infinitePlaces_subset
    hS.nonempty
  rw [chevalleyField, Field.finrank_kummerExtension K (SeparableClosure K) _ p hp le_sup_right
    (Subgroup.finiteIndex_iff.2 (hidx ▸ pow_ne_zero _ (NeZero.ne p))), hidx]

/-- **A generating set of an elementary abelian `p`-group contains a basis**: if a commutative
subgroup `H` of exponent dividing a prime `p` and of order `p ^ n` is generated by `f '' s`, then
it is generated by `f '' t` for a finite `t ⊆ s` with `n` elements. `H` is an `𝔽_p`-vector space
(`AddCommGroup.zmodModule`) of dimension `n` (`Module.natCard_eq_pow_finrank`) spanned by the
generators, which contain a basis (Mathlib's `exists_linearIndependent`); an `𝔽_p`-linear
combination of elements of `H` is a product of powers of them, so the basis generates `H`, and
preimages of distinct basis vectors are distinct. (Not in NSW; standard. Upstream suggestion in
`dashboard/upstream-suggestions.md`.) -/
-- blueprint: thm:chevalley-places
theorem _root_.Subgroup.exists_finset_card_eq_closure_image_eq {G ι : Type*} [Group G]
    {H : Subgroup G} [IsMulCommutative H] {p n : ℕ} [hp : Fact p.Prime]
    (hpow : ∀ x ∈ H, x ^ p = 1) (hH : Nat.card H = p ^ n) {f : ι → G} {s : Set ι}
    (hs : Subgroup.closure (f '' s) = H) :
    ∃ t : Finset ι, ↑t ⊆ s ∧ t.card = n ∧ Subgroup.closure (f '' t) = H := by
  classical
  subst hs
  set H := Subgroup.closure (f '' s)
  -- `H` as an `𝔽_p`-vector space
  let : CommGroup H := { (inferInstance : Group H) with mul_comm := mul_comm' }
  have hp' (a : Additive H) : p • a = 0 :=
    Additive.toMul.injective (Subtype.ext (hpow _ (Additive.toMul a).property))
  have : Module (ZMod p) (Additive H) := AddCommGroup.zmodModule hp'
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; exact pow_ne_zero _ hp.out.ne_zero)
  have : Finite (Additive H) := inferInstanceAs (Finite H)
  have : Module.Finite (ZMod p) (Additive H) := Module.Finite.of_finite
  -- the generators span it
  set X : Set (Additive H) := {a | ((Additive.toMul a : H) : G) ∈ f '' s}
  have hX : Submodule.span (ZMod p) X = (⊤ : Submodule (ZMod p) (Additive H)) := by
    refine eq_top_iff.2 fun a _ ↦ ?_
    have key (g : G) (hg : g ∈ H) :
        Additive.ofMul (⟨g, hg⟩ : H) ∈ Submodule.span (ZMod p) X := by
      induction hg using Subgroup.closure_induction with
      | mem x hx => exact Submodule.subset_span hx
      | one => exact zero_mem _
      | mul x y _ _ hx hy => exact add_mem hx hy
      | inv x _ hx => exact neg_mem hx
    exact key _ (Additive.toMul a).property
  -- a basis inside the generators: `n` vectors
  obtain ⟨b, hbX, hbspan, hbli⟩ := exists_linearIndependent (ZMod p) X
  rw [hX] at hbspan
  have : Fintype b := Fintype.ofFinite b
  have hbcard : b.toFinset.card = n := by
    have h1 := finrank_span_set_eq_card (R := ZMod p) (s := b) hbli
    rw [hbspan, finrank_top] at h1
    have h2 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive H)
    rw [Nat.card_zmod, show Nat.card (Additive H) = Nat.card H from rfl, hH] at h2
    rw [← h1]
    exact (Nat.pow_right_injective hp.out.two_le h2).symm
  -- distinct preimages of the basis vectors
  choose c hcs hc using fun a : b ↦ hbX a.property
  have hcinj : Function.Injective c := fun a a' h ↦ Subtype.ext <| Additive.toMul.injective <|
    Subtype.ext ((hc a).symm.trans ((congrArg f h).trans (hc a')))
  refine ⟨Finset.univ.image c, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
    exact hcs a
  · rw [Finset.card_image_of_injective _ hcinj, Finset.card_univ, ← Set.toFinset_card, hbcard]
  · refine le_antisymm (Subgroup.closure_mono (Set.image_mono fun i hi ↦ ?_)) fun g hg ↦ ?_
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
      exact hcs a
    -- an `𝔽_p`-linear combination of the basis vectors is a product of powers of them
    have key (y : Additive H) (hy : y ∈ Submodule.span (ZMod p) b) :
        ((Additive.toMul y : H) : G) ∈ Subgroup.closure (f '' ↑(Finset.univ.image c)) := by
      induction hy using Submodule.span_induction with
      | mem y hy =>
        exact Subgroup.subset_closure ⟨c ⟨y, hy⟩, Finset.mem_coe.2 (Finset.mem_image_of_mem _
          (Finset.mem_univ _)), hc _⟩
      | zero => exact one_mem _
      | add y z _ _ hy hz => exact mul_mem hy hz
      | smul a y _ hy =>
        rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul]
        exact pow_mem hy _
    exact key (Additive.ofMul ⟨g, hg⟩) (hbspan ▸ Submodule.mem_top)

/-- `e(w|v) f(w|v) = [L_w : K_v]` for a finite place `w` of a finite extension `L / K` of global
fields and `v = w|_K`: local-cft's `LocalField.ramificationIdx_mul_inertiaDeg` for `L_w / K_v`,
the intrinsic `e` and `f` being those of the completions (`ramificationIdx_eq_localField`,
`inertiaDeg_eq_localField`). (NSW VIII §1: `[K_𝔓 : k_𝔭] = e_𝔓 f_𝔓`, recalled from algebraic
number theory; bookkeeping.) -/
-- blueprint: thm:chevalley-places
theorem FinitePlace.ramificationIdx_mul_inertiaDeg [IsGlobalField K] {L : Type} [Field L]
    [Algebra K L] [FiniteDimensional K L] (w : FinitePlace L) :
    w.ramificationIdx K * w.inertiaDeg K =
      Module.finrank (w.comap K).completion w.completion := by
  have := IsGlobalField.of_finiteDimensional K L
  rw [ramificationIdx_eq_localField, inertiaDeg_eq_localField]
  exact LocalField.ramificationIdx_mul_inertiaDeg _ _

/-- The Frobenius `Frob_w` of a finite place `w` of a finite Galois extension `L / K` lies in the
decomposition group `G_w` (it is defined there, `FinitePlace.frobenius`). (NSW, the paragraph
before (9.1.3): `Frob_𝔭 ∈ G_𝔓`.) -/
-- blueprint: thm:chevalley-places
theorem FinitePlace.frobenius_mem_decompositionGroup [IsGlobalField K] {L : Type} [Field L]
    [Algebra K L] [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] (w : FinitePlace L) :
    w.frobenius K ∈ Place.decompositionGroup K (Sum.inl w) :=
  ((decompositionGroupMulEquivGal K w).symm _).property

/-- **The decomposition group of an unramified place is generated by its Frobenius**: for `L / K`
finite Galois and a finite place `w` of `L` with `e(w|v) = 1`, `G_w = ⟨Frob_w⟩`. The isomorphism
`G_w ≅ Gal(L_w/K_v)` (`decompositionGroupMulEquivGal`) sends `Frob_w` to the Frobenius of the
unramified extension `L_w / K_v` (`isUnramified_completion_iff`), which generates `Gal(L_w/K_v)`
(local-cft's `LocalField.IsUnramified.zpowers_frobenius`). (NSW VIII §1, recalled from algebraic
number theory: `G_𝔓 = G(K_𝔓|k_𝔭)` is cyclic, generated by `Frob_𝔓`, at an unramified `𝔓`.) -/
-- blueprint: thm:chevalley-places
theorem FinitePlace.zpowers_frobenius [IsGlobalField K] {L : Type} [Field L] [Algebra K L]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] (w : FinitePlace L)
    (hw : w.ramificationIdx K = 1) :
    Subgroup.zpowers (w.frobenius K) = Place.decompositionGroup K (Sum.inl w) := by
  have := isGalois_completion K w
  refine le_antisymm (Subgroup.zpowers_le.2 (frobenius_mem_decompositionGroup K w))
    fun g hg ↦ ?_
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ((LocalField.IsUnramified.zpowers_frobenius _ _
    ((isUnramified_completion_iff K w).1 hw)).symm ▸
      Subgroup.mem_top (decompositionGroupMulEquivGal K w ⟨g, hg⟩))
  refine Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩
  have h := congrArg (fun x ↦ ((decompositionGroupMulEquivGal K w).symm x : Gal(L/K))) hk
  simp only [map_zpow, MulEquiv.symm_apply_apply, Subgroup.coe_zpow] at h
  exact h

/-- **A decomposition group fixes the subextensions of local degree one**: for `L / K` finite
Galois, a subextension `E` and a finite place `w` of `L` with `[E_{w|_E} : K_v] = 1`, the
decomposition group `G_w ≤ Gal(L/K)` fixes `E`. An element of `G_w` acts on `L ⊆ L_w` as a
`K_v`-automorphism of `L_w` (`decompositionGroupMulEquivGal_apply`), and the image of `E` in `L_w`
lies in the image of `E_{w|_E} = K_v` (`Place.isScalarTower_completion`). (Not in NSW; standard:
the restriction of `G_w` to `E` is the decomposition group of `w|_E`, of order
`[E_{w|_E} : K_v]`.) -/
-- blueprint: thm:chevalley-places
theorem FinitePlace.decompositionGroup_le_fixingSubgroup [IsGlobalField K] {L : Type} [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (E : IntermediateField K L)
    (w : FinitePlace L) (hE : (Place.comap E (Sum.inl w : Place L)).localDegree K = 1) :
    Place.decompositionGroup K (Sum.inl w) ≤ E.fixingSubgroup := by
  set x : Place L := Sum.inl w
  intro g hg
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz ↦ ?_
  -- `K_v → E_{w|_E}` is onto
  rw [Place.localDegree_eq_finrank (x.comap E) (x.comap K)] at hE
  obtain ⟨c, hc⟩ : ∃ c, algebraMap (x.comap K).completion (x.comap E).completion c =
      algebraMap E (x.comap E).completion ⟨z, hz⟩ :=
    Algebra.mem_bot.1 ((Subalgebra.bot_eq_top_of_finrank_eq_one hE).symm ▸ Algebra.mem_top)
  -- so the image of `z` in `L_w` comes from `K_v`, and is fixed by `G_w = Gal(L_w/K_v)`
  have hzc : algebraMap L w.completion z =
      algebraMap (x.comap K).completion x.completion c := by
    have := Place.isScalarTower_completion (x.comap K) (x.comap E) x
    rw [IsScalarTower.algebraMap_apply (x.comap K).completion (x.comap E).completion
      x.completion, hc, Place.algebraMap_completion_algebraMap (x.comap E) x]
    rfl
  refine (algebraMap L w.completion).injective ?_
  rw [← decompositionGroupMulEquivGal_apply K w ⟨g, hg⟩ z, hzc]
  exact (decompositionGroupMulEquivGal K w ⟨g, hg⟩).commutes c

/-- For `L / K` finite Galois, a subextension `E` and a finite place `w` of `L` with
`[E_{w|_E} : K_v] = [L_w : K_v]`, the decomposition group of `w` in `Gal(L/E)` is trivial: its
order is `[L_w : E_{w|_E}]` (`card_decompositionGroup`), which is `1` by the tower law
(`Place.localDegree_mul_localDegree`). (Not in NSW; standard.) -/
-- blueprint: thm:chevalley-places
theorem FinitePlace.decompositionGroup_eq_bot_of_localDegree_eq [IsGlobalField K] {L : Type}
    [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (E : IntermediateField K L)
    (w : FinitePlace L)
    (h : (Place.comap E (Sum.inl w : Place L)).localDegree K =
      Place.localDegree K (Sum.inl w : Place L)) :
    Place.decompositionGroup E (Sum.inl w) = ⊥ := by
  have : IsGlobalField E := IsGlobalField.of_finiteDimensional K E
  have h1 := Place.localDegree_mul_localDegree (K := K) (M := E) (Sum.inl w : Place L)
  have h0 : 0 < (Place.comap E (Sum.inl w : Place L)).localDegree K := Module.finrank_pos
  rw [← h] at h1
  refine Subgroup.eq_bot_of_card_eq _ ((card_decompositionGroup E w).trans ?_)
  exact (Nat.mul_eq_right h0.ne').1 h1

/-- **Chevalley's auxiliary places in an elementary abelian extension**: for `T / K` finite
abelian of exponent `p` and degree `p ^ (n + 1)`, `L ⊆ T` of degree `p` and a finite set `S` of
places of `K`, there are `n` finite places `v ∉ S` of `K`, split completely in `L`, and places
`w ∣ v` of `T` whose Frobenius elements `Frob_w(T/K)` generate `Gal(T/L)`. (Proof of NSW (8.1.1),
not in NSW; hard node 5: the content of `exists_chevalley_places`.)

The Frobenius elements `Frob_w(T/L)` of the places `w` of `T` outside the places of `L` over `S`
or over a place ramified in `T` (finitely many: `FinitePlace.finite_setOf_not_isUnramifiedIn`,
`Place.finite_comap_eq`) generate `Gal(T/L)` (`closure_frobenius_eq_top`). For such `w`,
`v = w|_K` is unramified in `T`, so `G_w(T/K) = ⟨Frob_w(T/K)⟩` (`FinitePlace.zpowers_frobenius`)
has order `[T_w : K_v]` dividing `p`, and `[L_{w|_L} : K_v]` divides `[L : K] = p`
(`card_decompositionGroup`). If `[L_{w|_L} : K_v] = p`, then `[T_w : L_{w|_L}] = 1` and
`Frob_w(T/L) = 1` (`FinitePlace.decompositionGroup_eq_bot_of_localDegree_eq`). If it is `1`, `v`
splits completely in `L` (all places over `v` have the same local degree,
`FinitePlace.finrank_completion_eq_of_isGalois`, and `e f = [L_{w'} : K_v]`,
`FinitePlace.ramificationIdx_mul_inertiaDeg`), and `Frob_w(T/L) ∈ G_w(T/K) = G_{w'}(T/K) =
⟨Frob_{w'}(T/K)⟩` for the chosen place `w' ∣ v` (`Gal(T/K)` is abelian, so the decomposition groups
of the conjugate places `w`, `w'` coincide), and `Frob_{w'}(T/K)` lies in `Gal(T/L)`
(`FinitePlace.decompositionGroup_le_fixingSubgroup`). So the `Frob_{w'}(T/K)`, `v ∉ S` unramified
in `T` and split in `L`, generate the `𝔽_p`-vector space `Gal(T/L)` of dimension `n`, and a basis
among them (`Subgroup.exists_finset_card_eq_closure_image_eq`) comes from `n` distinct places. -/
-- blueprint: thm:chevalley-places
theorem exists_finset_closure_frobenius_eq_fixingSubgroup [IsGlobalField K] {T : Type}
    [Field T] [Algebra K T] [IsGlobalField T] [FiniteDimensional K T] [IsAbelianGalois K T]
    {p n : ℕ} [Fact p.Prime] (hpow : ∀ σ : Gal(T/K), σ ^ p = 1)
    (hT : Module.finrank K T = p ^ (n + 1)) (S : Finset (Place K)) (L : IntermediateField K T)
    (hL : Module.finrank K L = p) :
    ∃ S' : Finset (FinitePlace K), S'.card = n ∧ (∀ v ∈ S', Sum.inl v ∉ S) ∧
      (∀ v ∈ S', ∀ w : FinitePlace L, w.comap K = v →
        w.ramificationIdx K = 1 ∧ w.inertiaDeg K = 1) ∧
      ∃ w : S' → FinitePlace T, (∀ v, (w v).comap K = v) ∧
        Subgroup.closure (Set.range fun v ↦ (w v).frobenius K) = L.fixingSubgroup := by
  have hp : p.Prime := Fact.out
  have : IsGlobalField L := IsGlobalField.of_finiteDimensional K L
  -- `Gal(T/L)` has order `p ^ n`
  have hcard : Nat.card L.fixingSubgroup = p ^ n := by
    have h := Module.finrank_mul_finrank K L T
    rw [hL, hT, pow_succ'] at h
    rw [IsGalois.card_fixingSubgroup_eq_finrank]
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  -- a place `ρ v` of `T` over every finite place `v` of `K`, and its Frobenius `f v`
  choose ρ hρ using fun v : FinitePlace K ↦ FinitePlace.exists_comap_eq (L := T) v
  set f : FinitePlace K → Gal(T/K) := fun v ↦ (ρ v).frobenius K
  -- the places outside `S`, unramified in `T` and split completely in `L`
  set P : Set (FinitePlace K) := {v | Sum.inl v ∉ S ∧ v.IsUnramifiedIn T ∧
    ∀ w : FinitePlace L, w.comap K = v → w.ramificationIdx K = 1 ∧ w.inertiaDeg K = 1}
  have hcomap (w : FinitePlace T) : (w.comap L).comap K = w.comap K :=
    Sum.inl_injective (Place.comap_comap (K := K) (L := L) (Sum.inl w : Place T))
  -- a place of `T` outside `S`, unramified in `T`, at which `L` has local degree `1`, is over `P`
  have hP (w : FinitePlace T) (hwS : Sum.inl (w.comap K) ∉ S)
      (hwu : (w.comap K).IsUnramifiedIn T)
      (h1 : (Place.comap L (Sum.inl w : Place T)).localDegree K = 1) : w.comap K ∈ P := by
    refine ⟨hwS, hwu, fun w' hw' ↦ ?_⟩
    have : w'.LiesOver (w.comap K) := ⟨congrArg Subtype.val hw'⟩
    have : (w.comap L).LiesOver (w.comap K) := ⟨congrArg Subtype.val (hcomap w)⟩
    have h3 : w'.ramificationIdx K * w'.inertiaDeg K = 1 := by
      rw [FinitePlace.ramificationIdx_mul_inertiaDeg,
        FinitePlace.finrank_comap_completion (v := w.comap K) w',
        FinitePlace.finrank_completion_eq_of_isGalois (w.comap K) w' (w.comap L),
        ← FinitePlace.finrank_comap_completion (w.comap L)]
      exact h1
    exact mul_eq_one.1 h3
  -- at `v ∈ P`, `L` has local degree `1`
  have hloc (v : FinitePlace K) (hv : v ∈ P) :
      (Place.comap L (Sum.inl (ρ v) : Place T)).localDegree K = 1 := by
    obtain ⟨he, hf⟩ := hv.2.2 ((ρ v).comap L) ((hcomap (ρ v)).trans (hρ v))
    refine (FinitePlace.ramificationIdx_mul_inertiaDeg K ((ρ v).comap L)).symm.trans ?_
    rw [he, hf]
  -- decomposition groups of places over the same place coincide (`Gal(T/K)` is abelian)
  have hD (w w' : FinitePlace T) (h : w.comap K = w'.comap K) :
      Place.decompositionGroup K (Sum.inl w : Place T) =
        Place.decompositionGroup K (Sum.inl w' : Place T) := by
    obtain ⟨σ, hσ⟩ := Place.exists_smul_eq_of_comap_eq (K := K) (Sum.inl w : Place T)
      (Sum.inl w') (congrArg Sum.inl h)
    have hconj : (MulAut.conj σ).toMonoidHom = MonoidHom.id _ :=
      MonoidHom.ext fun g ↦ by simp [mul_comm' σ g]
    have h2 (x : Place T) :
        MulAction.stabilizer Gal(T/K) (σ • x) = MulAction.stabilizer Gal(T/K) x := by
      rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, hconj, Subgroup.map_id]
    rw [← hσ]
    exact (h2 _).symm
  -- the main step: the `f v`, `v ∈ P`, generate `Gal(T/L)`
  have hclosure : Subgroup.closure (f '' P) = L.fixingSubgroup := by
    refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact FinitePlace.decompositionGroup_le_fixingSubgroup K L (ρ v) (hloc v hv)
        (FinitePlace.frobenius_mem_decompositionGroup K (ρ v))
    -- the places of `L` over `S` or over a place ramified in `T`: finitely many
    set A : Set (Place L) := Place.comap K ⁻¹'
      (↑S ∪ Sum.inl '' {v : FinitePlace K | ¬ v.IsUnramifiedIn T})
    have hA : A.Finite := (S.finite_toSet.union
      ((FinitePlace.finite_setOf_not_isUnramifiedIn K (L := T)).image _)).preimage'
        fun b _ ↦ Place.finite_comap_eq b
    -- `Gal(T/L) ≅ L.fixingSubgroup ≤ Gal(T/K)`
    let φ : Gal(T/L) →* Gal(T/K) := L.fixingSubgroup.subtype.comp
      (IntermediateField.fixingSubgroupEquiv L).symm.toMonoidHom
    have hφ : (⊤ : Subgroup Gal(T/L)).map φ = L.fixingSubgroup := by
      rw [← MonoidHom.range_eq_map, MonoidHom.range_comp, MulEquiv.toMonoidHom_eq_coe,
        MonoidHom.range_eq_top_of_surjective _ (MulEquiv.surjective _), ← MonoidHom.range_eq_map,
        Subgroup.range_subtype]
    rw [← hφ, ← closure_frobenius_eq_top (L := L) (M := T) A hA, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨w, hwA, hwu, rfl⟩, rfl⟩
    -- `v = w|_K` lies outside `S` and is unramified in `T`
    have hwv : Place.comap K (Sum.inl (w.comap L) : Place L) = Sum.inl (w.comap K) :=
      congrArg Sum.inl (hcomap w)
    have hwS : Sum.inl (w.comap K) ∉ S := fun h ↦ hwA (Or.inl (by rw [hwv]; exact h))
    have hwT : (w.comap K).IsUnramifiedIn T :=
      not_not.1 fun h ↦ hwA (Or.inr ⟨_, h, hwv.symm⟩)
    have hwe : w.ramificationIdx K = 1 := hwT w rfl
    -- the local degree of `L` at `w|_L` divides `[L : K] = p`
    have hdvdL : (Place.comap L (Sum.inl w : Place T)).localDegree K ∣ p := by
      have h := Subgroup.card_subgroup_dvd_card
        (Place.decompositionGroup K (Sum.inl (w.comap L) : Place L))
      rw [FinitePlace.card_decompositionGroup, IsGalois.card_aut_eq_finrank, hL] at h
      exact h
    -- the local degree of `T` at `w` divides `p`: `G_w` is generated by `Frob_w`
    have hdvdT : Place.localDegree K (Sum.inl w : Place T) ∣ p := by
      have h := FinitePlace.card_decompositionGroup K w
      rw [← FinitePlace.zpowers_frobenius K w hwe, Nat.card_zpowers] at h
      have h' : Module.finrank (w.comap K).completion w.completion ∣ p :=
        h ▸ orderOf_dvd_of_pow_eq_one (hpow _)
      exact h'
    rcases (Nat.dvd_prime hp).1 hdvdL with h1 | h1
    · -- `w|_K` splits in `L`: `Frob_w(T/L) ∈ G_w(T/K) = ⟨f (w|_K)⟩`
      have hmem : (ρ (w.comap K)).frobenius K ∈ Subgroup.closure (f '' P) :=
        Subgroup.subset_closure ⟨w.comap K, hP w hwS hwT h1, rfl⟩
      refine Subgroup.zpowers_le.2 hmem ?_
      rw [FinitePlace.zpowers_frobenius K (ρ (w.comap K)) (hwT _ (hρ _)),
        ← hD w (ρ (w.comap K)) (hρ _).symm]
      exact MulAction.mem_stabilizer_iff.2 (MulAction.mem_stabilizer_iff.1
        (FinitePlace.frobenius_mem_decompositionGroup L w))
    · -- `w|_K` is inert in `L`: `G_w(T/L)` is trivial, so `Frob_w(T/L) = 1`
      have hTL := Place.localDegree_mul_localDegree (K := K) (M := L) (Sum.inl w : Place T)
      have heq : (Place.comap L (Sum.inl w : Place T)).localDegree K =
          Place.localDegree K (Sum.inl w : Place T) :=
        Nat.dvd_antisymm (Dvd.intro_left _ hTL) (h1 ▸ hdvdT)
      have hfrob : w.frobenius L = 1 := by
        have := FinitePlace.frobenius_mem_decompositionGroup L w
        rwa [FinitePlace.decompositionGroup_eq_bot_of_localDegree_eq K L w heq,
          Subgroup.mem_bot] at this
      rw [hfrob, map_one]
      exact one_mem _
  -- a basis of the `𝔽_p`-vector space `Gal(T/L)` among the generators
  obtain ⟨t, htP, htcard, htcl⟩ :=
    Subgroup.exists_finset_card_eq_closure_image_eq (fun x _ ↦ hpow x) hcard hclosure
  refine ⟨t, htcard, fun v hv ↦ (htP hv).1, fun v hv ↦ (htP hv).2.2, fun v ↦ ρ v,
    fun v ↦ hρ v, ?_⟩
  rw [← htcl, Set.image_eq_range]
  rfl

/-- Chevalley's auxiliary places for a subextension `L ⊆ T` cyclic of degree `p`: a set `S'` of
exactly `s - 1` finite places outside `S`, each splitting completely in `L`, whose Frobenius
elements `Frob_v(T/K)` generate (hence form a basis of) `Gal(T/L) ≅ (ℤ/p)^{s-1}`. -/
-- blueprint: thm:chevalley-places
structure IsChevalleyPlaces [IsGlobalField K] (S : Finset (Place K)) (p : ℕ)
    [FiniteDimensional K (chevalleyField K S p)] [IsGalois K (chevalleyField K S p)]
    [IsGlobalField (chevalleyField K S p)] (L : IntermediateField K (chevalleyField K S p))
    (S' : Finset (FinitePlace K)) : Prop where
  /-- `#S' = s - 1`. -/
  card_eq : S'.card = S.card - 1
  /-- The places of `S'` lie outside `S`. -/
  notMem : ∀ v ∈ S', Sum.inl v ∉ S
  /-- The places of `S'` split completely in `L`. -/
  splits : ∀ v ∈ S', ∀ w : FinitePlace L, w.comap K = v →
    w.ramificationIdx K = 1 ∧ w.inertiaDeg K = 1
  /-- The Frobenius elements of `S'` in `Gal(T/K)` generate `Gal(T/L)`. -/
  closure_frobenius : ∃ w : S' → FinitePlace (chevalleyField K S p),
    (∀ v, (w v).comap K = v) ∧
      Subgroup.closure (Set.range fun v => (w v).frobenius K) = L.fixingSubgroup

/-- **Chevalley's auxiliary places**: for `L ⊆ T` cyclic of degree `p` over `K` there is a set `S'`
of `s - 1` places as in `IsChevalleyPlaces`. (Proof of NSW (8.1.1), not in NSW; hard node 5.)

`T / K` is abelian of exponent `p` (Kummer theory, `Field.isAbelianGalois_kummerExtension`, the
Kummer group `K_Sˣ Kˣᵖ / Kˣᵖ` being finite, `index_range_powMonoidHom_subgroupOf_sUnits_sup`) of
degree `p ^ s` with `s ≥ 1` (`finrank_chevalleyField`), so this is
`exists_finset_closure_frobenius_eq_fixingSubgroup`. The hypotheses that `L / K` is Galois and
cyclic are not used: they follow from `T / K` abelian and `[L : K] = p`. -/
-- blueprint: thm:chevalley-places
theorem exists_chevalley_places [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) [FiniteDimensional K (chevalleyField K S p)]
    [IsGalois K (chevalleyField K S p)] [IsGlobalField (chevalleyField K S p)]
    (L : IntermediateField K (chevalleyField K S p)) [IsGalois K L] [IsCyclic Gal(L/K)]
    (hLp : Module.finrank K L = p) :
    ∃ S' : Finset (FinitePlace K), IsChevalleyPlaces K S p L S' := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  -- `T / K` is abelian of exponent `p` (Kummer theory)
  obtain ⟨hab, hexp⟩ := Field.isAbelianGalois_kummerExtension K (SeparableClosure K)
    (sUnits K S ⊔ (powMonoidHom p : Kˣ →* Kˣ).range) p hp le_sup_right
    (Subgroup.finiteIndex_iff.2 (by
      rw [index_range_powMonoidHom_subgroupOf_sUnits_sup K p S hS.infinitePlaces_subset
        hS.nonempty]
      exact pow_ne_zero _ (NeZero.ne p)))
  have : IsAbelianGalois K (chevalleyField K S p) := hab
  have hpow (σ : Gal(chevalleyField K S p/K)) : σ ^ p = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.1 hexp σ
  -- `[T : K] = p ^ s` with `s ≥ 1`
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 :=
    ⟨S.card - 1, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 hS.nonempty)).symm⟩
  obtain ⟨S', hcard, hS', hsplit, hfrob⟩ :=
    exists_finset_closure_frobenius_eq_fixingSubgroup K hpow
      ((finrank_chevalleyField K p hp S hS).trans (congrArg (p ^ ·) hn)) S L hLp
  exact ⟨S', ⟨by rw [hcard, hn, Nat.add_sub_cancel], hS', hsplit, hfrob⟩⟩

/-- `E_S = ∏_{v ∈ S} K_vˣᵖ × ∏_{v ∉ S} 𝒪_vˣ ≤ J_{K,S}`. (Hard node 5 (b).) -/
-- blueprint: thm:s-ideles-pow-index
def IdeleGroup.chevalleySubgroup (S : Finset (Place K)) (p : ℕ) : Subgroup (IdeleGroup K) :=
  (⨅ (v : Place K) (_ : v ∈ S),
      (powMonoidHom p : (v.completion)ˣ →* (v.completion)ˣ).range.comap
        (IdeleGroup.component K v)) ⊓
    IdeleGroup.sIdeles K S

/-- **The index of a subgroup of `J_{K,S}` cut out at finitely many places of `S`**: for finite
sets `T ⊆ S` of places and subgroups `H_v ≤ K_vˣ`, the `S`-idèles whose components at the places
`v ∈ T` lie in `H_v` have index `∏_{v ∈ T} [K_vˣ : H_v]` in `J_{K,S}`. The components at the places
of `T` give a homomorphism `J_{K,S} → ∏_{v ∈ T} K_vˣ / H_v` with this kernel, onto because an
`S`-idèle may have any components at the places of `S ⊇ T`: `∏_{v ∈ T} x_v`, with `x_v ∈ K_vˣ` at
`v` and `1` elsewhere, is one. (Not in NSW; standard. For `T = S` and `H_v = K_vˣᵖ` it is the
first equality of `index_chevalleySubgroup`, `[J_{K,S} : E_S] = ∏_{v ∈ S} [K_vˣ : K_vˣᵖ]`; for
Chevalley's core subgroup `D` it is the same count in `J_{K,S ∪ S'}`.) -/
-- blueprint: thm:s-ideles-pow-index
theorem IdeleGroup.relIndex_iInf_comap_component_sIdeles {S T : Finset (Place K)} (hTS : T ⊆ S)
    (H : (v : Place K) → Subgroup (v.completion)ˣ) :
    (⨅ (v : Place K) (_ : v ∈ T), (H v).comap (IdeleGroup.component K v)).relIndex
        (IdeleGroup.sIdeles K S) = ∏ v ∈ T, (H v).index := by
  -- the components at the places of `T`, modulo the `H_v`
  let f : IdeleGroup.sIdeles K S →* ((v : T) → ((v : Place K).completion)ˣ ⧸ H v) :=
    MonoidHom.pi fun v ↦ (QuotientGroup.mk' (H v)).comp
      ((IdeleGroup.component K v).comp (IdeleGroup.sIdeles K S).subtype)
  -- its kernel is the subgroup of the statement
  have hker : f.ker = (⨅ (v : Place K) (_ : v ∈ T),
      (H v).comap (IdeleGroup.component K v)).subgroupOf (IdeleGroup.sIdeles K S) := by
    ext α
    simp only [MonoidHom.mem_ker, funext_iff, MonoidHom.pi_apply, MonoidHom.coe_comp,
      QuotientGroup.coe_mk', Subgroup.coe_subtype, Function.comp_apply, Pi.one_apply,
      QuotientGroup.eq_one_iff, Subtype.forall, Subgroup.mem_subgroupOf, Subgroup.mem_iInf,
      Subgroup.mem_comap, f]
  -- it is onto: `∏_{v ∈ T} x_v` (`x_v` at `v`, `1` elsewhere) is an `S`-idèle
  have hsurj : Function.Surjective f := by
    intro q
    choose x hx using fun v : T ↦ QuotientGroup.mk_surjective (q v)
    have hmem (v : T) : IdeleGroup.ofCompletion K v (x v) ∈ IdeleGroup.sIdeles K S :=
      Subgroup.mem_iInf.2 fun u ↦ Subgroup.mem_iInf.2 fun hu ↦ by
        rw [Subgroup.mem_comap, IdeleGroup.component_ofCompletion_of_ne
          (fun h : u = (v : Place K) ↦ hu (h ▸ hTS v.property))]
        exact one_mem _
    refine ⟨⟨∏ v : T, IdeleGroup.ofCompletion K v (x v), Subgroup.prod_mem _ fun v _ ↦ hmem v⟩,
      funext fun v ↦ ?_⟩
    simp only [f, MonoidHom.pi_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
      QuotientGroup.mk'_apply]
    rw [map_prod (IdeleGroup.component K v), Fintype.prod_eq_single v fun u hu ↦
      IdeleGroup.component_ofCompletion_of_ne (fun h : (v : Place K) = u ↦
        hu (Subtype.ext h.symm)) _, IdeleGroup.component_ofCompletion_self, hx]
  rw [Subgroup.relIndex, ← hker, Subgroup.index_ker (G := IdeleGroup.sIdeles K S)
    (G' := (v : T) → ((v : Place K).completion)ˣ ⧸ H v) f, MonoidHom.range_eq_top.2 hsurj,
    Subgroup.card_top, Nat.card_pi, ← Finset.prod_coe_sort T]
  simp only [Subgroup.index_eq_card]

/-- `[J_{K,S} : E_S] = ∏_{v ∈ S} [K_vˣ : K_vˣᵖ] = p^{2s}` (local indices and the product formula,
`p` being an `S`-unit). (Proof of NSW (8.1.1), not in NSW; hard node 5 (b).)

The first equality is `relIndex_iInf_comap_component_sIdeles` for `T = S`. At every place
`[K_vˣ : K_vˣᵖ] = p · #μ_p(K_v) / |p|_v` (`Place.index_range_powMonoidHom`), and `#μ_p(K_v) = p`, a
primitive `p`-th root of unity of `K` staying one in `K_v`; so the product is
`p^{2s} / ∏_{v ∈ S} |p|_v`. The places outside `S` are finite places not above `p`, so `p` is an
`S`-unit and `|p|_v = 1` for `v ∉ S` (`IdeleGroup.mulSupport_normalizedAbs_subset`); hence
`∏_{v ∈ S} |p|_v = ∏_v |p|_v = 1` by the product formula (`Place.finprod_normalizedAbs_algebraMap`).
Of the hypotheses on `S` only `S ⊇ S_∞` and that `S` contains the places above `p` are used, and of
the primality of `p` only `p ≠ 0`. -/
-- blueprint: thm:s-ideles-pow-index
theorem IdeleGroup.index_chevalleySubgroup [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) :
    ((IdeleGroup.chevalleySubgroup K S p).subgroupOf (IdeleGroup.sIdeles K S)).index =
      p ^ (2 * S.card) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
  -- `p` is an `S`-unit: `S` contains the places above `p`
  have hpS : Units.mk0 (p : K) hp ∈ sUnits K S := by
    simp only [sUnits, Subgroup.mem_iInf, ValuationSubring.mem_unitGroup_iff, Units.val_mk0]
    intro v hv
    exact le_antisymm ((v.val.valuation_le_one_iff _).2 (natCast_mem _ p))
      (not_lt.1 fun h ↦ hv (hS.mem_of_valuation_lt_one v h))
  -- the product formula: `∏_{v ∈ S} |p|_v = ∏_v |p|_v = 1`
  have hsupp := IdeleGroup.mulSupport_normalizedAbs_subset hS.infinitePlaces_subset
    ((IdeleGroup.unitEmbedding_mem_sIdeles_iff K S _).2 hpS)
  have hprod : ∏ v ∈ S, v.normalizedAbs (algebraMap K v.completion (p : K)) = 1 :=
    (finprod_eq_prod_of_mulSupport_subset _ hsupp).symm.trans
      (Place.finprod_normalizedAbs_algebraMap hp)
  simp only [map_natCast] at hprod
  -- the local indices: `[K_vˣ : K_vˣᵖ] = p · #μ_p(K_v) / |p|_v = p² / |p|_v`
  have hloc (v : Place K) :
      ((powMonoidHom p : (v.completion)ˣ →* (v.completion)ˣ).range.index : ℝ) =
        p * p / v.normalizedAbs (p : v.completion) := by
    rw [Place.index_range_powMonoidHom v p hp,
      (hζ.map_of_injective (algebraMap K v.completion).injective).card_rootsOfUnity]
  rw [IdeleGroup.chevalleySubgroup, Subgroup.inf_subgroupOf_right, ← Subgroup.relIndex,
    IdeleGroup.relIndex_iInf_comap_component_sIdeles K le_rfl]
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_prod, Finset.prod_congr rfl fun v _ ↦ hloc v, Finset.prod_div_distrib,
    Finset.prod_const, ← NNReal.coe_prod, hprod, NNReal.coe_one, div_one, ← sq, ← pow_mul,
    Nat.cast_pow]

variable {K} in
open IntermediateField in
/-- **`L_w = K_v(α)` for `L = K(α)`**: for a finite extension `L = K(α)` and a place `w ∣ v`, the
image of `α` generates `L_w` over `K_v`. The intermediate field `K_v(α) ⊆ L_w` contains the image
of `L` (its preimage in `L` is an intermediate field of `L / K` containing `α`), it is closed, being
finite-dimensional over `K_v` (`Place.isClosed_of_finiteDimensional`), and `L` is dense in `L_w`
(`Place.denseRange_algebraMap`). (NSW VIII §1: the completion `K_𝔓` is `i_𝔓(K) k_𝔭`; not stated
there in this form.) -/
-- blueprint: thm:chevalley-units-intersection
theorem Place.adjoin_algebraMap_eq_top {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    (v : Place K) (w : Place L) [w.LiesOver v] {α : L} (hα : K⟮α⟯ = ⊤) :
    v.completion⟮algebraMap L w.completion α⟯ = ⊤ := by
  set F := v.completion⟮algebraMap L w.completion α⟯
  -- the image of `L` lies in `F`: its preimage is an intermediate field of `L / K` containing `α`
  let F' : IntermediateField K L :=
    (F.toSubfield.comap (algebraMap L w.completion)).toIntermediateField fun k ↦ by
      rw [Subfield.mem_comap, mem_toSubfield, ← algebraMap_completion_algebraMap v w k]
      exact F.algebraMap_mem _
  have hL (y : L) : algebraMap L w.completion y ∈ F := by
    have h : K⟮α⟯ ≤ F' := adjoin_simple_le_iff.2 (mem_adjoin_simple_self v.completion _)
    rw [hα] at h
    exact h (mem_top (x := y))
  -- `F` is closed in `L_w` (finite-dimensional over `K_v`), and `L` is dense in `L_w`
  have hcl : IsClosed (F : Set w.completion) :=
    isClosed_of_finiteDimensional v F.toSubalgebra.toSubmodule
  exact eq_top_iff.2 fun x _ ↦ hcl.closure_subset_iff.2 (Set.range_subset_iff.2 hL)
    (denseRange_algebraMap w x)

variable {K} in
open IntermediateField in
/-- **A Kummer extension is split at a place where its radicand is a power**: for `L = K(α)`
finite with `αⁿ = a ∈ Kˣ` and `μ_n ⊆ K`, if `a` is an `n`-th power in `K_v`, then `L_w = K_v` for
every place `w ∣ v` of `L`. `L_w = K_v(α)` (`Place.adjoin_algebraMap_eq_top`), and `K_v(α) = K_v`
for an `n`-th root `α` of an `n`-th power of `K_v`, `μ_n ⊆ K_v` (local-cft's
`IntermediateField.adjoin_simple_eq_bot_iff_mem_range_powMonoidHom`). (Proof of NSW (8.1.1), not in
NSW: the local half of "`v` splits completely in `K(a^{1/n})` iff `a ∈ K_vˣⁿ`".) -/
-- blueprint: thm:chevalley-units-intersection
theorem Place.finrank_completion_eq_one_of_pow_eq {L : Type} [Field L] [Algebra K L]
    [FiniteDimensional K L] (v : Place K) (w : Place L) [w.LiesOver v] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] {a : Kˣ} {α : L} (hαa : α ^ n = algebraMap K L a)
    (hα : K⟮α⟯ = ⊤) (ha : Units.map (algebraMap K v.completion : K →* v.completion) a ∈
      (powMonoidHom n : (v.completion)ˣ →* (v.completion)ˣ).range) :
    Module.finrank v.completion w.completion = 1 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have : HasEnoughRootsOfUnity v.completion n :=
    ⟨⟨_, hζ.map_of_injective (algebraMap K v.completion).injective⟩, rootsOfUnity.isCyclic _ _⟩
  have hβ : algebraMap L w.completion α ^ n = algebraMap v.completion w.completion
      (Units.map (algebraMap K v.completion : K →* v.completion) a) := by
    rw [← map_pow, hαa, Units.coe_map, MonoidHom.coe_ofClass,
      algebraMap_completion_algebraMap v w]
  rw [← bot_eq_top_iff_finrank_eq_one, ← Place.adjoin_algebraMap_eq_top v w hα, eq_comm,
    adjoin_simple_eq_bot_iff_mem_range_powMonoidHom n hβ]
  exact ha

variable {K} in
/-- At a finite place `v`, an element of `Kˣ` is a unit of `𝒪_v` iff it is a unit of the valuation
subring `v` of `K` (`FinitePlace.algebraMap_mem_integers_iff` for `a` and `a⁻¹`). (Not in NSW;
bookkeeping.) -/
-- blueprint: thm:chevalley-units-intersection
theorem FinitePlace.unitsMap_algebraMap_mem_units_iff (v : FinitePlace K) (a : Kˣ) :
    Units.map (algebraMap K v.completion : K →* v.completion) a ∈
      v.integers.toSubmonoid.units ↔ a ∈ v.val.unitGroup := by
  rw [ValuationSubring.mem_unitGroup_iff_mem_and_inv_mem, Submonoid.mem_units_iff]
  exact and_congr (v.algebraMap_mem_integers_iff _) (v.algebraMap_mem_integers_iff _)

variable {K} in
open IntermediateField ValuativeRel in
/-- **Kummer extensions are unramified away from the radicand and the exponent**: for
`L = K(α)` finite with `αⁿ = a ∈ Kˣ` and `μ_n ⊆ K`, a finite place `v` with `v(n) = 1` at which
`a` is a unit is unramified in `L`. For `w ∣ v`, `L_w = K_v(α)` (`Place.adjoin_algebraMap_eq_top`)
is generated by an `n`-th root of the unit `a` of `𝒪_v`, `n` being a unit of `𝒪_v`, so `L_w / K_v`
is unramified by the unramified Kummer criterion of local-cft
(`LocalField.isUnramified_iff_of_pow_eq_of_adjoin_eq_top`), i.e. `e(w|v) = 1`
(`FinitePlace.isUnramified_completion_iff`). (Proof of NSW (8.1.1), not in NSW; standard.) -/
-- blueprint: thm:chevalley-units-intersection
theorem FinitePlace.isUnramifiedIn_of_pow_eq [IsGlobalField K] {L : Type} [Field L]
    [Algebra K L] [FiniteDimensional K L] (v : FinitePlace K) (n : ℕ)
    [HasEnoughRootsOfUnity K n] (hn : v.val.valuation (n : K) = 1) {a : Kˣ}
    (ha : a ∈ v.val.unitGroup) {α : L} (hαa : α ^ n = algebraMap K L a) (hα : K⟮α⟯ = ⊤) :
    v.IsUnramifiedIn L := by
  rintro w rfl
  have := IsGlobalField.of_finiteDimensional K L
  rw [isUnramified_completion_iff]
  have hn0 : (n : K) ≠ 0 := fun h ↦ by simp [h] at hn
  have : NeZero n := ⟨fun h ↦ hn0 (by rw [h, Nat.cast_zero])⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have : HasEnoughRootsOfUnity (w.comap K).completion n :=
    ⟨⟨_, hζ.map_of_injective (algebraMap K (w.comap K).completion).injective⟩,
      rootsOfUnity.isCyclic _ _⟩
  -- `n` is a unit of `𝒪[K_v]`
  have hnv : valuation (w.comap K).completion (n : (w.comap K).completion) = 1 := by
    set u := integerUnitOfMemUnits (w.comap K) ((unitsMap_algebraMap_mem_units_iff (w.comap K)
      (Units.mk0 (n : K) hn0)).2 ((ValuationSubring.mem_unitGroup_iff _ _).2 hn))
    have h : valuation (w.comap K).completion ((u : 𝒪[(w.comap K).completion]) :
        (w.comap K).completion) = 1 :=
      (Valuation.integer.integers _).isUnit_iff_valuation_eq_one.1 u.isUnit
    rwa [coe_integerUnitOfMemUnits, Units.coe_map, Units.val_mk0, MonoidHom.coe_ofClass,
      map_natCast] at h
  -- `L_w = K_v(α)`, `αⁿ = a` a unit of `𝒪[K_v]`
  have hβ : (w.comap K).completion⟮algebraMap L w.completion α⟯ = ⊤ :=
    @Place.adjoin_algebraMap_eq_top K _ L _ _ _ (Sum.inl (w.comap K)) (Sum.inl w)
      (Place.liesOver_comap _) α hα
  have hpow : algebraMap L w.completion α ^ n = algebraMap (w.comap K).completion w.completion
      (Units.map (algebraMap K (w.comap K).completion : K →* (w.comap K).completion) a) := by
    rw [← map_pow, hαa, Units.coe_map, MonoidHom.coe_ofClass,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  exact (LocalField.isUnramified_iff_of_pow_eq_of_adjoin_eq_top _ _ n hnv hpow hβ).2
    (Subgroup.mem_sup_left ⟨integerUnitOfMemUnits (w.comap K)
      ((unitsMap_algebraMap_mem_units_iff (w.comap K) a).2 ha), Units.ext rfl⟩)

variable {K} in
open IntermediateField in
/-- **Chevalley's criterion for global `p`-th powers**: let `S` be as in `IsChevalleySet`, `S₁` a
finite set of places and `b ∈ K_{S₁}ˣ` a `p`-th power in `K_v` at every `v ∈ S`. If every `S`-idèle
`β` can be multiplied by some `c ∈ K_Sˣ` so that `c β` is a `p`-th power in `K_v` at every
`v ∈ S₁ ∖ S`, then `b` is a `p`-th power in `Kˣ`. (Proof of NSW (8.1.1), not in NSW; hard node 5
(c): the common core of `sUnits_inf_chevalleySubgroup`, where `S₁ = S` and `c = 1`, and of
`inf_chevalleyCoreSubgroup_eq_pow`, where `S₁ = S ∪ S'` and `c` is given by
`exists_mem_sUnits_forall_exists_pow_eq_mul`.)

Suppose `b ∉ Kˣᵖ`. The Kummer extension `M = K(b^{1/p}) = K(α)`, `αᵖ = b`
(`Field.kummerExtension_closure_singleton_sup_eq_adjoin`), is Galois of degree
`[⟨b⟩ Kˣᵖ : Kˣᵖ] = p` (`Field.finrank_kummerExtension`; the class of `b` in `⟨b⟩ / (⟨b⟩ ∩ Kˣᵖ)`
has order `p`), hence cyclic. Every idèle is `x β` with `x ∈ Kˣ` and `β ∈ J_{K,S}`
(`J_K = Kˣ J_{K,S}`), and the `S`-idèle `c β` is a norm from `J_M`, its components being local
norms (`IdeleGroup.mem_range_norm_iff_forall`): at `v ∈ S`, `b` is a `p`-th power in `K_v`, so
`M_w = K_v` (`Place.finrank_completion_eq_one_of_pow_eq`); at `v ∈ S₁ ∖ S`, `(c β)_v = yᵖ` and the
local degree `d = [M_w : K_v]` divides `[M : K] = p`, restriction `Gal(M_w/K_v) → Gal(M/K)` being
injective (`Place.restrictGal_injective`), so `yᵖ = N_{M_w/K_v}(y^{p/d})`; at `v ∉ S ∪ S₁`, `v` is
finite, not above `p`, and `b` is a unit at `v`, so `v` is unramified in `M`
(`FinitePlace.isUnramifiedIn_of_pow_eq`) and the unit `(c β)_v` is a norm
(`Place.exists_mem_units_norm_eq_of_notMem_infiniteOrRamifiedPlaces`). So `N_{M/K} C_M = C_K`,
contradicting the first inequality (`IdeleClassGroup.range_norm_ne_top_of_isCyclic`). The
primality of `p` gives `[M : K] = p` and the cyclicity of `M / K`. -/
-- blueprint: thm:chevalley-units-intersection
theorem IsChevalleySet.mem_range_powMonoidHom [IsGlobalField K] {p : ℕ} [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] {S : Finset (Place K)} (hS : IsChevalleySet K S p)
    (hp : (p : K) ≠ 0) {S₁ : Finset (Place K)} {b : Kˣ} (hb : b ∈ sUnits K S₁)
    (hbS : ∀ v ∈ S, Units.map (algebraMap K v.completion : K →* v.completion) b ∈
      (powMonoidHom p : (v.completion)ˣ →* (v.completion)ˣ).range)
    (hc : ∀ β ∈ IdeleGroup.sIdeles K S, ∃ c ∈ sUnits K S, ∀ v ∈ S₁, v ∉ S →
      IdeleGroup.component K v (IdeleGroup.unitEmbedding K c * β) ∈
        (powMonoidHom p : (v.completion)ˣ →* (v.completion)ˣ).range) :
    b ∈ (powMonoidHom p : Kˣ →* Kˣ).range := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_contra hx
  -- the Kummer extension `M = K(b^{1/p})`, of degree `[⟨b⟩ Kˣᵖ : Kˣᵖ] = p`
  set P := (powMonoidHom p : Kˣ →* Kˣ).range
  set Δ := Subgroup.closure {b} ⊔ P
  set M := Field.kummerExtension K (SeparableClosure K) Δ p
  have hidx : (P.subgroupOf Δ).index = p := by
    rw [← Subgroup.relIndex, Subgroup.relIndex_sup_right, Subgroup.relIndex,
      ← Subgroup.zpowers_eq_closure]
    -- `⟨b⟩ / (⟨b⟩ ∩ Kˣᵖ)` is generated by the class of `b`, of order `p`
    set g : Subgroup.zpowers b ⧸ P.subgroupOf (Subgroup.zpowers b) :=
      QuotientGroup.mk ⟨b, Subgroup.mem_zpowers b⟩
    have hgen (q : Subgroup.zpowers b ⧸ P.subgroupOf (Subgroup.zpowers b)) :
        q ∈ Subgroup.zpowers g := by
      obtain ⟨⟨_, k, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨k, rfl⟩
    rw [Subgroup.index_eq_card, ← orderOf_eq_card_of_forall_mem_zpowers hgen]
    refine orderOf_eq_prime ?_ ?_
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact ⟨b, rfl⟩
    · rw [Ne, QuotientGroup.eq_one_iff]
      exact hx
  have hfin : (P.subgroupOf Δ).FiniteIndex := ⟨hidx ▸ NeZero.ne p⟩
  obtain ⟨_, _⟩ :=
    Field.isGalois_kummerExtension K (SeparableClosure K) Δ p hp le_sup_right hfin
  have hdeg : Module.finrank K M = p :=
    (Field.finrank_kummerExtension K (SeparableClosure K) Δ p hp le_sup_right hfin).trans hidx
  have := IsGlobalField.of_finiteDimensional K M
  have : IsCyclic Gal(M/K) := isCyclic_of_prime_card (p := p)
    ((IsGalois.card_aut_eq_finrank K M).trans hdeg)
  -- `M = K(α)` with `αᵖ = b`
  have : NeZero (p : SeparableClosure K) :=
    ⟨by rw [← map_natCast (algebraMap K (SeparableClosure K))]; exact (map_ne_zero _).2 hp⟩
  obtain ⟨α₀, hα₀⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K (SeparableClosure K) b) p
  have hM : M = K⟮α₀⟯ :=
    Field.kummerExtension_closure_singleton_sup_eq_adjoin K (SeparableClosure K) p b hα₀
  have hmem : α₀ ∈ M := hM ▸ mem_adjoin_simple_self K α₀
  have hαp : (⟨α₀, hmem⟩ : M) ^ p = algebraMap K M b := Subtype.ext (by simpa using hα₀)
  have htop : K⟮(⟨α₀, hmem⟩ : M)⟯ = ⊤ :=
    lift_injective M (by rw [lift_adjoin_simple, lift_top]; exact hM.symm)
  -- `N_{M/K} C_M = C_K`, contradicting the first inequality
  refine IdeleClassGroup.range_norm_ne_top_of_isCyclic K M
    (hdeg ▸ (Fact.out : p.Prime).ne_one) (eq_top_iff.2 fun c _ ↦ ?_)
  obtain ⟨α', rfl⟩ := QuotientGroup.mk_surjective c
  have hα' : α' ∈ IdeleGroup.principalSubgroup K ⊔ IdeleGroup.sIdeles K S := by
    rw [hS.sup_sIdeles_eq_top]
    exact Subgroup.mem_top α'
  obtain ⟨k, hk, β, hβ, rfl⟩ := Subgroup.mem_sup.1 hα'
  obtain ⟨c, hc, hcv⟩ := hc β hβ
  have hcβ : IdeleGroup.unitEmbedding K c * β ∈ IdeleGroup.sIdeles K S :=
    mul_mem ((IdeleGroup.unitEmbedding_mem_sIdeles_iff K S c).2 hc) hβ
  -- the `S`-idèle `c β` is a norm: its components are local norms
  obtain ⟨γ, hγ⟩ := (IdeleGroup.mem_range_norm_iff_forall K M
      (IdeleGroup.unitEmbedding K c * β)).2 fun v ↦ by
    by_cases hv : v ∈ S
    · -- `v ∈ S`: `b` is a `p`-th power in `K_v`, so `M_w = K_v` and every element is a norm
      have h := Place.finrank_completion_eq_one_of_pow_eq v (Place.over M v) p hαp htop
        (hbS v hv)
      exact ⟨Units.map (algebraMap v.completion (Place.over M v).completion :
        v.completion →* (Place.over M v).completion)
          (IdeleGroup.component K v (IdeleGroup.unitEmbedding K c * β)),
        Units.ext (by simp [h])⟩
    by_cases hv₁ : v ∈ S₁
    · -- `v ∈ S₁ ∖ S`: `(c β)_v = yᵖ` with `yᵖ = N_{M_w/K_v}(y^{p/d})`, the local degree `d`
      -- dividing `[M : K] = p`
      obtain ⟨y, hy⟩ := hcv v hv₁ hv
      have hdvd : Module.finrank v.completion (Place.over M v).completion ∣ p := by
        rw [← hdeg, ← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank K M]
        exact Subgroup.card_dvd_of_injective _ (Place.restrictGal_injective v _)
      refine ⟨Units.map (algebraMap v.completion (Place.over M v).completion :
        v.completion →* (Place.over M v).completion)
          (y ^ (p / Module.finrank v.completion (Place.over M v).completion)), Units.ext ?_⟩
      rw [Units.coe_map, Units.coe_map, MonoidHom.coe_ofClass, Algebra.norm_algebraMap, ← hy,
        powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul,
        Nat.div_mul_cancel hdvd]
    · -- `v ∉ S ∪ S₁`: `v` is finite, not above `p`, and `b` is a unit at `v`, so `v` is
      -- unramified in `M`, and the unit `(c β)_v` is a norm
      have hvM : v ∉ infiniteOrRamifiedPlaces K M := fun h ↦ by
        rcases (Set.Finite.mem_toFinset _).1 h with h | ⟨v', hv', rfl⟩
        · exact hv (hS.infinitePlaces_subset h)
        · refine hv' (FinitePlace.isUnramifiedIn_of_pow_eq v' p ?_ ?_ hαp htop)
          · exact le_antisymm ((v'.val.valuation_le_one_iff _).2 (natCast_mem _ p))
              (not_lt.1 fun h ↦ hv (hS.mem_of_valuation_lt_one v' h))
          · exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hb v') hv₁
      obtain ⟨y, -, hy⟩ := Place.exists_mem_units_norm_eq_of_notMem_infiniteOrRamifiedPlaces
        hvM (Place.over M v) (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hcβ v) hv)
      exact ⟨y, hy⟩
  -- so the class of `x β = (x c⁻¹) (c β)` is the norm of the class of `γ`
  have hc' : IdeleGroup.unitEmbedding K c ∈ IdeleGroup.principalSubgroup K := ⟨c, rfl⟩
  refine ⟨QuotientGroup.mk γ, ?_⟩
  rw [IdeleClassGroup.norm, QuotientGroup.map_mk, hγ, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff k).2 hk, (QuotientGroup.eq_one_iff _).2 hc']

/-- `K_Sˣ ∩ E_S = (K_Sˣ)ᵖ`: an `S`-unit which is a `p`-th power at every place of `S` is a global
`p`-th power. (Proof of NSW (8.1.1), not in NSW; hard node 5 (c).)

`⊇` is clear. Conversely, `x ∈ K_Sˣ ∩ E_S` is a `p`-th power in `Kˣ` by Chevalley's criterion
`IsChevalleySet.mem_range_powMonoidHom` with `S₁ = S` and `c = 1`: otherwise the Kummer extension
`M = K(x^{1/p})` would be cyclic of degree `p`, split at the places of `S` and unramified outside
`S`, so that every `S`-idèle would be a norm from `J_M` and, as `J_K = Kˣ J_{K,S}`,
`N_{M/K} C_M = C_K`, against the first inequality. And an `S`-unit which is a `p`-th power in `Kˣ`
is one in `K_Sˣ` (`pow_mem_sUnits_iff`). -/
-- blueprint: thm:chevalley-units-intersection
theorem sUnits_inf_chevalleySubgroup [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) :
    sUnits K S ⊓ (IdeleGroup.chevalleySubgroup K S p).comap (IdeleGroup.unitEmbedding K) =
      (sUnits K S).map (powMonoidHom p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine le_antisymm ?_ ?_
  · -- `⊆`: Chevalley's criterion with `S₁ = S`, nothing to correct
    rintro x ⟨hxS, hxE⟩
    obtain ⟨y, rfl⟩ := hS.mem_range_powMonoidHom hp hxS
      (fun v hv ↦ Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hxE).1 v) hv)
      fun _ _ ↦ ⟨1, one_mem _, fun _ hv hv' ↦ (hv' hv).elim⟩
    exact ⟨y, (pow_mem_sUnits_iff (NeZero.ne p)).1 hxS, rfl⟩
  · -- `⊇`: `yᵖ` is an `S`-unit and a `p`-th power at every place
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨pow_mem hy p, Subgroup.mem_inf.2 ⟨Subgroup.mem_iInf.2 fun v ↦ Subgroup.mem_iInf.2
      fun _ ↦ ⟨IdeleGroup.component K v (IdeleGroup.unitEmbedding K y), ?_⟩,
      (IdeleGroup.unitEmbedding_mem_sIdeles_iff K S _).2 (pow_mem hy p)⟩⟩
    simp only [powMonoidHom_apply, map_pow]

open ValuativeRel Module in
/-- **A Galois extension of local fields acting faithfully on the residue field is unramified**:
for `E / F` finite Galois, if reduction `Gal(E/F) → Gal(ℓ/k)` to the residue field extension
(local-cft's `LocalField.galResidueHom`) is injective, then
`[E : F] = #Gal(E/F) ≤ #Gal(ℓ/k) = f(E/F) ≤ [E : F]`, so `f(E/F) = [E : F]`. The converse of
local-cft's `LocalField.IsUnramified.galResidueHom_bijective`. (Not in NSW; standard.
Dependency-change candidate for local-cft, whose `Unramified/Basic.lean` and
`Unramified/Kummer.lean` inline this count.) -/
-- blueprint: thm:kummer-norm-group
theorem _root_.LocalField.isUnramified_of_galResidueHom_injective (F E : Type) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E]
    [ValuativeExtension F E] [FiniteDimensional F E] [IsGalois F E]
    (hinj : Function.Injective (LocalField.galResidueHom F E)) : LocalField.IsUnramified F E := by
  rw [LocalField.isUnramified_iff_inertiaDeg_eq_finrank]
  have h1 : finrank F E ≤ LocalField.inertiaDeg F E := by
    rw [← IsGalois.card_aut_eq_finrank, ← LocalField.natCard_residueGal_eq_inertiaDeg]
    have : Finite ((𝒪[E] ⧸ 𝓂[E]) ≃ₐ[𝒪[F] ⧸ 𝓂[F]] (𝒪[E] ⧸ 𝓂[E])) :=
      Finite.of_injective _ DFunLike.coe_injective
    exact Nat.card_le_card_of_injective _ hinj
  have hef := LocalField.ramificationIdx_mul_inertiaDeg F E
  have he : LocalField.ramificationIdx F E ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hef
    exact finrank_pos.ne' hef.symm
  have h2 : LocalField.inertiaDeg F E ≤ finrank F E := by
    rw [← hef]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)
  omega

open ValuativeRel IntermediateField in
/-- **Unramified Kummer extensions with several generators**: a finite Galois extension `E / F` of
local fields generated by `n`-th roots of elements of `𝒪_Fˣ Fˣⁿ`, `n` a unit of `𝒪_F`, is
unramified. An automorphism `σ` acting trivially on the residue field fixes every generator `β`:
for `βⁿ = u bⁿ` with `u ∈ 𝒪_Fˣ` and `b ∈ Fˣ`, the `n`-th root `β₀ = β / b` of `u` is a unit of
`𝒪_E` with `σ β₀ ≡ β₀`, and `(σ β₀ - β₀) ∑ᵢ (σ β₀)ⁱ β₀ⁿ⁻¹⁻ⁱ = (σ β₀)ⁿ - β₀ⁿ = 0`, the sum being
`≡ n β₀ⁿ⁻¹`, a unit. So `Gal(E/F) → Gal(ℓ/k)` is injective
(`LocalField.isUnramified_of_galResidueHom_injective`). This is the argument of local-cft's
`LocalField.isUnramified_of_pow_eq_of_adjoin_eq_top` for several generators (that lemma treats one
generator and proves the Galois property, which is assumed here); `μ_n ⊆ F` is not needed. (Not in
NSW; standard. Dependency-change candidate for local-cft, next to that lemma.) -/
-- blueprint: thm:kummer-norm-group
theorem _root_.LocalField.isUnramified_of_forall_pow_eq_of_adjoin_eq_top (F E : Type) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E]
    [ValuativeExtension F E] [FiniteDimensional F E] [IsGalois F E] (n : ℕ)
    (hn : valuation F (n : F) = 1) {s : Set E} (hs : adjoin F s = ⊤)
    (h : ∀ β ∈ s, ∃ a ∈ (Units.map (𝒪[F].subtype : 𝒪[F] →* F)).range ⊔
      (powMonoidHom n : Fˣ →* Fˣ).range, β ^ n = algebraMap F E a) :
    LocalField.IsUnramified F E := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  -- `n` is a unit of `𝒪[E]`
  have hnu : IsUnit (n : 𝒪[E]) := by
    have h : IsUnit (n : 𝒪[F]) :=
      (Valuation.integer.integers _).isUnit_iff_valuation_eq_one.mpr (by simpa using hn)
    simpa using h.map (algebraMap 𝒪[F] 𝒪[E])
  refine LocalField.isUnramified_of_galResidueHom_injective F E
    ((injective_iff_map_eq_one _).2 fun σ hσ ↦ ?_)
  -- `σ` fixes every generator
  have hfix (β : E) (hβ : β ∈ s) : σ β = β := by
    obtain ⟨a, ha, hβa⟩ := h β hβ
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp ha
    have hb : algebraMap F E (b : F) ≠ 0 := by simp
    -- `β₀ = β / b` is an `n`-th root of the unit `u`
    set β₀ : E := β / algebraMap F E b with hβ₀def
    have hβ₀ : β₀ ^ n = algebraMap F E ((u : 𝒪[F]) : F) := by
      rw [div_pow, hβa, ← map_pow, ← map_div₀]
      congr 1
      simp
    -- `β₀` is a unit of `𝒪[E]`
    have hβint : β₀ ∈ 𝒪[E] := by
      rw [Valuation.mem_integer_iff, ← (valuation E).vle_one_iff]
      refine vle_one_of_eval_eq_zero
        (p := (Polynomial.X ^ n - Polynomial.C (u : 𝒪[F])).map
          ((algebraMap F E).comp (algebraMap 𝒪[F] F)))
        ((Polynomial.monic_X_pow_sub_C _ hn0).map _) (fun i ↦ ?_) ?_
      · rw [Polynomial.coeff_map, RingHom.comp_apply, ← map_one (algebraMap F E),
          ValuativeExtension.vle_iff_vle, (valuation F).vle_one_iff]
        exact ((Polynomial.X ^ n - Polynomial.C (u : 𝒪[F])).coeff i).property
      · simp [hβ₀, Algebra.algebraMap_ofSubsemiring_apply]
    set β' : 𝒪[E] := ⟨β₀, hβint⟩
    have hβn : β' ^ n = algebraMap 𝒪[F] 𝒪[E] u :=
      Subtype.ext (by rw [SubmonoidClass.coe_pow, Valuation.HasExtension.val_algebraMap, ← hβ₀])
    have hβu : IsUnit β' := (isUnit_pow_iff hn0).mp (hβn ▸ u.isUnit.map _)
    have hmem : σ • β' - β' ∈ 𝓂[E] := by
      rw [← Ideal.Quotient.eq, ← LocalField.galResidueHom_apply_mk, hσ, AlgEquiv.one_apply]
    have hpow : (σ • β') ^ n = β' ^ n := by
      rw [← smul_pow', hβn, smul_algebraMap]
    -- `∑ᵢ (σ β₀)ⁱ β₀ⁿ⁻¹⁻ⁱ ≡ n β₀ⁿ⁻¹ (mod 𝓂[E])` is a unit
    have hS : IsUnit (∑ i ∈ Finset.range n, (σ • β') ^ i * β' ^ (n - 1 - i)) := by
      have hres : IsLocalRing.residue 𝒪[E] (σ • β') = IsLocalRing.residue 𝒪[E] β' := by
        rwa [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_sum]
      calc ∑ i ∈ Finset.range n, IsLocalRing.residue 𝒪[E] ((σ • β') ^ i * β' ^ (n - 1 - i))
          = ∑ i ∈ Finset.range n, IsLocalRing.residue 𝒪[E] β' ^ (n - 1) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [map_mul, map_pow, map_pow, hres, ← pow_add]
              congr 1
              have := Finset.mem_range.mp hi
              omega
        _ = IsLocalRing.residue 𝒪[E] (n : 𝒪[E]) * IsLocalRing.residue 𝒪[E] β' ^ (n - 1) := by
            simp
        _ ≠ 0 := mul_ne_zero ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hnu)
            (pow_ne_zero _ ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hβu))
    have hσβ : σ • β' = β' := by
      have h0 : (∑ i ∈ Finset.range n, (σ • β') ^ i * β' ^ (n - 1 - i)) * (σ • β' - β') = 0 := by
        rw [geom_sum₂_mul, hpow, sub_self]
      exact sub_eq_zero.mp ((hS.mul_right_eq_zero).mp h0)
    have hσβ₀ : σ β₀ = β₀ := congrArg Subtype.val hσβ
    rw [← div_mul_cancel₀ β hb, map_mul, ← hβ₀def, hσβ₀, AlgEquiv.commutes]
  -- the generators generate `E`, so `σ = 1`
  have hsalg : Algebra.adjoin F s = ⊤ := by
    rw [← adjoin_toSubalgebra_of_isAlgebraic fun x _ ↦ IsAlgebraic.of_finite F x, hs,
      top_toSubalgebra]
  have : (σ : E →ₐ[F] E) = AlgHom.id F E := AlgHom.ext_of_adjoin_eq_top hsalg hfix
  exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun this x

variable {K} in
open IntermediateField in
/-- **`L_w` is generated over `K_v` by any set generating `L / K`**: for `L / K` finite, a place
`w ∣ v` and `s ⊆ L` with `K(s) = L`, `K_v(s) = L_w`. As for one generator
(`Place.adjoin_algebraMap_eq_top`): `K_v(s)` contains the image of `L`, its preimage being an
intermediate field of `L / K` containing `s`; it is closed, being finite-dimensional over `K_v`
(`Place.isClosed_of_finiteDimensional`); and `L` is dense in `L_w` (`Place.denseRange_algebraMap`).
(NSW VIII §1: the completion `K_𝔓` is `i_𝔓(K) k_𝔭`; not stated there in this form.) -/
-- blueprint: thm:kummer-norm-group
theorem Place.adjoin_image_algebraMap_eq_top {L : Type} [Field L] [Algebra K L]
    [FiniteDimensional K L] (v : Place K) (w : Place L) [w.LiesOver v] {s : Set L}
    (hs : adjoin K s = ⊤) : adjoin v.completion (algebraMap L w.completion '' s) = ⊤ := by
  set F := adjoin v.completion (algebraMap L w.completion '' s)
  -- the image of `L` lies in `F`: its preimage is an intermediate field of `L / K` containing `s`
  let F' : IntermediateField K L :=
    (F.toSubfield.comap (algebraMap L w.completion)).toIntermediateField fun k ↦ by
      rw [Subfield.mem_comap, mem_toSubfield, ← algebraMap_completion_algebraMap v w k]
      exact F.algebraMap_mem _
  have hL (y : L) : algebraMap L w.completion y ∈ F := by
    have h : adjoin K s ≤ F' :=
      adjoin_le_iff.2 fun x hx ↦ subset_adjoin v.completion _ ⟨x, hx, rfl⟩
    rw [hs] at h
    exact h (mem_top (x := y))
  -- `F` is closed in `L_w` (finite-dimensional over `K_v`), and `L` is dense in `L_w`
  have hcl : IsClosed (F : Set w.completion) :=
    isClosed_of_finiteDimensional v F.toSubalgebra.toSubmodule
  exact eq_top_iff.2 fun x _ ↦ hcl.closure_subset_iff.2 (Set.range_subset_iff.2 hL)
    (denseRange_algebraMap w x)

variable {K} in
open ValuativeRel in
/-- An element of `v.unitGroup · Kˣⁿ` maps into `𝒪_vˣ K_vˣⁿ`, written with local-cft's
`𝒪[K_v]ˣ ⊆ K_vˣ` as in its unramified Kummer criterion: units at `v` are units of `𝒪_v`
(`FinitePlace.unitsMap_algebraMap_mem_units_iff`), and `n`-th powers map to `n`-th powers. (Not in
NSW; bookkeeping.) -/
-- blueprint: thm:kummer-norm-group
theorem FinitePlace.unitsMap_algebraMap_mem_sup_range_powMonoidHom (v : FinitePlace K) (n : ℕ)
    {a : Kˣ} (ha : a ∈ v.val.unitGroup ⊔ (powMonoidHom n).range) :
    Units.map (algebraMap K v.completion : K →* v.completion) a ∈
      (Units.map (𝒪[v.completion].subtype : 𝒪[v.completion] →* v.completion)).range ⊔
        (powMonoidHom n).range := by
  have h : v.val.unitGroup ⊔ (powMonoidHom n).range ≤
      ((Units.map (𝒪[v.completion].subtype : 𝒪[v.completion] →* v.completion)).range ⊔
        (powMonoidHom n).range).comap
          (Units.map (algebraMap K v.completion : K →* v.completion)) := by
    refine sup_le (fun u hu ↦ Subgroup.mem_sup_left ⟨integerUnitOfMemUnits v
      ((unitsMap_algebraMap_mem_units_iff v u).2 hu), Units.ext rfl⟩) ?_
    rintro _ ⟨b, rfl⟩
    exact Subgroup.mem_sup_right ⟨Units.map (algebraMap K v.completion : K →* v.completion) b,
      (map_pow _ b n).symm⟩
  exact h ha

variable {K} in
open IntermediateField ValuativeRel in
/-- **Kummer extensions are unramified at the finite places not above the exponent at which the
radicands are units**: for `Δ ≤ Kˣ` such that `M = K(Δ^{1/n}) ⊆ Kˢᵉᵖ` is finite Galois over `K`, a
finite place `v` with `v(n) = 1` and `Δ ⊆ v.unitGroup · Kˣⁿ` is unramified in `M`. For `w ∣ v`,
`M_w` is generated over `K_v` by the images of the `n`-th roots in `M` of the elements of `Δ`
(`Place.adjoin_image_algebraMap_eq_top`), whose `n`-th powers lie in `𝒪_vˣ K_vˣⁿ`
(`FinitePlace.unitsMap_algebraMap_mem_sup_range_powMonoidHom`); so the Galois extension `M_w / K_v`
(`FinitePlace.isGalois_completion`) is unramified
(`LocalField.isUnramified_of_forall_pow_eq_of_adjoin_eq_top`), i.e. `e(w|v) = 1`
(`FinitePlace.isUnramified_completion_iff`). The several-radicand form of
`FinitePlace.isUnramifiedIn_of_pow_eq`. (Proof of NSW (8.1.1), not in NSW; standard.) -/
-- blueprint: thm:kummer-norm-group
theorem FinitePlace.isUnramifiedIn_kummerExtension [IsGlobalField K] (v : FinitePlace K) (n : ℕ)
    (hn : v.val.valuation (n : K) = 1) {Δ : Subgroup Kˣ}
    (hΔ : Δ ≤ v.val.unitGroup ⊔ (powMonoidHom n).range)
    [FiniteDimensional K (Field.kummerExtension K (SeparableClosure K) Δ n)]
    [IsGalois K (Field.kummerExtension K (SeparableClosure K) Δ n)] :
    v.IsUnramifiedIn (Field.kummerExtension K (SeparableClosure K) Δ n) := by
  set M := Field.kummerExtension K (SeparableClosure K) Δ n
  rintro w rfl
  have := IsGlobalField.of_finiteDimensional K M
  rw [isUnramified_completion_iff]
  have := isGalois_completion K w
  have hn0 : (n : K) ≠ 0 := fun h ↦ by simp [h] at hn
  -- `n` is a unit of `𝒪[K_v]`
  have hnv : valuation (w.comap K).completion (n : (w.comap K).completion) = 1 := by
    set u := integerUnitOfMemUnits (w.comap K) ((unitsMap_algebraMap_mem_units_iff (w.comap K)
      (Units.mk0 (n : K) hn0)).2 ((ValuationSubring.mem_unitGroup_iff _ _).2 hn))
    have h : valuation (w.comap K).completion ((u : 𝒪[(w.comap K).completion]) :
        (w.comap K).completion) = 1 :=
      (Valuation.integer.integers _).isUnit_iff_valuation_eq_one.1 u.isUnit
    rwa [coe_integerUnitOfMemUnits, Units.coe_map, Units.val_mk0, MonoidHom.coe_ofClass,
      map_natCast] at h
  -- the `n`-th roots of the elements of `Δ` generate `M`
  set s : Set M := {β | ∃ a ∈ Δ, β ^ n = algebraMap K M a}
  have hs : adjoin K s = ⊤ := by
    refine lift_injective M ?_
    rw [lift_adjoin, lift_top]
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin_le_iff.2 fun α ⟨a, ha, hα⟩ ↦ ?_)
    · rintro _ ⟨β, -, rfl⟩
      exact β.property
    · exact subset_adjoin K _ ⟨⟨α, Field.mem_kummerExtension_of_pow_eq ha hα⟩, ⟨a, ha,
        Subtype.ext (by simpa using hα)⟩, rfl⟩
  have hβ : adjoin (w.comap K).completion (algebraMap M w.completion '' s) = ⊤ :=
    @Place.adjoin_image_algebraMap_eq_top K _ M _ _ _ (Sum.inl (w.comap K)) (Sum.inl w)
      (Place.liesOver_comap _) s hs
  refine LocalField.isUnramified_of_forall_pow_eq_of_adjoin_eq_top _ _ n hnv hβ ?_
  rintro _ ⟨β, ⟨a, ha, hβa⟩, rfl⟩
  refine ⟨Units.map (algebraMap K (w.comap K).completion : K →* (w.comap K).completion) a,
    FinitePlace.unitsMap_algebraMap_mem_sup_range_powMonoidHom _ n (hΔ ha), ?_⟩
  rw [← map_pow, hβa, Units.coe_map, MonoidHom.coe_ofClass,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

variable {K} in
/-- **In a Galois extension of exponent dividing `n`, the `n`-th powers are local norms**: for
`L / K` finite Galois with `Gal(L/K)` of exponent dividing `n` and a place `w ∣ v`,
`K_vˣⁿ ⊆ N_{L_w/K_v}(L_wˣ)`. `Gal(L_w/K_v)` embeds into `Gal(L/K)`
(`FinitePlace.restrictDecompositionGroup_injective` at finite places, the inverse of
`NumberField.InfinitePlace.decompositionGroupMulEquivGal` at infinite places), so `τⁿ = 1` for its
elements `τ`; by local reciprocity `K_vˣ / N(L_wˣ) ≅ Gal(L_w/K_v)ᵃᵇ` (local-cft's
`LocalField.normResidueMulEquiv`, resp. `NumberField.InfinitePlace.normResidueMulEquiv`), the class
of `xⁿ` is an `n`-th power in a group of exponent dividing `n`, hence trivial. (NSW (7.2.11),
(7.2.17), applied in the proof of NSW (8.1.1); not stated in NSW.) -/
-- blueprint: thm:kummer-norm-group
theorem Place.range_powMonoidHom_le_range_unitsMap_norm [IsGlobalField K] {L : Type} [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {n : ℕ}
    (hn : Monoid.exponent Gal(L/K) ∣ n) (v : Place K) (w : Place L) [w.LiesOver v] :
    (powMonoidHom n : (v.completion)ˣ →* (v.completion)ˣ).range ≤
      (Units.map (Algebra.norm v.completion : w.completion →* v.completion)).range := by
  have hσ (σ : Gal(L/K)) : σ ^ n = 1 := Monoid.exponent_dvd_iff_forall_pow_eq_one.1 hn σ
  have := IsGlobalField.of_finiteDimensional K L
  obtain ⟨rfl⟩ := ‹w.LiesOver v›
  rcases w with w | w
  · -- a finite place: `K_vˣ / N(L_wˣ) ≃* Gal(L_w/K_v)ᵃᵇ`
    have := FinitePlace.isGalois_completion K w
    have key (y : ((w.comap K).completion)ˣ) : y ^ n ∈ (Units.map
        (Algebra.norm (w.comap K).completion : w.completion →* (w.comap K).completion)).range := by
      let e := LocalField.normResidueMulEquiv (w.comap K).completion w.completion
      refine (QuotientGroup.eq_one_iff _).1 (e.map_eq_one_iff.1 ?_)
      obtain ⟨τ, hτ⟩ := Group.Abelianization.surjective_of _ (e (QuotientGroup.mk y))
      have hτn : τ ^ n = 1 := FinitePlace.restrictDecompositionGroup_injective K w
        (Subtype.ext (by rw [map_pow, map_one, Subgroup.coe_pow, hσ, Subgroup.coe_one]))
      rw [QuotientGroup.mk_pow, map_pow, ← hτ, ← map_pow, hτn, map_one]
    rintro _ ⟨y, rfl⟩
    exact key y
  · -- an infinite place: `K_vˣ / N(L_wˣ) ≃* Gal(L_w/K_v)`
    let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    have key (y : ((w.comap (algebraMap K L)).Completion)ˣ) : y ^ n ∈ (Units.map
        (Algebra.norm (w.comap (algebraMap K L)).Completion :
          w.Completion →* (w.comap (algebraMap K L)).Completion)).range := by
      let e := NumberField.InfinitePlace.normResidueMulEquiv (w.comap (algebraMap K L)) w
      let d := NumberField.InfinitePlace.decompositionGroupMulEquivGal (K := K) w
      have hτn (τ : MulAction.stabilizer Gal(L/K) w) : τ ^ n = 1 :=
        Subtype.ext (by rw [Subgroup.coe_pow, hσ, Subgroup.coe_one])
      refine (QuotientGroup.eq_one_iff _).1 (e.map_eq_one_iff.1 ?_)
      rw [QuotientGroup.mk_pow, map_pow, ← d.apply_symm_apply (e _), ← map_pow, hτn, map_one]
    rintro _ ⟨y, rfl⟩
    exact key y

/-- **The index of `Kˣ E` through a subgroup of `S`-idèles**: let `S` be a finite set of places
with `J_K = Kˣ J_{K,S}`, let `n ≠ 0`, and let `E ≤ J_{K,S}` be a subgroup whose global elements
are the `n`-th powers of the `S`-units, `K_Sˣ ∩ E = K_Sˣⁿ`. Then `[J_K : Kˣ E] · [K_Sˣ : K_Sˣⁿ]`
divides `[J_{K,S} : E]`. As `J_K = Kˣ J_{K,S}`, `[J_K : Kˣ E] = [J_{K,S} : J_{K,S} ∩ Kˣ E]`, which
divides `[J_{K,S} : E K_Sˣ]` (`Kˣ ∩ J_{K,S} = K_Sˣ`, `IdeleGroup.unitEmbedding_mem_sIdeles_iff`);
and `[J_{K,S} : E] = [J_{K,S} : E K_Sˣ] · [K_Sˣ : K_Sˣ ∩ E]`, with `K_Sˣ ∩ E = K_Sˣⁿ` of index
`[K_Sˣ : K_Sˣⁿ]` (an `S`-unit which is an `n`-th power in `Kˣ` is the `n`-th power of an `S`-unit,
`pow_mem_sUnits_iff`). (Proof of NSW (8.1.1), not in NSW: the index computation of Chevalley's
argument, shared by the Kummer case (`IdeleClassGroup.index_range_norm_mul_pow_dvd_relIndex`,
with `[K_Sˣ : K_Sˣⁿ] = n^{#S}`) and the Artin–Schreier case of
`thm:second-inequality-artin-schreier` (with `[K_Sˣ : K_Sˣᵖ] = p^{#S - 1}` in characteristic `p`).)
-/
-- blueprint: thm:kummer-norm-group
theorem IdeleGroup.index_sup_mul_index_range_powMonoidHom_dvd_relIndex [IsGlobalField K] (n : ℕ)
    [NeZero n] (S : Finset (Place K))
    (hS : IdeleGroup.principalSubgroup K ⊔ IdeleGroup.sIdeles K S = ⊤)
    {E : Subgroup (IdeleGroup K)} (hEJ : E ≤ IdeleGroup.sIdeles K S)
    (hEU : sUnits K S ⊓ E.comap (IdeleGroup.unitEmbedding K) = (sUnits K S).map (powMonoidHom n)) :
    (IdeleGroup.principalSubgroup K ⊔ E).index *
        (powMonoidHom n : sUnits K S →* sUnits K S).range.index ∣
      E.relIndex (IdeleGroup.sIdeles K S) := by
  set P := (powMonoidHom n : Kˣ →* Kˣ).range
  set A := IdeleGroup.principalSubgroup K
  set J := IdeleGroup.sIdeles K S
  set Q := (powMonoidHom n : sUnits K S →* sUnits K S).range
  -- `Kˣ ∩ J_{K,S} = K_Sˣ`
  have hAJ : A ⊓ J = (sUnits K S).map (IdeleGroup.unitEmbedding K) := by
    ext x
    constructor
    · rintro ⟨⟨y, rfl⟩, hy⟩
      exact ⟨y, (IdeleGroup.unitEmbedding_mem_sIdeles_iff K S y).1 hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, rfl⟩, (IdeleGroup.unitEmbedding_mem_sIdeles_iff K S y).2 hy⟩
  -- `[K_Sˣ : K_Sˣ ∩ E] = [K_Sˣ : K_Sˣⁿ]`
  have hpow : (sUnits K S).map (powMonoidHom n) = sUnits K S ⊓ P := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨pow_mem hy n, y, rfl⟩
    · rintro ⟨hx, y, rfl⟩
      exact ⟨y, (pow_mem_sUnits_iff (NeZero.ne n)).1 hx, rfl⟩
  have hPS : P.relIndex (sUnits K S) = Q.index := by
    have h : P.subgroupOf (sUnits K S) = Q := by
      ext ⟨u, hu⟩
      simp only [Subgroup.mem_subgroupOf, MonoidHom.mem_range, powMonoidHom_apply, P, Q]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y, (pow_mem_sUnits_iff (NeZero.ne n)).1 (hy ▸ hu)⟩, Subtype.ext hy⟩,
        fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩⟩
    rw [Subgroup.relIndex, h]
  have h1 : E.relIndex (A ⊓ J) = Q.index := by
    rw [hAJ, ← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_left, hEU, hpow,
      Subgroup.inf_relIndex_left, hPS]
  -- `[J_{K,S} : E] = [J_{K,S} : E K_Sˣ] · [K_Sˣ : K_Sˣⁿ]`
  have h2 : E.relIndex J = (E ⊔ (A ⊓ J)).relIndex J * Q.index := by
    have h := Subgroup.relIndex_mul_relIndex E (E ⊔ (A ⊓ J)) J le_sup_left
      (sup_le hEJ inf_le_right)
    rw [Subgroup.relIndex_sup_left, h1] at h
    rw [← h, mul_comm]
  -- `[J_K : Kˣ E] = [J_{K,S} : J_{K,S} ∩ Kˣ E]`, as `J_K = Kˣ J_{K,S}`
  have h3 : (A ⊔ E).index = (A ⊔ E).relIndex J := by
    have hJ : J ⊔ (A ⊔ E) = ⊤ := eq_top_iff.2 (hS ▸ sup_le (le_sup_left.trans le_sup_right)
      le_sup_left)
    rw [← Subgroup.relIndex_top_right, ← hJ, Subgroup.relIndex_sup_right]
  rw [h2, h3]
  exact mul_dvd_mul_right (Subgroup.relIndex_dvd_of_le_left J
    (sup_le le_sup_right (inf_le_left.trans le_sup_left))) _

/-- **The norm index through a subgroup of `S`-idèles**: let `S ⊇ S_∞` be a finite nonempty set of
places with `J_K = Kˣ J_{K,S}`, let `μ_n ⊆ K`, and let `E ≤ J_{K,S}` be a subgroup of idèlic norms
from `L` whose global elements are the `n`-th powers of the `S`-units, `K_Sˣ ∩ E = K_Sˣⁿ`. Then
`[C_K : N_{L/K} C_L] · n^{#S}` divides `[J_{K,S} : E]`. The image `E Kˣ / Kˣ` of `E` in `C_K` lies
in `N_{L/K} C_L`, and its index `[J_K : E Kˣ] = [J_{K,S} : J_{K,S} ∩ E Kˣ]` (`J_K = Kˣ J_{K,S}`)
divides `[J_{K,S} : E K_Sˣ]` (`Kˣ ∩ J_{K,S} = K_Sˣ`, `IdeleGroup.unitEmbedding_mem_sIdeles_iff`);
and `[J_{K,S} : E] = [J_{K,S} : E K_Sˣ] · [K_Sˣ : K_Sˣ ∩ E]` with
`[K_Sˣ : K_Sˣⁿ] = n^{#S}` (`index_range_powMonoidHom_sUnits`); the count without the norms is
`IdeleGroup.index_sup_mul_index_range_powMonoidHom_dvd_relIndex`. (Proof of NSW (8.1.1), not in
NSW: the index computation of Chevalley's argument, shared by `index_le_of_kummer` (`E = E_S`) and
`index_norm_le_of_isChevalleyPlaces` (Chevalley's core subgroup `D`, with `S ∪ S'` for `S`).) -/
-- blueprint: thm:kummer-norm-group
theorem IdeleClassGroup.index_range_norm_mul_pow_dvd_relIndex [IsGlobalField K] {L : Type}
    [Field L] [Algebra K L] [IsGlobalField L] [FiniteDimensional K L] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : S.Nonempty) (hS : IdeleGroup.principalSubgroup K ⊔ IdeleGroup.sIdeles K S = ⊤)
    {E : Subgroup (IdeleGroup K)} (hEJ : E ≤ IdeleGroup.sIdeles K S)
    (hEN : E ≤ (IdeleGroup.norm K L).range)
    (hEU : sUnits K S ⊓ E.comap (IdeleGroup.unitEmbedding K) = (sUnits K S).map (powMonoidHom n)) :
    (IdeleClassGroup.norm K L).range.index * n ^ S.card ∣
      E.relIndex (IdeleGroup.sIdeles K S) := by
  set A := IdeleGroup.principalSubgroup K
  -- `[J_K : Kˣ E] · n^{#S}` divides `[J_{K,S} : E]`
  have h := IdeleGroup.index_sup_mul_index_range_powMonoidHom_dvd_relIndex K n S hS hEJ hEU
  rw [index_range_powMonoidHom_sUnits K n S hS₁ hS₂] at h
  -- `[C_K : E Kˣ / Kˣ] = [J_K : Kˣ E]`
  have h3 : ((A ⊔ E).map (QuotientGroup.mk' A)).index = (A ⊔ E).index :=
    Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective A)
      (by rw [QuotientGroup.ker_mk']; exact le_sup_left)
  -- `E Kˣ / Kˣ ≤ N_{L/K} C_L`
  have h4 : (A ⊔ E).map (QuotientGroup.mk' A) ≤ (IdeleClassGroup.norm K L).range := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, e, he, rfl⟩ := Subgroup.mem_sup.1 hx
    obtain ⟨γ, hγ⟩ := hEN he
    refine ⟨QuotientGroup.mk γ, ?_⟩
    rw [IdeleClassGroup.norm, QuotientGroup.map_mk, hγ, QuotientGroup.mk'_apply, mul_comm,
      QuotientGroup.mk_mul_of_mem e ha]
  exact (mul_dvd_mul_right ((Subgroup.index_dvd_of_le h4).trans h3.dvd) _).trans h

/-- **The norm index of the full Kummer extension**: `E_S ⊆ N_{T/K} J_T` and
`[C_K : N_{T/K} C_T] ≤ [J_K : Kˣ E_S] = p^s = [T : K]`. (Proof of NSW (8.1.1), not in NSW; hard node
5 (a)–(c) assembled.)

Local norms (`IdeleGroup.mem_range_norm_iff_forall`): `Gal(T/K)` has exponent dividing `p`
(`Field.isAbelianGalois_kummerExtension`), so at `v ∈ S` the component `β_v ∈ K_vˣᵖ` of `β ∈ E_S`
is a local norm by local reciprocity (`Place.range_powMonoidHom_le_range_unitsMap_norm`); at
`v ∉ S`, `v` is finite, not above `p`, and the `S`-units are units at `v`, so `v` is unramified in
`T` (`FinitePlace.isUnramifiedIn_kummerExtension`) and the unit `β_v` is a local norm
(`Place.exists_mem_units_norm_eq_of_notMem_infiniteOrRamifiedPlaces`). Index: `E_S Kˣ / Kˣ` lies
in `N_{T/K} C_T`, and as `J_K = Kˣ J_{K,S}` its index `[J_K : E_S Kˣ]` is
`[J_{K,S} : J_{K,S} ∩ E_S Kˣ]`, which divides `[J_{K,S} : E_S K_Sˣ]`; and
`[J_{K,S} : E_S] = [J_{K,S} : E_S K_Sˣ] · [K_Sˣ : K_Sˣ ∩ E_S]` with `[J_{K,S} : E_S] = p^{2s}`
(`IdeleGroup.index_chevalleySubgroup`) and `K_Sˣ ∩ E_S = K_Sˣᵖ` (`sUnits_inf_chevalleySubgroup`)
of index `p^s` in `K_Sˣ` (`index_range_powMonoidHom_sUnits`). This count is
`IdeleClassGroup.index_range_norm_mul_pow_dvd_relIndex` for `E = E_S`. -/
-- blueprint: thm:kummer-norm-group
theorem IdeleClassGroup.index_le_of_kummer [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) [FiniteDimensional K (chevalleyField K S p)]
    [IsGalois K (chevalleyField K S p)] [IsGlobalField (chevalleyField K S p)] :
    IdeleGroup.chevalleySubgroup K S p ≤ (IdeleGroup.norm K (chevalleyField K S p)).range ∧
      (IdeleClassGroup.norm K (chevalleyField K S p)).range.index ≤ p ^ S.card := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set T := chevalleyField K S p
  set P := (powMonoidHom p : Kˣ →* Kˣ).range
  -- `Gal(T/K)` has exponent dividing `p`
  have hexp : Monoid.exponent Gal(T/K) ∣ p := by
    refine (Field.isAbelianGalois_kummerExtension K (SeparableClosure K) _ p hp le_sup_right
      ⟨?_⟩).2
    rw [index_range_powMonoidHom_subgroupOf_sUnits_sup K p S hS.infinitePlaces_subset
      hS.nonempty]
    exact pow_ne_zero _ (NeZero.ne p)
  -- `E_S ⊆ N_{T/K} J_T`: the components of `β ∈ E_S` are local norms
  have hE : IdeleGroup.chevalleySubgroup K S p ≤ (IdeleGroup.norm K T).range := by
    intro β hβ
    obtain ⟨hβp, hβS⟩ := Subgroup.mem_inf.1 hβ
    refine (IdeleGroup.mem_range_norm_iff_forall K T β).2 fun v ↦ ?_
    by_cases hv : v ∈ S
    · -- `v ∈ S`: `β_v ∈ K_vˣᵖ`, a local norm as `Gal(T_w/K_v)` has exponent dividing `p`
      exact Place.range_powMonoidHom_le_range_unitsMap_norm hexp v (Place.over T v)
        (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hβp v) hv)
    · -- `v ∉ S`: `v` is finite and unramified in `T`, and `β_v` is a unit
      have hv' : v ∉ infiniteOrRamifiedPlaces K T := fun h ↦ by
        rcases (Set.Finite.mem_toFinset _).1 h with h | ⟨v', hv', rfl⟩
        · exact hv (hS.infinitePlaces_subset h)
        · have : FiniteDimensional K (Field.kummerExtension K (SeparableClosure K)
              (sUnits K S ⊔ P) p) := ‹FiniteDimensional K T›
          have : IsGalois K (Field.kummerExtension K (SeparableClosure K)
              (sUnits K S ⊔ P) p) := ‹IsGalois K T›
          refine hv' (FinitePlace.isUnramifiedIn_kummerExtension v' p ?_ ?_)
          · exact le_antisymm ((v'.val.valuation_le_one_iff _).2 (natCast_mem _ p))
              (not_lt.1 fun h ↦ hv (hS.mem_of_valuation_lt_one v' h))
          · have hSv : sUnits K S ≤ v'.val.unitGroup := fun x hx ↦
              Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hx v') hv
            exact sup_le_sup_right hSv _
      obtain ⟨y, -, hy⟩ := Place.exists_mem_units_norm_eq_of_notMem_infiniteOrRamifiedPlaces
        hv' (Place.over T v) (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hβS v) hv)
      exact ⟨y, hy⟩
  refine ⟨hE, ?_⟩
  -- `[C_K : N_{T/K} C_T] · p^s` divides `[J_{K,S} : E_S] = p^{2s}`
  have h := IdeleClassGroup.index_range_norm_mul_pow_dvd_relIndex K p S hS.infinitePlaces_subset
    hS.nonempty hS.sup_sIdeles_eq_top (E := IdeleGroup.chevalleySubgroup K S p) inf_le_right hE
    (sUnits_inf_chevalleySubgroup K p hp S hS)
  rw [Subgroup.relIndex, IdeleGroup.index_chevalleySubgroup K p hp S hS, two_mul, pow_add] at h
  exact Nat.le_of_dvd (pow_pos (NeZero.pos p) _)
    (Nat.dvd_of_mul_dvd_mul_right (pow_pos (NeZero.pos p) _) h)

open Classical in
/-- Chevalley's core subgroup
`D = ∏_{v ∈ S} K_vˣᵖ × ∏_{v ∈ S'} K_vˣ × ∏_{v ∉ S ∪ S'} 𝒪_vˣ ≤ J_{K,S ∪ S'}`. -/
-- blueprint: thm:chevalley-intersection
def IdeleGroup.chevalleyCoreSubgroup (S : Finset (Place K)) (S' : Finset (FinitePlace K))
    (p : ℕ) : Subgroup (IdeleGroup K) :=
  (⨅ (v : Place K) (_ : v ∈ S),
      (powMonoidHom p : (v.completion)ˣ →* (v.completion)ˣ).range.comap
        (IdeleGroup.component K v)) ⊓
    IdeleGroup.sIdeles K (S ∪ S'.map ⟨Sum.inl, Sum.inl_injective⟩)

/-- Chevalley (a), **local norms**: `D ⊆ N_{L/K} J_L`. (Proof of NSW (8.1.1), not in NSW; hard
node 5 (c).)

By `IdeleGroup.mem_range_norm_iff_forall` it suffices that every component `β_v` of `β ∈ D` is a
local norm from `L_w`, `w = Place.over L v`. At `v ∈ S'`, `v` splits completely in `L`
(`IsChevalleyPlaces.splits`), so `[L_w : K_v] = e f = 1`
(`FinitePlace.ramificationIdx_mul_inertiaDeg`) and every element of `K_vˣ` is a norm
(`Algebra.range_unitsMap_norm_eq_top_of_finrank_eq_one`). At the other places the local argument
is read off the full Kummer extension `T ⊇ L` instead of a Kummer generator of `L`: the idèle with
component `β_v` at `v` and `1` elsewhere lies in `E_S` (`β_v ∈ K_vˣᵖ` if `v ∈ S`, `β_v ∈ 𝒪_vˣ` if
`v ∉ S ∪ S'`), hence in `N_{T/K} J_T` (`IdeleClassGroup.index_le_of_kummer`: local reciprocity at
`S`, `T / K` unramified outside `S`), and `N_{T/K} = N_{L/K} ∘ N_{T/L}` (`IdeleGroup.norm_norm`),
so `β_v` is the `v`-component of an idèlic norm from `L`, a local norm
(`IdeleGroup.component_norm_mem_range_unitsMap_norm`). Neither `[L : K] = p` nor the cyclicity of
`L / K` is used, hence the binder name `_hLp`: the inclusion holds for every Galois subextension
`L ⊆ T` in which the places of `S'` split completely. -/
-- blueprint: thm:chevalley-intersection
theorem IdeleGroup.chevalleyCoreSubgroup_le_range_norm [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) [FiniteDimensional K (chevalleyField K S p)]
    [IsGalois K (chevalleyField K S p)] [IsGlobalField (chevalleyField K S p)]
    (L : IntermediateField K (chevalleyField K S p)) [IsGalois K L] [IsCyclic Gal(L/K)]
    (_hLp : Module.finrank K L = p) (S' : Finset (FinitePlace K))
    (hS' : IsChevalleyPlaces K S p L S') :
    IdeleGroup.chevalleyCoreSubgroup K S S' p ≤ (IdeleGroup.norm K L).range := by
  classical
  -- `E_S ⊆ N_{T/K} J_T`
  have hE := (IdeleClassGroup.index_le_of_kummer K p hp S hS).1
  intro β hβ
  obtain ⟨hβp, hβS⟩ := Subgroup.mem_inf.1 hβ
  refine (IdeleGroup.mem_range_norm_iff_forall K L β).2 fun v ↦ ?_
  by_cases hv : ∃ v' ∈ S', Sum.inl v' = v
  · -- `v ∈ S'`: `v` splits completely in `L`, so `L_w = K_v` and every element is a norm
    obtain ⟨v', hv', hvv⟩ := hv
    have hdeg : ∀ w : Place L, w.comap K = v → w.localDegree K = 1 := by
      rintro (w | w) hw
      · obtain ⟨he, hf⟩ := hS'.splits v' hv' w (Sum.inl_injective (hw.trans hvv.symm))
        have h := FinitePlace.ramificationIdx_mul_inertiaDeg K w
        rw [he, hf] at h
        exact h.symm
      · exact (Sum.inr_ne_inl (hw.trans hvv.symm)).elim
    rw [Algebra.range_unitsMap_norm_eq_top_of_finrank_eq_one
      ((Place.localDegree_eq_finrank _ v).symm.trans (hdeg _ Place.LiesOver.comap_eq))]
    exact Subgroup.mem_top _
  · -- otherwise the idèle with component `β_v` at `v` and `1` elsewhere lies in `E_S`
    have hmem : IdeleGroup.ofCompletion K v (IdeleGroup.component K v β) ∈
        IdeleGroup.chevalleySubgroup K S p := by
      refine Subgroup.mem_inf.2 ⟨Subgroup.mem_iInf.2 fun u ↦ Subgroup.mem_iInf.2 fun hu ↦ ?_,
        Subgroup.mem_iInf.2 fun u ↦ Subgroup.mem_iInf.2 fun hu ↦ ?_⟩
      · -- at `u ∈ S` the component is `β_v ∈ K_vˣᵖ` (if `u = v`) or `1`
        rw [Subgroup.mem_comap]
        by_cases huv : u = v
        · subst huv
          rw [IdeleGroup.component_ofCompletion_self]
          exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hβp u) hu
        · rw [IdeleGroup.component_ofCompletion_of_ne huv]
          exact one_mem _
      · -- at `u ∉ S` the component is the unit `β_v` (if `u = v ∉ S ∪ S'`) or `1`
        rw [Subgroup.mem_comap]
        by_cases huv : u = v
        · subst huv
          rw [IdeleGroup.component_ofCompletion_self]
          refine Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hβS u) ?_
          rw [Finset.mem_union, Finset.mem_map]
          rintro (h | ⟨v', hv', h⟩)
          · exact hu h
          · exact hv ⟨v', hv', h⟩
        · rw [IdeleGroup.component_ofCompletion_of_ne huv]
          exact one_mem _
    -- so it is `N_{T/K} γ = N_{L/K} (N_{T/L} γ)`, whose `v`-component is a local norm from `L`
    obtain ⟨γ, hγ⟩ := hE hmem
    have h := IdeleGroup.component_norm_mem_range_unitsMap_norm (L := L)
      (IdeleGroup.norm L (chevalleyField K S p) γ) v
    rwa [IdeleGroup.norm_norm K (chevalleyField K S p) L, hγ,
      IdeleGroup.component_ofCompletion_self] at h

variable {K} in
open ValuativeRel IsDedekindDomain in
/-- **Index of the `n`-th powers of units at a finite place not above `n`**: for a finite place
`v` with `v(n) = 1`, `[𝒪_vˣ : 𝒪_vˣⁿ] = #μ_n(K_v)`. This is local-cft's
`LocalField.index_range_powMonoidHom_integerUnits`, `[𝒪ˣ : 𝒪ˣⁿ] = #(𝒪 / n𝒪) · #μ_n(𝒪)`, at the
local field `K_v`: `𝒪 / n𝒪 = 0`, `n` being a unit of `𝒪_v`, and `#μ_n(𝒪) = #μ_n(K_v)`
(`LocalField.natCard_rootsOfUnity_integer`); the units of `𝒪_v` are those of local-cft's
integers `𝒪[K_v]` (`HeightOneSpectrum.mem_integer_adicCompletion_iff`). (Not in NSW; standard:
`𝒪_vˣ / 𝒪_vˣⁿ ≅ κ(v)ˣ / κ(v)ˣⁿ` by Hensel's lemma.) -/
-- blueprint: thm:chevalley-intersection
theorem FinitePlace.index_range_powMonoidHom_integerUnits [IsGlobalField K] (v : FinitePlace K)
    (n : ℕ) (hn : v.val.valuation (n : K) = 1) :
    (powMonoidHom n : v.integers.toSubring.toSubmonoid.units →*
      v.integers.toSubring.toSubmonoid.units).range.index =
      Nat.card (rootsOfUnity n v.completion) := by
  have hn0 : (n : K) ≠ 0 := fun h ↦ by simp [h] at hn
  have hnv : (n : v.completion) ≠ 0 := by
    rw [← map_natCast (algebraMap K v.completion)]
    exact (map_ne_zero _).2 hn0
  -- `n` is a unit of `𝒪[K_v]`
  have hnu : IsUnit (n : 𝒪[v.completion]) := by
    refine ⟨integerUnitOfMemUnits v ((unitsMap_algebraMap_mem_units_iff v
      (Units.mk0 (n : K) hn0)).2 ((ValuationSubring.mem_unitGroup_iff _ _).2 hn)), Subtype.ext ?_⟩
    simp
  -- the units of `𝒪_v` are those of `𝒪[K_v]`
  let e : v.integers.toSubring.toSubmonoid.units ≃* 𝒪[v.completion]ˣ :=
    { toFun := fun x ↦ integerUnitOfMemUnits v x.property
      invFun := fun y ↦ ⟨Units.map (𝒪[v.completion].subtype : 𝒪[v.completion] →* v.completion) y,
        (Submonoid.mem_units_iff _ _).2
          ⟨HeightOneSpectrum.mem_integer_adicCompletion_iff.1 (y : 𝒪[v.completion]).property,
            HeightOneSpectrum.mem_integer_adicCompletion_iff.1
              (y⁻¹ : 𝒪[v.completion]ˣ).val.property⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Units.ext rfl)
      right_inv := fun _ ↦ Units.ext (Subtype.ext rfl)
      map_mul' := fun _ _ ↦ Units.ext (Subtype.ext rfl) }
  have : Subsingleton (𝒪[v.completion] ⧸ Ideal.span {(n : 𝒪[v.completion])}) :=
    Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 hnu)
  rw [MulEquiv.index_range_powMonoidHom e n,
    LocalField.index_range_powMonoidHom_integerUnits v.completion n hnv, Nat.card_unique, one_mul,
    LocalField.natCard_rootsOfUnity_integer v.completion n fun h ↦ hn0 (by rw [h, Nat.cast_zero])]

variable {K} in
open IntermediateField in
/-- **The Kummer extension of a group of local `p`-th powers at Chevalley's places lies in `L`**:
for `L ⊆ T` and places `S'` as in `IsChevalleyPlaces`, if every element of a subgroup
`Δ ≤ K_Sˣ Kˣᵖ` is a `p`-th power in `K_v` for all `v ∈ S'`, then `K(Δ^{1/p}) ⊆ L` (inside
`Kˢᵉᵖ`). A generator `α` of `K(Δ^{1/p})`, `αᵖ = a ∈ Δ`, lies in `T`. At `v ∈ S'`, `a ∈ K_vˣᵖ`, so
`K(α)` has local degree `1` at the places over `v` (`Place.finrank_completion_eq_one_of_pow_eq`),
and the decomposition group of the chosen place `w ∣ v` of `T`, which contains `Frob_w(T/K)`,
fixes `K(α)` (`FinitePlace.decompositionGroup_le_fixingSubgroup`). These Frobenius elements
generate `Gal(T/L)`, so `α ∈ L` by the Galois correspondence for `T / K`. (Proof of NSW (8.1.1), not
in NSW; hard node 5 (c): the half "`c ∈ K_vˣᵖ` for all `v ∈ S'` ⟹ `⟨Gal(T/L), c⟩ = 1`" of the Kummer
duality in the proof of `thm:chevalley-intersection` (b).) -/
-- blueprint: thm:chevalley-intersection
theorem IsChevalleyPlaces.kummerExtension_le_lift [IsGlobalField K] {p : ℕ} [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] {S : Finset (Place K)} [FiniteDimensional K (chevalleyField K S p)]
    [IsGalois K (chevalleyField K S p)] [IsGlobalField (chevalleyField K S p)]
    {L : IntermediateField K (chevalleyField K S p)} {S' : Finset (FinitePlace K)}
    (hS' : IsChevalleyPlaces K S p L S') {Δ : Subgroup Kˣ}
    (hΔ : Δ ≤ sUnits K S ⊔ (powMonoidHom p).range)
    (hΔv : ∀ v ∈ S', ∀ a ∈ Δ, Units.map (algebraMap K v.completion : K →* v.completion) a ∈
      (powMonoidHom p : (v.completion)ˣ →* (v.completion)ˣ).range) :
    Field.kummerExtension K (SeparableClosure K) Δ p ≤ lift L := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨w, hw, hcl⟩ := hS'.closure_frobenius
  refine adjoin_le_iff.2 ?_
  rintro α ⟨a, ha, hα⟩
  -- `α ∈ T`
  have hαT : α ∈ chevalleyField K S p := Field.mem_kummerExtension_of_pow_eq (hΔ ha) hα
  set β : chevalleyField K S p := ⟨α, hαT⟩
  set E : IntermediateField K (chevalleyField K S p) := K⟮β⟯
  -- the Frobenius elements of the places of `S'` fix `E = K(β)`: `E` is split at `v ∈ S'`
  have hfix : L.fixingSubgroup ≤ E.fixingSubgroup := by
    rw [← hcl, Subgroup.closure_le]
    rintro _ ⟨v, rfl⟩
    refine FinitePlace.decompositionGroup_le_fixingSubgroup K E (w v) ?_
      (FinitePlace.frobenius_mem_decompositionGroup K (w v))
    have : (Place.comap E (Sum.inl (w v) : Place (chevalleyField K S p))).LiesOver
        (Sum.inl (v : FinitePlace K)) :=
      ⟨(Place.comap_comap (K := K) (L := E) (Sum.inl (w v) : Place (chevalleyField K S p))).trans
        (congrArg Sum.inl (hw v))⟩
    rw [Place.localDegree_eq_finrank _ (Sum.inl (v : FinitePlace K))]
    exact Place.finrank_completion_eq_one_of_pow_eq (Sum.inl (v : FinitePlace K)) _ p
      (α := ⟨β, mem_adjoin_simple_self K β⟩) (Subtype.ext (Subtype.ext (by simpa using hα)))
      (lift_injective E (by rw [lift_adjoin_simple, lift_top])) (hΔv v v.property a ha)
  -- so `β ∈ L`, by the Galois correspondence for `T / K`
  have hβ : β ∈ L := by
    rw [← IsGalois.fixedField_fixingSubgroup L, mem_fixedField_iff]
    exact fun σ hσ ↦ (mem_fixingSubgroup_iff _ _).1 (hfix hσ) β (mem_adjoin_simple_self K β)
  exact (mem_lift β).2 hβ

/-- Chevalley (b), **Kummer duality with the Frobenius basis**: `K_Sˣ → ∏_{v ∈ S'} 𝒪_vˣ/𝒪_vˣᵖ` is
onto: for every family of units `u_v ∈ 𝒪_vˣ` there is `c ∈ K_Sˣ` with `c u_v ∈ 𝒪_vˣᵖ` for all
`v ∈ S'`. (Proof of NSW (8.1.1), not in NSW; hard node 5 (c).)

The map `φ : K_Sˣ → ∏_{v ∈ S'} 𝒪_vˣ/𝒪_vˣᵖ` is defined as the places of `S'` lie outside `S`. Its
target has order `p ^ (s - 1)`: at `v ∈ S'`, which does not lie above `p`,
`[𝒪_vˣ : 𝒪_vˣᵖ] = #μ_p(K_v) = p` (`FinitePlace.index_range_powMonoidHom_integerUnits`). Its kernel
`B` contains `K_Sˣᵖ`, and `[B : K_Sˣᵖ] = [B Kˣᵖ : Kˣᵖ]` (`K_Sˣ ∩ Kˣᵖ = K_Sˣᵖ`,
`pow_mem_sUnits_iff`) is the degree of `K((B Kˣᵖ)^{1/p})` (`Field.finrank_kummerExtension`), which
lies in `L` (`IsChevalleyPlaces.kummerExtension_le_lift`), so `[B : K_Sˣᵖ] ≤ [L : K] = p`. As
`[K_Sˣ : K_Sˣᵖ] = p ^ s` (`index_range_powMonoidHom_sUnits`), the image of `φ` has order
`[K_Sˣ : B] ≥ p ^ (s - 1)`, and `φ` is onto. Deviation from the blueprint's sketch: instead of
identifying the kernel with the annihilator of `Gal(T/L)` under the perfect Kummer pairing, only
the inclusion `K((B Kˣᵖ)^{1/p}) ⊆ L` and the Kummer degree formula are used. The hypotheses that
`L / K` is Galois and cyclic are not used (they follow from `T / K` abelian and `[L : K] = p`); they
are kept so that the three parts of the node share one hypothesis list. -/
-- blueprint: thm:chevalley-intersection
theorem exists_mem_sUnits_forall_exists_pow_eq_mul [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) [FiniteDimensional K (chevalleyField K S p)]
    [IsGalois K (chevalleyField K S p)] [IsGlobalField (chevalleyField K S p)]
    (L : IntermediateField K (chevalleyField K S p)) [IsGalois K L] [IsCyclic Gal(L/K)]
    (hLp : Module.finrank K L = p) (S' : Finset (FinitePlace K))
    (hS' : IsChevalleyPlaces K S p L S') (u : (v : S') → ((v : FinitePlace K).completion)ˣ)
    (hu : ∀ v : S', u v ∈ (v : FinitePlace K).integers.toSubring.toSubmonoid.units) :
    ∃ c ∈ sUnits K S, ∀ v : S', ∃ y ∈ (v : FinitePlace K).integers.toSubring.toSubmonoid.units,
      Units.map (algebraMap K (v : FinitePlace K).completion : K →* _) c * u v = y ^ p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set A := sUnits K S
  set P := (powMonoidHom p : Kˣ →* Kˣ).range
  -- `𝒪_vˣ` and its `p`-th powers at the places `v ∈ S'`
  set U : (v : S') → Subgroup ((v : FinitePlace K).completion)ˣ :=
    fun v ↦ (v : FinitePlace K).integers.toSubring.toSubmonoid.units
  set Q : (v : S') → Subgroup (U v) := fun v ↦ (powMonoidHom p : U v →* U v).range
  -- the `S`-units are units at the places of `S'`, which lie outside `S`
  have hAU (v : S') (c : A) : Units.map (algebraMap K (v : FinitePlace K).completion :
      K →* (v : FinitePlace K).completion) c ∈ U v :=
    (FinitePlace.unitsMap_algebraMap_mem_units_iff _ _).2
      (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 c.property v) (hS'.notMem v v.property))
  -- `φ : K_Sˣ → ∏_{v ∈ S'} 𝒪_vˣ / 𝒪_vˣᵖ`
  let φ : A →* ((v : S') → U v ⧸ Q v) := MonoidHom.pi fun v ↦ (QuotientGroup.mk' (Q v)).comp
    (((Units.map (algebraMap K (v : FinitePlace K).completion :
      K →* (v : FinitePlace K).completion)).comp A.subtype).codRestrict (U v) (hAU v))
  have hφ (c : A) (v : S') : φ c v = QuotientGroup.mk ⟨_, hAU v c⟩ := rfl
  -- the target has `p ^ (s - 1)` elements: `[𝒪_vˣ : 𝒪_vˣᵖ] = #μ_p(K_v) = p` for `v ∈ S'`
  have hcard : Nat.card ((v : S') → U v ⧸ Q v) = p ^ (S.card - 1) := by
    have hQ (v : S') : Nat.card (U v ⧸ Q v) = p := by
      have hpv : (v : FinitePlace K).val.valuation (p : K) = 1 :=
        le_antisymm (((v : FinitePlace K).val.valuation_le_one_iff _).2 (natCast_mem _ p))
          (not_lt.1 fun h ↦ hS'.notMem v v.property (hS.mem_of_valuation_lt_one v h))
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
      have : HasEnoughRootsOfUnity (v : FinitePlace K).completion p :=
        ⟨⟨_, hζ.map_of_injective (algebraMap K (v : FinitePlace K).completion).injective⟩,
          rootsOfUnity.isCyclic _ _⟩
      rw [← Subgroup.index_eq_card, FinitePlace.index_range_powMonoidHom_integerUnits _ p hpv,
        HasEnoughRootsOfUnity.natCard_rootsOfUnity]
    rw [Nat.card_pi, Finset.prod_congr rfl fun v _ ↦ hQ v, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, hS'.card_eq]
  have : Finite ((v : S') → U v ⧸ Q v) :=
    Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ (NeZero.ne p))
  -- `K_Sˣᵖ ≤ ker φ`, of index `[K_Sˣ : K_Sˣᵖ] = p ^ s`
  set PA := (powMonoidHom p : A →* A).range
  have hPA : PA ≤ φ.ker := by
    rintro _ ⟨c, rfl⟩
    refine MonoidHom.mem_ker.2 (funext fun v ↦ ?_)
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (φ c v)
    rw [powMonoidHom_apply, map_pow, Pi.pow_apply, ← hx, ← QuotientGroup.mk_pow, Pi.one_apply,
      QuotientGroup.eq_one_iff]
    exact ⟨x, rfl⟩
  have hidxA : PA.index = p ^ S.card :=
    index_range_powMonoidHom_sUnits K p S hS.infinitePlaces_subset hS.nonempty
  -- the key step: `[ker φ : K_Sˣᵖ] ≤ p`, by Kummer theory
  have hkey : PA.relIndex φ.ker ≤ p := by
    set Δ := φ.ker.map A.subtype ⊔ P
    have hcomap : P.comap A.subtype = PA := by
      ext ⟨x, hx⟩
      simp only [Subgroup.mem_comap, Subgroup.coe_subtype]
      refine ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y, (pow_mem_sUnits_iff (NeZero.ne p)).1 ?_⟩, Subtype.ext hy⟩,
        fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩⟩
      rw [← powMonoidHom_apply, hy]
      exact hx
    -- `[Δ : Kˣᵖ] = [ker φ : K_Sˣᵖ]`, which is finite
    have hrel : P.relIndex Δ = PA.relIndex φ.ker := by
      rw [Subgroup.relIndex_sup_right, ← Subgroup.relIndex_comap, hcomap]
    have hfin : (P.subgroupOf Δ).FiniteIndex := ⟨by
      rw [← Subgroup.relIndex, hrel]
      intro h
      have := Subgroup.relIndex_dvd_index_of_le hPA
      rw [h, zero_dvd_iff, hidxA] at this
      exact pow_ne_zero _ (NeZero.ne p) this⟩
    -- every element of `Δ` is a `p`-th power at the places of `S'`
    have hΔv : ∀ v ∈ S', ∀ a ∈ Δ, Units.map (algebraMap K v.completion : K →* v.completion) a ∈
        (powMonoidHom p : (v.completion)ˣ →* (v.completion)ˣ).range := by
      intro v hv a ha
      have hle : Δ ≤ (powMonoidHom p : (v.completion)ˣ →* (v.completion)ˣ).range.comap
          (Units.map (algebraMap K v.completion : K →* v.completion)) := by
        refine sup_le (fun _ hb ↦ ?_) (fun _ hb ↦ ?_)
        · obtain ⟨c, hc, rfl⟩ := hb
          have h := congrFun (MonoidHom.mem_ker.1 hc) ⟨v, hv⟩
          rw [hφ, Pi.one_apply, QuotientGroup.eq_one_iff] at h
          obtain ⟨y, hy⟩ := h
          exact ⟨y, congrArg Subtype.val hy⟩
        · obtain ⟨y, rfl⟩ := hb
          exact ⟨Units.map (algebraMap K v.completion : K →* v.completion) y, by simp⟩
      exact hle ha
    -- `K(Δ^{1/p}) ⊆ L`, so `[Δ : Kˣᵖ] = [K(Δ^{1/p}) : K] ≤ [L : K] = p`
    have hle := hS'.kummerExtension_le_lift
      (sup_le (Subgroup.map_le_iff_le_comap.2 fun c _ ↦ Subgroup.mem_sup_left c.property)
        le_sup_right) hΔv
    have : FiniteDimensional K (IntermediateField.lift L) :=
      (IntermediateField.liftAlgEquiv L).toLinearEquiv.finiteDimensional
    rw [← hrel, Subgroup.relIndex, ← Field.finrank_kummerExtension K (SeparableClosure K) Δ p hp
      le_sup_right hfin]
    calc Module.finrank K (Field.kummerExtension K (SeparableClosure K) Δ p)
        ≤ Module.finrank K (IntermediateField.lift L) :=
          IntermediateField.finrank_le_of_le_right hle
      _ = p := (IntermediateField.liftAlgEquiv L).toLinearEquiv.finrank_eq.symm.trans hLp
  -- so `[K_Sˣ : ker φ] ≥ p ^ (s - 1)`, and `φ` is onto
  have hker : p ^ (S.card - 1) ≤ φ.ker.index := by
    have h := Subgroup.relIndex_mul_index hPA
    rw [hidxA, ← Nat.succ_pred_eq_of_pos (Finset.card_pos.2 hS.nonempty), pow_succ'] at h
    exact Nat.le_of_mul_le_mul_left (h ▸ Nat.mul_le_mul_right _ hkey) (NeZero.pos p)
  have hsurj : Function.Surjective φ := by
    refine MonoidHom.range_eq_top.1
      (Subgroup.eq_top_of_le_card (MonoidHom.range (N := (v : S') → U v ⧸ Q v) φ) ?_)
    rw [hcard, ← Subgroup.index_ker (G' := (v : S') → U v ⧸ Q v) φ]
    exact hker
  -- `c ∈ K_Sˣ` with `c ≡ u_v` modulo `𝒪_vˣᵖ` at all `v ∈ S'`; then `c⁻¹` does it
  obtain ⟨c, hc⟩ := hsurj fun v ↦ QuotientGroup.mk ⟨u v, hu v⟩
  refine ⟨(c : Kˣ)⁻¹, inv_mem c.property, fun v ↦ ?_⟩
  have h := congrFun hc v
  rw [hφ, QuotientGroup.eq] at h
  obtain ⟨y, hy⟩ := h
  refine ⟨y, y.property, ?_⟩
  rw [map_inv]
  exact (congrArg Subtype.val hy).symm

open Classical in
/-- Chevalley (c), **global elements of `D`**: `Kˣ ∩ D = (K_{S ∪ S'}ˣ)ᵖ`. (Proof of NSW (8.1.1),
not in NSW; hard node 5 (c).)

`⊇` is clear. Conversely, for `b ∈ Kˣ ∩ D` the principal idèle of `b` is an `S ∪ S'`-idèle, so `b`
is an `S ∪ S'`-unit (`IdeleGroup.unitEmbedding_mem_sIdeles_iff`), and it is a `p`-th power in `K_v`
at every `v ∈ S`. Chevalley's criterion `IsChevalleySet.mem_range_powMonoidHom` with `S₁ = S ∪ S'`
makes `b` a `p`-th power in `Kˣ`, the correction at `S'` being (b)
(`exists_mem_sUnits_forall_exists_pow_eq_mul`: for `β ∈ J_{K,S}` some `c ∈ K_Sˣ` has
`c β_v ∈ 𝒪_vˣᵖ` at every `v ∈ S'`). In the criterion, the Kummer extension `M = K(b^{1/p})` would
otherwise be cyclic of degree `p` with `c β` a local norm at every place (at `v ∈ S'` because the
local degree divides `p`), so `N_{M/K} C_M = C_K`, against the first inequality. Finally an
`S ∪ S'`-unit which is a `p`-th power in `Kˣ` is one in `K_{S ∪ S'}ˣ` (`pow_mem_sUnits_iff`:
`v(y) = v(b) / p = 0` outside `S ∪ S'`). Deviation from the blueprint's sketch: instead of
concluding `M = K` for `M` of degree `1` or `p`, the criterion argues by contradiction with
`b ∉ Kˣᵖ`, so that `[M : K] = p` and `M / K` is cyclic. The hypotheses on `L` (Galois, cyclic,
`[L : K] = p`) enter only through (b). -/
-- blueprint: thm:chevalley-intersection
theorem inf_chevalleyCoreSubgroup_eq_pow [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) [FiniteDimensional K (chevalleyField K S p)]
    [IsGalois K (chevalleyField K S p)] [IsGlobalField (chevalleyField K S p)]
    (L : IntermediateField K (chevalleyField K S p)) [IsGalois K L] [IsCyclic Gal(L/K)]
    (hLp : Module.finrank K L = p) (S' : Finset (FinitePlace K))
    (hS' : IsChevalleyPlaces K S p L S') :
    (IdeleGroup.chevalleyCoreSubgroup K S S' p).comap (IdeleGroup.unitEmbedding K) =
      (sUnits K ↑(S ∪ S'.map ⟨Sum.inl, Sum.inl_injective⟩)).map (powMonoidHom p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine le_antisymm ?_ ?_
  · -- `⊆`: Chevalley's criterion with `S₁ = S ∪ S'`, the correction at `S'` given by (b)
    intro b hb
    obtain ⟨hbp, hbS⟩ := Subgroup.mem_inf.1 (Subgroup.mem_comap.1 hb)
    have hbS'' := (IdeleGroup.unitEmbedding_mem_sIdeles_iff K _ b).1 hbS
    -- by (b), every `β ∈ J_{K,S}` has some `c ∈ K_Sˣ` with `c β_v ∈ 𝒪_vˣᵖ` at every `v ∈ S'`
    have hc (β : IdeleGroup K) (hβ : β ∈ IdeleGroup.sIdeles K S) : ∃ c ∈ sUnits K S,
        ∀ v ∈ S ∪ S'.map ⟨Sum.inl, Sum.inl_injective⟩, v ∉ S →
          IdeleGroup.component K v (IdeleGroup.unitEmbedding K c * β) ∈
            (powMonoidHom p : (v.completion)ˣ →* (v.completion)ˣ).range := by
      obtain ⟨c, hc, hcv⟩ := exists_mem_sUnits_forall_exists_pow_eq_mul K p hp S hS L hLp S' hS'
        (fun v ↦ IdeleGroup.component K (Sum.inl (v : FinitePlace K)) β)
        (fun v ↦ Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hβ _) (hS'.notMem v v.property))
      refine ⟨c, hc, fun v hv₁ hv ↦ ?_⟩
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 ((Finset.mem_union.1 hv₁).resolve_left hv)
      obtain ⟨y, -, hy⟩ := hcv ⟨v', hv'⟩
      exact ⟨y, hy.symm.trans (map_mul (IdeleGroup.component K (Sum.inl v'))
        (IdeleGroup.unitEmbedding K c) β).symm⟩
    obtain ⟨y, rfl⟩ := hS.mem_range_powMonoidHom hp hbS''
      (fun v hv ↦ Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hbp v) hv) hc
    exact ⟨y, (pow_mem_sUnits_iff (NeZero.ne p)).1 hbS'', rfl⟩
  · -- `⊇`: `yᵖ` is an `S ∪ S'`-unit and a `p`-th power at every place
    rintro _ ⟨y, hy, rfl⟩
    refine Subgroup.mem_comap.2 (Subgroup.mem_inf.2 ⟨Subgroup.mem_iInf.2 fun v ↦
      Subgroup.mem_iInf.2 fun _ ↦ ⟨IdeleGroup.component K v (IdeleGroup.unitEmbedding K y), ?_⟩,
      (IdeleGroup.unitEmbedding_mem_sIdeles_iff K _ _).2 (pow_mem hy p)⟩)
    simp only [powMonoidHom_apply, map_pow]

variable {K} in
/-- **Norm groups shrink along extensions**: for finite extensions `L`, `M` of `K` and a
`K`-embedding `f : L → M`, `N_{M/K} C_M ⊆ N_{L/K} C_L`. With `M` an `L`-algebra through `f`,
`N_{M/K} = N_{L/K} ∘ N_{M/L}` (`IdeleClassGroup.norm_norm`). In particular the norm group of `L`
depends on `L` only up to `K`-isomorphism, which is how
`index_norm_le_of_isCyclic_prime_of_hasEnoughRootsOfUnity` passes from `L` to its image in `Kˢᵉᵖ`.
(Not in NSW in this form; standard.) -/
-- blueprint: thm:second-inequality-kummer
theorem IdeleClassGroup.range_norm_le_of_algHom [IsGlobalField K] {L M : Type} [Field L]
    [Field M] [Algebra K L] [Algebra K M] [IsGlobalField L] [IsGlobalField M]
    [FiniteDimensional K L] [FiniteDimensional K M] (f : L →ₐ[K] M) :
    (IdeleClassGroup.norm K M).range ≤ (IdeleClassGroup.norm K L).range := by
  let : Algebra L M := f.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algHom f
  have : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite K L M
  rintro _ ⟨x, rfl⟩
  rw [← IdeleClassGroup.norm_norm K M L]
  exact ⟨_, rfl⟩

variable {K} in
/-- **Chevalley's sets of places exist**: for `p` invertible in `K` and `a ∈ Kˣ` there is a finite
set `S` of places as in `IsChevalleySet` with `a ∈ K_Sˣ`. Take `S = S₀ ∪ S₁`, where `S₀ ⊇ S_∞` is
finite, nonempty and has `J_K = Kˣ J_{K,S}` for every `S ⊇ S₀`
(`IdeleGroup.exists_finset_mul_sIdeles_eq_top`), and `S₁` is the finite set
(`FinitePlace.finite_setOf_notMem`) of the finite places at which `p⁻¹`, `a` or `a⁻¹` is not
integral; it contains the places above `p`, since `v(p) < 1` means `v(p⁻¹) > 1`. (Proof of NSW
(8.1.1), not in NSW: the choice of `S` in the setting of `chevalleyField`, enlarged so that `a` is
an `S`-unit.) -/
-- blueprint: thm:second-inequality-kummer
theorem exists_isChevalleySet [IsGlobalField K] {p : ℕ} (hp : (p : K) ≠ 0) (a : Kˣ) :
    ∃ S : Finset (Place K), IsChevalleySet K S p ∧ a ∈ sUnits K S := by
  classical
  obtain ⟨S₀, hS₀inf, hS₀ne, hS₀⟩ := IdeleGroup.exists_finset_mul_sIdeles_eq_top K
  -- the finite places at which `p⁻¹`, `a` or `a⁻¹` is not integral: finitely many
  have hfin : {v : FinitePlace K | (p : K)⁻¹ ∉ v.val ∨ (a : K) ∉ v.val ∨
      ((a⁻¹ : Kˣ) : K) ∉ v.val}.Finite :=
    (FinitePlace.finite_setOf_notMem _).union
      ((FinitePlace.finite_setOf_notMem _).union (FinitePlace.finite_setOf_notMem _))
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place K),
      S = S₀ ∪ hfin.toFinset.map (⟨Sum.inl, Sum.inl_injective⟩ : FinitePlace K ↪ Place K) :=
    ⟨_, rfl⟩
  have hS₀S : S₀ ⊆ S := hS ▸ Finset.subset_union_left
  -- at a finite place outside `S`, `p⁻¹`, `a` and `a⁻¹` are integral
  have hmem {v : FinitePlace K} (hv : (Sum.inl v : Place K) ∉ S) :
      ¬((p : K)⁻¹ ∉ v.val ∨ (a : K) ∉ v.val ∨ ((a⁻¹ : Kˣ) : K) ∉ v.val) := fun h ↦ hv (by
    rw [hS]
    exact Finset.mem_union_right (α := Place K) _
      (Finset.mem_map_of_mem _ (hfin.mem_toFinset.2 h)))
  refine ⟨S, ⟨hS₀inf.trans (Finset.coe_subset.2 hS₀S), hS₀ne.mono hS₀S, fun v hv ↦ ?_,
    hS₀ S hS₀S⟩, mem_sUnits.2 fun v hv ↦ ?_⟩
  · -- a place above `p`: `v(p) < 1`, so `p⁻¹ ∉ v`
    by_contra h
    refine hmem h (Or.inl fun h' ↦ ?_)
    rw [← ValuationSubring.valuation_le_one_iff, ← Valuation.one_le_val_iff _ hp] at h'
    exact not_le.2 hv h'
  · -- a finite place outside `S`: `a` and `a⁻¹` lie in `v`
    push Not at hmem
    obtain ⟨-, h₁, h₂⟩ := hmem hv
    exact ⟨h₁, h₂⟩

open Classical in
/-- **The second inequality for a cyclic subextension of `T`**: for `L ⊆ T` cyclic of degree `p`
over `K` and Chevalley's places `S'` (`IsChevalleyPlaces`), `[C_K : N_{L/K} C_L] ≤ p`. (Proof of
NSW (8.1.1), not in NSW; hard node 5 (d), the index computation.)

Chevalley's core subgroup `D ≤ J_{K,S ∪ S'}` (`IdeleGroup.chevalleyCoreSubgroup`) consists of
norms from `L` (`IdeleGroup.chevalleyCoreSubgroup_le_range_norm`), and its global elements are
`K_{S ∪ S'}ˣ ∩ D = (K_{S ∪ S'}ˣ)ᵖ` (`inf_chevalleyCoreSubgroup_eq_pow`); as
`J_K = Kˣ J_{K,S ∪ S'}`, `[C_K : N_{L/K} C_L] · p^{#(S ∪ S')}` divides `[J_{K,S ∪ S'} : D]`
(`IdeleClassGroup.index_range_norm_mul_pow_dvd_relIndex`). Here
`[J_{K,S ∪ S'} : D] = ∏_{v ∈ S} [K_vˣ : K_vˣᵖ] = p^{2s}`
(`IdeleGroup.relIndex_iInf_comap_component_sIdeles`, the product being computed by
`IdeleGroup.index_chevalleySubgroup`) and `#(S ∪ S') = 2s - 1`, the `s - 1` places of `S'` lying
outside `S`; so `[C_K : N_{L/K} C_L]` divides `p`. The hypotheses on `L` are the shared hypothesis
list of `thm:chevalley-intersection`, whose parts (a) and (c) are used. -/
-- blueprint: thm:second-inequality-kummer
theorem IdeleClassGroup.index_norm_le_of_isChevalleyPlaces [IsGlobalField K] (p : ℕ)
    [Fact p.Prime] [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) [FiniteDimensional K (chevalleyField K S p)]
    [IsGalois K (chevalleyField K S p)] [IsGlobalField (chevalleyField K S p)]
    (L : IntermediateField K (chevalleyField K S p)) [IsGalois K L] [IsCyclic Gal(L/K)]
    [IsGlobalField L] (hLp : Module.finrank K L = p) (S' : Finset (FinitePlace K))
    (hS' : IsChevalleyPlaces K S p L S') :
    (IdeleClassGroup.norm K L).range.index ≤ p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set S₂ : Finset (Place K) := S ∪ S'.map ⟨Sum.inl, Sum.inl_injective⟩ with hS₂
  -- `#(S ∪ S') + 1 = 2s`: `S'` consists of `s - 1` places outside `S`
  have hcard : S₂.card + 1 = 2 * S.card := by
    rw [hS₂, Finset.card_union_of_disjoint, Finset.card_map, hS'.card_eq]
    · have := Finset.card_pos.2 hS.nonempty
      omega
    · refine Finset.disjoint_left.2 fun v hvS hvS' ↦ ?_
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hvS'
      exact hS'.notMem v' hv' hvS
  -- `[J_{K,S ∪ S'} : D] = ∏_{v ∈ S} [K_vˣ : K_vˣᵖ] = p^{2s}`
  have hDJ : (IdeleGroup.chevalleyCoreSubgroup K S S' p).relIndex (IdeleGroup.sIdeles K S₂) =
      p ^ (2 * S.card) := by
    have h := IdeleGroup.index_chevalleySubgroup K p hp S hS
    rw [IdeleGroup.chevalleySubgroup, Subgroup.inf_subgroupOf_right, ← Subgroup.relIndex,
      IdeleGroup.relIndex_iInf_comap_component_sIdeles K le_rfl] at h
    rw [IdeleGroup.chevalleyCoreSubgroup, Subgroup.inf_relIndex_right,
      IdeleGroup.relIndex_iInf_comap_component_sIdeles K Finset.subset_union_left, h]
  -- `[C_K : N_{L/K} C_L] · p^{2s - 1}` divides `p^{2s}`: `D` consists of norms from `L`
  -- (Chevalley (a)), and its global elements are `(K_{S ∪ S'}ˣ)ᵖ` (Chevalley (c))
  have h := IdeleClassGroup.index_range_norm_mul_pow_dvd_relIndex K p S₂
    (hS.infinitePlaces_subset.trans (Finset.coe_subset.2 Finset.subset_union_left))
    (hS.nonempty.mono Finset.subset_union_left)
    (eq_top_iff.2 (hS.sup_sIdeles_eq_top ▸
      sup_le_sup_left (IdeleGroup.sIdeles_mono K Finset.subset_union_left) _))
    (E := IdeleGroup.chevalleyCoreSubgroup K S S' p) inf_le_right
    (IdeleGroup.chevalleyCoreSubgroup_le_range_norm K p hp S hS L hLp S' hS') (by
      rw [inf_chevalleyCoreSubgroup_eq_pow K p hp S hS L hLp S' hS']
      exact inf_eq_right.2 (Subgroup.map_le_iff_le_comap.2 fun x hx ↦ pow_mem hx p))
  rw [hDJ, ← hcard, pow_succ, mul_comm (p ^ S₂.card)] at h
  exact Nat.le_of_dvd (NeZero.pos p) (Nat.dvd_of_mul_dvd_mul_right (pow_pos (NeZero.pos p) _) h)

/-- **The second inequality, Kummer case**: for `L / K` cyclic of prime degree `p ≠ char K` with
`μ_p ⊆ K`, `[C_K : N_{L/K} C_L] ≤ p`. (NSW (8.1.1); proof not in NSW. Hard node 5 (d).)

By cyclic Kummer theory (Mathlib's `exists_root_adjoin_eq_top_of_isCyclic`), `L = K(α)` with
`αᵖ = a ∈ Kˣ`. Choose `S` as in `IsChevalleySet` with `a ∈ K_Sˣ` (`exists_isChevalleySet`); then
`T = K((K_Sˣ)^{1/p})` (`chevalleyField`) is finite Galois over `K`
(`Field.isGalois_kummerExtension`), and a `K`-embedding `ι : L → Kˢᵉᵖ` (Mathlib's
`IsSepClosed.lift`) maps `L = K(α)` onto `K(ι α) ⊆ T`, as `(ι α)ᵖ = a ∈ K_Sˣ`. Its image `L'`, an
intermediate field of `T / K`, is `K`-isomorphic to `L`, hence cyclic of degree `p` over `K`; so
Chevalley's places `S'` exist (`exists_chevalley_places`) and `[C_K : N_{L'/K} C_{L'}] ≤ p`
(`IdeleClassGroup.index_norm_le_of_isChevalleyPlaces`), while `N_{L/K} C_L = N_{L'/K} C_{L'}`
(`IdeleClassGroup.range_norm_le_of_algHom` in both directions). Deviation from the blueprint's
sketch: `L` is an abstract extension of `K`, so it is first moved into `T` by a `K`-embedding. -/
-- blueprint: thm:second-inequality-kummer
theorem IdeleClassGroup.index_norm_le_of_isCyclic_prime_of_hasEnoughRootsOfUnity {L : Type}
    [Field L] [Algebra K L] [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] (p : ℕ) [Fact p.Prime] [HasEnoughRootsOfUnity K p]
    (hp : (p : K) ≠ 0) (hL : Module.finrank K L = p) :
    (IdeleClassGroup.norm K L).range.index ≤ p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  -- `L = K(α)` with `αᵖ = a ∈ Kˣ` (cyclic Kummer theory)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
  obtain ⟨α, ⟨a₀, ha₀⟩, hα⟩ := exists_root_adjoin_eq_top_of_isCyclic K L
    ⟨ζ, (mem_primitiveRoots Module.finrank_pos).2 (hL ▸ hζ)⟩
  rw [hL] at ha₀
  have ha₀0 : a₀ ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, pow_eq_zero_iff (NeZero.ne p)] at ha₀
    rw [ha₀, IntermediateField.adjoin_zero, IntermediateField.bot_eq_top_iff_finrank_eq_one,
      hL] at hα
    exact (Fact.out : p.Prime).ne_one hα
  set a := Units.mk0 a₀ ha₀0
  -- a Chevalley set `S` with `a ∈ K_Sˣ`
  obtain ⟨S, hS, haS⟩ := exists_isChevalleySet hp a
  -- `T = K((K_Sˣ)^{1/p})` is finite Galois over `K`
  obtain ⟨hTfd, hTgal⟩ := Field.isGalois_kummerExtension K (SeparableClosure K)
    (sUnits K S ⊔ (powMonoidHom p : Kˣ →* Kˣ).range) p hp le_sup_right ⟨by
      rw [index_range_powMonoidHom_subgroupOf_sUnits_sup K p S hS.infinitePlaces_subset
        hS.nonempty]
      exact pow_ne_zero _ (NeZero.ne p)⟩
  have : FiniteDimensional K (chevalleyField K S p) := hTfd
  have : IsGalois K (chevalleyField K S p) := hTgal
  have := IsGlobalField.of_finiteDimensional K (chevalleyField K S p)
  -- embed `L` into `Kˢᵉᵖ`: its image `K(ι α)`, `(ι α)ᵖ = a ∈ K_Sˣ`, lies in `T`
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have hιT : ι.fieldRange ≤ chevalleyField K S p := by
    rw [← IntermediateField.map_top, ← hα, IntermediateField.adjoin_map, Set.image_singleton,
      IntermediateField.adjoin_simple_le_iff]
    refine Field.mem_kummerExtension_of_pow_eq (Subgroup.mem_sup_left haS) ?_
    rw [← map_pow, ← ha₀, AlgHom.commutes]
    rfl
  -- the image `L'` of `L`, as an intermediate field of `T / K`: cyclic of degree `p`
  set L' := IntermediateField.restrict hιT
  let e : L ≃ₐ[K] L' := (show L ≃ₐ[K] ι.fieldRange from AlgEquiv.ofInjectiveField ι).trans
    (IntermediateField.restrictAlgEquiv hιT)
  have hL' : Module.finrank K L' = p := e.toLinearEquiv.finrank_eq.symm.trans hL
  have : IsGalois K L' := IsGalois.of_algEquiv e
  have : IsCyclic Gal(L'/K) :=
    isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank K L').trans hL')
  have := IsGlobalField.of_finiteDimensional K L'
  -- Chevalley's places for `L' ⊆ T`, and `N_{L/K} C_L = N_{L'/K} C_{L'}`
  obtain ⟨S', hS'⟩ := exists_chevalley_places K p hp S hS L' hL'
  rw [le_antisymm (IdeleClassGroup.range_norm_le_of_algHom e.symm.toAlgHom)
    (IdeleClassGroup.range_norm_le_of_algHom e.toAlgHom)]
  exact IdeleClassGroup.index_norm_le_of_isChevalleyPlaces K p hp S hS L' hL' S' hS'

end IsGlobalField
