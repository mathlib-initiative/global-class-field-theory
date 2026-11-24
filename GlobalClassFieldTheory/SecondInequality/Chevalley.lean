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
  whose Frobenius fixes a subextension splits in it.
* `Algebra.range_unitsMap_norm_eq_top_of_finrank_eq_one` (in degree one every unit is a norm),
  `IsGlobalField.Place.isOpenEmbedding_unitsVal` (`K_vˣ` is an open subspace of `K_v`).
* `AddSubgroup.index_range_nsmul_eq_pow_finrank_mul_card_ker`,
  `Subgroup.index_range_powMonoidHom_eq_pow_finrank_mul_card_ker`: `[M : nM] = n ^ rank M · #M[n]`
  for a finitely generated abelian group `M`.
* `IsGlobalField.index_range_powMonoidHom_sUnits`: `[K_Sˣ : K_Sˣⁿ] = n ^ #S` if `μ_n ⊆ K`.
* `IsGlobalField.finrank_chevalleyField`, `IsGlobalField.exists_chevalley_places`.
* `IsGlobalField.IdeleGroup.relIndex_iInf_comap_component_sIdeles`: for places `T ⊆ S` and
  subgroups `H_v ≤ K_vˣ`, the `S`-idèles with `α_v ∈ H_v` for `v ∈ T` have index
  `∏_{v ∈ T} [K_vˣ : H_v]` in `J_{K,S}`.
* `IsGlobalField.IdeleGroup.index_chevalleySubgroup`, `IsGlobalField.sUnits_inf_chevalleySubgroup`,
  `IsGlobalField.IdeleClassGroup.index_le_of_kummer`.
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
* `IsGlobalField.IdeleClassGroup.index_norm_le_of_isCyclic_prime_of_hasEnoughRootsOfUnity`: the
  second inequality in the Kummer case.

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
inequality. The local statements are read off `M_w = K_v(α)` (`Place.adjoin_algebraMap_eq_top`) with
the generator form of local-cft's Kummer tools (node `def:local-kummer`:
`IntermediateField.adjoin_simple_eq_bot_iff_mem_range_powMonoidHom` and
`LocalField.isUnramified_iff_of_pow_eq_of_adjoin_eq_top`), which apply to `M_w / K_v` directly; the
forms `LocalField.isUnramified_kummer_iff`, `LocalField.finrank_kummer_eq_one_iff` of node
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
`[J_{K,S} : E_S K_Sˣ] = [J_{K,S} : E_S] / [K_Sˣ : K_Sˣ ∩ E_S] = p^{2s} / p^s`.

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

/-- **Places whose Frobenius fixes a subextension split in it**: for `M / L` finite Galois, a finite
place `w` of `M` with `w|_L` unramified in `M`, and a subextension `E` fixed by `Frob_w`, the local
degree `[E_{w|_E} : L_{w|_L}]` is `1`. The Galois group of the unramified extension `M_w / L_v` is
generated by its Frobenius (local-cft's `LocalField.IsUnramified.zpowers_frobenius`), which is
`Frob_w` on `M ⊆ M_w` (`FinitePlace.decompositionGroupMulEquivGal_apply`) and so fixes `E`; by
continuity (`FinitePlace.continuous_algEquiv_completion`) and density of `E` in `E_{w|_E}`
(`Place.denseRange_algebraMap`), `Gal(M_w/L_v)` fixes the image of `E_{w|_E}` in `M_w`, which
therefore lies in `L_v` (`M_w / L_v` is Galois, `Place.isGalois_completion`); so
`L_v → E_{w|_E}` is onto (`Place.isScalarTower_completion`). (Proof of NSW (8.1.1), not in NSW:
`w|_L` splits completely in `E`.) -/
-- blueprint: thm:frobenius-generate
theorem FinitePlace.localDegree_comap_eq_one_of_frobenius_mem_fixingSubgroup {L M : Type}
    [Field L] [Field M] [Algebra L M] [IsGlobalField L] [IsGlobalField M] [FiniteDimensional L M]
    [IsGalois L M] (E : IntermediateField L M) (w : FinitePlace M)
    (hw : (w.comap L).IsUnramifiedIn M) (hE : w.frobenius L ∈ E.fixingSubgroup) :
    (Place.comap E (Sum.inl w : Place M)).localDegree L = 1 := by
  set x : Place M := Sum.inl w
  rw [Place.localDegree_eq_finrank (x.comap E) (x.comap L)]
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
  -- so `Gal(M_w/L_v)` fixes the image of `E_{w|_E}`, in which `E` is dense
  have hfix' (τ : Gal(x.completion/(x.comap L).completion)) (y : (x.comap E).completion) :
      τ (algebraMap (x.comap E).completion x.completion y) =
        algebraMap (x.comap E).completion x.completion y := by
    have hτ : Continuous τ := continuous_algEquiv_completion (K := L) (L := M) (v := w.comap L)
      (w := w) τ
    refine congrFun ((Place.denseRange_algebraMap (x.comap E)).equalizer
      (hτ.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _) (funext fun z ↦ ?_)) y
    simp only [Function.comp_apply]
    rw [Place.algebraMap_completion_algebraMap (x.comap E) x z]
    exact hfix τ _ z.property
  -- hence lies in `L_v` (`M_w / L_v` is Galois), and `L_v → E_{w|_E}` is onto
  have hsurj : Function.Surjective
      (algebraMap (x.comap L).completion (x.comap E).completion) := by
    intro y
    obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
      (F := (x.comap L).completion) (E := x.completion) _).2 (hfix' · y)
    refine ⟨c, (algebraMap (x.comap E).completion x.completion).injective ?_⟩
    have := Place.isScalarTower_completion (x.comap L) (x.comap E) x
    rw [← IsScalarTower.algebraMap_apply, hc]
  exact Subalgebra.bot_eq_top_iff_finrank_eq_one.1
    (eq_top_iff.2 fun y _ ↦ Algebra.mem_bot.2 (hsurj y))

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

/-- `[T : K] = p^s` (`[K_Sˣ : K_Sˣᵖ] = p^s` by the `S`-unit theorem; Kummer theory). (Proof of NSW
(8.1.1); hard node 5.)

By Kummer theory (`Field.finrank_kummerExtension`), `[T : K] = [K_Sˣ Kˣᵖ : Kˣᵖ]`, which is
`[K_Sˣ : K_Sˣ ∩ Kˣᵖ] = [K_Sˣ : K_Sˣᵖ]` (`pow_mem_sUnits_iff`), and that is `p^s`
(`index_range_powMonoidHom_sUnits`). Of the hypotheses on `S` only `S ⊇ S_∞` and `S ≠ ∅` are
used, and of the primality of `p` only `p ≠ 0`. -/
-- blueprint: def:second-inequality-setup
theorem finrank_chevalleyField [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) :
    Module.finrank K (chevalleyField K S p) = p ^ S.card := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  -- `[K_Sˣ Kˣᵖ : Kˣᵖ] = [K_Sˣ : K_Sˣ ∩ Kˣᵖ] = [K_Sˣ : K_Sˣᵖ] = p^s`
  have hidx : ((powMonoidHom p : Kˣ →* Kˣ).range.subgroupOf
      (sUnits K S ⊔ (powMonoidHom p).range)).index = p ^ S.card := by
    have h : (powMonoidHom p : Kˣ →* Kˣ).range.subgroupOf (sUnits K S) =
        (powMonoidHom p : sUnits K S →* sUnits K S).range := by
      ext ⟨u, hu⟩
      simp only [Subgroup.mem_subgroupOf, MonoidHom.mem_range, powMonoidHom_apply]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y, (pow_mem_sUnits_iff (NeZero.ne p)).1 (hy ▸ hu)⟩, Subtype.ext hy⟩,
        fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩⟩
    rw [← Subgroup.relIndex, Subgroup.relIndex_sup_right, Subgroup.relIndex, h,
      index_range_powMonoidHom_sUnits K p S hS.infinitePlaces_subset hS.nonempty]
  rw [chevalleyField, Field.finrank_kummerExtension K (SeparableClosure K) _ p hp le_sup_right
    (Subgroup.finiteIndex_iff.2 (hidx ▸ pow_ne_zero _ (NeZero.ne p))), hidx]

/-- Chevalley's auxiliary places for a subextension `L ⊆ T` cyclic of degree `p`: a set `S'` of
exactly `s - 1` finite places outside `S`, each splitting completely in `L`, whose Frobenius
elements `Frob_v(T/K)` generate (hence form a basis of) `Gal(T/L) ≅ (ℤ/p)^{s-1}`. -/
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
of `s - 1` places as in `IsChevalleyPlaces`. (Proof of NSW (8.1.1), not in NSW; hard node 5.) -/
-- blueprint: thm:chevalley-places
theorem exists_chevalley_places [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) [FiniteDimensional K (chevalleyField K S p)]
    [IsGalois K (chevalleyField K S p)] [IsGlobalField (chevalleyField K S p)]
    (L : IntermediateField K (chevalleyField K S p)) [IsGalois K L] [IsCyclic Gal(L/K)]
    (hLp : Module.finrank K L = p) :
    ∃ S' : Finset (FinitePlace K), IsChevalleyPlaces K S p L S' :=
  sorry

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

open IntermediateField in
/-- `K_Sˣ ∩ E_S = (K_Sˣ)ᵖ`: an `S`-unit which is a `p`-th power at every place of `S` is a global
`p`-th power. (Proof of NSW (8.1.1), not in NSW; hard node 5 (c).)

`⊇` is clear. Conversely, an `S`-unit which is a `p`-th power in `Kˣ` is one in `K_Sˣ`
(`pow_mem_sUnits_iff`); so let `x ∈ K_Sˣ ∩ E_S` and suppose `x ∉ Kˣᵖ`. The Kummer extension
`M = K(x^{1/p}) = K(α)`, `αᵖ = x` (`Field.kummerExtension_closure_singleton_sup_eq_adjoin`), is
Galois of degree `[⟨x⟩ Kˣᵖ : Kˣᵖ] = p` (`Field.finrank_kummerExtension`), hence cyclic. Every
`S`-idèle `β` is a norm from `J_M`, its components being local norms
(`IdeleGroup.mem_range_norm_iff_forall`): at `v ∈ S`, `x` is a `p`-th power in `K_v`, so
`M_w = K_v` (`Place.finrank_completion_eq_one_of_pow_eq`); at `v ∉ S`, `v` is finite, not above
`p`, and `x` is a unit at `v`, so `v` is unramified in `M` (`FinitePlace.isUnramifiedIn_of_pow_eq`)
and the unit `β_v` is a norm
(`Place.exists_mem_units_norm_eq_of_notMem_infiniteOrRamifiedPlaces`). As `J_K = Kˣ J_{K,S}`, this
gives `N_{M/K} C_M = C_K`, contradicting the first inequality
(`IdeleClassGroup.range_norm_ne_top_of_isCyclic`). The primality of `p` gives `[M : K] = p` (the
class of `x` in `⟨x⟩ / (⟨x⟩ ∩ Kˣᵖ)` has order `p`) and the cyclicity of `M / K`. -/
-- blueprint: thm:chevalley-units-intersection
theorem sUnits_inf_chevalleySubgroup [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) :
    sUnits K S ⊓ (IdeleGroup.chevalleySubgroup K S p).comap (IdeleGroup.unitEmbedding K) =
      (sUnits K S).map (powMonoidHom p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine le_antisymm ?_ ?_
  · -- `⊆`: an `S`-unit which is a `p`-th power in `Kˣ` is one in `K_Sˣ`
    rintro x ⟨hxS, hxE⟩
    suffices hx : x ∈ (powMonoidHom p : Kˣ →* Kˣ).range by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨y, (pow_mem_sUnits_iff (NeZero.ne p)).1 hxS, rfl⟩
    by_contra hx
    -- `x` is a `p`-th power at every place of `S`
    have hxv (v : Place K) (hv : v ∈ S) : Units.map (algebraMap K v.completion : K →* v.completion)
        x ∈ (powMonoidHom p : (v.completion)ˣ →* (v.completion)ˣ).range :=
      Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hxE).1 v) hv
    -- the Kummer extension `M = K(x^{1/p})`, of degree `[⟨x⟩ Kˣᵖ : Kˣᵖ] = p`
    set P := (powMonoidHom p : Kˣ →* Kˣ).range
    set Δ := Subgroup.closure {x} ⊔ P
    set M := Field.kummerExtension K (SeparableClosure K) Δ p
    have hidx : (P.subgroupOf Δ).index = p := by
      rw [← Subgroup.relIndex, Subgroup.relIndex_sup_right, Subgroup.relIndex,
        ← Subgroup.zpowers_eq_closure]
      -- `⟨x⟩ / (⟨x⟩ ∩ Kˣᵖ)` is generated by the class of `x`, of order `p`
      set g : Subgroup.zpowers x ⧸ P.subgroupOf (Subgroup.zpowers x) :=
        QuotientGroup.mk ⟨x, Subgroup.mem_zpowers x⟩
      have hgen (q : Subgroup.zpowers x ⧸ P.subgroupOf (Subgroup.zpowers x)) :
          q ∈ Subgroup.zpowers g := by
        obtain ⟨⟨_, k, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨k, rfl⟩
      rw [Subgroup.index_eq_card, ← orderOf_eq_card_of_forall_mem_zpowers hgen]
      refine orderOf_eq_prime ?_ ?_
      · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        exact ⟨x, rfl⟩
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
    -- `M = K(α)` with `αᵖ = x`
    have : NeZero (p : SeparableClosure K) :=
      ⟨by rw [← map_natCast (algebraMap K (SeparableClosure K))]; exact (map_ne_zero _).2 hp⟩
    obtain ⟨α₀, hα₀⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K (SeparableClosure K) x) p
    have hM : M = K⟮α₀⟯ :=
      Field.kummerExtension_closure_singleton_sup_eq_adjoin K (SeparableClosure K) p x hα₀
    have hmem : α₀ ∈ M := hM ▸ mem_adjoin_simple_self K α₀
    have hαp : (⟨α₀, hmem⟩ : M) ^ p = algebraMap K M x := Subtype.ext (by simpa using hα₀)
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
    -- the `S`-idèle `β` is a norm: its components are local norms
    obtain ⟨γ, hγ⟩ := (IdeleGroup.mem_range_norm_iff_forall K M β).2 fun v ↦ by
      by_cases hv : v ∈ S
      · -- `v ∈ S`: `x` is a `p`-th power in `K_v`, so `M_w = K_v` and every element is a norm
        have h := Place.finrank_completion_eq_one_of_pow_eq v (Place.over M v) p hαp htop
          (hxv v hv)
        exact ⟨Units.map (algebraMap v.completion (Place.over M v).completion :
          v.completion →* (Place.over M v).completion) (IdeleGroup.component K v β),
          Units.ext (by simp [h])⟩
      · -- `v ∉ S`: `v` is finite, not above `p`, and `x` is a unit at `v`, so `v` is unramified
        -- in `M`, and the unit `β_v` is a norm
        have hv' : v ∉ infiniteOrRamifiedPlaces K M := fun h ↦ by
          rcases (Set.Finite.mem_toFinset _).1 h with h | ⟨v', hv', rfl⟩
          · exact hv (hS.infinitePlaces_subset h)
          · refine hv' (FinitePlace.isUnramifiedIn_of_pow_eq v' p ?_ ?_ hαp htop)
            · exact le_antisymm ((v'.val.valuation_le_one_iff _).2 (natCast_mem _ p))
                (not_lt.1 fun h ↦ hv (hS.mem_of_valuation_lt_one v' h))
            · exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hxS v') hv
        obtain ⟨y, -, hy⟩ := Place.exists_mem_units_norm_eq_of_notMem_infiniteOrRamifiedPlaces
          hv' (Place.over M v) (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hβ v) hv)
        exact ⟨y, hy⟩
    refine ⟨QuotientGroup.mk γ, ?_⟩
    rw [IdeleClassGroup.norm, QuotientGroup.map_mk, hγ, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff k).2 hk, one_mul]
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
of index `p^s` in `K_Sˣ` (`index_range_powMonoidHom_sUnits`). -/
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
  -- `[K_Sˣ : K_Sˣ ∩ Kˣᵖ] = [K_Sˣ : K_Sˣᵖ] = p^s`
  have hPS : P.relIndex (sUnits K S) = p ^ S.card := by
    have h : P.subgroupOf (sUnits K S) = (powMonoidHom p : sUnits K S →* sUnits K S).range := by
      ext ⟨u, hu⟩
      simp only [Subgroup.mem_subgroupOf, MonoidHom.mem_range, powMonoidHom_apply, P]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y, (pow_mem_sUnits_iff (NeZero.ne p)).1 (hy ▸ hu)⟩, Subtype.ext hy⟩,
        fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩⟩
    rw [Subgroup.relIndex, h,
      index_range_powMonoidHom_sUnits K p S hS.infinitePlaces_subset hS.nonempty]
  -- `Gal(T/K)` has exponent dividing `p`
  have hexp : Monoid.exponent Gal(T/K) ∣ p := by
    refine (Field.isAbelianGalois_kummerExtension K (SeparableClosure K) _ p hp le_sup_right
      ⟨?_⟩).2
    rw [← Subgroup.relIndex, Subgroup.relIndex_sup_right, hPS]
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
  set A := IdeleGroup.principalSubgroup K
  set J := IdeleGroup.sIdeles K S
  set E := IdeleGroup.chevalleySubgroup K S p
  -- `Kˣ ∩ J_{K,S} = K_Sˣ`
  have hAJ : A ⊓ J = (sUnits K S).map (IdeleGroup.unitEmbedding K) := by
    ext x
    constructor
    · rintro ⟨⟨y, rfl⟩, hy⟩
      exact ⟨y, (IdeleGroup.unitEmbedding_mem_sIdeles_iff K S y).1 hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, rfl⟩, (IdeleGroup.unitEmbedding_mem_sIdeles_iff K S y).2 hy⟩
  -- `[K_Sˣ : K_Sˣ ∩ E_S] = [K_Sˣ : K_Sˣᵖ] = p^s`
  have hpow : (sUnits K S).map (powMonoidHom p) = sUnits K S ⊓ P := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨pow_mem hy p, y, rfl⟩
    · rintro ⟨hx, y, rfl⟩
      exact ⟨y, (pow_mem_sUnits_iff (NeZero.ne p)).1 hx, rfl⟩
  have h1 : E.relIndex (A ⊓ J) = p ^ S.card := by
    rw [hAJ, ← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_left,
      sUnits_inf_chevalleySubgroup K p hp S hS, hpow, Subgroup.inf_relIndex_left, hPS]
  -- `[J_{K,S} : E_S K_Sˣ] = p^{2s} / p^s = p^s`
  have h2 : (E ⊔ (A ⊓ J)).relIndex J = p ^ S.card := by
    have h := Subgroup.relIndex_mul_relIndex E (E ⊔ (A ⊓ J)) J le_sup_left
      (sup_le inf_le_right inf_le_right)
    have hEJ : E.relIndex J = p ^ (2 * S.card) := IdeleGroup.index_chevalleySubgroup K p hp S hS
    rw [Subgroup.relIndex_sup_left, h1, hEJ, two_mul, pow_add] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos p) _) h
  -- `[C_K : E_S Kˣ / Kˣ] = [J_K : E_S Kˣ] = [J_{K,S} : J_{K,S} ∩ E_S Kˣ]`, as `J_K = Kˣ J_{K,S}`
  have h3 : ((E ⊔ A).map (QuotientGroup.mk' A)).index = (E ⊔ A).relIndex J := by
    have hJ : J ⊔ (E ⊔ A) = ⊤ := eq_top_iff.2 (hS.sup_sIdeles_eq_top ▸
      sup_le (le_sup_right.trans le_sup_right) le_sup_left)
    rw [Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective A)
      (by rw [QuotientGroup.ker_mk']; exact le_sup_right), ← Subgroup.relIndex_top_right, ← hJ,
      Subgroup.relIndex_sup_right]
  -- `E_S Kˣ / Kˣ ≤ N_{T/K} C_T`
  have h4 : (E ⊔ A).map (QuotientGroup.mk' A) ≤ (IdeleClassGroup.norm K T).range := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, he, a, ha, rfl⟩ := Subgroup.mem_sup.1 hx
    obtain ⟨γ, hγ⟩ := hE he
    refine ⟨QuotientGroup.mk γ, ?_⟩
    rw [IdeleClassGroup.norm, QuotientGroup.map_mk, hγ, QuotientGroup.mk'_apply,
      QuotientGroup.mk_mul_of_mem e ha]
  exact Nat.le_of_dvd (pow_pos (NeZero.pos p) _) ((Subgroup.index_dvd_of_le h4).trans
    (h3 ▸ h2 ▸ Subgroup.relIndex_dvd_of_le_left J (sup_le_sup_left inf_le_left E)))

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

/-- Chevalley (a), **local norms**: `D ⊆ N_{L/K} J_L`. -/
-- blueprint: thm:chevalley-intersection
theorem IdeleGroup.chevalleyCoreSubgroup_le_range_norm [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) [FiniteDimensional K (chevalleyField K S p)]
    [IsGalois K (chevalleyField K S p)] [IsGlobalField (chevalleyField K S p)]
    (L : IntermediateField K (chevalleyField K S p)) [IsGalois K L] [IsCyclic Gal(L/K)]
    (hLp : Module.finrank K L = p) (S' : Finset (FinitePlace K))
    (hS' : IsChevalleyPlaces K S p L S') :
    IdeleGroup.chevalleyCoreSubgroup K S S' p ≤ (IdeleGroup.norm K L).range :=
  sorry

/-- Chevalley (b), **Kummer duality with the Frobenius basis**: `K_Sˣ → ∏_{v ∈ S'} 𝒪_vˣ/𝒪_vˣᵖ` is
onto: for every family of units `u_v ∈ 𝒪_vˣ` there is `c ∈ K_Sˣ` with `c u_v ∈ 𝒪_vˣᵖ` for all
`v ∈ S'`. -/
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
      Units.map (algebraMap K (v : FinitePlace K).completion : K →* _) c * u v = y ^ p :=
  sorry

open Classical in
/-- Chevalley (c), **global elements of `D`**: `Kˣ ∩ D = (K_{S ∪ S'}ˣ)ᵖ`. -/
-- blueprint: thm:chevalley-intersection
theorem inf_chevalleyCoreSubgroup_eq_pow [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) [FiniteDimensional K (chevalleyField K S p)]
    [IsGalois K (chevalleyField K S p)] [IsGlobalField (chevalleyField K S p)]
    (L : IntermediateField K (chevalleyField K S p)) [IsGalois K L] [IsCyclic Gal(L/K)]
    (hLp : Module.finrank K L = p) (S' : Finset (FinitePlace K))
    (hS' : IsChevalleyPlaces K S p L S') :
    (IdeleGroup.chevalleyCoreSubgroup K S S' p).comap (IdeleGroup.unitEmbedding K) =
      (sUnits K ↑(S ∪ S'.map ⟨Sum.inl, Sum.inl_injective⟩)).map (powMonoidHom p) :=
  sorry

/-- **The second inequality, Kummer case**: for `L / K` cyclic of prime degree `p ≠ char K` with
`μ_p ⊆ K`, `[C_K : N_{L/K} C_L] ≤ p`. (NSW (8.1.1); proof not in NSW. Hard node 5 (d).) -/
-- blueprint: thm:second-inequality-kummer
theorem IdeleClassGroup.index_norm_le_of_isCyclic_prime_of_hasEnoughRootsOfUnity {L : Type}
    [Field L] [Algebra K L] [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] (p : ℕ) [Fact p.Prime] [HasEnoughRootsOfUnity K p]
    (hp : (p : K) ≠ 0) (hL : Module.finrank K L = p) :
    (IdeleClassGroup.norm K L).range.index ≤ p :=
  sorry

end IsGlobalField
