/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.IdealTheoretic.CongruenceSubgroup
public import GlobalClassFieldTheory.Reciprocity.NormGroups
public import GlobalClassFieldTheory.SecondInequality.Basic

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
* `IsGlobalField.IdeleClassGroup.exists_range_norm_eq`: the existence theorem.
* `IsGlobalField.universalNormSubgroup_eq_connectedComponent`: NSW (8.2.1).
* `IsGlobalField.surjective_artinMap_of_charZero`, `IsGlobalField.injective_artinMap_of_charP`.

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

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.24)–(8.1.26),
  (8.2.1), (8.2.2); the proof of (8.1.24) is not in NSW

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

/-- **The existence theorem**: every open subgroup of finite index of `C_K` is the norm group
`N_{L/K} C_L` of a finite abelian extension `L ⊆ Kˢᵉᵖ`. (NSW (8.1.24); proof not in NSW.) -/
-- blueprint: thm:existence
theorem exists_range_norm_eq (H : Subgroup (IdeleClassGroup K))
    (hH : IsOpen (H : Set (IdeleClassGroup K))) (hfin : H.FiniteIndex) :
    ∃ (L : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K L),
      IsAbelianGalois K L ∧
        haveI := IsGlobalField.of_finiteDimensional K L
        (IdeleClassGroup.norm K L).range = H :=
  sorry

/-- **The existence theorem**, as an order isomorphism: `L ↦ N_{L/K} C_L` is an inclusion-reversing
bijection from the finite abelian extensions of `K` inside `Kˢᵉᵖ` onto the open subgroups of finite
index of `C_K`. (NSW (8.1.24).) -/
-- blueprint: thm:existence
def normGroupOrderIso :
    {L : IntermediateField K (SeparableClosure K) // FiniteDimensional K L ∧ IsAbelianGalois K L} ≃o
      {H : Subgroup (IdeleClassGroup K) //
        IsOpen (H : Set (IdeleClassGroup K)) ∧ H.FiniteIndex}ᵒᵈ where
  toEquiv := Equiv.ofBijective
    (fun L =>
      haveI := L.property.1
      haveI := IsGlobalField.of_finiteDimensional K L.val
      OrderDual.toDual ⟨(IdeleClassGroup.norm K L.val).range, sorry⟩)
    sorry
  map_rel_iff' := sorry

end IdeleClassGroup

/-- **Universal norms and the connected component**: `⋂_L N_{L/K} C_L = D_K`, the connected
component of `1` in `C_K` (trivial for function fields). (NSW (8.2.1)(ii), (iii).) -/
-- blueprint: thm:norm-group-connected-component
theorem universalNormSubgroup_eq_connectedComponent :
    (universalNormSubgroup K : Set (IdeleClassGroup K)) = connectedComponent 1 :=
  sorry

/-- For a number field, `0 → D_K → C_K → G_Kᵃᵇ → 0` is exact: the Artin map is surjective. (NSW
(8.1.25), (8.2.2).) -/
-- blueprint: thm:artin-map-injective-mod-D
theorem surjective_artinMap_of_charZero [CharZero K] : Function.Surjective (artinMap K) :=
  sorry

/-- For a global function field, the Artin map `C_K → G_Kᵃᵇ` is injective. (NSW (8.1.26).) -/
-- blueprint: thm:artin-map-injective-mod-D
theorem injective_artinMap_of_charP (p : ℕ) [Fact p.Prime] [CharP K p] :
    Function.Injective (artinMap K) :=
  sorry

end IsGlobalField
