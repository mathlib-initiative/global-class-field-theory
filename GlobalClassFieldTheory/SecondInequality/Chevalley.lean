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

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.1); the proof
  is not in NSW

## Tags

second inequality, Chevalley, Kummer theory, Frobenius, `S`-units
-/

@[expose] public noncomputable section

namespace IsGlobalField

variable (K : Type) [Field K]

/-- **Frobenius elements generate abelian Galois groups**: for `M / L` finite abelian and a finite
set `T` of places of `L`, the Frobenius elements of the finite places `v ∉ T` of `L` unramified in
`M` generate `Gal(M/L)`. (Proof of NSW (8.1.1), not in NSW; this replaces Čebotarev in Chevalley's
argument.) -/
-- blueprint: thm:frobenius-generate
theorem closure_frobenius_eq_top {L M : Type} [Field L] [Field M] [Algebra L M] [IsGlobalField L]
    [IsGlobalField M] [FiniteDimensional L M] [IsGalois L M] [IsMulCommutative Gal(M/L)]
    (T : Set (Place L)) (hT : T.Finite) :
    Subgroup.closure {σ : Gal(M/L) | ∃ w : FinitePlace M, Sum.inl (w.comap L) ∉ T ∧
      (w.comap L).IsUnramifiedIn M ∧ σ = w.frobenius L} = ⊤ :=
  sorry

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

/-- `K_Sˣ ∩ E_S = (K_Sˣ)ᵖ`: an `S`-unit which is a `p`-th power at every place of `S` is a global
`p`-th power. (Hard node 5 (c).) -/
-- blueprint: thm:chevalley-units-intersection
theorem sUnits_inf_chevalleySubgroup [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) :
    sUnits K S ⊓ (IdeleGroup.chevalleySubgroup K S p).comap (IdeleGroup.unitEmbedding K) =
      (sUnits K S).map (powMonoidHom p) :=
  sorry

/-- **The norm index of the full Kummer extension**: `E_S ⊆ N_{T/K} J_T` and
`[C_K : N_{T/K} C_T] ≤ [J_K : Kˣ E_S] = p^s = [T : K]`. (Hard node 5 (a)–(c) assembled.) -/
-- blueprint: thm:kummer-norm-group
theorem IdeleClassGroup.index_le_of_kummer [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) [FiniteDimensional K (chevalleyField K S p)]
    [IsGalois K (chevalleyField K S p)] [IsGlobalField (chevalleyField K S p)] :
    IdeleGroup.chevalleySubgroup K S p ≤ (IdeleGroup.norm K (chevalleyField K S p)).range ∧
      (IdeleClassGroup.norm K (chevalleyField K S p)).range.index ≤ p ^ S.card :=
  sorry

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
