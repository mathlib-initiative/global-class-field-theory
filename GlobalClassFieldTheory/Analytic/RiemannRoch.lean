/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.IdeleNorm

import GlobalClassFieldTheory.FunctionField.ConstantFieldExtension
import GlobalClassFieldTheory.Galois.DecompositionGroup

/-!
# Riemann–Roch spaces of global function fields (adelic form)

For a global field `K` and a divisor `D = ∑_v D_v v` (a finitely supported function on the finite
places), let `A(D) ⊆ 𝔸_K` be the adèles `a` with `v(a_v) ≤ exp (D v)` at every finite place (for
the multiplicative valuations of the completions, a uniformiser having valuation `exp (-1)`), and
let `L(D) = K ∩ A(D)` be the Riemann–Roch space. This file proves the adelic part of the
Riemann–Roch theorem for function fields (Weil's proof): with `N(D) = ∏_v q_v ^ D_v`,

* `[A(D') : A(D)] = N(D') / N(D)` for `D ≤ D'` (`AdeleRing.relIndex_divisorSubgroup`);
* `#L(D') · [𝔸_K : K + A(D)] = #L(D) · [𝔸_K : K + A(D')] · [A(D') : A(D)]` for `D ≤ D'`
  (`natCard_riemannRochSpace_mul_index`), so that `#L(D) = c₀ · [𝔸_K : K + A(D)] · N(D)` with
  `c₀ = #L(0) / [𝔸_K : K + A(0)]` (`natCard_riemannRochSpace_eq`);
* for a function field, `L(D)` is finite (`finite_riemannRochSpace`), and `𝔸_K = K + A(D)`, hence
  `#L(D) = c₀ · N(D)`, as soon as `N(D)` is large enough
  (`exists_forall_natCard_riemannRochSpace_eq`).

In the language of curves, `#L(D) = q^{ℓ(D)}`, `[𝔸_K : K + A(D)] = q^{h¹(D)}` and
`N(D) = q^{deg D}`, and the statements read `ℓ(D) - h¹(D) = deg D + ℓ(0) - h¹(0)` and
`h¹(D) = 0` for `deg D ≫ 0`. They are the input of the asymptotic count of effective divisors on
which the analytic theory of the zeta function of a function field rests.

## Main definitions

* `IsGlobalField.FinitePlace.ballSubgroup`: the balls `{x ∈ K_v | v(x) ≤ exp n}`.
* `IsGlobalField.AdeleRing.evalFinite`: the component `𝔸_K → K_v` at a finite place.
* `IsGlobalField.AdeleRing.divisorSubgroup`: the subgroup `A(D)` of the adèles.
* `IsGlobalField.divisorNorm`: the norm `N(D) = ∏_v q_v ^ D_v` of a divisor.
* `IsGlobalField.riemannRochSpace`: the Riemann–Roch space `L(D) = K ∩ A(D)`.

## Main statements

* `IsGlobalField.AdeleRing.relIndex_divisorSubgroup`: `[A(D') : A(D)] = N(D') / N(D)`.
* `IsGlobalField.natCard_riemannRochSpace_mul_index`: the Euler characteristic identity.
* `IsGlobalField.natCard_riemannRochSpace_eq`: `#L(D) = c₀ · [𝔸_K : K + A(D)] · N(D)`.
* `IsGlobalField.finite_riemannRochSpace`: `L(D)` is finite for a function field.
* `IsGlobalField.exists_forall_natCard_riemannRochSpace_eq`: `#L(D) = c₀ · N(D)` for `N(D) ≫ 0`.

## Implementation notes

This file formalises the node `thm:ff-riemann-roch` of blueprint chapter `chap:analytic`, an input
of the node `thm:ff-chebotarev` (optional, research-level, sequenced last): the analytic input of
Čebotarev's theorem for function fields is the simple pole of the zeta function at `s = 1`, which
rests on the count of effective divisors of large degree given by the statements above. Divisors are
Mathlib's finitely supported functions `FinitePlace K →₀ ℤ`; places are the intrinsic finite places
of `rem:lean-conventions`. The finiteness statements come from the topology of the adèles: `A(D)` is
open, and compact for a function field (`AdeleRing.isCompact_setOf_forall_normalizedAbs_le`), `K` is
discrete in `𝔸_K` and `𝔸_K / K` is compact (`AdeleRing.compactSpace_quotient`). The index
`[A(D) : A(D + v)] = q_v` is computed at the place `v`, where `A(D + v) / A(D)` is the quotient of
two balls of `K_v`, and the Euler characteristic identity is the index calculus of the subgroups
`K ∩ A(D) ⊆ K ∩ A(D')` and `K + A(D) ⊆ K + A(D')` of `𝔸_K`
(`AddSubgroup.relIndex_eq_relIndex_inf_mul_relIndex_sup`). No canonical divisor is needed for the
vanishing of `h¹` in large degree: `𝔸_K = K + A(D₁)` for one divisor `D₁` by compactness of
`𝔸_K / K`, and multiplication by a nonzero `f ∈ L(D - D₁)` carries `A(D₁)` into `A(D)`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.3) (the
  analytic theory of function fields is not in NSW; this file follows Weil's adelic proof of the
  Riemann–Roch theorem)

## Tags

Riemann–Roch space, divisor, adèle, function field, Euler characteristic
-/

@[expose] public noncomputable section

open IsDedekindDomain ValuativeRel
open scoped WithZero

/-- **Index calculus in an abelian group.** For subgroups `U ≤ U'` and `P` of an abelian group,
`[U' : U] = [P ∩ U' : P ∩ U] · [P + U' : P + U]` (the modular law
`(P + U) ∩ U' = U + (P ∩ U')`). (Not in NSW; standard. The form of the Riemann–Roch identity
`ℓ(D') - ℓ(D) + h¹(D) - h¹(D') = deg D' - deg D` used here.) -/
-- blueprint: thm:ff-riemann-roch
theorem AddSubgroup.relIndex_eq_relIndex_inf_mul_relIndex_sup {G : Type*} [AddCommGroup G]
    (P U U' : AddSubgroup G) (h : U ≤ U') :
    U.relIndex U' = (P ⊓ U).relIndex (P ⊓ U') * (P ⊔ U).relIndex (P ⊔ U') := by
  have h₁ : (P ⊔ U).relIndex (P ⊔ U') = (P ⊔ U).relIndex U' := by
    rw [show P ⊔ U' = U' ⊔ (P ⊔ U) by
      rw [sup_comm U', sup_assoc, sup_of_le_right h], AddSubgroup.relIndex_sup_right]
  have h₂ : (P ⊔ U) ⊓ U' = U ⊔ (P ⊓ U') := by
    rw [sup_comm P U]
    exact sup_inf_assoc_of_le P h
  have h₃ : U.relIndex (U ⊔ (P ⊓ U')) = (P ⊓ U).relIndex (P ⊓ U') := by
    rw [AddSubgroup.relIndex_sup_left, ← AddSubgroup.inf_relIndex_right U (P ⊓ U')]
    congr 1
    rw [inf_comm P U', ← inf_assoc, inf_of_le_left h, inf_comm]
  rw [h₁, ← AddSubgroup.inf_relIndex_right (P ⊔ U) U', h₂, ← h₃,
    AddSubgroup.relIndex_mul_relIndex _ _ _ le_sup_left (sup_le h inf_le_right)]

namespace IsGlobalField

variable {K : Type} [Field K]

/-! ### Balls of the completions -/

/-- The ball `{x ∈ K_v | v(x) ≤ exp n}` of the completion at a finite place, as an additive
subgroup (`𝔪_v ^ (-n)`; the valuation of a uniformiser is `exp (-1)`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-riemann-roch
def FinitePlace.ballSubgroup (v : FinitePlace K) (n : ℤ) : AddSubgroup v.completion where
  carrier := {x | Valued.v x ≤ WithZero.exp n}
  add_mem' {a b} ha hb :=
    show Valued.v (a + b) ≤ _ from (Valuation.map_add Valued.v a b).trans (max_le ha hb)
  zero_mem' := show Valued.v (0 : v.completion) ≤ _ by simp
  neg_mem' {a} ha := show Valued.v (-a) ≤ _ by rw [Valuation.map_neg]; exact ha

/-- Membership in a ball: `x ∈ B_n ↔ v(x) ≤ exp n`. -/
-- blueprint: thm:ff-riemann-roch
theorem FinitePlace.mem_ballSubgroup {v : FinitePlace K} {n : ℤ} {x : v.completion} :
    x ∈ v.ballSubgroup n ↔ Valued.v x ≤ WithZero.exp n :=
  Iff.rfl

/-- Multiplication by `c ≠ 0` carries the ball of radius `exp n` onto the ball of radius
`exp n · v(c)`. (Not in NSW; standard.) -/
-- blueprint: thm:ff-riemann-roch
theorem FinitePlace.map_mul_ballSubgroup (v : FinitePlace K) {c : v.completion} (hc : c ≠ 0)
    (n : ℤ) : (v.ballSubgroup n).map (AddMonoidHom.mulLeft c) =
      v.ballSubgroup (n + WithZero.log (Valued.v c)) := by
  have hc' : Valued.v c ≠ 0 := by simpa using hc
  ext y
  simp only [AddSubgroup.mem_map, AddMonoidHom.coe_mulLeft, mem_ballSubgroup]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [map_mul, WithZero.exp_add, WithZero.exp_log hc', mul_comm (WithZero.exp n)]
    exact mul_le_mul_right hx _
  · intro hy
    refine ⟨c⁻¹ * y, ?_, mul_inv_cancel_left₀ hc y⟩
    rw [map_mul, map_inv₀]
    rw [WithZero.exp_add, WithZero.exp_log hc'] at hy
    calc (Valued.v c)⁻¹ * Valued.v y ≤ (Valued.v c)⁻¹ * (WithZero.exp n * Valued.v c) :=
          mul_le_mul_right hy _
      _ = WithZero.exp n := by rw [mul_comm (WithZero.exp n), inv_mul_cancel_left₀ hc']

/-- `[𝒪_v : 𝔪_v] = q_v`: the index of the ball of radius `exp (-1)` in the ball of radius `1` is
the order of the residue field (`HeightOneSpectrum.residueFieldEquivIntegerAdicCompletion`). (Not
in NSW; standard.) -/
-- blueprint: thm:ff-riemann-roch
theorem FinitePlace.relIndex_ballSubgroup_neg_one_zero (v : FinitePlace K) :
    (v.ballSubgroup (-1)).relIndex (v.ballSubgroup 0) =
      Nat.card (IsLocalRing.ResidueField v.val) := by
  have hO (x : v.completion) : x ∈ v.ballSubgroup 0 ↔ x ∈ 𝒪[v.completion] := by
    rw [mem_ballSubgroup, WithZero.exp_zero, mem_integer_iff_le_one Valued.v]
  -- the residue map `B_0 → 𝓀[K_v]`, onto with kernel `B_{-1}`
  let φ : v.ballSubgroup 0 →+ 𝓀[v.completion] :=
    { toFun := fun x ↦ IsLocalRing.residue 𝒪[v.completion] ⟨x, (hO x).1 x.property⟩
      map_zero' := (IsLocalRing.residue 𝒪[v.completion]).map_zero
      map_add' := fun x y ↦ by
        rw [← map_add]
        rfl }
  have hsurj : Function.Surjective φ := by
    intro r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    exact ⟨⟨x, (hO x).2 x.property⟩, rfl⟩
  have hker : φ.ker = (v.ballSubgroup (-1)).addSubgroupOf (v.ballSubgroup 0) := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, mem_ballSubgroup]
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_lt_one Valued.v,
      ← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add, neg_add_cancel,
      WithZero.exp_zero]
  rw [AddSubgroup.relIndex, ← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv]
  exact (Nat.card_congr (HeightOneSpectrum.residueFieldEquivIntegerAdicCompletion K
    v.toHeightOneSpectrum).toEquiv).symm

/-- `[B_{n+1} : B_n] = q_v`: multiplication by an element of valuation `exp (-(n + 1))` carries
the pair of balls onto `𝔪_v ⊆ 𝒪_v` (`relIndex_ballSubgroup_neg_one_zero`). (Not in NSW;
standard.) -/
-- blueprint: thm:ff-riemann-roch
theorem FinitePlace.relIndex_ballSubgroup (v : FinitePlace K) (n : ℤ) :
    (v.ballSubgroup n).relIndex (v.ballSubgroup (n + 1)) =
      Nat.card (IsLocalRing.ResidueField v.val) := by
  obtain ⟨c, hc⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective (R := v.val) K
    v.toHeightOneSpectrum (WithZero.exp (-(n + 1)))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact WithZero.zero_ne_coe hc
  have hinj : Function.Injective (AddMonoidHom.mulLeft c) := mul_right_injective₀ hc0
  rw [← AddSubgroup.relIndex_map_map_of_injective _ _ hinj, v.map_mul_ballSubgroup hc0,
    v.map_mul_ballSubgroup hc0]
  rw [hc, WithZero.log_exp, show n + -(n + 1) = -1 by ring, show n + 1 + -(n + 1) = 0 by ring]
  exact v.relIndex_ballSubgroup_neg_one_zero

/-- The balls of `K_v` are open: the ball of radius `exp n = v(c)` is the preimage of the open
`𝒪_v` under `x ↦ c⁻¹ x`. (Not in NSW; standard.) -/
-- blueprint: thm:ff-riemann-roch
theorem FinitePlace.isOpen_ballSubgroup (v : FinitePlace K) (n : ℤ) :
    IsOpen (v.ballSubgroup n : Set v.completion) := by
  obtain ⟨c, hc⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective (R := v.val) K
    v.toHeightOneSpectrum (WithZero.exp n)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact WithZero.zero_ne_coe hc
  have : IsTopologicalRing v.completion := Place.instIsTopologicalRingCompletion (Sum.inl v)
  have h : (v.ballSubgroup n : Set v.completion) =
      (fun x ↦ c⁻¹ * x) ⁻¹' (v.integers : Set v.completion) := by
    ext x
    rw [SetLike.mem_coe, mem_ballSubgroup, Set.mem_preimage, SetLike.mem_coe,
      HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀, hc]
    exact (inv_mul_le_one₀ (by simp)).symm
  rw [h]
  exact (Valued.isOpen_valuationSubring v.completion).preimage (continuous_const_mul _)

/-! ### The subgroups `A(D)` of the adèles -/

/-- The component `𝔸_K → K_v`, `a ↦ a_v`, at a finite place, as an additive map. -/
-- blueprint: thm:ff-riemann-roch
def AdeleRing.evalFinite (v : FinitePlace K) : AdeleRing K →+ v.completion where
  toFun a := a (Sum.inl v)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The component at a finite place is multiplicative. -/
-- blueprint: thm:ff-riemann-roch
theorem AdeleRing.evalFinite_mul (v : FinitePlace K) (a b : AdeleRing K) :
    AdeleRing.evalFinite v (a * b) = AdeleRing.evalFinite v a * AdeleRing.evalFinite v b :=
  rfl

/-- The component at a finite place is continuous. -/
-- blueprint: thm:ff-riemann-roch
theorem AdeleRing.continuous_evalFinite (v : FinitePlace K) :
    Continuous (AdeleRing.evalFinite v) :=
  RestrictedProduct.continuous_eval (R := fun v : Place K ↦ v.completion) (Sum.inl v)

/-- The adèle with `x` at the finite place `v` and `0` elsewhere has component `x` at `v`. -/
-- blueprint: thm:ff-riemann-roch
theorem AdeleRing.evalFinite_single_self [DecidableEq (Place K)] (v : FinitePlace K)
    (x : v.completion) :
    AdeleRing.evalFinite v
      (RestrictedProduct.single (fun w : Place K ↦ w.integers) (Sum.inl v) x) = x :=
  RestrictedProduct.single_eq_same (G := fun w : Place K ↦ w.completion)
    (fun w : Place K ↦ w.integers) (Sum.inl v) x

/-- The adèle with `x` at the finite place `v` and `0` elsewhere has component `0` at `w ≠ v`. -/
-- blueprint: thm:ff-riemann-roch
theorem AdeleRing.evalFinite_single_of_ne [DecidableEq (Place K)] {v w : FinitePlace K}
    (h : w ≠ v) (x : v.completion) :
    AdeleRing.evalFinite w
      (RestrictedProduct.single (fun w : Place K ↦ w.integers) (Sum.inl v) x) = 0 :=
  RestrictedProduct.single_eq_of_ne (G := fun w : Place K ↦ w.completion)
    (fun w : Place K ↦ w.integers) (i := Sum.inl v) (j := Sum.inl w) x
    fun h' ↦ h (Sum.inl_injective h')

/-- The subgroup `A(D) = {a ∈ 𝔸_K | v(a_v) ≤ exp (D v) for every finite place v}` of the adèles
attached to a divisor `D` (no condition at the infinite places, which a function field does not
have). (Not in NSW; Weil's adelic formulation of the Riemann–Roch theorem.) -/
-- blueprint: thm:ff-riemann-roch
def AdeleRing.divisorSubgroup (D : FinitePlace K →₀ ℤ) : AddSubgroup (AdeleRing K) where
  carrier := {a | ∀ v : FinitePlace K, Valued.v (AdeleRing.evalFinite v a) ≤ WithZero.exp (D v)}
  add_mem' {a b} ha hb v := by
    rw [map_add]
    exact (Valuation.map_add _ _ _).trans (max_le (ha v) (hb v))
  zero_mem' v := by simp
  neg_mem' {a} ha v := by
    rw [map_neg, Valuation.map_neg]
    exact ha v

/-- Membership in `A(D)`. -/
-- blueprint: thm:ff-riemann-roch
theorem AdeleRing.mem_divisorSubgroup {D : FinitePlace K →₀ ℤ} {a : AdeleRing K} :
    a ∈ AdeleRing.divisorSubgroup D ↔
      ∀ v : FinitePlace K, Valued.v (AdeleRing.evalFinite v a) ≤ WithZero.exp (D v) :=
  Iff.rfl

/-- `A(D)` is monotone in `D`. -/
-- blueprint: thm:ff-riemann-roch
theorem AdeleRing.divisorSubgroup_mono {D D' : FinitePlace K →₀ ℤ} (h : D ≤ D') :
    AdeleRing.divisorSubgroup D ≤ AdeleRing.divisorSubgroup D' :=
  fun _ ha v ↦ (ha v).trans (WithZero.exp_le_exp.2 (h v))

/-- `A(D)` is open: it is cut out by the open condition `a_v ∈ 𝒪_v` outside the support of `D`
(`RestrictedProduct.isOpen_forall_imp_mem`) and finitely many open ball conditions. (Not in NSW;
standard.) -/
-- blueprint: thm:ff-riemann-roch
theorem AdeleRing.isOpen_divisorSubgroup (D : FinitePlace K →₀ ℤ) :
    IsOpen (AdeleRing.divisorSubgroup D : Set (AdeleRing K)) := by
  classical
  have h₁ : IsOpen {a : AdeleRing K | ∀ v : Place K,
      (∀ w ∈ D.support, v ≠ Sum.inl w) → a v ∈ (v.integers : Set v.completion)} :=
    RestrictedProduct.isOpen_forall_imp_mem (R := fun v : Place K ↦ v.completion)
      Place.isOpen_integers.out
  have h₂ : IsOpen (⋂ w ∈ D.support, AdeleRing.evalFinite w ⁻¹'
      (w.ballSubgroup (D w) : Set w.completion)) :=
    isOpen_biInter_finset fun w _ ↦
      (w.isOpen_ballSubgroup (D w)).preimage (AdeleRing.continuous_evalFinite w)
  refine (Set.ext fun a ↦ ?_ : (AdeleRing.divisorSubgroup D : Set (AdeleRing K)) = _) ▸
    h₁.inter h₂
  simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
    Set.mem_preimage, FinitePlace.mem_ballSubgroup]
  refine ⟨fun ha ↦ ⟨fun v hv ↦ ?_, fun w _ ↦ ha w⟩, fun ⟨ha₁, ha₂⟩ w ↦ ?_⟩
  · rcases v with v | v
    · have hv' : v ∉ D.support := fun h ↦ hv v h rfl
      have := ha v
      rw [Finsupp.notMem_support_iff.1 hv', WithZero.exp_zero] at this
      exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 this
    · trivial
  · by_cases hw : w ∈ D.support
    · exact ha₂ w hw
    · rw [Finsupp.notMem_support_iff.1 hw, WithZero.exp_zero]
      exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1
        (ha₁ (Sum.inl w) fun w' hw' h ↦ hw (Sum.inl_injective h ▸ hw'))

/-- **`[A(D + v) : A(D)] = q_v`.** The component at `v` maps `A(D + v)` onto the ball
`B_{D_v + 1}` of `K_v` (an element of the ball is the component of the adèle supported at `v`), and
`A(D)` is the preimage of `B_{D_v}` (`FinitePlace.relIndex_ballSubgroup`). (Not in NSW;
standard.) -/
-- blueprint: thm:ff-riemann-roch
theorem AdeleRing.relIndex_divisorSubgroup_add_single (D : FinitePlace K →₀ ℤ)
    (v : FinitePlace K) :
    (AdeleRing.divisorSubgroup D).relIndex (AdeleRing.divisorSubgroup (D + Finsupp.single v 1)) =
      Nat.card (IsLocalRing.ResidueField v.val) := by
  classical
  have hD : AdeleRing.divisorSubgroup D = (v.ballSubgroup (D v)).comap (AdeleRing.evalFinite v) ⊓
      AdeleRing.divisorSubgroup (D + Finsupp.single v 1) := by
    ext a
    simp only [AddSubgroup.mem_inf, AddSubgroup.mem_comap, mem_divisorSubgroup,
      FinitePlace.mem_ballSubgroup]
    refine ⟨fun ha ↦ ⟨ha v, fun w ↦ (ha w).trans (WithZero.exp_le_exp.2 ?_)⟩,
      fun ⟨ha, ha'⟩ w ↦ ?_⟩
    · simp only [Finsupp.coe_add, Pi.add_apply, le_add_iff_nonneg_right]
      exact Finsupp.single_nonneg.2 zero_le_one w
    · by_cases hw : w = v
      · subst hw
        exact ha
      · simpa [Finsupp.single_eq_of_ne hw] using ha' w
  have hmap : (AdeleRing.divisorSubgroup (D + Finsupp.single v 1)).map
      (AdeleRing.evalFinite v) = v.ballSubgroup (D v + 1) := by
    ext x
    simp only [AddSubgroup.mem_map, FinitePlace.mem_ballSubgroup]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have := ha v
      rwa [Finsupp.add_apply, Finsupp.single_eq_same] at this
    · intro hx
      refine ⟨RestrictedProduct.single (fun w : Place K ↦ w.integers) (Sum.inl v) x,
        fun w ↦ ?_, AdeleRing.evalFinite_single_self v x⟩
      by_cases hw : w = v
      · subst hw
        rwa [AdeleRing.evalFinite_single_self, Finsupp.add_apply, Finsupp.single_eq_same]
      · rw [AdeleRing.evalFinite_single_of_ne hw, map_zero]
        exact zero_le
  rw [hD, AddSubgroup.inf_relIndex_right, AddSubgroup.relIndex_comap, hmap,
    FinitePlace.relIndex_ballSubgroup]

/-- `[A(D + k v) : A(D)] = q_v ^ k` for `k ∈ ℕ`, by induction on `k`
(`relIndex_divisorSubgroup_add_single`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-riemann-roch
theorem AdeleRing.relIndex_divisorSubgroup_add_single_natCast (D : FinitePlace K →₀ ℤ)
    (v : FinitePlace K) (k : ℕ) :
    ((AdeleRing.divisorSubgroup D).relIndex
      (AdeleRing.divisorSubgroup (D + Finsupp.single v (k : ℤ))) : ℝ) =
      (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ k := by
  induction k with
  | zero => simp [AddSubgroup.relIndex_self]
  | succ k ih =>
    have h₁ : D ≤ D + Finsupp.single v (k : ℤ) :=
      le_add_of_nonneg_right (Finsupp.single_nonneg.2 (Nat.cast_nonneg k))
    have h₂ : D + Finsupp.single v ((k + 1 : ℕ) : ℤ) =
        D + Finsupp.single v (k : ℤ) + Finsupp.single v 1 := by
      rw [add_assoc, ← Finsupp.single_add, Nat.cast_succ]
    have h₃ : D + Finsupp.single v (k : ℤ) ≤ D + Finsupp.single v ((k + 1 : ℕ) : ℤ) := by
      rw [h₂]
      exact le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ (AdeleRing.divisorSubgroup_mono h₁)
      (AdeleRing.divisorSubgroup_mono h₃), Nat.cast_mul, ih, h₂,
      AdeleRing.relIndex_divisorSubgroup_add_single, pow_succ]

/-! ### The norm of a divisor -/

/-- The norm `N(D) = ∏_v q_v ^ D_v` of a divisor, `q_v` the order of the residue field of `v`
(for a function field with constant field `𝔽_q`, `N(D) = q ^ deg D`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-riemann-roch
def divisorNorm (D : FinitePlace K →₀ ℤ) : ℝ :=
  ∏ᶠ v, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ D v

/-- The factors of `N(D)` are `1` outside the support of `D`. -/
-- blueprint: thm:ff-riemann-roch
theorem hasFiniteMulSupport_divisorNorm (D : FinitePlace K →₀ ℤ) :
    (fun v : FinitePlace K ↦
      (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ D v).HasFiniteMulSupport :=
  D.support.finite_toSet.subset (Function.mulSupport_subset_iff'.2 fun v hv ↦ by
    simp [Finsupp.notMem_support_iff.1 hv])

/-- `N(0) = 1`. -/
-- blueprint: thm:ff-riemann-roch
theorem divisorNorm_zero : divisorNorm (0 : FinitePlace K →₀ ℤ) = 1 := by
  simp [divisorNorm]

/-- `N(n v) = q_v ^ n`. -/
-- blueprint: thm:ff-riemann-roch
theorem divisorNorm_single (v : FinitePlace K) (n : ℤ) :
    divisorNorm (Finsupp.single v n) = (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ n := by
  classical
  rw [divisorNorm, finprod_eq_single _ v fun w hw ↦ by simp [Finsupp.single_eq_of_ne hw]]
  simp

variable [IsGlobalField K]

/-- The residue field of a finite place of a global field is nonempty: `0 < q_v`. -/
-- blueprint: thm:ff-riemann-roch
theorem FinitePlace.natCard_residueField_pos (v : FinitePlace K) :
    0 < (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) := by
  have := v.finite_residueField
  exact_mod_cast Nat.card_pos

/-- The norm of divisors is multiplicative: `N(D + D') = N(D) N(D')`. -/
-- blueprint: thm:ff-riemann-roch
theorem divisorNorm_add (D D' : FinitePlace K →₀ ℤ) :
    divisorNorm (D + D') = divisorNorm D * divisorNorm D' := by
  rw [divisorNorm, divisorNorm, divisorNorm, ← finprod_mul_distrib
    (hasFiniteMulSupport_divisorNorm D) (hasFiniteMulSupport_divisorNorm D')]
  exact finprod_congr fun v ↦ by
    simp only [Finsupp.coe_add, Pi.add_apply]
    exact zpow_add₀ v.natCard_residueField_pos.ne' _ _

/-- `N(D) > 0`. -/
-- blueprint: thm:ff-riemann-roch
theorem divisorNorm_pos (D : FinitePlace K →₀ ℤ) : 0 < divisorNorm D :=
  finprod_induction (0 < ·) zero_lt_one (fun _ _ ↦ mul_pos)
    fun v ↦ zpow_pos v.natCard_residueField_pos _

/-- `N(-D) = N(D)⁻¹`. -/
-- blueprint: thm:ff-riemann-roch
theorem divisorNorm_neg (D : FinitePlace K →₀ ℤ) : divisorNorm (-D) = (divisorNorm D)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← divisorNorm_add, neg_add_cancel, divisorNorm_zero]

/-- `N(D - D') = N(D) / N(D')`. -/
-- blueprint: thm:ff-riemann-roch
theorem divisorNorm_sub (D D' : FinitePlace K →₀ ℤ) :
    divisorNorm (D - D') = divisorNorm D / divisorNorm D' := by
  rw [sub_eq_add_neg, divisorNorm_add, divisorNorm_neg, div_eq_mul_inv]

/-- `[A(D + E) : A(D)] = N(E)` for `E ≥ 0`, by induction on `E`
(`relIndex_divisorSubgroup_add_single_natCast`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-riemann-roch
theorem AdeleRing.relIndex_divisorSubgroup_add (E : FinitePlace K →₀ ℤ) (hE : 0 ≤ E) :
    ∀ D : FinitePlace K →₀ ℤ, ((AdeleRing.divisorSubgroup D).relIndex
      (AdeleRing.divisorSubgroup (D + E)) : ℝ) = divisorNorm E := by
  induction E using Finsupp.induction with
  | zero => intro D; simp [AddSubgroup.relIndex_self, divisorNorm_zero]
  | single_add v n E hv hn ih =>
    intro D
    have hn0 : 0 ≤ n := by simpa [Finsupp.notMem_support_iff.1 hv] using hE v
    have hE' : 0 ≤ E := fun w ↦ by
      by_cases hw : w = v
      · subst hw
        simp [Finsupp.notMem_support_iff.1 hv]
      · simpa [Finsupp.single_eq_of_ne hw] using hE w
    lift n to ℕ using hn0
    have h₁ : D ≤ D + Finsupp.single v (n : ℤ) :=
      le_add_of_nonneg_right (Finsupp.single_nonneg.2 (Nat.cast_nonneg n))
    rw [← add_assoc, ← AddSubgroup.relIndex_mul_relIndex _ _ _
      (AdeleRing.divisorSubgroup_mono h₁)
      (AdeleRing.divisorSubgroup_mono (le_add_of_nonneg_right hE')), Nat.cast_mul,
      AdeleRing.relIndex_divisorSubgroup_add_single_natCast, ih hE', divisorNorm_add,
      divisorNorm_single, zpow_natCast]

/-- **`[A(D') : A(D)] = N(D') / N(D)` for `D ≤ D'`.** (Not in NSW; standard.) -/
-- blueprint: thm:ff-riemann-roch
theorem AdeleRing.relIndex_divisorSubgroup {D D' : FinitePlace K →₀ ℤ} (h : D ≤ D') :
    ((AdeleRing.divisorSubgroup D).relIndex (AdeleRing.divisorSubgroup D') : ℝ) =
      divisorNorm D' / divisorNorm D := by
  have := AdeleRing.relIndex_divisorSubgroup_add (D' - D) (sub_nonneg.2 h) D
  rwa [add_sub_cancel, divisorNorm_sub] at this

/-! ### Riemann–Roch spaces -/

/-- The **Riemann–Roch space** `L(D) = K ∩ A(D) = {x ∈ K | v(x) ≤ exp (D v) for every finite
place v}` of a divisor (for a function field, the space of functions with poles bounded by `D`),
as an additive subgroup of `K`. (Not in NSW; standard.) -/
-- blueprint: thm:ff-riemann-roch
def riemannRochSpace (D : FinitePlace K →₀ ℤ) : AddSubgroup K :=
  (AdeleRing.divisorSubgroup D).comap (algebraMap K (AdeleRing K)).toAddMonoidHom

/-- Membership in `L(D)`, with the adic valuations of `K` at the finite places. -/
-- blueprint: thm:ff-riemann-roch
theorem mem_riemannRochSpace {D : FinitePlace K →₀ ℤ} {x : K} :
    x ∈ riemannRochSpace D ↔
      ∀ v : FinitePlace K, v.toHeightOneSpectrum.valuation K x ≤ WithZero.exp (D v) := by
  refine forall_congr' fun v ↦ ?_
  rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v.toHeightOneSpectrum x]
  rfl

/-- `#L(D)` is the order of the subgroup `K ∩ A(D)` of the adèles (`K → 𝔸_K` is injective). -/
-- blueprint: thm:ff-riemann-roch
theorem natCard_riemannRochSpace (D : FinitePlace K →₀ ℤ) :
    Nat.card (riemannRochSpace D) = Nat.card ↥((algebraMap K (AdeleRing K)).range.toAddSubgroup ⊓
      AdeleRing.divisorSubgroup D) := by
  set f := (algebraMap K (AdeleRing K)).toAddMonoidHom
  have hf : Function.Injective f := (algebraMap K (AdeleRing K)).injective
  have h : (algebraMap K (AdeleRing K)).range.toAddSubgroup ⊓ AdeleRing.divisorSubgroup D =
      (riemannRochSpace D).map f := by
    rw [riemannRochSpace, AddSubgroup.map_comap_eq]
    rfl
  rw [h]
  exact Nat.card_congr (AddSubgroup.equivMapOfInjective _ f hf).toEquiv

/-- **The Euler characteristic identity**: for `D ≤ D'`,
`#L(D') · [𝔸_K : K + A(D)] = #L(D) · [𝔸_K : K + A(D')] · [A(D') : A(D)]`, i.e.
`ℓ(D') - h¹(D') - (ℓ(D) - h¹(D)) = deg D' - deg D` (`relIndex_eq_relIndex_inf_mul_relIndex_sup`).
(Not in NSW; Weil's adelic proof of the Riemann–Roch theorem.) -/
-- blueprint: thm:ff-riemann-roch
theorem natCard_riemannRochSpace_mul_index {D D' : FinitePlace K →₀ ℤ} (h : D ≤ D') :
    Nat.card (riemannRochSpace D') *
      ((algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔ AdeleRing.divisorSubgroup D).index =
    Nat.card (riemannRochSpace D) *
      ((algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔ AdeleRing.divisorSubgroup D').index *
      (AdeleRing.divisorSubgroup D).relIndex (AdeleRing.divisorSubgroup D') := by
  set P := (algebraMap K (AdeleRing K)).range.toAddSubgroup
  have hle := AdeleRing.divisorSubgroup_mono h
  rw [AddSubgroup.relIndex_eq_relIndex_inf_mul_relIndex_sup P _ _ hle, natCard_riemannRochSpace,
    natCard_riemannRochSpace,
    ← AddSubgroup.relIndex_mul_card (P ⊓ AdeleRing.divisorSubgroup D),
    inf_of_le_left (inf_le_inf_left P hle),
    ← AddSubgroup.relIndex_mul_index (sup_le_sup_left hle P)]
  ring

/-- An open subgroup of `𝔸_K` containing `K` has finite index: the quotient is discrete
(`QuotientAddGroup.discreteTopology`) and compact, being an image of the compact `𝔸_K / K`
(`AdeleRing.compactSpace_quotient`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-riemann-roch
theorem AdeleRing.finiteIndex_of_isOpen (H : AddSubgroup (AdeleRing K))
    (hK : (algebraMap K (AdeleRing K)).range.toAddSubgroup ≤ H)
    (hH : IsOpen (H : Set (AdeleRing K))) : H.FiniteIndex := by
  set P := (algebraMap K (AdeleRing K)).range.toAddSubgroup
  have := AdeleRing.compactSpace_quotient K
  have : DiscreteTopology (AdeleRing K ⧸ H) := QuotientAddGroup.discreteTopology hH
  let f : AdeleRing K ⧸ P →+ AdeleRing K ⧸ H := QuotientAddGroup.map P H (AddMonoidHom.id _) hK
  have hf : Continuous f := by
    rw [(QuotientAddGroup.isQuotientMap_mk P).continuous_iff]
    exact (QuotientAddGroup.isQuotientMap_mk H).continuous
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨a, rfl⟩
  have : CompactSpace (AdeleRing K ⧸ H) :=
    ⟨by simpa [Set.range_eq_univ.2 hsurj] using isCompact_range hf⟩
  have : Finite (AdeleRing K ⧸ H) := finite_of_compact_of_discrete
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- `h¹(D)` is finite: `K + A(D)` is an open subgroup of `𝔸_K` containing `K`. (Not in NSW;
standard: the finiteness of the genus.) -/
-- blueprint: thm:ff-riemann-roch
theorem finiteIndex_sup_divisorSubgroup (D : FinitePlace K →₀ ℤ) :
    ((algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔ AdeleRing.divisorSubgroup D).FiniteIndex :=
  AdeleRing.finiteIndex_of_isOpen _ le_sup_left
    (AddSubgroup.isOpen_mono le_sup_right (AdeleRing.isOpen_divisorSubgroup D))

omit [IsGlobalField K] in
/-- Every adèle lies in some `A(D)`: its components are integral at almost all places. -/
-- blueprint: thm:ff-riemann-roch
theorem AdeleRing.exists_mem_divisorSubgroup (a : AdeleRing K) :
    ∃ D : FinitePlace K →₀ ℤ, a ∈ AdeleRing.divisorSubgroup D := by
  classical
  have hfin : {v : FinitePlace K | AdeleRing.evalFinite v a ∉ v.integers}.Finite :=
    ((Filter.eventually_cofinite.1 a.property).preimage Sum.inl_injective.injOn).subset
      fun _ hv ↦ hv
  refine ⟨Finsupp.ofSupportFinite (fun v ↦ if AdeleRing.evalFinite v a ∈ v.integers then 0
    else WithZero.log (Valued.v (AdeleRing.evalFinite v a))) (hfin.subset fun v hv ↦ ?_),
    fun v ↦ ?_⟩
  · by_contra h
    exact hv (by simp [not_not.1 h])
  · rw [Finsupp.ofSupportFinite_coe]
    split_ifs with h
    · rw [WithZero.exp_zero]
      exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 h
    · have h0 : Valued.v (AdeleRing.evalFinite v a) ≠ 0 := fun h0 ↦ h (by
        rw [(Valuation.zero_iff _).1 h0]
        exact zero_mem _)
      rw [WithZero.exp_log h0]

/-- **`h¹` vanishes for one divisor**: `𝔸_K = K + A(D₁)` for some `D₁`. The images of the open
subgroups `A(D)` in the compact `𝔸_K / K` form a directed open cover
(`exists_mem_divisorSubgroup`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-riemann-roch
theorem exists_sup_divisorSubgroup_eq_top :
    ∃ D : FinitePlace K →₀ ℤ,
      (algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔ AdeleRing.divisorSubgroup D = ⊤ := by
  set P := (algebraMap K (AdeleRing K)).range.toAddSubgroup
  have := AdeleRing.compactSpace_quotient K
  obtain ⟨D, hD⟩ := isCompact_univ.elim_directed_cover
    (fun D : FinitePlace K →₀ ℤ ↦ (QuotientAddGroup.mk : AdeleRing K → AdeleRing K ⧸ P) ''
      (AdeleRing.divisorSubgroup D))
    (fun D ↦ QuotientAddGroup.isOpenMap_coe _ (AdeleRing.isOpen_divisorSubgroup D))
    (fun x _ ↦ by
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨D, hD⟩ := AdeleRing.exists_mem_divisorSubgroup a
      exact Set.mem_iUnion.2 ⟨D, a, hD, rfl⟩)
    (fun D D' ↦ ⟨D ⊔ D', Set.image_mono (AdeleRing.divisorSubgroup_mono le_sup_left),
      Set.image_mono (AdeleRing.divisorSubgroup_mono le_sup_right)⟩)
  refine ⟨D, eq_top_iff.2 fun a _ ↦ ?_⟩
  obtain ⟨b, hb, hab⟩ := hD (Set.mem_univ (a : AdeleRing K ⧸ P))
  rw [QuotientAddGroup.eq] at hab
  have : a = (-b + a) + b := by abel
  rw [this]
  exact add_mem (AddSubgroup.mem_sup_left hab) (AddSubgroup.mem_sup_right hb)

/-- If `𝔸_K = K + A(D₁)` and `L(D - D₁) ≠ 0`, then `𝔸_K = K + A(D)`: multiplication by a
nonzero `f ∈ L(D - D₁)` is an automorphism of `𝔸_K` preserving `K` and carrying `A(D₁)` into
`A(D)`. (Not in NSW; standard.) -/
-- blueprint: thm:ff-riemann-roch
theorem sup_divisorSubgroup_eq_top_of_mem {D D₁ : FinitePlace K →₀ ℤ}
    (hD₁ : (algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔ AdeleRing.divisorSubgroup D₁ = ⊤)
    {f : K} (hf : f ∈ riemannRochSpace (D - D₁)) (hf0 : f ≠ 0) :
    (algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔ AdeleRing.divisorSubgroup D = ⊤ := by
  refine eq_top_iff.2 fun a _ ↦ ?_
  -- write `f⁻¹ a = x + b` with `x ∈ K` and `b ∈ A(D₁)`
  have h := hD₁ ▸ AddSubgroup.mem_top (algebraMap K (AdeleRing K) f⁻¹ * a)
  obtain ⟨x, hx, b, hb, hxb⟩ := AddSubgroup.mem_sup.1 h
  have ha : a = algebraMap K (AdeleRing K) f * x + algebraMap K (AdeleRing K) f * b := by
    rw [← mul_add, hxb, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hf0, map_one, one_mul]
  rw [ha]
  refine add_mem (AddSubgroup.mem_sup_left ?_) (AddSubgroup.mem_sup_right fun v ↦ ?_)
  · obtain ⟨y, rfl⟩ := hx
    exact ⟨f * y, map_mul _ _ _⟩
  · have hfv := hf v
    have hbv := hb v
    rw [AdeleRing.evalFinite_mul, map_mul]
    calc _ ≤ WithZero.exp ((D - D₁) v) * WithZero.exp (D₁ v) := mul_le_mul' hfv hbv
      _ = WithZero.exp (D v) := by
        rw [← WithZero.exp_add, Finsupp.sub_apply, sub_add_cancel]

/-- **The Riemann–Roch identity**: `#L(D) = c₀ · [𝔸_K : K + A(D)] · N(D)` with
`c₀ = #L(0) / [𝔸_K : K + A(0)]`, i.e. `ℓ(D) - h¹(D) = deg D + ℓ(0) - h¹(0)`: the Euler
characteristic identity (`natCard_riemannRochSpace_mul_index`) for `D ≤ D ⊔ 0` and `0 ≤ D ⊔ 0`,
with the indices of `A(·)` given by `AdeleRing.relIndex_divisorSubgroup`. (Not in NSW; Weil's
adelic proof of the Riemann–Roch theorem.) -/
-- blueprint: thm:ff-riemann-roch
theorem natCard_riemannRochSpace_eq (D : FinitePlace K →₀ ℤ) :
    (Nat.card (riemannRochSpace D) : ℝ) =
      Nat.card (riemannRochSpace (0 : FinitePlace K →₀ ℤ)) /
        ((algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔ AdeleRing.divisorSubgroup 0).index *
      ((algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔ AdeleRing.divisorSubgroup D).index *
      divisorNorm D := by
  set P := (algebraMap K (AdeleRing K)).range.toAddSubgroup
  have e₁ := congrArg (Nat.cast : ℕ → ℝ) (natCard_riemannRochSpace_mul_index
    (le_sup_left : D ≤ D ⊔ 0))
  have e₂ := congrArg (Nat.cast : ℕ → ℝ) (natCard_riemannRochSpace_mul_index
    (le_sup_right : (0 : FinitePlace K →₀ ℤ) ≤ D ⊔ 0))
  push_cast at e₁ e₂
  rw [AdeleRing.relIndex_divisorSubgroup le_sup_left] at e₁
  rw [AdeleRing.relIndex_divisorSubgroup le_sup_right, divisorNorm_zero, div_one] at e₂
  have h₀ : ((P ⊔ AdeleRing.divisorSubgroup 0).index : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (finiteIndex_sup_divisorSubgroup 0).index_ne_zero
  have hP : ((P ⊔ AdeleRing.divisorSubgroup (D ⊔ 0)).index : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (finiteIndex_sup_divisorSubgroup _).index_ne_zero
  have hNP := (divisorNorm_pos (D ⊔ 0)).ne'
  have hND := (divisorNorm_pos D).ne'
  field_simp at e₁ ⊢
  apply mul_left_cancel₀ (mul_ne_zero hP hNP)
  linear_combination ((P ⊔ AdeleRing.divisorSubgroup D).index * divisorNorm D) * e₂ -
    (P ⊔ AdeleRing.divisorSubgroup 0).index * e₁

/-! ### Function fields -/

section CharP

variable (p : ℕ) [Fact p.Prime] [CharP K p]
include p

/-- `A(D)` is compact for a function field: it is a box of compact balls, almost all of them
`𝒪_v` (`AdeleRing.isCompact_setOf_forall_normalizedAbs_le`; a function field has no infinite
place). (Not in NSW; standard.) -/
-- blueprint: thm:ff-riemann-roch
theorem AdeleRing.isCompact_divisorSubgroup (D : FinitePlace K →₀ ℤ) :
    IsCompact (AdeleRing.divisorSubgroup D : Set (AdeleRing K)) := by
  have := NumberField.InfinitePlace.isEmpty_of_charP K p
  have hle {v : FinitePlace K} {x : v.completion} {n : ℤ} :
      (v.normalizedAbs x : ℝ) ≤ (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ n ↔
        Valued.v x ≤ WithZero.exp n := by
    have h := WithZeroMulInt.toNNReal_strictMono v.one_lt_natCard_residueField
    rw [← h.le_iff_le, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp,
      ← NNReal.coe_le_coe, NNReal.coe_zpow, NNReal.coe_natCast]
    rfl
  set c : Place K → ℝ := Sum.elim
    (fun v ↦ (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (D v)) fun _ ↦ 1
  have hc : ∀ᶠ v in Filter.cofinite, c v ≤ 1 := by
    refine Filter.eventually_cofinite.2 ((D.support.finite_toSet.image Sum.inl).subset ?_)
    rintro (v | w) hv
    · refine ⟨v, Finsupp.mem_support_iff.2 fun h ↦ hv ?_, rfl⟩
      simp [c, h]
    · exact isEmptyElim w
  refine (Set.ext fun a ↦ ?_ : (AdeleRing.divisorSubgroup D : Set (AdeleRing K)) = _) ▸
    AdeleRing.isCompact_setOf_forall_normalizedAbs_le c hc
  refine ⟨fun ha v ↦ ?_, fun ha v ↦ hle.1 (ha (Sum.inl v))⟩
  rcases v with v | w
  · exact hle.2 (ha v)
  · exact isEmptyElim w

/-- **`L(D)` is finite** for a function field: `K` meets the compact `A(D)` in a finite set
(`AdeleRing.finite_setOf_algebraMap_mem`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-riemann-roch
theorem finite_riemannRochSpace (D : FinitePlace K →₀ ℤ) :
    Finite (riemannRochSpace (K := K) D) := by
  have := FinitePlace.nonempty_of_charP K p
  have : Nonempty (Place K) := ⟨Sum.inl (Classical.arbitrary _)⟩
  exact (AdeleRing.finite_setOf_algebraMap_mem
    (AdeleRing.isCompact_divisorSubgroup p D)).to_subtype

/-- **The Riemann–Roch theorem in large degree** for a function field: there is `C` such that
`𝔸_K = K + A(D)` and `#L(D) = c₀ · N(D)`, `c₀ = #L(0) / [𝔸_K : K + A(0)]`, whenever
`N(D) ≥ C` (`h¹(D) = 0` and `ℓ(D) = deg D + ℓ(0) - h¹(0)` for `deg D ≫ 0`). With `D₁` such that
`𝔸_K = K + A(D₁)` (`exists_sup_divisorSubgroup_eq_top`), `#L(D - D₁) ≥ c₀ N(D - D₁) ≥ 2` for
`N(D)` large (`natCard_riemannRochSpace_eq`), and a nonzero element of `L(D - D₁)` gives
`𝔸_K = K + A(D)` (`sup_divisorSubgroup_eq_top_of_mem`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-riemann-roch
theorem exists_forall_natCard_riemannRochSpace_eq :
    ∃ C : ℝ, ∀ D : FinitePlace K →₀ ℤ, C ≤ divisorNorm D →
      (algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔ AdeleRing.divisorSubgroup D = ⊤ ∧
      (Nat.card (riemannRochSpace D) : ℝ) =
        Nat.card (riemannRochSpace (0 : FinitePlace K →₀ ℤ)) /
          ((algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔
            AdeleRing.divisorSubgroup 0).index * divisorNorm D := by
  set P := (algebraMap K (AdeleRing K)).range.toAddSubgroup
  obtain ⟨D₁, hD₁⟩ := exists_sup_divisorSubgroup_eq_top (K := K)
  set c₀ : ℝ := Nat.card (riemannRochSpace (0 : FinitePlace K →₀ ℤ)) /
    (P ⊔ AdeleRing.divisorSubgroup 0).index
  have hc₀ : 0 < c₀ := by
    have := finite_riemannRochSpace p (0 : FinitePlace K →₀ ℤ)
    have h0 := (finiteIndex_sup_divisorSubgroup (K := K) 0).index_ne_zero
    exact div_pos (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 (Nat.pos_of_ne_zero h0))
  refine ⟨2 * divisorNorm D₁ / c₀, fun D hD ↦ ?_⟩
  have hsup : P ⊔ AdeleRing.divisorSubgroup D = ⊤ := by
    have hN : 2 / c₀ ≤ divisorNorm (D - D₁) := by
      rw [divisorNorm_sub, le_div_iff₀ (divisorNorm_pos D₁)]
      rw [div_le_iff₀ hc₀] at hD
      rw [div_mul_eq_mul_div, div_le_iff₀ hc₀]
      linarith
    have hL : (2 : ℝ) ≤ Nat.card (riemannRochSpace (D - D₁)) := by
      rw [natCard_riemannRochSpace_eq]
      have h1 : (1 : ℝ) ≤ (P ⊔ AdeleRing.divisorSubgroup (D - D₁)).index :=
        Nat.one_le_cast.2 (Nat.pos_of_ne_zero (finiteIndex_sup_divisorSubgroup _).index_ne_zero)
      calc (2 : ℝ) = c₀ * 1 * (2 / c₀) := by field_simp
        _ ≤ c₀ * (P ⊔ AdeleRing.divisorSubgroup (D - D₁)).index * divisorNorm (D - D₁) := by
          gcongr
    have : Finite (riemannRochSpace (D - D₁)) := finite_riemannRochSpace p _
    have : Nontrivial (riemannRochSpace (D - D₁)) :=
      Finite.one_lt_card_iff_nontrivial.1 (by exact_mod_cast hL)
    obtain ⟨f, hf⟩ := exists_ne (0 : riemannRochSpace (D - D₁))
    exact sup_divisorSubgroup_eq_top_of_mem hD₁ f.property fun h ↦ hf (Subtype.ext h)
  refine ⟨hsup, ?_⟩
  rw [natCard_riemannRochSpace_eq, hsup, AddSubgroup.index_top, Nat.cast_one, mul_one]

end CharP

end IsGlobalField
