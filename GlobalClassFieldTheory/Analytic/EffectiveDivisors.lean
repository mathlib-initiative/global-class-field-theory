/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.RiemannRoch

import GlobalClassFieldTheory.FunctionField.ConstantFieldExtension
import GlobalClassFieldTheory.FunctionField.DegreeSurjective

/-!
# Effective divisors of a global function field

For a global function field `K` with constant field `𝔽_q`, this file introduces the divisor
`div x` of an element, the degree of divisors, the principal divisors and the divisor classes of
degree `0`, and counts the effective divisors of a given degree. With the Riemann–Roch identity of
`GlobalClassFieldTheory.Analytic.RiemannRoch`, the number of effective divisors of degree `n` is
`h (c₀ qⁿ - 1) / (q₀ - 1)` for `n` large, `h` the class number, `q₀ = #L(0)` the order of the field
of constants and `c₀ = #L(0) / [𝔸_K : K + A(0)]` (`= q^{1 - g}` in the language of curves).

## Main definitions

* `IsGlobalField.divisorOf`: the divisor `div x = ∑_v ord_v(x) v`.
* `IsGlobalField.divisorDegree`: the degree `deg D = ∑_v D_v deg v`.
* `IsGlobalField.principalDivisors`: the subgroup of principal divisors.
* `IsGlobalField.degreeZeroClasses`: the divisor classes of degree `0`.

## Main statements

* `IsGlobalField.divisorNorm_divisorOf`: the product formula `N(div x) = 1`.
* `IsGlobalField.natCard_riemannRochSpace_ne_zero`: `#(L(D) ∖ 0) = #{E ≥ 0 | E ~ D} · #(L(0) ∖ 0)`.
* `IsGlobalField.finite_setOf_degree_le`: finitely many places of bounded degree.
* `IsGlobalField.exists_divisorDegree_eq`: every integer is the degree of a divisor.
* `IsGlobalField.finite_degreeZeroClasses`: the class number is finite.
* `IsGlobalField.exists_forall_natCard_nonneg_divisorDegree_eq`: the number of effective divisors
  of degree `n` for `n` large.

## Implementation notes

This file formalises the node `thm:ff-effective-divisors` of blueprint chapter `chap:analytic`, an
input of the node `thm:ff-chebotarev` (optional, research-level, sequenced last): the count of
effective divisors is the input of the simple pole of the zeta function of a function field at
`s = 1`, the analytic input of Čebotarev's theorem. Divisors are Mathlib's finitely supported
functions `FinitePlace K →₀ ℤ` on the intrinsic finite places; the class group is Mathlib's quotient
group by `principalDivisors`. The finiteness of the class number is derived from the Riemann–Roch
identity (a class of large degree contains an effective divisor) and the finiteness of the places of
bounded degree, which is elementary: a place of degree `d ≤ n` divides `f ^ {q ^ d} - f` or the
denominator of `f`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1
  and (9.1.3) (the analytic theory of function fields is not in NSW)

## Tags

divisor, effective divisor, class number, degree, function field
-/

@[expose] public noncomputable section

open IsDedekindDomain
open scoped WithZero

namespace IsGlobalField

variable {K : Type} [Field K] [IsGlobalField K]

/-- The **divisor** `div x = ∑_v ord_v(x) v` of `x ∈ K`, `ord_v(x) = -log v(x)` the order of `x`
at the finite place `v` (`div 0 = 0`, a junk value). It is finitely supported: `x` and `x⁻¹` lie
in almost every place (`FinitePlace.finite_setOf_notMem`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-effective-divisors
def divisorOf (x : K) : FinitePlace K →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v ↦ -WithZero.log (v.toHeightOneSpectrum.valuation K x)) <| by
    refine ((FinitePlace.finite_setOf_notMem x).union
      (FinitePlace.finite_setOf_notMem x⁻¹)).subset fun v hv ↦ ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    have h1 := ((IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv
      v.val).le_one_iff_le_one.trans (v.val.valuation_le_one_iff x)).2 h.1
    have h2 := ((IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv
      v.val).le_one_iff_le_one.trans (v.val.valuation_le_one_iff x⁻¹)).2 h.2
    rw [map_inv₀] at h2
    rcases eq_or_ne (v.toHeightOneSpectrum.valuation K x) 0 with h0 | h0
    · exact hv (by simp [h0])
    · have : v.toHeightOneSpectrum.valuation K x = 1 :=
        le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.2 h0)).1 h2)
      exact hv (by simp [this])

/-- The coefficient of `div x` at `v` is `-log v(x)`. -/
-- blueprint: thm:ff-effective-divisors
theorem divisorOf_apply (x : K) (v : FinitePlace K) :
    divisorOf x v = -WithZero.log (v.toHeightOneSpectrum.valuation K x) := rfl

/-- `div (x y) = div x + div y` for `x, y ≠ 0`. -/
-- blueprint: thm:ff-effective-divisors
theorem divisorOf_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    divisorOf (x * y) = divisorOf x + divisorOf y := by
  ext v
  simp only [divisorOf_apply, Finsupp.coe_add, Pi.add_apply, map_mul]
  rw [WithZero.log_mul (by simpa using hx) (by simpa using hy), neg_add]

/-- `div 1 = 0`. -/
-- blueprint: thm:ff-effective-divisors
theorem divisorOf_one : divisorOf (1 : K) = 0 := by
  ext v
  simp [divisorOf_apply]

/-- `div x⁻¹ = -div x` for `x ≠ 0`. -/
-- blueprint: thm:ff-effective-divisors
theorem divisorOf_inv {x : K} (hx : x ≠ 0) : divisorOf x⁻¹ = -divisorOf x := by
  rw [eq_neg_iff_add_eq_zero, ← divisorOf_mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx,
    divisorOf_one]

/-- `x ≠ 0` lies in `L(D)` iff `D + div x ≥ 0`. -/
-- blueprint: thm:ff-effective-divisors
theorem mem_riemannRochSpace_iff_le {D : FinitePlace K →₀ ℤ} {x : K} (hx : x ≠ 0) :
    x ∈ riemannRochSpace D ↔ 0 ≤ D + divisorOf x := by
  rw [mem_riemannRochSpace]
  refine forall_congr' fun v ↦ ?_
  have h0 : v.toHeightOneSpectrum.valuation K x ≠ 0 := by simpa using hx
  rw [Finsupp.coe_add, Pi.add_apply, divisorOf_apply, Finsupp.coe_zero, Pi.zero_apply,
    ← WithZero.log_le_iff_le_exp h0]
  omega


/-- The constant field of a global field of characteristic `p` has at least two elements:
`1 < q` (`exists_constantFieldCard_eq_pow`). -/
-- blueprint: thm:ff-effective-divisors
theorem one_lt_constantFieldCard (p : ℕ) [Fact p.Prime] [CharP K p] : 1 < constantFieldCard K := by
  obtain ⟨k, hk, hq⟩ := exists_constantFieldCard_eq_pow K p
  exact hq ▸ Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt

omit [IsGlobalField K] in
/-- The **degree** `deg D = ∑_v D_v deg v` of a divisor, `deg v = [κ(v) : κ]`
(`FinitePlace.degree`), as an additive map. (NSW VIII §1, `deg 𝔭`; standard.) -/
-- blueprint: thm:ff-effective-divisors
def divisorDegree : (FinitePlace K →₀ ℤ) →+ ℤ :=
  (Finsupp.linearCombination ℤ fun v : FinitePlace K ↦ (v.degree : ℤ)).toAddMonoidHom

omit [IsGlobalField K] in
/-- `deg (n v) = n deg v`. -/
-- blueprint: thm:ff-effective-divisors
theorem divisorDegree_single (v : FinitePlace K) (n : ℤ) :
    divisorDegree (Finsupp.single v n) = n * v.degree := by
  simp [divisorDegree, Finsupp.linearCombination_single]

/-- `N(D) = q ^ deg D` for a function field with constant field `𝔽_q`
(`FinitePlace.natCard_residueField_eq_pow_degree`). -/
-- blueprint: thm:ff-effective-divisors
theorem divisorNorm_eq_zpow (p : ℕ) [Fact p.Prime] [CharP K p] (D : FinitePlace K →₀ ℤ) :
    divisorNorm D = (constantFieldCard K : ℝ) ^ divisorDegree D := by
  have hq : (constantFieldCard K : ℝ) ≠ 0 := by
    have := one_lt_constantFieldCard (K := K) p
    positivity
  induction D using Finsupp.induction with
  | zero => simp [divisorNorm_zero]
  | single_add v n E _ _ ih =>
    rw [divisorNorm_add, divisorNorm_single, ih, map_add, divisorDegree_single,
      FinitePlace.natCard_residueField_eq_pow_degree K p, Nat.cast_pow, ← zpow_natCast,
      ← zpow_mul, mul_comm (v.degree : ℤ) n, zpow_add₀ hq]

/-- **The product formula for divisors**: `N(div x) = 1` for `x ≠ 0`, i.e. `deg div x = 0`
(`Place.finprod_normalizedAbs_algebraMap`; a function field has no infinite place). (NSW VIII
§1.) -/
-- blueprint: thm:ff-effective-divisors
theorem divisorNorm_divisorOf (p : ℕ) [Fact p.Prime] [CharP K p] {x : K} (hx : x ≠ 0) :
    divisorNorm (divisorOf x) = 1 := by
  have := NumberField.InfinitePlace.isEmpty_of_charP K p
  have hfin :
      (fun v : Place K ↦ v.normalizedAbs (algebraMap K v.completion x)).HasFiniteMulSupport :=
    IdeleGroup.hasFiniteMulSupport_normalizedAbs (IdeleGroup.unitEmbedding K (Units.mk0 x hx))
  have h := (finprod_sum_type (α := FinitePlace K) (β := NumberField.InfinitePlace K)
    hfin).symm.trans
    (Place.finprod_normalizedAbs_algebraMap hx)
  rw [finprod_of_isEmpty (α := NumberField.InfinitePlace K), mul_one] at h
  have h₀ : ∏ᶠ v : FinitePlace K, v.normalizedAbs (algebraMap K v.completion x) = 1 := h
  have h' : NNReal.toRealHom.toMonoidHom
      (∏ᶠ v : FinitePlace K, v.normalizedAbs (algebraMap K v.completion x)) = 1 := by
    rw [h₀, map_one]
  rw [NNReal.toRealHom.toMonoidHom.map_finprod_of_injective NNReal.coe_injective] at h'
  have key (v : FinitePlace K) : NNReal.toRealHom.toMonoidHom
      (v.normalizedAbs (algebraMap K v.completion x)) =
      (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-divisorOf x) v := by
    have h0 : v.toHeightOneSpectrum.valuation K x ≠ 0 := by simpa using hx
    have hval : Valued.v (algebraMap K v.completion x) = v.toHeightOneSpectrum.valuation K x :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ x
    rw [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, NNReal.coe_toRealHom,
      FinitePlace.normalizedAbs, hval, WithZeroMulInt.toNNReal_neg_apply _ h0, NNReal.coe_zpow,
      NNReal.coe_natCast, Finsupp.neg_apply, divisorOf_apply, neg_neg]
  rw [finprod_congr key] at h'
  rw [← inv_inj, ← divisorNorm_neg, inv_one]
  exact h'

/-- A principal divisor has degree `0` (`divisorNorm_divisorOf`). -/
-- blueprint: thm:ff-effective-divisors
theorem divisorDegree_divisorOf (p : ℕ) [Fact p.Prime] [CharP K p] {x : K} (hx : x ≠ 0) :
    divisorDegree (divisorOf x) = 0 := by
  have h := divisorNorm_divisorOf p hx
  rw [divisorNorm_eq_zpow p] at h
  have hq : (1 : ℝ) < constantFieldCard K := by exact_mod_cast one_lt_constantFieldCard (K := K) p
  exact (zpow_eq_one_iff_right₀ (by positivity) hq.ne').1 h

omit [IsGlobalField K] in
/-- An effective divisor of degree `0` is `0` (the places have positive degree). -/
-- blueprint: thm:ff-effective-divisors
theorem eq_zero_of_nonneg_of_divisorDegree_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p]
    [IsGlobalField K] {E : FinitePlace K →₀ ℤ} (hE : 0 ≤ E) (h : divisorDegree E = 0) :
    E = 0 := by
  have h' : ∑ v ∈ E.support, E v * (v.degree : ℤ) = 0 := by
    rw [← h]
    simp [divisorDegree, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ mul_nonneg (hE v) (Nat.cast_nonneg _)] at h'
  ext v
  by_cases hv : v ∈ E.support
  · have := h' v hv
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · exact absurd h0 (Nat.cast_ne_zero.2 (FinitePlace.degree_pos K p v).ne')
  · exact Finsupp.notMem_support_iff.1 hv

/-- The nonzero elements of `L(0)` (the constants) have divisor `0`: `div c ≥ 0` has degree `0`. -/
-- blueprint: thm:ff-effective-divisors
theorem divisorOf_eq_zero_of_mem (p : ℕ) [Fact p.Prime] [CharP K p] {c : K}
    (hc : c ∈ riemannRochSpace (0 : FinitePlace K →₀ ℤ)) (hc0 : c ≠ 0) : divisorOf c = 0 := by
  rw [mem_riemannRochSpace_iff_le hc0, zero_add] at hc
  exact eq_zero_of_nonneg_of_divisorDegree_eq_zero p hc (divisorDegree_divisorOf p hc0)

/-- **Effective divisors in a class**: `#(L(D) ∖ 0) = #{E ≥ 0 | E ~ D} · #(L(0) ∖ 0)`. The map
`f ↦ D + div f` sends `L(D) ∖ 0` onto the effective divisors linearly equivalent to `D`, with
fibres the orbits of the nonzero constants `L(0) ∖ 0` (`divisorOf_eq_zero_of_mem`). (Not in NSW;
standard.) -/
-- blueprint: thm:ff-effective-divisors
theorem natCard_riemannRochSpace_ne_zero (p : ℕ) [Fact p.Prime] [CharP K p]
    (D : FinitePlace K →₀ ℤ) :
    Nat.card {f : riemannRochSpace D // f ≠ 0} =
      Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ ∃ x : K, x ≠ 0 ∧ E = D + divisorOf x} *
        Nat.card {c : riemannRochSpace (0 : FinitePlace K →₀ ℤ) // c ≠ 0} := by
  classical
  set Y := {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ ∃ x : K, x ≠ 0 ∧ E = D + divisorOf x}
  -- a function with divisor `E - D`, for `E` in `Y`
  let s : (FinitePlace K →₀ ℤ) → K := fun E ↦
    if h : ∃ x : K, x ≠ 0 ∧ E = D + divisorOf x then h.choose else 1
  have hs (E : Y) : s E.val ≠ 0 ∧ E.val = D + divisorOf (s E.val) := by
    simp only [s]
    split_ifs with h
    · exact h.choose_spec
    · exact absurd E.property.2 h
  have hY (f : riemannRochSpace D) (hf : f ≠ 0) :
      0 ≤ D + divisorOf (f : K) ∧ ∃ x : K, x ≠ 0 ∧ D + divisorOf (f : K) = D + divisorOf x :=
    ⟨(mem_riemannRochSpace_iff_le (fun h ↦ hf (Subtype.ext h))).1 f.property,
      f, fun h ↦ hf (Subtype.ext h), rfl⟩
  have hdiv (E : Y) (c : {c : riemannRochSpace (0 : FinitePlace K →₀ ℤ) // c ≠ 0}) :
      D + divisorOf ((c.val : K) * s E.val) = E.val := by
    have hc0 : (c.val : K) ≠ 0 := fun h ↦ c.property (Subtype.ext h)
    rw [divisorOf_mul hc0 (hs E).1, divisorOf_eq_zero_of_mem p c.val.property hc0, zero_add,
      ← (hs E).2]
  let e : {f : riemannRochSpace D // f ≠ 0} ≃
      Y × {c : riemannRochSpace (0 : FinitePlace K →₀ ℤ) // c ≠ 0} :=
    { toFun := fun f ↦
        let E : Y := ⟨D + divisorOf (f.val : K), hY f.val f.property⟩
        have hf0 : (f.val : K) ≠ 0 := fun h ↦ f.property (Subtype.ext h)
        have hsE := hs E
        ⟨E, ⟨⟨(f.val : K) / s E.val, by
          rw [mem_riemannRochSpace_iff_le (div_ne_zero hf0 hsE.1), zero_add, div_eq_mul_inv,
            divisorOf_mul hf0 (inv_ne_zero hsE.1), divisorOf_inv hsE.1]
          have := hsE.2
          simp only [E] at this
          rw [add_right_inj] at this
          rw [this, add_neg_cancel]⟩, fun h ↦ div_ne_zero hf0 hsE.1 (congrArg Subtype.val h)⟩⟩
      invFun := fun Ec ↦
        have hc0 : (Ec.2.val : K) ≠ 0 := fun h ↦ Ec.2.property (Subtype.ext h)
        have hsE := hs Ec.1
        ⟨⟨(Ec.2.val : K) * s Ec.1.val, by
          rw [mem_riemannRochSpace_iff_le (mul_ne_zero hc0 hsE.1), hdiv]
          exact Ec.1.property.1⟩, fun h ↦ mul_ne_zero hc0 hsE.1 (congrArg Subtype.val h)⟩
      left_inv := fun f ↦ Subtype.ext (Subtype.ext (div_mul_cancel₀ _ (hs _).1))
      right_inv := fun Ec ↦ by
        have hsE := hs Ec.1
        refine Prod.ext (Subtype.ext (hdiv Ec.1 Ec.2)) (Subtype.ext (Subtype.ext ?_))
        dsimp only
        rw [hdiv, mul_div_cancel_right₀ _ hsE.1] }
  rw [Nat.card_congr e, Nat.card_prod]


/-- A function field has an element `f` with `f ^ N ≠ f` for every `N > 1`: the image of `t` for
a presentation `K / 𝔽_p(t)`. -/
-- blueprint: thm:ff-effective-divisors
theorem exists_pow_ne_self_of_charP (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ f : K, ∀ N : ℕ, 1 < N → f ^ N ≠ f := by
  obtain _ | ⟨p', _, alg, hfin⟩ := IsGlobalField.out (K := K)
  · exact absurd (CharP.cast_eq_zero K p) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  refine ⟨algebraMap (RatFunc (ZMod p')) K RatFunc.X, fun N hN h ↦ ?_⟩
  rw [← map_pow, ← sub_eq_zero, ← map_sub, map_eq_zero, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_sub, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
  exact Polynomial.X_pow_sub_X_ne_zero hN h

/-- **Finitely many places of bounded degree.** With `f` as in `exists_pow_ne_self_of_charP` and
`g = ∏_{1 ≤ d ≤ n} (f ^ {q ^ d} - f) ≠ 0`, a place of degree `d ≤ n` at which `f` is integral sees
`f ^ {q ^ d} ≡ f` (`FiniteField.pow_card` in `κ(v)`, of order `q ^ d`), so `g` is not a unit there;
hence it is one of the finitely many places where `f` or `g⁻¹` is not integral. (Not in NSW;
standard.) -/
-- blueprint: thm:ff-effective-divisors
theorem finite_setOf_degree_le (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) :
    {v : FinitePlace K | v.degree ≤ n}.Finite := by
  classical
  obtain ⟨f, hf⟩ := exists_pow_ne_self_of_charP (K := K) p
  have hq := one_lt_constantFieldCard (K := K) p
  set g : K := ∏ d ∈ Finset.Icc 1 n, (f ^ constantFieldCard K ^ d - f)
  have hg : g ≠ 0 := Finset.prod_ne_zero_iff.2 fun d hd ↦ sub_ne_zero.2 (hf _
    (Nat.one_lt_pow (by have := (Finset.mem_Icc.1 hd).1; omega) hq))
  refine ((FinitePlace.finite_setOf_notMem f).union
    (FinitePlace.finite_setOf_notMem g⁻¹)).subset fun v hv ↦ ?_
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  obtain ⟨hfv, hgv⟩ := hcon
  have hfin := v.finite_residueField
  have hcard := FinitePlace.natCard_residueField_eq_pow_degree K p v
  have hd : v.degree ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨FinitePlace.degree_pos K p v, hv⟩
  generalize v.degree = d at hcard hd
  generalize v.val = A at hfv hgv hfin hcard
  have : Fintype (IsLocalRing.ResidueField A) := Fintype.ofFinite _
  -- `f ^ q ^ d ≡ f` modulo the maximal ideal of `A`
  have hmem : (⟨f ^ constantFieldCard K ^ d - f, sub_mem (pow_mem hfv _) hfv⟩ : A) ∈
      IsLocalRing.maximalIdeal A := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    have h := FiniteField.pow_card (IsLocalRing.residue A ⟨f, hfv⟩)
    rw [Fintype.card_eq_nat_card, hcard, ← map_pow] at h
    have e : (⟨f ^ constantFieldCard K ^ d - f, sub_mem (pow_mem hfv _) hfv⟩ : A) =
        ⟨f, hfv⟩ ^ constantFieldCard K ^ d - ⟨f, hfv⟩ := rfl
    rw [e, map_sub, h, sub_self]
  -- so `g` is a nonunit of `A`, contradicting `g⁻¹ ∈ A`
  have hgmem : g ∈ A := prod_mem fun j _ ↦ sub_mem (pow_mem hfv _) hfv
  have hgmax : (⟨g, hgmem⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
    have e : (⟨g, hgmem⟩ : A) = ∏ j ∈ Finset.Icc 1 n,
        (⟨f, hfv⟩ ^ constantFieldCard K ^ j - ⟨f, hfv⟩ : A) := by
      ext
      simp [g]
    rw [e, ← Finset.mul_prod_erase _ _ hd]
    exact Ideal.mul_mem_right _ _ hmem
  have hunit : IsUnit (⟨g, hgmem⟩ : A) :=
    IsUnit.of_mul_eq_one (b := ⟨g⁻¹, hgv⟩) (Subtype.ext (mul_inv_cancel₀ hg))
  exact (IsLocalRing.mem_maximalIdeal _).1 hgmax hunit


omit [IsGlobalField K] in
/-- `deg E = ∑_{v ∈ supp E} E_v deg v`. -/
-- blueprint: thm:ff-effective-divisors
theorem divisorDegree_eq_sum (E : FinitePlace K →₀ ℤ) :
    divisorDegree E = ∑ v ∈ E.support, E v * (v.degree : ℤ) := by
  simp [divisorDegree, Finsupp.linearCombination_apply, Finsupp.sum]

/-- **Finitely many effective divisors of a given degree**: their supports lie in the finite set
of places of degree `≤ n` (`finite_setOf_degree_le`) and their coefficients in `[0, n]`. (Not in
NSW; standard.) -/
-- blueprint: thm:ff-effective-divisors
theorem finite_setOf_nonneg_divisorDegree_eq (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℤ) :
    {E : FinitePlace K →₀ ℤ | 0 ≤ E ∧ divisorDegree E = n}.Finite := by
  set S := {v : FinitePlace K | v.degree ≤ n.toNat}
  have hS : S.Finite := finite_setOf_degree_le p n.toNat
  have : Finite S := hS.to_subtype
  -- the coefficients of such an `E` are in `[0, n]` and supported in `S`
  have hbound {E : FinitePlace K →₀ ℤ} (hE : 0 ≤ E ∧ divisorDegree E = n) {v : FinitePlace K}
      (hv : v ∈ E.support) : E v * (v.degree : ℤ) ≤ n := by
    rw [← hE.2, divisorDegree_eq_sum]
    exact Finset.single_le_sum (fun w _ ↦ mul_nonneg (hE.1 w) (Nat.cast_nonneg _)) hv
  have hdeg := FinitePlace.degree_pos K p
  refine Set.Finite.of_finite_image (f := fun E : FinitePlace K →₀ ℤ ↦ fun v : S ↦ E v) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ : S ↦ Set.Icc (0 : ℤ) n) fun _ ↦ Set.finite_Icc _ _).subset ?_
    rintro _ ⟨E, hE, rfl⟩ v _
    refine ⟨hE.1 v, (?_ : E v ≤ n)⟩
    by_cases hv : (v : FinitePlace K) ∈ E.support
    · have h1 := hbound hE hv
      have h2 : (1 : ℤ) ≤ (v.val.degree : ℤ) := by exact_mod_cast hdeg v
      exact le_trans (le_mul_of_one_le_right (hE.1 v) h2) h1
    · rw [Finsupp.notMem_support_iff.1 hv]
      have : (0 : ℤ) ≤ divisorDegree E := by
        rw [divisorDegree_eq_sum]
        exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (hE.1 w) (Nat.cast_nonneg _)
      exact hE.2 ▸ this
  · intro E hE E' hE' h
    ext v
    have hsupp {F : FinitePlace K →₀ ℤ} (hF : 0 ≤ F ∧ divisorDegree F = n) {w : FinitePlace K}
        (hw : w ∈ F.support) : w ∈ S := by
      have h1 := hbound hF hw
      have h2 : (1 : ℤ) ≤ F w := by
        have h0 : (0 : ℤ) ≤ F w := hF.1 w
        have := Finsupp.mem_support_iff.1 hw
        omega
      have h3 : (w.degree : ℤ) ≤ n :=
        le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h2) h1
      have h4 : w.degree ≤ n.toNat := by omega
      exact h4
    by_cases hv : v ∈ E.support ∨ v ∈ E'.support
    · have hvS : v ∈ S := hv.elim (hsupp hE) (hsupp hE')
      exact congrFun h ⟨v, hvS⟩
    · rw [not_or] at hv
      rw [Finsupp.notMem_support_iff.1 hv.1, Finsupp.notMem_support_iff.1 hv.2]


/-- **Every integer is the degree of a divisor** (F. K. Schmidt): the image of `deg` is a subgroup
`(d)` of `ℤ` whose generator divides every place degree, so `d = ±1`
(`FinitePlace.eq_one_of_forall_dvd_degree`). (NSW VIII §1, before (8.1.26).) -/
-- blueprint: thm:ff-effective-divisors
theorem exists_divisorDegree_eq (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℤ) :
    ∃ D : FinitePlace K →₀ ℤ, divisorDegree D = n := by
  set H := (divisorDegree (K := K)).range
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := H)
  have hdvd (m : ℤ) (hm : m ∈ H) : (g : ℤ) ∣ m := by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ⟨m, hm⟩)
    have := congrArg Subtype.val hk
    simp only [AddSubgroup.coe_zsmul, smul_eq_mul] at this
    exact ⟨k, by rw [← this, mul_comm]⟩
  have hdeg (v : FinitePlace K) : (v.degree : ℤ) ∈ H :=
    ⟨Finsupp.single v 1, by rw [divisorDegree_single, one_mul]⟩
  obtain ⟨v₀⟩ := FinitePlace.nonempty_of_charP K p
  have hg0 : (g : ℤ).natAbs ≠ 0 := fun h ↦ by
    have := hdvd _ (hdeg v₀)
    rw [Int.natAbs_eq_zero.1 h, zero_dvd_iff, Nat.cast_eq_zero] at this
    exact (FinitePlace.degree_pos K p v₀).ne' this
  have h1 := FinitePlace.eq_one_of_forall_dvd_degree K p (Nat.pos_of_ne_zero hg0)
    fun v ↦ Int.natAbs_dvd_natAbs.2 (hdvd _ (hdeg v))
  have hmem : (g : ℤ) ∣ n := by
    rcases Int.natAbs_eq_iff.1 h1 with h | h <;> rw [h] <;> simp
  obtain ⟨k, hk⟩ := hmem
  obtain ⟨D, hD⟩ := g.property
  exact ⟨k • D, by rw [map_zsmul, hD, hk, smul_eq_mul, mul_comm]⟩

/-- The subgroup of **principal divisors** `div x`, `x ∈ Kˣ`. (Not in NSW; standard.) -/
-- blueprint: thm:ff-effective-divisors
def principalDivisors : AddSubgroup (FinitePlace K →₀ ℤ) where
  carrier := {D | ∃ x : K, x ≠ 0 ∧ divisorOf x = D}
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, mul_ne_zero hx hy, divisorOf_mul hx hy⟩
  zero_mem' := ⟨1, one_ne_zero, divisorOf_one⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, inv_ne_zero hx, divisorOf_inv hx⟩

/-- Two divisors have the same class modulo principal divisors iff they differ by a `div x`. -/
-- blueprint: thm:ff-effective-divisors
theorem mk_eq_mk_iff_exists_divisorOf {D E : FinitePlace K →₀ ℤ} :
    (QuotientAddGroup.mk E : (FinitePlace K →₀ ℤ) ⧸ (principalDivisors (K := K))) =
      QuotientAddGroup.mk D ↔ ∃ x : K, x ≠ 0 ∧ E = D + divisorOf x := by
  rw [QuotientAddGroup.eq]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x⁻¹, inv_ne_zero hx, by rw [divisorOf_inv hx, h]; abel⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, inv_ne_zero hx, by rw [divisorOf_inv hx]; abel⟩

/-- The divisor classes of degree `0`, `Cl⁰ = Div⁰ / P`, as a subgroup of the divisor class
group `Div / P`; its order is the class number `h`. (Not in NSW; standard.) -/
-- blueprint: thm:ff-effective-divisors
def degreeZeroClasses : AddSubgroup ((FinitePlace K →₀ ℤ) ⧸ (principalDivisors (K := K))) :=
  (divisorDegree (K := K)).ker.map (QuotientAddGroup.mk' _)


/-- In a finite type, `#{x // x ≠ a} + 1 = #α`. (Not in NSW; standard.) -/
-- blueprint: thm:ff-effective-divisors
theorem _root_.Nat.card_subtype_ne_add_one {α : Type*} [Finite α] (a : α) :
    Nat.card {x : α // x ≠ a} + 1 = Nat.card α := by
  classical
  have := Fintype.ofFinite α
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨a⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun x ↦ x = a), Fintype.card_subtype_eq]
  omega

/-- If `N(D)` is large, `#{E ≥ 0 | E ~ D} · (#L(0) - 1) = c₀ N(D) - 1`, with
`c₀ = #L(0) / [𝔸_K : K + A(0)]` (`exists_forall_natCard_riemannRochSpace_eq`,
`natCard_riemannRochSpace_ne_zero`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-effective-divisors
theorem exists_forall_natCard_effective (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ C : ℝ, ∀ D : FinitePlace K →₀ ℤ, C ≤ divisorNorm D →
      (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ ∃ x : K, x ≠ 0 ∧ E = D + divisorOf x} : ℝ) *
        (Nat.card (riemannRochSpace (0 : FinitePlace K →₀ ℤ)) - 1) =
      Nat.card (riemannRochSpace (0 : FinitePlace K →₀ ℤ)) /
        ((algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔
          AdeleRing.divisorSubgroup 0).index * divisorNorm D - 1 := by
  obtain ⟨C, hC⟩ := exists_forall_natCard_riemannRochSpace_eq (K := K) p
  refine ⟨C, fun D hD ↦ ?_⟩
  have := finite_riemannRochSpace p D
  have := finite_riemannRochSpace p (0 : FinitePlace K →₀ ℤ)
  have h := congrArg (Nat.cast : ℕ → ℝ) (natCard_riemannRochSpace_ne_zero p D)
  have h₁ := Nat.card_subtype_ne_add_one (0 : riemannRochSpace D)
  have h₂ := Nat.card_subtype_ne_add_one (0 : riemannRochSpace (0 : FinitePlace K →₀ ℤ))
  rw [← (hC D hD).2]
  have e₁ : (Nat.card (riemannRochSpace D) : ℝ) = Nat.card {f : riemannRochSpace D // f ≠ 0} + 1 :=
    by exact_mod_cast h₁.symm
  have e₂ : (Nat.card (riemannRochSpace (0 : FinitePlace K →₀ ℤ)) : ℝ) =
      Nat.card {c : riemannRochSpace (0 : FinitePlace K →₀ ℤ) // c ≠ 0} + 1 := by
    exact_mod_cast h₂.symm
  rw [e₁, e₂, add_sub_cancel_right, add_sub_cancel_right, h, Nat.cast_mul]


/-- Membership in `Cl⁰`: the class of a divisor of degree `0`. -/
-- blueprint: thm:ff-effective-divisors
theorem mem_degreeZeroClasses {c : (FinitePlace K →₀ ℤ) ⧸ (principalDivisors (K := K))} :
    c ∈ degreeZeroClasses ↔ ∃ D : FinitePlace K →₀ ℤ, divisorDegree D = 0 ∧
      (QuotientAddGroup.mk D : (FinitePlace K →₀ ℤ) ⧸ (principalDivisors (K := K))) = c := by
  simp [degreeZeroClasses]

/-- Linearly equivalent divisors have the same degree (`divisorDegree_divisorOf`). -/
-- blueprint: thm:ff-effective-divisors
theorem divisorDegree_eq_of_mk_eq (p : ℕ) [Fact p.Prime] [CharP K p] {D E : FinitePlace K →₀ ℤ}
    (h : (QuotientAddGroup.mk E : (FinitePlace K →₀ ℤ) ⧸ (principalDivisors (K := K))) =
      QuotientAddGroup.mk D) : divisorDegree E = divisorDegree D := by
  obtain ⟨x, hx, rfl⟩ := mk_eq_mk_iff_exists_divisorOf.1 h
  rw [map_add, divisorDegree_divisorOf p hx, add_zero]

/-- The constant `c₀ = #L(0) / [𝔸_K : K + A(0)]` is positive for a function field. -/
-- blueprint: thm:ff-effective-divisors
theorem natCard_riemannRochSpace_zero_div_index_pos (p : ℕ) [Fact p.Prime] [CharP K p] :
    0 < (Nat.card (riemannRochSpace (0 : FinitePlace K →₀ ℤ)) : ℝ) /
      ((algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔ AdeleRing.divisorSubgroup 0).index := by
  have := finite_riemannRochSpace p (0 : FinitePlace K →₀ ℤ)
  have h0 := (finiteIndex_sup_divisorSubgroup (K := K) 0).index_ne_zero
  exact div_pos (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 (Nat.pos_of_ne_zero h0))

/-- **The class number is finite.** For `n₀` with `q ^ {n₀}` large and `B` of degree `n₀`, every
class `c` of degree `0` makes `c + [B]` contain an effective divisor of degree `n₀`
(`exists_forall_natCard_riemannRochSpace_eq`), and `c` is recovered from it; there are finitely many
effective divisors of degree `n₀` (`finite_setOf_nonneg_divisorDegree_eq`). (Not in NSW;
standard.) -/
-- blueprint: thm:ff-effective-divisors
theorem finite_degreeZeroClasses (p : ℕ) [Fact p.Prime] [CharP K p] :
    Finite (degreeZeroClasses (K := K)) := by
  obtain ⟨C, hC⟩ := exists_forall_natCard_riemannRochSpace_eq (K := K) p
  set c₀ : ℝ := Nat.card (riemannRochSpace (0 : FinitePlace K →₀ ℤ)) /
    ((algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔ AdeleRing.divisorSubgroup 0).index
  have hc₀ : 0 < c₀ := natCard_riemannRochSpace_zero_div_index_pos p
  have hq : (1 : ℝ) < constantFieldCard K := by exact_mod_cast one_lt_constantFieldCard (K := K) p
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (max C (2 / c₀)) hq
  obtain ⟨B, hB⟩ := exists_divisorDegree_eq (K := K) p n₀
  have key (c : degreeZeroClasses (K := K)) : ∃ E : {E : FinitePlace K →₀ ℤ //
      0 ≤ E ∧ divisorDegree E = n₀}, QuotientAddGroup.mk' principalDivisors E.val =
        (c : (FinitePlace K →₀ ℤ) ⧸ (principalDivisors (K := K))) +
          QuotientAddGroup.mk' principalDivisors B := by
    obtain ⟨D, hD0, hDc⟩ := mem_degreeZeroClasses.1 c.property
    have hN : C ≤ divisorNorm (D + B) := by
      rw [divisorNorm_eq_zpow p, map_add, hD0, hB, zero_add, zpow_natCast]
      exact (le_max_left _ _).trans hn₀.le
    have hL := (hC _ hN).2
    have h2 : (2 : ℝ) ≤ Nat.card (riemannRochSpace (D + B)) := by
      rw [hL, divisorNorm_eq_zpow p, map_add, hD0, hB, zero_add, zpow_natCast]
      have := (le_max_right C (2 / c₀)).trans hn₀.le
      rw [div_le_iff₀ hc₀] at this
      linarith
    have : Finite (riemannRochSpace (D + B)) := finite_riemannRochSpace p _
    have : Nontrivial (riemannRochSpace (D + B)) :=
      Finite.one_lt_card_iff_nontrivial.1 (by exact_mod_cast h2)
    obtain ⟨f, hf⟩ := exists_ne (0 : riemannRochSpace (D + B))
    have hf0 : (f : K) ≠ 0 := fun h ↦ hf (Subtype.ext h)
    refine ⟨⟨D + B + divisorOf (f : K), (mem_riemannRochSpace_iff_le hf0).1 f.property, ?_⟩, ?_⟩
    · rw [map_add, map_add, hD0, hB, divisorDegree_divisorOf p hf0, zero_add, add_zero]
    · rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
        mk_eq_mk_iff_exists_divisorOf.2 ⟨(f : K), hf0, rfl⟩,
        QuotientAddGroup.mk_add, hDc]
  choose φ hφ using key
  have := (finite_setOf_nonneg_divisorDegree_eq (K := K) p n₀).to_subtype
  refine Finite.of_injective φ fun c c' h ↦ Subtype.ext ?_
  have := (hφ c).symm.trans
    ((congrArg (fun E ↦ QuotientAddGroup.mk' principalDivisors E.val) h).trans
    (hφ c'))
  exact add_right_cancel this


/-- **The number of effective divisors of degree `n`**, for `n` large:
`#{E ≥ 0 | deg E = n} · (q₀ - 1) = h · (c₀ qⁿ - 1)`, with `q₀ = #L(0)`, `h = #Cl⁰` and
`c₀ = #L(0) / [𝔸_K : K + A(0)]`. The effective divisors of degree `n` are sorted by their classes
`c + [B]` (`c ∈ Cl⁰`, `B` of degree `n`, `exists_divisorDegree_eq`), each of which contains
`(c₀ qⁿ - 1) / (q₀ - 1)` of them (`exists_forall_natCard_effective`). (Not in NSW; standard: the
input of the rationality of the zeta function.) -/
-- blueprint: thm:ff-effective-divisors
theorem exists_forall_natCard_nonneg_divisorDegree_eq (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ n₁ : ℤ, ∀ n : ℤ, n₁ ≤ n →
      (Nat.card {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} : ℝ) *
        (Nat.card (riemannRochSpace (0 : FinitePlace K →₀ ℤ)) - 1) =
      Nat.card (degreeZeroClasses (K := K)) *
        (Nat.card (riemannRochSpace (0 : FinitePlace K →₀ ℤ)) /
          ((algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔
            AdeleRing.divisorSubgroup 0).index * (constantFieldCard K : ℝ) ^ n - 1) := by
  classical
  obtain ⟨C, hC⟩ := exists_forall_natCard_effective (K := K) p
  have hq : (1 : ℝ) < constantFieldCard K := by exact_mod_cast one_lt_constantFieldCard (K := K) p
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt C hq
  refine ⟨n₁, fun n hn ↦ ?_⟩
  have hqn : C ≤ (constantFieldCard K : ℝ) ^ n :=
    hn₁.le.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ hq.le hn)
  obtain ⟨B, hB⟩ := exists_divisorDegree_eq (K := K) p n
  have := finite_degreeZeroClasses (K := K) p
  have := Fintype.ofFinite (degreeZeroClasses (K := K))
  set π := QuotientAddGroup.mk' (principalDivisors (K := K))
  -- the effective divisors of degree `n`, sorted by their classes `c + [B]`, `c` of degree `0`
  set F : degreeZeroClasses (K := K) → Type :=
    fun c ↦ {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ π E = (c : _) + π B}
  have hF (c : degreeZeroClasses (K := K)) {E : FinitePlace K →₀ ℤ} (hE : π E = (c : _) + π B) :
      divisorDegree E = n := by
    obtain ⟨D, hD0, hDc⟩ := mem_degreeZeroClasses.1 c.property
    have hDc' : π D = c := hDc
    rw [← hDc', ← map_add] at hE
    rw [divisorDegree_eq_of_mk_eq p hE, map_add, hD0, hB, zero_add]
  let e : {E : FinitePlace K →₀ ℤ // 0 ≤ E ∧ divisorDegree E = n} ≃ Σ c, F c :=
    { toFun := fun E ↦ ⟨⟨π E.val - π B, mem_degreeZeroClasses.2 ⟨E.val - B, by
          rw [map_sub, E.property.2, hB, sub_self], QuotientAddGroup.mk_sub _ _ _⟩⟩,
        E.val, E.property.1, by simp⟩
      invFun := fun cE ↦ ⟨cE.2.val, cE.2.property.1, hF cE.1 cE.2.property.2⟩
      left_inv := fun E ↦ rfl
      right_inv := fun cE ↦ by
        obtain ⟨c, E, hE₀, hE⟩ := cE
        refine Sigma.subtype_ext (Subtype.ext ?_) rfl
        dsimp only
        rw [hE, add_sub_cancel_right] }
  -- each class `c + [B]` has `c₀ qⁿ - 1` effective divisors, up to the factor `q₀ - 1`
  have hcount (c : degreeZeroClasses (K := K)) : (Nat.card (F c) : ℝ) *
      (Nat.card (riemannRochSpace (0 : FinitePlace K →₀ ℤ)) - 1) =
      Nat.card (riemannRochSpace (0 : FinitePlace K →₀ ℤ)) /
        ((algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔
          AdeleRing.divisorSubgroup 0).index * (constantFieldCard K : ℝ) ^ n - 1 := by
    obtain ⟨D, hD0, hDc⟩ := mem_degreeZeroClasses.1 c.property
    have hDc' : π D = c := hDc
    have hN : divisorNorm (D + B) = (constantFieldCard K : ℝ) ^ n := by
      rw [divisorNorm_eq_zpow p, map_add, hD0, hB, zero_add]
    rw [← hN, ← hC _ (hN ▸ hqn)]
    congr 2
    refine Nat.card_congr (Equiv.subtypeEquivRight fun E ↦ and_congr_right fun _ ↦ ?_)
    rw [← hDc', ← map_add]
    exact mk_eq_mk_iff_exists_divisorOf
  have : ∀ c, Finite (F c) := fun c ↦ by
    have := (finite_setOf_nonneg_divisorDegree_eq (K := K) p n).to_subtype
    exact Finite.of_injective (fun E : F c ↦ (⟨E.val, E.property.1, hF c E.property.2⟩ :
      {E : FinitePlace K →₀ ℤ | 0 ≤ E ∧ divisorDegree E = n}))
      fun E E' h ↦ Subtype.ext (by simpa using h)
  rw [Nat.card_congr e, Nat.card_sigma, Nat.cast_sum, Finset.sum_mul,
    Finset.sum_congr rfl fun c _ ↦ hcount c, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul]

end IsGlobalField
