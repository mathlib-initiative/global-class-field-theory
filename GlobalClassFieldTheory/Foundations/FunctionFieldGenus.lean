/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.Place
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# The constants and the genus of a function field are finite

For a function field `K / 𝔽_q(t)`, with rings of integers `R` away from infinity and `R_∞` at
infinity, the elements of `K` lying in every finite place (the constants, `H⁰(X, 𝒪_X)`) are
finitely many, and so is `K / (R + R_∞)` (`H¹(X, 𝒪_X)`, whose dimension is the genus).

## Main definitions

None: this file only states theorems.

## Main statements

* `FunctionField.finite_setOf_forall_mem`: the elements of a function field lying in every finite
  place are finitely many.
* `FunctionField.finite_quotient_ringOfIntegers_sup_ringOfIntegersAtInfinity`: the finiteness of
  the genus, `K / (R + R_∞)` is finite.
* `RatFunc.exists_mem_degreeLT_X_pow_mul_sub_mem_valuationSubring`: the expansion of `f ∈ F(t)` at
  `∞` to a given order.

## Implementation notes

The three declarations of this file belong to the blueprint node `thm:ff-units` (chapter
`chap:foundations`) and were proved for it in `GlobalClassFieldTheory.Foundations.SUnits`
(gcft-130). They are moved here verbatim — same names, statements, proofs and blueprint anchors —
so that `GlobalClassFieldTheory.Foundations.AdeleRing`, which `SUnits` imports, can use them: the
finiteness of the constants gives the discreteness of a function field in its adèles, and the
finiteness of the genus their cocompactness (`thm:adele-discrete-cocompact`). Upstream suggestion
S39.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §3
  (uses them; proofs not in NSW)

## Tags

function field, constants, genus, ring of integers at infinity
-/

@[expose] public section

open Polynomial IsDedekindDomain
open scoped IntermediateField WithZero

/-- Every rational function `f ∈ F(t)` is, for every `c ∈ ℕ`, of the form `P + A / tᶜ + Q` with
`P, A ∈ F[t]`, `deg A < c` and `tᶜ Q ∈ 𝒪_∞` (the "Laurent expansion at `∞` to order `c`"): divide
`f tᶜ = num · tᶜ / denom` with remainder by `denom`, then the quotient with remainder by `tᶜ`.
(Not in NSW; standard.) -/
-- blueprint: thm:ff-units
theorem RatFunc.exists_mem_degreeLT_X_pow_mul_sub_mem_valuationSubring (F : Type*) [Field F]
    [DecidableEq (RatFunc F)] (f : RatFunc F) (c : ℕ) :
    ∃ P A : F[X], A ∈ degreeLT F c ∧ RatFunc.X ^ c * (f - algebraMap F[X] (RatFunc F) P -
      algebraMap F[X] (RatFunc F) A / RatFunc.X ^ c) ∈
        (RatFunc.inftyValuation F).valuationSubring := by
  set q := (f.num * Polynomial.X ^ c) /ₘ f.denom
  set r := (f.num * Polynomial.X ^ c) %ₘ f.denom
  refine ⟨q /ₘ Polynomial.X ^ c, q %ₘ Polynomial.X ^ c, ?_, ?_⟩
  · rw [mem_degreeLT, ← degree_X_pow (R := F) c]
    exact degree_modByMonic_lt _ (monic_X_pow c)
  have hden : algebraMap F[X] (RatFunc F) f.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 f.denom_ne_zero
  have hX : (RatFunc.X : RatFunc F) ^ c ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have h1 := congrArg (algebraMap F[X] (RatFunc F))
    (modByMonic_add_div (f.num * Polynomial.X ^ c) f.denom)
  have h2 := congrArg (algebraMap F[X] (RatFunc F)) (modByMonic_add_div q (Polynomial.X ^ c))
  simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X] at h1 h2
  have key : RatFunc.X ^ c * (f - algebraMap F[X] (RatFunc F) (q /ₘ Polynomial.X ^ c) -
      algebraMap F[X] (RatFunc F) (q %ₘ Polynomial.X ^ c) / RatFunc.X ^ c) =
      algebraMap F[X] (RatFunc F) r / algebraMap F[X] (RatFunc F) f.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom f]
    field_simp
    linear_combination -(algebraMap F[X] (RatFunc F) f.denom * h2) - h1
  rw [key, Valuation.mem_valuationSubring_iff, map_div₀]
  by_cases hr : r = 0
  · rw [hr, map_zero, map_zero, zero_div]
    exact zero_le_one
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation.polynomial _ hr, RatFunc.inftyValuation.polynomial _ f.denom_ne_zero,
    ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_le_exp, sub_nonpos, Nat.cast_le]
  exact (natDegree_lt_natDegree hr (degree_modByMonic_lt _ (RatFunc.monic_denom f))).le

namespace FunctionField

section

variable (Fq K : Type*) [Field Fq] [Finite Fq] [Field K] [Algebra Fq[X] K]
  [Algebra (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]

include Fq in
/-- **The constants of a function field are finitely many**: the elements of `K` lying in every
finite place form a finite set. (Not in NSW; standard.) Such an `x` lies in every localisation of
the rings of integers `R` and `R_∞` away from and at infinity, so it is integral over `𝔽_q[t]` and
over `𝒪_∞` (`HeightOneSpectrum.mem_integers_of_valuation_le_one`). The coefficients of its minimal
polynomial over `𝔽_q[t]` are then polynomials lying in `𝒪_∞`
(`minpoly.isIntegrallyClosed_eq_field_fractions'`), i.e. constants, so `x` is a root of one of the
finitely many nonzero polynomials over `𝔽_q` of degree at most `[K : 𝔽_q(t)]`. -/
-- blueprint: thm:ff-units
theorem finite_setOf_forall_mem :
    {x : K | ∀ v : IsGlobalField.FinitePlace K, x ∈ v.val}.Finite := by
  classical
  set O := (RatFunc.inftyValuation Fq).valuationSubring
  -- such an `x` is integral over `𝔽_q[t]` and over `𝒪_∞`
  have hint (x : K) (hx : ∀ v : IsGlobalField.FinitePlace K, x ∈ v.val) :
      IsIntegral Fq[X] x ∧ IsIntegral O x := by
    constructor
    · obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one
        (R := ringOfIntegers Fq K) K x fun v ↦ by
          have := hx (HeightOneSpectrum.toFinitePlace K v)
          rwa [HeightOneSpectrum.coe_toFinitePlace,
            HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
            Valuation.mem_valuationSubring_iff] at this
      exact y.property
    · obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one
        (R := ringOfIntegersAtInfinity Fq K) K x fun v ↦ by
          have := hx (HeightOneSpectrum.toFinitePlace K v)
          rwa [HeightOneSpectrum.coe_toFinitePlace,
            HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
            Valuation.mem_valuationSubring_iff] at this
      exact y.property
  set n := Module.finrank (RatFunc Fq) K
  -- the finite set of polynomials over `𝔽_q` of degree `≤ n`, viewed over `𝔽_q[t]`
  have : Finite (degreeLT Fq (n + 1)) :=
    Finite.of_equiv _ (degreeLTEquiv Fq (n + 1)).toEquiv.symm
  have hfin : ((fun Q : Fq[X] ↦ Q.map (C : Fq →+* Fq[X])) ''
      (degreeLT Fq (n + 1) : Set Fq[X])).Finite :=
    (Set.toFinite _).image _
  refine (hfin.biUnion fun P _ ↦ (P.aroots K).toFinset.finite_toSet).subset fun x hx ↦ ?_
  obtain ⟨hR, hO⟩ := hint x hx
  have hmR := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc Fq) hR
  have hmO := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc Fq) hO
  -- the coefficients of the minimal polynomial of `x` over `𝔽_q[t]` lie in `𝒪_∞`: constants
  have hconst (i : ℕ) :
      (minpoly Fq[X] x).coeff i = C (((minpoly Fq[X] x).coeff i).coeff 0) := by
    have hc : algebraMap Fq[X] (RatFunc Fq) ((minpoly Fq[X] x).coeff i) ∈ O := by
      have := congrArg (·.coeff i) (hmR.symm.trans hmO)
      simp only [coeff_map] at this
      rw [this]
      exact ((minpoly O x).coeff i).property
    by_cases hc0 : (minpoly Fq[X] x).coeff i = 0
    · rw [hc0, coeff_zero, map_zero]
    · rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation_apply,
        RatFunc.inftyValuation.polynomial _ hc0, ← WithZero.exp_zero, WithZero.exp_le_exp] at hc
      exact eq_C_of_natDegree_eq_zero (by omega)
  have hQ : ((minpoly Fq[X] x).map constantCoeff).map C = minpoly Fq[X] x := by
    ext i : 2
    rw [coeff_map, coeff_map, constantCoeff_apply]
    exact (hconst i).symm
  refine Set.mem_biUnion (x := minpoly Fq[X] x) ⟨(minpoly Fq[X] x).map constantCoeff, ?_, hQ⟩ ?_
  · rw [SetLike.mem_coe, mem_degreeLT]
    refine (degree_le_of_natDegree_le ?_).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
    calc ((minpoly Fq[X] x).map constantCoeff).natDegree ≤ (minpoly Fq[X] x).natDegree :=
          natDegree_map_le
      _ = (minpoly (RatFunc Fq) x).natDegree := by
          rw [hmR, natDegree_map_eq_of_injective (IsFractionRing.injective _ _)]
      _ ≤ n := minpoly.natDegree_le x
  · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_aroots']
    exact ⟨(Polynomial.map_ne_zero_iff (FunctionField.algebraMap_injective Fq K)).2
      (minpoly.ne_zero hR), minpoly.aeval _ _⟩

omit [Algebra.IsSeparable (RatFunc Fq) K] in
/-- **Finiteness of the genus**: for a function field `K / 𝔽_q(t)`, the quotient of `K` by the
sum of the rings of integers `R` away from infinity and `R_∞` at infinity is finite (it is
`H¹(X, 𝒪_X)`). (Not in NSW; standard.) Take a basis `bᵢ` of `K / 𝔽_q(t)` of elements of `R`
(`FiniteDimensional.exists_is_basis_integral`) and `c` with `t⁻ᶜ bᵢ ∈ R_∞` for all `i`
(`exists_integral_multiples`). Expanding the coordinates of `x ∈ K` at `∞` to order `c`
(`RatFunc.exists_mem_degreeLT_X_pow_mul_sub_mem_valuationSubring`) writes `x` modulo `R + R_∞` as
`∑ (Aᵢ / tᶜ) • bᵢ` with `deg Aᵢ < c`: finitely many classes. -/
-- blueprint: thm:ff-units
theorem finite_quotient_ringOfIntegers_sup_ringOfIntegersAtInfinity [DecidableEq (RatFunc Fq)] :
    Finite (K ⧸ ((ringOfIntegers Fq K).toSubring.toAddSubgroup ⊔
      (ringOfIntegersAtInfinity Fq K).toSubring.toAddSubgroup)) := by
  classical
  set O := (RatFunc.inftyValuation Fq).valuationSubring
  set H := (ringOfIntegers Fq K).toSubring.toAddSubgroup ⊔
    (ringOfIntegersAtInfinity Fq K).toSubring.toAddSubgroup
  -- a basis of `K / 𝔽_q(t)` of elements integral over `𝔽_q[t]`
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral Fq[X] (RatFunc Fq) K
  -- a common denominator at `∞`
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples O (RatFunc Fq) (Finset.univ.image b)
  have hyO : (y : RatFunc Fq).intDegree ≤ 0 := by
    have := y.property
    rwa [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation_apply,
      RatFunc.inftyValuation_of_ne_zero _ (by simpa using hy0), ← WithZero.exp_zero,
      WithZero.exp_le_exp] at this
  set c := (-(y : RatFunc Fq).intDegree).toNat
  have hy0' : (y : RatFunc Fq) ≠ 0 := by simpa using hy0
  have hcy : (c : ℤ) = -(y : RatFunc Fq).intDegree := Int.toNat_of_nonneg (by omega)
  have hc (i : s) : (RatFunc.X⁻¹ : RatFunc Fq) ^ c • b i ∈ ringOfIntegersAtInfinity Fq K := by
    have hyb : y • b i ∈ ringOfIntegersAtInfinity Fq K :=
      hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hu : (RatFunc.X⁻¹ : RatFunc Fq) ^ c * (y : RatFunc Fq)⁻¹ ∈ O := by
      rw [Valuation.mem_valuationSubring_iff, map_mul, map_pow, map_inv₀, map_inv₀,
        RatFunc.inftyValuation.X, RatFunc.inftyValuation_apply (x := (y : RatFunc Fq)),
        RatFunc.inftyValuation_of_ne_zero _ hy0', ← WithZero.exp_neg, ← WithZero.exp_neg,
        ← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
      simp only [nsmul_eq_mul, mul_neg, mul_one]
      omega
    have h := Subalgebra.smul_mem _ hyb (⟨_, hu⟩ : O)
    rwa [← algebraMap_smul (RatFunc Fq), ← algebraMap_smul (RatFunc Fq) y, smul_smul,
      ValuationSubring.algebraMap_apply, ValuationSubring.algebraMap_apply,
      inv_mul_cancel_right₀ hy0'] at h
  have htail (i : s) {Q : RatFunc Fq} (hQ : RatFunc.X ^ c * Q ∈ O) :
      Q • b i ∈ ringOfIntegersAtInfinity Fq K := by
    have h := Subalgebra.smul_mem _ (hc i) (⟨_, hQ⟩ : O)
    have hQ' : (RatFunc.X ^ c * Q) * (RatFunc.X ^ c)⁻¹ = Q := by
      rw [← div_eq_mul_inv, mul_div_cancel_left₀ _ (pow_ne_zero c RatFunc.X_ne_zero)]
    rwa [← algebraMap_smul (RatFunc Fq), smul_smul, ValuationSubring.algebraMap_apply,
      inv_pow, Subtype.coe_mk, hQ'] at h
  -- every class of `K / (R + R∞)` is represented by a "polar part" `∑ (Aᵢ / tᶜ) • bᵢ`
  have : Finite (degreeLT Fq c) := Finite.of_equiv _ (degreeLTEquiv Fq c).toEquiv.symm
  refine Finite.of_surjective (fun A : s → degreeLT Fq c ↦ (QuotientAddGroup.mk
    (∑ i, (algebraMap Fq[X] (RatFunc Fq) (A i) / RatFunc.X ^ c) • b i) : K ⧸ H)) fun x ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  choose P A hA hPA using fun i ↦
    RatFunc.exists_mem_degreeLT_X_pow_mul_sub_mem_valuationSubring Fq (b.repr x i) c
  refine ⟨fun i ↦ ⟨A i, hA i⟩, QuotientAddGroup.eq.2 ?_⟩
  have hx : -(∑ i, (algebraMap Fq[X] (RatFunc Fq) (A i) / RatFunc.X ^ c) • b i) + x =
      (∑ i, algebraMap Fq[X] (RatFunc Fq) (P i) • b i) +
        ∑ i, (b.repr x i - algebraMap Fq[X] (RatFunc Fq) (P i) -
          algebraMap Fq[X] (RatFunc Fq) (A i) / RatFunc.X ^ c) • b i := by
    conv_lhs => rw [← b.sum_repr x]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← neg_smul, ← add_smul, ← add_smul]
    congr 1
    ring
  rw [hx]
  refine add_mem (AddSubgroup.mem_sup_left (sum_mem fun i _ ↦ ?_))
    (AddSubgroup.mem_sup_right (sum_mem fun i _ ↦ htail i (hPA i)))
  rw [Subring.mem_toAddSubgroup, Subalgebra.mem_toSubring, algebraMap_smul]
  exact Subalgebra.smul_mem _ (hb i) _

end

end FunctionField
