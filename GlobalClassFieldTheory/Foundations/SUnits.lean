/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.SIdeles
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup

import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.NumberTheory.ClassNumber.FunctionField
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.DedekindDomain.PID

/-!
# The `S`-unit theorem

For a global field `K` and a finite nonempty set `S ⊇ S_∞` of places, the group `K_Sˣ` of
`S`-units is finitely generated of rank `#S - 1` (its torsion, the group of roots of unity of `K`,
is not described here). For function fields this is proved from the finiteness of the constants,
of the genus and of the class group; for number fields from Dirichlet's unit theorem and the
finiteness of the class group.

## Main definitions

None: this file only states theorems.

## Main statements

* `FunctionField.rank_sUnits`, `NumberField.rank_sUnits`: the `S`-unit theorem for function fields
  and for number fields.
* `IsGlobalField.sUnits_fg`, `IsGlobalField.rank_sUnits`: the `S`-unit theorem.
* `FunctionField.finite_setOf_forall_mem`: the elements of a function field lying in every finite
  place (the constants) are finitely many.
* `FunctionField.finite_quotient_ringOfIntegers_sup_ringOfIntegersAtInfinity`: the finiteness of
  the genus, `K / (R + R_∞)` is finite for the rings of integers `R` away from and `R_∞` at
  infinity.
* `FunctionField.exists_notMem_forall_ne_mem`: there is a function with a pole at one place only.
* `IsGlobalField.isSeparable_adjoin_of_transcendental`: a function field is separable over
  `𝔽_p(g)` for every transcendental `g` which is not a `p`-th power; on the way the Mathlib-shaped
  `Algebra.IsSeparable.of_adjoin_range_frobenius_eq_top` (a finite extension `K / F` with
  `K = F(Kᵖ)` is separable) and `Subfield.closure_insert_range_frobenius_eq_top_of_notMem`
  (`[K : Kᵖ] ≤ p`).
* `FunctionField.exists_valuationOfNeZero_ne_one`: for two places `v ≠ v'` there is a function
  with a zero or pole at `v` and divisor supported on `{v, v'}`.
* `IsDedekindDomain.HeightOneSpectrum.exists_ne_zero_forall_mem_iff_eq`: in a Dedekind domain with
  finite class group, some nonzero element lies in a given height-one prime and in no other.

## Implementation notes

This file formalises the section "`S`-idèles and `S`-units" (the unit theorems) of blueprint
chapter `chap:foundations` (nodes `thm:ff-units`, `thm:s-unit-theorem`). The rank is
`Module.finrank ℤ (Additive (sUnits K S))`, the rank of the free part. The `S`-unit theorem is a
stated Mathlib TODO (`Mathlib.RingTheory.DedekindDomain.SInteger`); upstream suggestion S8 (with
the Dedekind-domain lemma `HeightOneSpectrum.exists_ne_zero_forall_mem_iff_eq` of the number-field
proof), with the Mathlib-shaped ingredients of the function-field proof below as upstream
suggestion S39.

The proof of `NumberField.rank_sUnits` (not in NSW) is the classical one. The valuations at the
finite places of `S` map `K_Sˣ` to `ℤ^{S_f}` with kernel `(𝓞 K)ˣ` (an element of `K` lying in every
finite place lies in `𝓞 K`), finitely generated of rank `#S_∞ - 1` by Dirichlet's unit theorem
(`NumberField.Units.finrank_eq`); the image has full rank `#S_f`, since for `v ∈ S_f` a generator of
the principal ideal `𝔭_v ^ h`, `h` the class number, is an `S`-unit with a zero at `v` only.
`IsGlobalField.sUnits_fg` and `IsGlobalField.rank_sUnits` split into the number-field case and the
function-field case, the latter through a separable presentation over `𝔽_p(t)`
(`IsGlobalField.exists_isSeparable_functionField`).

The proof of `FunctionField.rank_sUnits` (not in NSW) avoids divisors and Riemann–Roch. The
valuations at the places of `S` other than one place `v₁ ∈ S` map `K_Sˣ` to `ℤ^{S ∖ {v₁}}` with
finite kernel: an element of the kernel or its inverse lies in every finite place, hence is a
constant, and the constants are finitely many (the coefficients of the minimal polynomial of a
constant over `𝔽_q[t]` lie in `𝔽_q[t] ∩ 𝒪_∞ = 𝔽_q`). This gives finite generation and
`rank ≤ #S - 1`. For `rank ≥ #S - 1` one needs, for every pair of places `v ≠ v₁`, a function with
divisor supported on `{v, v₁}` and nonzero at `v`. The pigeonhole principle in the finite group
`K / (R + R_∞)` applied to the powers of `π⁻¹`, `π` a generator of one place at infinity of the
semilocal principal ideal domain `R_∞`, produces a function `g` with a pole at one place `v₀`
only; taking one of minimal pole order, `g` is not a `p`-th power, so `K / 𝔽_p(g)` is separable
(`K = Kᵖ(t)` for a separating `t`, hence `[K : Kᵖ] ≤ p` and `K = Kᵖ(g)`, and a finite extension
`K / F` with `K = F(Kᵖ)` is separable). The class group of the integral closure of `𝔽_p[g]`, whose
height-one primes are the places other than `v₀`, is finite (Mathlib), so a power of every such
place is principal: this is a function with divisor supported on `{v, v₀}`, and two of them
combine to one supported on `{v, v₁}`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §3
  (uses it; proof not in NSW)

## Tags

`S`-units, unit theorem, Dirichlet, function field, separating transcendental
-/

@[expose] public section

open Polynomial IsDedekindDomain
open scoped IntermediateField WithZero

/-- A finite extension `K / F` of exponential characteristic `p` such that `K = F(Kᵖ)` is
separable: the converse of `IntermediateField.adjoin_eq_adjoin_pow_expChar_of_isSeparable'` for
`S = K`. (Not in NSW; standard. Upstream suggestion S39.)

Let `L` be the separable closure of `F` in `K`, so that `K / L` is purely inseparable of some
exponent `e`. From `K = L(Kᵖ)` one gets `K = L(K^{p^m})` for all `m`, by applying `x ↦ x^{p^m}` to
`K = L(Kᵖ)`; for `m = e`, `K^{p^e} ⊆ L`, so `K = L`. -/
-- blueprint: thm:ff-units
theorem Algebra.IsSeparable.of_adjoin_range_frobenius_eq_top {F K : Type*} [Field F] [Field K]
    [Algebra F K] [FiniteDimensional F K] (p : ℕ) [ExpChar K p]
    (h : IntermediateField.adjoin F (Set.range (frobenius K p)) = ⊤) :
    Algebra.IsSeparable F K := by
  have h' : Subfield.closure (Set.range (algebraMap F K) ∪ Set.range (frobenius K p)) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubfield, h, IntermediateField.top_toSubfield]
  set L := separableClosure F K
  have : IsPurelyInseparable L K := separableClosure.isPurelyInseparable F K
  have : FiniteDimensional L K := Module.Finite.of_restrictScalars_finite F L K
  -- the closures `C m = L(K^{p^m})`
  obtain ⟨C, hC⟩ : ∃ C : ℕ → Subfield K,
      ∀ m, C m = Subfield.closure ((L : Set K) ∪ Set.range (iterateFrobenius K p m)) :=
    ⟨_, fun _ ↦ rfl⟩
  have hC1 : C 1 = ⊤ := by
    refine top_unique ?_
    rw [← h', hC]
    refine Subfield.closure_mono (Set.union_subset_union ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      exact L.algebraMap_mem x
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, by simp [frobenius_def]⟩
  have hmono (m : ℕ) : C m ≤ C (m + 1) := by
    rw [hC m, Subfield.closure_le]
    refine Set.union_subset (fun y hy ↦ hC (m + 1) ▸ Subfield.subset_closure (Or.inl hy)) ?_
    rintro _ ⟨x, rfl⟩
    have hle : C 1 ≤ (C (m + 1)).comap (iterateFrobenius K p m) := by
      rw [hC 1, Subfield.closure_le]
      refine Set.union_subset (fun y hy ↦ ?_) ?_
      · rw [Subfield.coe_comap, Set.mem_preimage, hC]
        refine Subfield.subset_closure (Or.inl ?_)
        rw [iterateFrobenius_def]
        exact pow_mem hy _
      · rintro _ ⟨y, rfl⟩
        rw [Subfield.coe_comap, Set.mem_preimage, hC]
        refine Subfield.subset_closure (Or.inr ⟨y, ?_⟩)
        rw [iterateFrobenius_def, iterateFrobenius_def, iterateFrobenius_def, pow_one, ← pow_mul,
          ← pow_succ']
    have hx : x ∈ C 1 := by rw [hC1]; exact Subfield.mem_top x
    exact hle hx
  have htop (m : ℕ) : C m = ⊤ := by
    induction m with
    | zero =>
      refine top_unique fun x _ ↦ ?_
      rw [hC]
      exact Subfield.subset_closure (Or.inr ⟨x, by simp⟩)
    | succ m ih => exact top_unique (ih ▸ hmono m)
  -- at the exponent `e` of `K / L`, `K^{p^e} ⊆ L`, so `L = K`
  rw [← separableClosure.eq_top_iff]
  refine top_unique fun x _ ↦ ?_
  have hle : C (IsPurelyInseparable.exponent L K) ≤ L.toSubfield := by
    rw [hC, Subfield.closure_le]
    refine Set.union_subset subset_rfl ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := IsPurelyInseparable.exponent_def' L p y
    rw [iterateFrobenius_def, ← hz]
    exact z.property
  have hx : x ∈ C (IsPurelyInseparable.exponent L K) := by rw [htop]; exact Subfield.mem_top x
  exact hle hx

/-- In characteristic `p`, if `K = Kᵖ(t)` for some `t`, then `K = Kᵖ(g)` for every `g ∉ Kᵖ`.
(Not in NSW; standard. Upstream suggestion S39.)

`K / Kᵖ` is purely inseparable. As `tᵖ ∈ Kᵖ`, `[K : Kᵖ] = [Kᵖ(t) : Kᵖ] ≤ p`, while the minimal
polynomial of `g` over `Kᵖ` is `X^{p^n} - c` (purely inseparable) with `n ≥ 1` as `g ∉ Kᵖ`, so
`[Kᵖ(g) : Kᵖ] ≥ p ≥ [K : Kᵖ]`. -/
-- blueprint: thm:ff-units
theorem Subfield.closure_insert_range_frobenius_eq_top_of_notMem {K : Type*} [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] {t g : K}
    (ht : Subfield.closure (insert t (Set.range (frobenius K p))) = ⊤)
    (hg : g ∉ Set.range (frobenius K p)) :
    Subfield.closure (insert g (Set.range (frobenius K p))) = ⊤ := by
  set Kp := (frobenius K p).fieldRange
  have hadj (x : K) : (IntermediateField.adjoin Kp {x}).toSubfield =
      Subfield.closure (insert x (Set.range (frobenius K p))) := by
    rw [IntermediateField.adjoin_toSubfield, Set.union_singleton]
    congr 2
    ext y
    simp only [Set.mem_range, Subtype.exists]
    exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hp := (Fact.out : p.Prime)
  have hpow (x : K) : x ^ p ∈ Kp := ⟨x, frobenius_def p x⟩
  have hroot (x : K) : aeval x (X ^ p - C (⟨x ^ p, hpow x⟩ : Kp)) = 0 := by
    simp [sub_eq_zero]; rfl
  have hint (x : K) : IsIntegral Kp x :=
    ⟨_, monic_X_pow_sub_C (⟨x ^ p, hpow x⟩ : Kp) hp.ne_zero, hroot x⟩
  -- `K = Kp⟮t⟯` has degree at most `p` over `Kp`
  have htop : IntermediateField.adjoin Kp {t} = ⊤ :=
    IntermediateField.toSubfield_injective (by rw [hadj, ht]; rfl)
  have : FiniteDimensional Kp K := by
    have := IntermediateField.adjoin.finiteDimensional (hint t)
    rw [htop] at this
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have hle : Module.finrank Kp K ≤ p := by
    rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank (hint t)]
    calc (minpoly Kp t).natDegree ≤ (X ^ p - C (⟨t ^ p, hpow t⟩ : Kp)).natDegree :=
          natDegree_le_of_dvd (minpoly.dvd Kp t (hroot t))
            (X_pow_sub_C_ne_zero hp.pos _)
      _ = p := natDegree_X_pow_sub_C _
  -- `K / Kp` is purely inseparable and `g ∉ Kp`, so `g` has degree `≥ p` over `Kp`
  have : IsPurelyInseparable Kp K :=
    (isPurelyInseparable_iff_pow_mem Kp p).2 fun x ↦ ⟨1, ⟨x ^ p, hpow x⟩, by simp; rfl⟩
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C Kp p g
  have hn : n ≠ 0 := by
    rintro rfl
    refine hg ?_
    have h0 := minpoly.aeval Kp g
    rw [hy, pow_zero, pow_one, map_sub, aeval_X, aeval_C, sub_eq_zero] at h0
    rw [h0]
    exact y.property
  have hge : p ≤ Module.finrank Kp (IntermediateField.adjoin Kp {g}) := by
    rw [IntermediateField.adjoin.finrank (hint g), hy, natDegree_X_pow_sub_C]
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.2 hn)
  have heq : IntermediateField.adjoin Kp {g} = ⊤ :=
    IntermediateField.eq_of_le_of_finrank_le le_top (by rw [IntermediateField.finrank_top']; omega)
  rw [← hadj, heq]
  rfl

/-- A function field `K / 𝔽_q(t)`, finite and separable over a finite field `𝔽_q` of
characteristic `p`, is `Kᵖ(t)`. (Not in NSW; standard.) Since `K / 𝔽_q(t)` is separable,
`K = 𝔽_q(t)(Kᵖ)` (`IntermediateField.adjoin_eq_adjoin_pow_expChar_of_isSeparable'`), and
`𝔽_q(t) ⊆ Kᵖ(t)` because `𝔽_q` is perfect. -/
-- blueprint: thm:ff-units
theorem FunctionField.closure_insert_range_frobenius_eq_top (Fq K : Type*) [Field Fq] [Finite Fq]
    [Field K] [Algebra (RatFunc Fq) K] [Algebra.IsSeparable (RatFunc Fq) K] (p : ℕ)
    [Fact p.Prime] [CharP Fq p] [CharP K p] :
    Subfield.closure (insert (algebraMap (RatFunc Fq) K RatFunc.X) (Set.range (frobenius K p))) =
      ⊤ := by
  set D := Subfield.closure (insert (algebraMap (RatFunc Fq) K RatFunc.X)
    (Set.range (frobenius K p)))
  -- `K = 𝔽_q(t)(Kᵖ)`, since `K / 𝔽_q(t)` is separable
  have h := IntermediateField.adjoin_eq_adjoin_pow_expChar_of_isSeparable' (RatFunc Fq) K
    Set.univ p
  rw [IntermediateField.adjoin_univ] at h
  have h' := congrArg IntermediateField.toSubfield h
  rw [IntermediateField.adjoin_toSubfield, IntermediateField.top_toSubfield] at h'
  refine top_unique ?_
  rw [h', Subfield.closure_le]
  refine Set.union_subset ?_ ?_
  · -- `𝔽_q(t) ⊆ Kᵖ(t)`: `𝔽_q` is perfect
    have hpoly (P : Fq[X]) :
        algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) P) ∈ D := by
      induction P using Polynomial.induction_on' with
      | add P Q hP hQ => rw [map_add, map_add]; exact add_mem hP hQ
      | monomial n a =>
        obtain ⟨b, rfl⟩ := surjective_frobenius Fq p a
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X,
          RatFunc.algebraMap_C]
        refine mul_mem (Subfield.subset_closure (Or.inr ⟨algebraMap (RatFunc Fq) K
          (RatFunc.C b), ?_⟩)) (pow_mem (Subfield.subset_closure (Or.inl rfl)) _)
        rw [frobenius_def, frobenius_def, ← map_pow, ← map_pow]
    rintro _ ⟨f, rfl⟩
    induction f using RatFunc.induction_on with
    | f P Q _ => rw [map_div₀]; exact div_mem (hpoly P) (hpoly Q)
  · exact Set.image_subset_iff.2 fun x _ ↦ Subfield.subset_closure (Or.inr ⟨x, frobenius_def p x⟩)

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

namespace IsGlobalField.FinitePlace

variable {K : Type*} [Field K]

/-- An element of `K` lies in the valuation subring of a finite place `v` iff its `v`-adic
valuation (at the maximal ideal of the discrete valuation ring `v`) is `≤ 1`. (Not in NSW;
bookkeeping.) -/
-- blueprint: thm:ff-units
theorem mem_iff_valuation_le_one (v : FinitePlace K) (x : K) :
    x ∈ v.val ↔ v.toHeightOneSpectrum.valuation K x ≤ 1 :=
  ((IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv v.val).le_one_iff_le_one.trans
    (v.val.valuation_le_one_iff x)).symm

/-- `mem_iff_valuation_le_one` for units, in terms of the multiplicative `ℤ`-valued valuation
`valuationOfNeZero : Kˣ →* Multiplicative ℤ`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:ff-units
theorem mem_iff_valuationOfNeZero_le_one (v : FinitePlace K) (x : Kˣ) :
    (x : K) ∈ v.val ↔ v.toHeightOneSpectrum.valuationOfNeZero x ≤ 1 := by
  rw [mem_iff_valuation_le_one, ← HeightOneSpectrum.valuationOfNeZero_eq, ← WithZero.coe_one,
    WithZero.coe_le_coe]

/-- A unit `x ∈ Kˣ` is a unit of the valuation subring of a finite place `v` iff
`valuationOfNeZero x = 1`, i.e. iff `x` has neither a zero nor a pole at `v`. (Not in NSW;
bookkeeping.) -/
-- blueprint: thm:ff-units
theorem mem_unitGroup_iff_valuationOfNeZero_eq_one (v : FinitePlace K) (x : Kˣ) :
    x ∈ v.val.unitGroup ↔ v.toHeightOneSpectrum.valuationOfNeZero x = 1 := by
  rw [ValuationSubring.mem_unitGroup_iff,
    ← (IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv v.val).eq_one_iff_eq_one,
    ← HeightOneSpectrum.valuationOfNeZero_eq, ← WithZero.coe_one, WithZero.coe_inj]
  rfl

/-- In characteristic `p`, if some `g ∈ K` has a pole at a finite place `v₀` and at no other finite
place, then there is such an element which is moreover not a `p`-th power: one of minimal pole
order, since a `p`-th root of such an element would again have a pole at `v₀` only, of `p` times
smaller order. (Not in NSW; standard.) -/
-- blueprint: thm:ff-units
theorem exists_notMem_forall_ne_mem_notMem_range_frobenius (p : ℕ) [Fact p.Prime] [CharP K p]
    {v₀ : FinitePlace K} {g : K} (hg₀ : g ∉ v₀.val) (hg : ∀ w, w ≠ v₀ → g ∈ w.val) :
    ∃ g' : K, g' ∉ v₀.val ∧ (∀ w, w ≠ v₀ → g' ∈ w.val) ∧ g' ∉ Set.range (frobenius K p) := by
  classical
  have hp := (Fact.out : p.Prime)
  -- an element with a pole at `v₀` only, of minimal pole order
  have hP : ∃ n, ∃ h : K, (h ∉ v₀.val ∧ ∀ w, w ≠ v₀ → h ∈ w.val) ∧
      (WithZero.log (v₀.toHeightOneSpectrum.valuation K h)).toNat = n :=
    ⟨_, g, ⟨hg₀, hg⟩, rfl⟩
  obtain ⟨h, ⟨hh₀, hh⟩, hn⟩ := Nat.find_spec hP
  refine ⟨h, hh₀, hh, ?_⟩
  -- its `p`-th root would have a pole at `v₀` only, of smaller order
  rintro ⟨y, rfl⟩
  rw [frobenius_def] at hh₀ hh hn
  have hy₀ : y ∉ v₀.val := fun hy ↦ hh₀ (pow_mem hy p)
  have hy (w : FinitePlace K) (hw : w ≠ v₀) : y ∈ w.val := by
    have := hh w hw
    rwa [mem_iff_valuation_le_one, map_pow, pow_le_one_iff hp.ne_zero,
      ← mem_iff_valuation_le_one] at this
  have hlog : 0 < WithZero.log (v₀.toHeightOneSpectrum.valuation K y) := by
    rw [mem_iff_valuation_le_one, not_le] at hy₀
    have hy0 : v₀.toHeightOneSpectrum.valuation K y ≠ 0 := ne_of_gt (zero_lt_one.trans hy₀)
    rwa [← WithZero.exp_log hy0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hy₀
  refine Nat.find_min hP (m := (WithZero.log (v₀.toHeightOneSpectrum.valuation K y)).toNat) ?_
    ⟨y, ⟨hy₀, hy⟩, rfl⟩
  rw [← hn, map_pow, WithZero.log_pow, nsmul_eq_mul]
  have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  apply Int.toNat_lt_toNat _ |>.2 <;> nlinarith

end IsGlobalField.FinitePlace

namespace IsGlobalField

/-- A global field `K` of characteristic `p` is finite over `𝔽_p(g)` for every `g ∈ K`
transcendental over `𝔽_p`. (Not in NSW; standard.) `K` is essentially of finite type over `𝔽_p`
and of transcendence degree one (a separable presentation over `𝔽_p(t)`,
`exists_isSeparable_functionField`), so `{g}` is a transcendence basis: `K / 𝔽_p(g)` is algebraic,
hence finite. -/
-- blueprint: thm:ff-units
theorem finiteDimensional_adjoin_of_transcendental (K : Type*) [Field K] [IsGlobalField K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] {g : K} (hg : Transcendental (ZMod p) g) :
    FiniteDimensional (ZMod p)⟮g⟯ K := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  obtain ⟨_, _, -⟩ := exists_isSeparable_functionField K p
  -- `K` is essentially of finite type and of transcendence degree one over `𝔽_p`
  let : Algebra (ZMod p)[X] K :=
    ((algebraMap (RatFunc (ZMod p)) K).comp (algebraMap (ZMod p)[X] _)).toAlgebra
  have : IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (ZMod p) (ZMod p)[X] K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.EssFiniteType (ZMod p)[X] K :=
    have : Algebra.EssFiniteType (ZMod p)[X] (RatFunc (ZMod p)) :=
      .of_isLocalization _ (nonZeroDivisors _)
    .comp _ (RatFunc (ZMod p)) _
  have : Algebra.EssFiniteType (ZMod p) K := .comp _ (ZMod p)[X] _
  have : Algebra.IsAlgebraic (ZMod p)[X] K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := RatFunc (ZMod p))).mpr inferInstance
  have : FaithfulSMul (ZMod p)[X] K := (faithfulSMul_iff_algebraMap_injective _ _).mpr <|
    (algebraMap (RatFunc (ZMod p)) K).injective.comp (IsFractionRing.injective _ _)
  have htr : Algebra.trdeg (ZMod p) K = 1 := by
    rw [← ((IsTranscendenceBasis.polynomial PUnit (ZMod p)).algebraMap_comp
      (A := K)).cardinalMk_eq_trdeg, Cardinal.mk_fintype, Fintype.card_punit, Nat.cast_one]
  -- `{g}` is a transcendence basis, so `K / 𝔽_p⟮g⟯` is algebraic, hence finite
  have hb : IsTranscendenceBasis (ZMod p) (fun _ : PUnit ↦ g) :=
    (algebraicIndependent_unique_type_iff.2 hg).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [htr, Cardinal.mk_fintype, Fintype.card_punit, Nat.cast_one])
  have := hb.isAlgebraic_field
  rw [Set.range_const] at this
  have : Algebra.EssFiniteType (ZMod p)⟮g⟯ K := .of_comp (ZMod p) _ _
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

/-- A global field `K` of characteristic `p` is separable over `𝔽_p(g)` for every `g ∈ K`
transcendental over `𝔽_p` which is not a `p`-th power. (Not in NSW; standard: such a `g` is a
separating transcendental.) For a separable presentation `K / 𝔽_p(t)`, `K = Kᵖ(t)`
(`FunctionField.closure_insert_range_frobenius_eq_top`), hence `K = Kᵖ(g)`
(`Subfield.closure_insert_range_frobenius_eq_top_of_notMem`), so `K = 𝔽_p(g)(Kᵖ)` and the finite
extension `K / 𝔽_p(g)` is separable (`Algebra.IsSeparable.of_adjoin_range_frobenius_eq_top`). -/
-- blueprint: thm:ff-units
theorem isSeparable_adjoin_of_transcendental (K : Type*) [Field K] [IsGlobalField K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] {g : K}
    (hg : Transcendental (ZMod p) g) (hgp : g ∉ Set.range (frobenius K p)) :
    Algebra.IsSeparable (ZMod p)⟮g⟯ K := by
  have := finiteDimensional_adjoin_of_transcendental K p hg
  obtain ⟨_, _, _⟩ := exists_isSeparable_functionField K p
  have hK := Subfield.closure_insert_range_frobenius_eq_top_of_notMem p
    (FunctionField.closure_insert_range_frobenius_eq_top (ZMod p) K p) hgp
  refine Algebra.IsSeparable.of_adjoin_range_frobenius_eq_top p
    (IntermediateField.toSubfield_injective ?_)
  rw [IntermediateField.adjoin_toSubfield, IntermediateField.top_toSubfield, eq_top_iff, ← hK]
  exact Subfield.closure_mono (Set.insert_subset
    (Or.inl ⟨⟨g, IntermediateField.mem_adjoin_simple_self _ _⟩, rfl⟩) Set.subset_union_right)

/-- In a global field `K` of characteristic `p`, let `g` have a pole at a finite place `v₀` and at
no other finite place, and not be a `p`-th power. Then for every finite place `v ≠ v₀` there is a
unit `a ∈ Kˣ` with a zero at `v` and neither zero nor pole outside `{v, v₀}`. (Not in NSW;
standard.) `K / 𝔽_p(g)` is finite and separable (`isSeparable_adjoin_of_transcendental`; `g` is
transcendental, as it has a pole), so the integral closure `A` of `𝔽_p[g]` in `K` has finite class
group (Mathlib); its height-one primes are the places other than `v₀`, which contain `g`
(`HeightOneSpectrum.exists_toFinitePlace_eq`). A power `𝔭ⁿ = (a)` of the prime `𝔭` of `v` is
principal, and `a` lies in `𝔭` and in no other height-one prime of `A`. -/
-- blueprint: thm:ff-units
theorem exists_valuationOfNeZero_of_forall_ne_mem (K : Type*) [Field K] [IsGlobalField K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] {v₀ : FinitePlace K} {g : K}
    (hg₀ : g ∉ v₀.val) (hg : ∀ w, w ≠ v₀ → g ∈ w.val) (hgp : g ∉ Set.range (frobenius K p))
    {v : FinitePlace K} (hv : v ≠ v₀) :
    ∃ a : Kˣ, v.toHeightOneSpectrum.valuationOfNeZero a ≠ 1 ∧
      ∀ w, w ≠ v → w ≠ v₀ → w.toHeightOneSpectrum.valuationOfNeZero a = 1 := by
  -- `g` is transcendental: an element algebraic over `𝔽_p` lies in every valuation subring
  have hgt : Transcendental (ZMod p) g := fun h ↦ hg₀ <|
    v₀.val.mem_of_isIntegral (fun s ↦ by
      rw [← ZMod.natCast_zmod_val s, map_natCast]
      exact natCast_mem _ _) h.isIntegral
  -- the presentation `𝔽_p(t) ≃ 𝔽_p⟮g⟯ ⊆ K`, `t ↦ g`: finite and separable
  have := finiteDimensional_adjoin_of_transcendental K p hgt
  have := isSeparable_adjoin_of_transcendental K p hgt hgp
  let e := RatFunc.algEquivOfTranscendental g hgt
  let : Algebra (RatFunc (ZMod p)) K :=
    ((algebraMap (ZMod p)⟮g⟯ K).comp e.toRingEquiv.toRingHom).toAlgebra
  have he : (algebraMap (RatFunc (ZMod p)) K).comp e.symm.toRingEquiv.toRingHom =
      (RingEquiv.refl K).toRingHom.comp (algebraMap (ZMod p)⟮g⟯ K) :=
    RingHom.ext fun y ↦ congrArg (algebraMap _ K) (e.apply_symm_apply y)
  have : FiniteDimensional (RatFunc (ZMod p)) K := .of_equiv_equiv e.symm.toRingEquiv (.refl K) he
  have : Algebra.IsSeparable (RatFunc (ZMod p)) K :=
    .of_equiv_equiv e.symm.toRingEquiv (.refl K) he
  let : Algebra (ZMod p)[X] K :=
    ((algebraMap (RatFunc (ZMod p)) K).comp (algebraMap (ZMod p)[X] _)).toAlgebra
  have : IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) K := .of_algebraMap_eq fun _ ↦ rfl
  have hX : algebraMap (RatFunc (ZMod p)) K RatFunc.X = g :=
    RatFunc.algEquivOfTranscendental_X g hgt
  -- the places other than `v₀` contain `g`, so they are localisations of `A = ringOfIntegers`
  have hloc (w : FinitePlace K) (hw : w ≠ v₀) :
      ∃ 𝔮 : HeightOneSpectrum (FunctionField.ringOfIntegers (ZMod p) K),
        HeightOneSpectrum.toFinitePlace K 𝔮 = w :=
    HeightOneSpectrum.exists_toFinitePlace_eq w
      (FunctionField.algebraMap_ringOfIntegers_mem_of_X_mem (hX ▸ hg w hw))
  obtain ⟨𝔭, rfl⟩ := hloc v hv
  -- a power `𝔭ⁿ = (a)` is principal, the class group of `A` being finite
  have h𝔭 : 𝔭.asIdeal ∈ nonZeroDivisors (Ideal (FunctionField.ringOfIntegers (ZMod p) K)) :=
    mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot
  have hn : Fintype.card (ClassGroup (FunctionField.ringOfIntegers (ZMod p) K)) ≠ 0 :=
    Fintype.card_ne_zero
  have hprinc : (𝔭.asIdeal ^ Fintype.card
      (ClassGroup (FunctionField.ringOfIntegers (ZMod p) K))).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem h𝔭 _)]
    have h1 := pow_card_eq_one (x := ClassGroup.mk0 ⟨𝔭.asIdeal, h𝔭⟩)
    rwa [← map_pow] at h1
  obtain ⟨a, ha⟩ := hprinc.principal
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [Submodule.span_singleton_eq_bot.2 rfl] at ha
    exact 𝔭.ne_bot ((pow_eq_zero_iff hn).1 ha)
  -- `a` lies in `𝔭` and in no other height-one prime of `A`
  have hmem (𝔮 : HeightOneSpectrum (FunctionField.ringOfIntegers (ZMod p) K)) :
      a ∈ 𝔮.asIdeal ↔ 𝔮 = 𝔭 := by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Ideal.pow_le_self hn (ha ▸ Submodule.mem_span_singleton_self a)⟩
    have hle : 𝔭.asIdeal ^ Fintype.card (ClassGroup (FunctionField.ringOfIntegers (ZMod p) K)) ≤
        𝔮.asIdeal := by
      rw [ha, Submodule.span_le, Set.singleton_subset_iff]
      exact h
    exact (HeightOneSpectrum.ext
      (𝔭.isMaximal.eq_of_le 𝔮.isPrime.ne_top (𝔮.isPrime.le_of_pow_le hle))).symm
  have ha0' : algebraMap (FunctionField.ringOfIntegers (ZMod p) K) K a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha0
  have hval (𝔮 : HeightOneSpectrum (FunctionField.ringOfIntegers (ZMod p) K)) :
      ((HeightOneSpectrum.toFinitePlace K 𝔮).toHeightOneSpectrum.valuationOfNeZero
        (Units.mk0 _ ha0') : ℤᵐ⁰) = 𝔮.intValuation a := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0,
      HeightOneSpectrum.valuation_toHeightOneSpectrum_toFinitePlace,
      HeightOneSpectrum.valuation_of_algebraMap]
  refine ⟨Units.mk0 _ ha0', ?_, fun w hw hw₀ ↦ ?_⟩
  · rw [Ne, ← WithZero.coe_inj, hval, WithZero.coe_one, HeightOneSpectrum.intValuation_eq_one_iff,
      not_not, hmem]
  · obtain ⟨𝔮, rfl⟩ := hloc w hw₀
    rw [← WithZero.coe_inj, hval, WithZero.coe_one, HeightOneSpectrum.intValuation_eq_one_iff, hmem]
    exact fun h ↦ hw (h ▸ rfl)

end IsGlobalField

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

include Fq in
/-- **A function with a single pole**: some `g ∈ K` has a pole at one finite place `v₀` and lies in
every other finite place. (Not in NSW; standard.) The ring of integers at infinity `R_∞` has
finitely many height-one primes (the places over `∞`, `InfinitePlace.instFinite`), so it is a
principal ideal domain; let `π` generate one of them, `v₀`, so that `z = π⁻¹` has a pole at `v₀`
and at no other place over `∞`. The finite group `K / (R + R_∞)`
(`finite_quotient_ringOfIntegers_sup_ringOfIntegersAtInfinity`) contains the classes of all powers
of `z`, so `z^{j+1} - z^{i+1} = r + s` with `i < j`, `r ∈ R`, `s ∈ R_∞`; then `g = r` lies in every
place containing `t` (as `r ∈ R`) and in every other place over `∞` (as `z, s` do), and has a pole
at `v₀` of the order of that of `z^{j+1}`. -/
-- blueprint: thm:ff-units
theorem exists_notMem_forall_ne_mem :
    ∃ (v₀ : IsGlobalField.FinitePlace K) (g : K), g ∉ v₀.val ∧ ∀ w, w ≠ v₀ → g ∈ w.val := by
  classical
  set O := (RatFunc.inftyValuation Fq).valuationSubring
  set t := algebraMap (RatFunc Fq) K RatFunc.X
  -- the places at infinity are finitely many (`InfinitePlace.instFinite`), so
  -- `ringOfIntegersAtInfinity` is a principal ideal domain
  have : IsPrincipalIdealRing (ringOfIntegersAtInfinity Fq K) :=
    IsPrincipalIdealRing.of_finite_primes <| ((Set.finite_range
      (fun w : HeightOneSpectrum (ringOfIntegersAtInfinity Fq K) ↦ w.asIdeal)).insert ⊥).subset
      fun I hI ↦ by
        by_cases h : I = ⊥
        · exact Or.inl h
        · exact Or.inr ⟨⟨I, hI, h⟩, rfl⟩
  -- `t⁻¹ ∈ ringOfIntegersAtInfinity` is not a unit there, so it lies in a place `𝔪` at infinity
  have ht0 : t ≠ 0 := (map_ne_zero_iff _ (algebraMap (RatFunc Fq) K).injective).2 RatFunc.X_ne_zero
  have htinv : t⁻¹ ∈ ringOfIntegersAtInfinity Fq K := by
    have hX : (RatFunc.X⁻¹ : RatFunc Fq) ∈ O := by
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, RatFunc.inftyValuation.X]
      exact inv_le_one_of_one_le₀ (by simp)
    have := Subalgebra.algebraMap_mem (ringOfIntegersAtInfinity Fq K) (⟨_, hX⟩ : O)
    rwa [IsScalarTower.algebraMap_apply O (RatFunc Fq) K, ValuationSubring.algebraMap_apply,
      map_inv₀] at this
  have htnot : t ∉ ringOfIntegersAtInfinity Fq K := by
    intro ht
    have hint : IsIntegral O (RatFunc.X : RatFunc Fq) :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom O (RatFunc Fq) K)
        (algebraMap (RatFunc Fq) K).injective).1 ht
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    have hyO := y.property
    rw [ValuationSubring.algebraMap_apply] at hy
    rw [hy, Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation.X] at hyO
    exact absurd hyO (by simp)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal
    (Ideal.span {(⟨t⁻¹, htinv⟩ : ringOfIntegersAtInfinity Fq K)}) <| by
      rw [Ne, Ideal.span_singleton_eq_top, isUnit_iff_exists_inv]
      rintro ⟨u, hu⟩
      refine htnot ?_
      have hu' := congrArg (fun x : ringOfIntegersAtInfinity Fq K ↦ (x : K)) hu
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at hu'
      rw [(inv_mul_eq_one₀ ht0).1 hu']
      exact u.property
  have hM0 : M ≠ ⊥ := fun h ↦ by
    have := hle (Ideal.mem_span_singleton_self _)
    rw [h, Ideal.mem_bot] at this
    exact inv_ne_zero ht0 (congrArg Subtype.val this)
  let 𝔪 : HeightOneSpectrum (ringOfIntegersAtInfinity Fq K) := ⟨M, hM.isPrime, hM0⟩
  -- a generator `π` of `𝔪`, and `z = π⁻¹`: a pole at `𝔪` only, among the places at infinity
  obtain ⟨π, hπ⟩ := (IsPrincipalIdealRing.principal M).principal
  have hmemval (w : HeightOneSpectrum (ringOfIntegersAtInfinity Fq K)) (x : K) :
      x ∈ (HeightOneSpectrum.toFinitePlace K w).val ↔ w.valuation K x ≤ 1 := by
    rw [HeightOneSpectrum.coe_toFinitePlace,
      HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
      Valuation.mem_valuationSubring_iff]
  have hπM : π ∈ M := hπ ▸ Submodule.mem_span_singleton_self π
  have hπ0 : algebraMap (ringOfIntegersAtInfinity Fq K) K π ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h ↦ hM0 ?_
    rw [hπ, h, Submodule.span_singleton_eq_bot.2 rfl]
  set z : K := (algebraMap (ringOfIntegersAtInfinity Fq K) K π)⁻¹
  have hz₀ : 1 < 𝔪.valuation K z := by
    rw [map_inv₀, one_lt_inv₀ ((Valuation.pos_iff _).2 hπ0)]
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem 𝔪 π).2 hπM
  have hz (w : HeightOneSpectrum (ringOfIntegersAtInfinity Fq K)) (hw : w ≠ 𝔪) :
      w.valuation K z = 1 := by
    rw [map_inv₀, inv_eq_one, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    refine fun hπw ↦ hw (HeightOneSpectrum.ext (hM.eq_of_le w.isPrime.ne_top ?_).symm)
    rw [hπ, Submodule.span_le, Set.singleton_subset_iff]
    exact hπw
  -- pigeonhole in the finite group `K / (R + R∞)`: `z^{j+1} - z^{i+1} = r + s`, `i < j`
  have := finite_quotient_ringOfIntegers_sup_ringOfIntegersAtInfinity Fq K
  have key (i j : ℕ) (hlt : i < j) (heq : (QuotientAddGroup.mk (z ^ (i + 1)) : K ⧸
      ((ringOfIntegers Fq K).toSubring.toAddSubgroup ⊔
        (ringOfIntegersAtInfinity Fq K).toSubring.toAddSubgroup)) =
          QuotientAddGroup.mk (z ^ (j + 1))) :
      ∃ (v₀ : IsGlobalField.FinitePlace K) (g : K), g ∉ v₀.val ∧ ∀ w, w ≠ v₀ → g ∈ w.val := by
    obtain ⟨r, hr, s, hs, hrs⟩ := AddSubgroup.mem_sup.1 (QuotientAddGroup.eq.1 heq)
    refine ⟨HeightOneSpectrum.toFinitePlace K 𝔪, r, fun hr₀ ↦ ?_, fun w hw ↦ ?_⟩
    · have hs₀ := HeightOneSpectrum.algebraMap_mem_toFinitePlace K 𝔪 ⟨s, hs⟩
      have := add_mem hr₀ hs₀
      rw [show r + algebraMap (ringOfIntegersAtInfinity Fq K) K ⟨s, hs⟩ = r + s from rfl, hrs,
        hmemval, Valuation.map_add_eq_of_lt_right, map_pow] at this
      · exact not_le.2 (one_lt_pow₀ hz₀ (Nat.succ_ne_zero j)) this
      · rw [Valuation.map_neg, map_pow, map_pow]
        exact pow_lt_pow_right₀ hz₀ (Nat.succ_lt_succ hlt)
    · by_cases htw : t ∈ w.val
      · exact algebraMap_ringOfIntegers_mem_of_X_mem htw ⟨r, hr⟩
      obtain ⟨w', rfl⟩ := HeightOneSpectrum.exists_toFinitePlace_eq w
        (algebraMap_ringOfIntegersAtInfinity_mem_of_X_notMem htw)
      have hzw : z ∈ (HeightOneSpectrum.toFinitePlace K w').val :=
        (hmemval w' z).2 (hz w' fun h ↦ hw (h ▸ rfl)).le
      have hsw := HeightOneSpectrum.algebraMap_mem_toFinitePlace K w' ⟨s, hs⟩
      have hr' : r = -z ^ (i + 1) + z ^ (j + 1) - s := by rw [← hrs]; ring
      rw [hr']
      exact sub_mem (add_mem (neg_mem (pow_mem hzw _)) (pow_mem hzw _)) hsw
  obtain ⟨i, j, hij, hfij⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦
    (QuotientAddGroup.mk (z ^ (n + 1)) : K ⧸ ((ringOfIntegers Fq K).toSubring.toAddSubgroup ⊔
      (ringOfIntegersAtInfinity Fq K).toSubring.toAddSubgroup)))
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h hfij
  · exact key j i h hfij.symm

variable {K}

include Fq in
/-- A unit of a function field lying in every finite place has finite order: its powers lie in the
finite set of constants (`finite_setOf_forall_mem`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-units
theorem isOfFinOrder_of_forall_mem {x : Kˣ}
    (hx : ∀ v : IsGlobalField.FinitePlace K, (x : K) ∈ v.val) : IsOfFinOrder x := by
  by_contra h
  rw [← injective_pow_iff_not_isOfFinOrder] at h
  -- the powers of `x` would be infinitely many distinct elements of a finite set
  refine Set.infinite_range_of_injective (Units.val_injective.comp h) <|
    (finite_setOf_forall_mem Fq K).subset (Set.range_subset_iff.2 fun n v ↦ ?_)
  simp only [Function.comp_apply, Units.val_pow_eq_pow_val]
  exact pow_mem (hx v) n

include Fq in
/-- A function without zeros or poles outside one finite place `v` has none at `v` either: `x` or
`x⁻¹` lies in every finite place, so `x` has finite order (`isOfFinOrder_of_forall_mem`) and its
valuation at `v` is trivial. (Not in NSW; standard.) -/
-- blueprint: thm:ff-units
theorem valuationOfNeZero_eq_one_of_forall_ne {v : IsGlobalField.FinitePlace K} {x : Kˣ}
    (hx : ∀ w, w ≠ v → w.toHeightOneSpectrum.valuationOfNeZero x = 1) :
    v.toHeightOneSpectrum.valuationOfNeZero x = 1 := by
  -- `x` or `x⁻¹` lies in every finite place, so `x` has finite order
  have key (y : Kˣ) (hy : ∀ w, w ≠ v → w.toHeightOneSpectrum.valuationOfNeZero y = 1)
      (hyv : v.toHeightOneSpectrum.valuationOfNeZero y ≤ 1) :
      v.toHeightOneSpectrum.valuationOfNeZero y = 1 := by
    have hfin : IsOfFinOrder y := isOfFinOrder_of_forall_mem Fq fun w ↦ by
      rw [IsGlobalField.FinitePlace.mem_iff_valuationOfNeZero_le_one]
      by_cases hw : w = v
      · exact hw ▸ hyv
      · exact (hy w hw).le
    obtain ⟨n, hn, hyn⟩ := isOfFinOrder_iff_pow_eq_one.1
      ((v.toHeightOneSpectrum.valuationOfNeZero).isOfFinOrder hfin)
    rw [← toAdd_eq_zero, toAdd_pow, smul_eq_zero] at hyn
    exact toAdd_eq_zero.1 (hyn.resolve_left hn.ne')
  rcases le_total (v.toHeightOneSpectrum.valuationOfNeZero x) 1 with h | h
  · exact key x hx h
  · have := key x⁻¹ (fun w hw ↦ by rw [map_inv, hx w hw, inv_one]) (by rwa [map_inv, inv_le_one'])
    rwa [map_inv, inv_eq_one] at this

include Fq in
/-- For two finite places `v ≠ v'` of a function field there is a unit with a zero or pole at `v`
whose divisor is supported on `{v, v'}`. (Not in NSW; standard: a multiple of
`deg(v') v - deg(v) v'` is principal, `Pic⁰` being finite; here it comes from the finiteness of a
class group.) A function `g` with a pole at one place
`v₀` only (`exists_notMem_forall_ne_mem`), not a `p`-th power
(`IsGlobalField.FinitePlace.exists_notMem_forall_ne_mem_notMem_range_frobenius`), gives for every
`u ≠ v₀` a unit with divisor supported on `{u, v₀}`, with a pole at `v₀`
(`IsGlobalField.exists_valuationOfNeZero_of_forall_ne_mem`,
`valuationOfNeZero_eq_one_of_forall_ne`); two of them combine to cancel the pole at `v₀`. -/
-- blueprint: thm:ff-units
theorem exists_valuationOfNeZero_ne_one [IsGlobalField K] {v v' : IsGlobalField.FinitePlace K}
    (hvv' : v ≠ v') :
    ∃ f : Kˣ, v.toHeightOneSpectrum.valuationOfNeZero f ≠ 1 ∧
      ∀ w, w ≠ v → w ≠ v' → w.toHeightOneSpectrum.valuationOfNeZero f = 1 := by
  set p := ringChar Fq
  have : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc Fq) K).injective p
  let : Algebra (ZMod p) K := (ZMod.castHom dvd_rfl K).toAlgebra
  -- a place `v₀` and an element with a pole at `v₀` only which is not a `p`-th power
  obtain ⟨v₀, g, hg₀, hg⟩ := exists_notMem_forall_ne_mem Fq K
  obtain ⟨g, hg₀, hg, hgp⟩ :=
    IsGlobalField.FinitePlace.exists_notMem_forall_ne_mem_notMem_range_frobenius p hg₀ hg
  have hD {u : IsGlobalField.FinitePlace K} (hu : u ≠ v₀) :=
    IsGlobalField.exists_valuationOfNeZero_of_forall_ne_mem K p hg₀ hg hgp hu
  -- the elements so obtained have a pole at `v₀`
  have hD₀ {u : IsGlobalField.FinitePlace K} {a : Kˣ}
      (ha : u.toHeightOneSpectrum.valuationOfNeZero a ≠ 1)
      (ha' : ∀ w, w ≠ u → w ≠ v₀ → w.toHeightOneSpectrum.valuationOfNeZero a = 1) :
      v₀.toHeightOneSpectrum.valuationOfNeZero a ≠ 1 := fun h ↦ by
    refine ha (valuationOfNeZero_eq_one_of_forall_ne Fq fun w hw ↦ ?_)
    by_cases hw₀ : w = v₀
    · exact hw₀ ▸ h
    · exact ha' w hw hw₀
  by_cases h' : v' = v₀
  · subst h'
    exact hD hvv'
  by_cases h : v = v₀
  · subst h
    obtain ⟨a, ha, ha'⟩ := hD h'
    exact ⟨a, hD₀ ha ha', fun w hw hw' ↦ ha' w hw' hw⟩
  -- otherwise combine the elements for `v` and `v'` to cancel the pole at `v₀`
  obtain ⟨a, ha, ha'⟩ := hD h
  obtain ⟨b, hb, hb'⟩ := hD h'
  set α := Multiplicative.toAdd (v₀.toHeightOneSpectrum.valuationOfNeZero a)
  set β := Multiplicative.toAdd (v₀.toHeightOneSpectrum.valuationOfNeZero b)
  have hβ : β ≠ 0 := fun h0 ↦ hD₀ hb hb' (toAdd_eq_zero.1 h0)
  refine ⟨a ^ β * b ^ (-α), ?_, fun w hw hw' ↦ ?_⟩
  · rw [map_mul, map_zpow, map_zpow, hb' v hvv' h, one_zpow, mul_one, Ne, ← toAdd_eq_zero,
      toAdd_zpow, smul_eq_zero, not_or]
    exact ⟨hβ, fun h0 ↦ ha (toAdd_eq_zero.1 h0)⟩
  · by_cases hw₀ : w = v₀
    · subst hw₀
      rw [map_mul, map_zpow, map_zpow, ← toAdd_eq_zero, toAdd_mul, toAdd_zpow, toAdd_zpow,
        smul_eq_mul, smul_eq_mul]
      ring
    · rw [map_mul, map_zpow, map_zpow, ha' w hw hw₀, hb' w hw' hw₀, one_zpow, one_zpow, mul_one]

end

/-- **The `S`-unit theorem for function fields.** For a global function field `K` and a finite
nonempty set `S` of places, `K_Sˣ` is finitely generated of rank `#S - 1`. (NSW VIII §3 uses it;
proof not in NSW.)

All places are finite. Fix `v₁ ∈ S`. The valuations at the places of `S ∖ {v₁}` map `K_Sˣ` to
`ℤ^{S ∖ {v₁}}`; an element of the kernel has neither zero nor pole outside `v₁`, hence none at all
(`valuationOfNeZero_eq_one_of_forall_ne`), and is a constant: the kernel is finite
(`finite_setOf_forall_mem`). So `K_Sˣ` is finitely generated of rank `≤ #S - 1`. Conversely the
units with divisor supported on `{v, v₁}`, `v ∈ S ∖ {v₁}` (`exists_valuationOfNeZero_ne_one`), are
`S`-units whose images in `ℤ^{S ∖ {v₁}}` form a diagonal family with nonzero diagonal, so the
rank is `≥ #S - 1`. -/
-- blueprint: thm:ff-units
theorem rank_sUnits (Fq K : Type*) [Field Fq] [Finite Fq] [Field K] [Algebra Fq[X] K]
    [Algebra (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K] [FunctionField Fq K]
    [Algebra.IsSeparable (RatFunc Fq) K] [IsGlobalField K]
    (S : Finset (IsGlobalField.Place K)) (hS : S.Nonempty) :
    Group.FG (IsGlobalField.sUnits K S) ∧
      Module.finrank ℤ (Additive (IsGlobalField.sUnits K S)) = S.card - 1 := by
  classical
  -- a function field has no archimedean places: `S` consists of finite places
  set p := ringChar Fq
  have : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc Fq) K).injective p
  have := NumberField.InfinitePlace.isEmpty_of_charP K p
  -- the finite places in `S`: all of `S`
  let ι : IsGlobalField.FinitePlace K → IsGlobalField.Place K := Sum.inl
  obtain ⟨T, hT, hTS⟩ : ∃ T : Finset (IsGlobalField.FinitePlace K), T.card = S.card ∧
      ∀ v, v ∈ T ↔ Sum.inl v ∈ S := by
    refine ⟨S.preimage ι Sum.inl_injective.injOn, (Finset.card_preimage _ _ _).trans ?_,
      fun v ↦ Finset.mem_preimage⟩
    refine congrArg Finset.card (Finset.filter_true_of_mem ?_)
    rintro (v | w) -
    · exact ⟨v, rfl⟩
    · exact isEmptyElim w
  obtain ⟨v₁, hv₁⟩ : T.Nonempty := by
    obtain ⟨v | w, hv⟩ := hS
    · exact ⟨v, (hTS v).2 hv⟩
    · exact isEmptyElim w
  have hT' : (T.erase v₁).card = S.card - 1 := by
    rw [Finset.card_erase_of_mem hv₁, hT]
  have hmem (x : Kˣ) : x ∈ IsGlobalField.sUnits K S ↔ ∀ v : IsGlobalField.FinitePlace K,
      Sum.inl v ∉ (S : Set (IsGlobalField.Place K)) →
        v.toHeightOneSpectrum.valuationOfNeZero x = 1 := by
    simp only [IsGlobalField.sUnits, Subgroup.mem_iInf,
      IsGlobalField.FinitePlace.mem_unitGroup_iff_valuationOfNeZero_eq_one]
  -- the valuations at the places of `S` other than `v₁`
  let ψ : Additive (IsGlobalField.sUnits K S) →+ (T.erase v₁ → ℤ) :=
    { toFun := fun x v ↦ Multiplicative.toAdd (v.val.toHeightOneSpectrum.valuationOfNeZero
        ((Additive.toMul x : IsGlobalField.sUnits K S) : Kˣ))
      map_zero' := by
        ext v
        simp
      map_add' := fun x y ↦ by
        ext v
        simp [toMul_add, toAdd_mul] }
  have hψ (x : Additive (IsGlobalField.sUnits K S)) (v : T.erase v₁) :
      ψ x v = Multiplicative.toAdd (v.val.toHeightOneSpectrum.valuationOfNeZero
        ((Additive.toMul x : IsGlobalField.sUnits K S) : Kˣ)) :=
    rfl
  -- its kernel consists of constants, hence is finite
  have hker : Finite ψ.toIntLinearMap.ker := by
    have := (finite_setOf_forall_mem Fq K).to_subtype
    refine Finite.of_injective (β := {x : K | ∀ v : IsGlobalField.FinitePlace K, x ∈ v.val})
      (fun x ↦ ⟨(((Additive.toMul x.val : IsGlobalField.sUnits K S) : Kˣ) : K), fun w ↦ ?_⟩)
      fun x y hxy ↦ ?_
    · have hx := x.property
      rw [LinearMap.mem_ker] at hx
      have hw' (w : IsGlobalField.FinitePlace K) (hw : w ≠ v₁) :
          w.toHeightOneSpectrum.valuationOfNeZero
            ((Additive.toMul x.val : IsGlobalField.sUnits K S) : Kˣ) = 1 := by
        by_cases hwS : Sum.inl w ∈ S
        · have := congrFun hx ⟨w, Finset.mem_erase.2 ⟨hw, (hTS w).2 hwS⟩⟩
          rwa [AddMonoidHom.coe_toIntLinearMap, hψ, Pi.zero_apply, toAdd_eq_zero] at this
        · exact (hmem _).1 (Additive.toMul x.val).property w hwS
      rw [IsGlobalField.FinitePlace.mem_iff_valuationOfNeZero_le_one]
      by_cases hw : w = v₁
      · rw [hw]
        exact (valuationOfNeZero_eq_one_of_forall_ne Fq hw').le
      · exact (hw' w hw).le
    · have h := congrArg Subtype.val hxy
      exact Subtype.ext (Additive.toMul.injective (Subtype.ext (Units.val_injective h)))
  -- `K_Sˣ` is finitely generated
  have hfin : Module.Finite ℤ (Additive (IsGlobalField.sUnits K S)) := by
    rw [Module.finite_def]
    refine Submodule.fg_of_fg_map_of_fg_inf_ker ψ.toIntLinearMap (IsNoetherian.noetherian _) ?_
    rw [top_inf_eq, ← Module.Finite.iff_fg]
    exact Module.Finite.of_finite
  refine ⟨GroupFG.iff_add_fg.2 (Module.Finite.iff_addGroup_fg.1 hfin), le_antisymm ?_ ?_⟩
  · -- upper bound: `K_Sˣ` embeds in `ℤ^{S ∖ {v₁}}` modulo its finite torsion
    have hk : Module.finrank ℤ ψ.toIntLinearMap.ker = 0 :=
      Module.finrank_eq_zero_of_rank_eq_zero <| rank_eq_zero_iff.2 fun x ↦ by
        obtain ⟨n, hn, hnx⟩ := (isOfFinAddOrder_of_finite x).exists_nsmul_eq_zero
        exact ⟨n, by exact_mod_cast hn.ne', by rw [natCast_zsmul]; exact hnx⟩
    rw [← LinearMap.finrank_range_add_finrank_ker ψ.toIntLinearMap, hk, add_zero, ← hT']
    calc _ ≤ Module.finrank ℤ (T.erase v₁ → ℤ) := Submodule.finrank_le _
      _ = (T.erase v₁).card := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  · -- lower bound: for `v ∈ S ∖ {v₁}` an `S`-unit with divisor supported on `{v, v₁}`
    have hf (v : T.erase v₁) := exists_valuationOfNeZero_ne_one Fq
      (Finset.ne_of_mem_erase v.property)
    choose f hfv hfw using hf
    have hfS (v : T.erase v₁) : f v ∈ IsGlobalField.sUnits K S :=
      (hmem _).2 fun w hw ↦ hfw v w
        (fun h ↦ hw (h ▸ (hTS _).1 (Finset.mem_of_mem_erase v.property)))
        (fun h ↦ hw (h ▸ (hTS _).1 hv₁))
    have hli : LinearIndependent ℤ (ψ.toIntLinearMap ∘
        fun v ↦ Additive.ofMul (⟨f v, hfS v⟩ : IsGlobalField.sUnits K S)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have := congrFun hg i
      rw [Finset.sum_apply, Finset.sum_eq_single i] at this
      · simp only [Function.comp_apply, Pi.smul_apply, AddMonoidHom.coe_toIntLinearMap, hψ,
          toMul_ofMul, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
        exact this.resolve_right fun h0 ↦ hfv i (toAdd_eq_zero.1 h0)
      · intro j _ hji
        simp only [Function.comp_apply, Pi.smul_apply, AddMonoidHom.coe_toIntLinearMap, hψ,
          toMul_ofMul, smul_eq_mul]
        rw [hfw j i.val (fun h ↦ hji (Subtype.ext h).symm) (Finset.ne_of_mem_erase i.property),
          toAdd_one, mul_zero]
      · simp
    rw [hT'.symm]
    simpa using (hli.of_comp _).fintype_card_le_finrank

end FunctionField

/-- In a Dedekind domain with finite class group, some nonzero element lies in a given height-one
prime `𝔭` and in no other height-one prime: a generator of the principal ideal `𝔭 ^ h`, `h` the
class number (`pow_card_eq_one'` in the class group). (Not in NSW; standard.) -/
-- blueprint: thm:s-unit-theorem
theorem IsDedekindDomain.HeightOneSpectrum.exists_ne_zero_forall_mem_iff_eq {R : Type*}
    [CommRing R] [IsDedekindDomain R] [Finite (ClassGroup R)] (𝔭 : HeightOneSpectrum R) :
    ∃ a : R, a ≠ 0 ∧ ∀ 𝔮 : HeightOneSpectrum R, a ∈ 𝔮.asIdeal ↔ 𝔮 = 𝔭 := by
  -- `𝔭 ^ h = (a)` is principal, `h` the class number
  have h𝔭 : 𝔭.asIdeal ∈ nonZeroDivisors (Ideal R) := mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot
  have hn : Nat.card (ClassGroup R) ≠ 0 := Nat.card_pos.ne'
  have hprinc : (𝔭.asIdeal ^ Nat.card (ClassGroup R)).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem h𝔭 _)]
    have h1 := pow_card_eq_one' (x := ClassGroup.mk0 ⟨𝔭.asIdeal, h𝔭⟩)
    rwa [← map_pow] at h1
  obtain ⟨a, ha⟩ := hprinc.principal
  refine ⟨a, ?_, fun 𝔮 ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rintro rfl
    rw [Submodule.span_singleton_eq_bot.2 rfl] at ha
    exact 𝔭.ne_bot ((pow_eq_zero_iff hn).1 ha)
  · -- a height-one prime containing `a` contains `𝔭 ^ h`, hence `𝔭`, and `𝔭` is maximal
    have hle : 𝔭.asIdeal ^ Nat.card (ClassGroup R) ≤ 𝔮.asIdeal := by
      rw [ha, Submodule.span_le, Set.singleton_subset_iff]
      exact h
    exact (HeightOneSpectrum.ext
      (𝔭.isMaximal.eq_of_le 𝔮.isPrime.ne_top (𝔮.isPrime.le_of_pow_le hle))).symm
  · subst h
    exact Ideal.pow_le_self hn (ha ▸ Submodule.mem_span_singleton_self a)

namespace NumberField

/-- **The `S`-unit theorem for number fields.** For a number field `K` and a finite set `S` of
places containing the infinite places, `K_Sˣ` is finitely generated of rank `#S - 1`. (NSW VIII §3
uses it; proof not in NSW. A stated Mathlib TODO in `SInteger.lean`; upstream suggestion S8.)

The valuations at the finite places of `S` map `K_Sˣ` to `ℤ^{S_f}`. The kernel is `(𝓞 K)ˣ`: an
element of `K` lying in every finite place lies in every localisation of `𝓞 K`, hence in `𝓞 K`
(`HeightOneSpectrum.mem_integers_of_valuation_le_one`), and conversely every finite place contains
`𝓞 K` (`RingOfIntegers.algebraMap_mem_valuationSubring`); by Dirichlet's unit theorem it is finitely
generated of rank `r₁ + r₂ - 1 = #S_∞ - 1` (`NumberField.Units.finrank_eq`). The image is finitely
generated and has full rank `#S_f`: for `v ∈ S_f`, a generator of the principal ideal `𝔭_v ^ h`, `h`
the class number, is an `S`-unit with a zero at `v` and no other zero or pole
(`HeightOneSpectrum.exists_ne_zero_forall_mem_iff_eq`), and these form a diagonal family with
nonzero diagonal. So the rank is `(#S_∞ - 1) + #S_f = #S - 1`. -/
-- blueprint: thm:s-unit-theorem
theorem rank_sUnits (K : Type*) [Field K] [NumberField K] (S : Finset (IsGlobalField.Place K))
    (hS : IsGlobalField.infinitePlaces K ⊆ S) :
    Group.FG (IsGlobalField.sUnits K S) ∧
      Module.finrank ℤ (Additive (IsGlobalField.sUnits K S)) = S.card - 1 := by
  classical
  -- the finite places in `S`; `S` contains every infinite place
  set T : Finset (IsGlobalField.FinitePlace K) := S.preimage Sum.inl Sum.inl_injective.injOn
  have hTS (v : IsGlobalField.FinitePlace K) : v ∈ T ↔ Sum.inl v ∈ S := Finset.mem_preimage
  have hcard : S.card = T.card + Fintype.card (InfinitePlace K) := by
    rw [← Finset.card_univ, ← Finset.card_disjSum]
    refine congrArg Finset.card (Finset.ext fun v ↦ ?_)
    rcases v with v | w
    · exact (hTS v).symm.trans Finset.inl_mem_disjSum.symm
    · exact iff_of_true (hS ⟨w, rfl⟩) (Finset.inr_mem_disjSum.2 (Finset.mem_univ w))
  have hmem (x : Kˣ) : x ∈ IsGlobalField.sUnits K S ↔ ∀ v : IsGlobalField.FinitePlace K,
      Sum.inl v ∉ (S : Set (IsGlobalField.Place K)) →
        v.toHeightOneSpectrum.valuationOfNeZero x = 1 := by
    simp only [IsGlobalField.sUnits, Subgroup.mem_iInf,
      IsGlobalField.FinitePlace.mem_unitGroup_iff_valuationOfNeZero_eq_one]
  -- the units of `𝓞 K` have neither zeros nor poles: they are `S`-units
  have hunit (u : (𝓞 K)ˣ) (v : IsGlobalField.FinitePlace K) :
      v.toHeightOneSpectrum.valuationOfNeZero (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) =
        1 := by
    rw [← IsGlobalField.FinitePlace.mem_unitGroup_iff_valuationOfNeZero_eq_one,
      ValuationSubring.mem_unitGroup_iff_mem_and_inv_mem, ← map_inv, Units.coe_map,
      Units.coe_map]
    exact ⟨RingOfIntegers.algebraMap_mem_valuationSubring _ _,
      RingOfIntegers.algebraMap_mem_valuationSubring _ _⟩
  let φ : Additive (𝓞 K)ˣ →+ Additive (IsGlobalField.sUnits K S) := MonoidHom.toAdditive
    ((Units.map (algebraMap (𝓞 K) K).toMonoidHom).codRestrict _
      fun u ↦ (hmem _).2 fun v _ ↦ hunit u v)
  have hφ (u : Additive (𝓞 K)ˣ) :
      (((Additive.toMul (φ u) : IsGlobalField.sUnits K S) : Kˣ) : K) =
        algebraMap (𝓞 K) K ((Additive.toMul u : (𝓞 K)ˣ) : 𝓞 K) :=
    rfl
  have hφinj : Function.Injective φ := fun u u' h ↦ by
    have h' := congrArg (fun x ↦ (((Additive.toMul x : IsGlobalField.sUnits K S) : Kˣ) : K)) h
    simp only [hφ] at h'
    exact Additive.toMul.injective (Units.ext (IsFractionRing.injective (𝓞 K) K h'))
  -- the valuations at the finite places of `S`
  let ψ : Additive (IsGlobalField.sUnits K S) →+ (T → ℤ) :=
    { toFun := fun x v ↦ Multiplicative.toAdd (v.val.toHeightOneSpectrum.valuationOfNeZero
        ((Additive.toMul x : IsGlobalField.sUnits K S) : Kˣ))
      map_zero' := by
        ext v
        simp
      map_add' := fun x y ↦ by
        ext v
        simp [toMul_add, toAdd_mul] }
  have hψ (x : Additive (IsGlobalField.sUnits K S)) (v : T) :
      ψ x v = Multiplicative.toAdd (v.val.toHeightOneSpectrum.valuationOfNeZero
        ((Additive.toMul x : IsGlobalField.sUnits K S) : Kˣ)) :=
    rfl
  -- an element of `K` lying in every finite place is an integer
  have hint (z : K) (hz : ∀ v : IsGlobalField.FinitePlace K, z ∈ v.val) :
      ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = z :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K z fun 𝔮 ↦ by
      have := hz (HeightOneSpectrum.toFinitePlace K 𝔮)
      rwa [HeightOneSpectrum.coe_toFinitePlace,
        HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
        Valuation.mem_valuationSubring_iff] at this
  -- the kernel of `ψ` is `(𝓞 K)ˣ`
  have hker : LinearMap.ker ψ.toIntLinearMap = LinearMap.range φ.toIntLinearMap := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · rw [LinearMap.mem_ker] at hx
      set y := ((Additive.toMul x : IsGlobalField.sUnits K S) : Kˣ)
      have hy (v : IsGlobalField.FinitePlace K) : y ∈ v.val.unitGroup := by
        rw [IsGlobalField.FinitePlace.mem_unitGroup_iff_valuationOfNeZero_eq_one]
        by_cases hvS : Sum.inl v ∈ S
        · have := congrFun hx ⟨v, (hTS v).2 hvS⟩
          rwa [AddMonoidHom.coe_toIntLinearMap, hψ, Pi.zero_apply, toAdd_eq_zero] at this
        · exact (hmem _).1 (Additive.toMul x).property v hvS
      -- `y` and `y⁻¹` are integers, so `y` is a unit of `𝓞 K`
      obtain ⟨a, ha⟩ := hint y fun v ↦
        ((ValuationSubring.mem_unitGroup_iff_mem_and_inv_mem _ _).1 (hy v)).1
      obtain ⟨b, hb⟩ := hint ((y⁻¹ : Kˣ) : K) fun v ↦
        ((ValuationSubring.mem_unitGroup_iff_mem_and_inv_mem _ _).1 (hy v)).2
      have hab : a * b = 1 := IsFractionRing.injective (𝓞 K) K (by
        rw [map_mul, ha, hb, Units.mul_inv, map_one])
      refine ⟨Additive.ofMul ⟨a, b, hab, mul_comm b a ▸ hab⟩, ?_⟩
      exact Additive.toMul.injective (Subtype.ext (Units.ext ((hφ _).trans ha)))
    · rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_ker]
      ext v
      rw [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_toIntLinearMap, hψ, Pi.zero_apply,
        toAdd_eq_zero]
      exact hunit _ _
  -- `K_Sˣ` is finitely generated: so are the kernel `(𝓞 K)ˣ` and the image of `ψ`
  have hfin : Module.Finite ℤ (Additive (IsGlobalField.sUnits K S)) := by
    rw [Module.finite_def]
    refine Submodule.fg_of_fg_map_of_fg_inf_ker ψ.toIntLinearMap (IsNoetherian.noetherian _) ?_
    rw [top_inf_eq, hker, LinearMap.range_eq_map]
    exact (Module.finite_def.1 inferInstance).map _
  refine ⟨GroupFG.iff_add_fg.2 (Module.Finite.iff_addGroup_fg.1 hfin), ?_⟩
  -- the rank of the kernel is that of `(𝓞 K)ˣ`, the Dirichlet rank
  have hk : Module.finrank ℤ (LinearMap.ker ψ.toIntLinearMap) = Units.rank K := by
    rw [hker, LinearMap.finrank_range_of_inj hφinj, Units.finrank_eq]
  -- the image of `ψ` has full rank `#T`: for `v ∈ T`, an `S`-unit with a zero at `v` only
  have hr : Module.finrank ℤ (LinearMap.range ψ.toIntLinearMap) = T.card := by
    refine le_antisymm ?_ ?_
    · calc _ ≤ Module.finrank ℤ (T → ℤ) := Submodule.finrank_le _
        _ = T.card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have hf (v : T) : ∃ a : Kˣ, v.val.toHeightOneSpectrum.valuationOfNeZero a ≠ 1 ∧
        ∀ w : IsGlobalField.FinitePlace K, w ≠ v.val →
          w.toHeightOneSpectrum.valuationOfNeZero a = 1 := by
      obtain ⟨𝔭, h𝔭⟩ := (finitePlaceEquiv K).surjective v.val
      obtain ⟨a, ha0, ha⟩ := 𝔭.exists_ne_zero_forall_mem_iff_eq
      have ha0' : algebraMap (𝓞 K) K a ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha0
      have hval (𝔮 : HeightOneSpectrum (𝓞 K)) :
          ((HeightOneSpectrum.toFinitePlace K 𝔮).toHeightOneSpectrum.valuationOfNeZero
            (Units.mk0 _ ha0') : ℤᵐ⁰) = 𝔮.intValuation a := by
        rw [HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0,
          HeightOneSpectrum.valuation_toHeightOneSpectrum_toFinitePlace,
          HeightOneSpectrum.valuation_of_algebraMap]
      refine ⟨Units.mk0 _ ha0', ?_, fun w hw ↦ ?_⟩
      · rw [← h𝔭, finitePlaceEquiv_apply, Ne, ← WithZero.coe_inj, hval, WithZero.coe_one,
          HeightOneSpectrum.intValuation_eq_one_iff, not_not, ha]
      · obtain ⟨𝔮, rfl⟩ := (finitePlaceEquiv K).surjective w
        rw [finitePlaceEquiv_apply, ← WithZero.coe_inj, hval, WithZero.coe_one,
          HeightOneSpectrum.intValuation_eq_one_iff, ha]
        exact fun h ↦ hw (h ▸ h𝔭)
    choose f hfv hfw using hf
    have hfS (v : T) : f v ∈ IsGlobalField.sUnits K S :=
      (hmem _).2 fun w hw ↦ hfw v w fun h ↦ hw (h ▸ (hTS _).1 v.property)
    -- their images form a diagonal family with nonzero diagonal
    have hli : LinearIndependent ℤ (fun v : T ↦ (⟨ψ (Additive.ofMul ⟨f v, hfS v⟩),
        LinearMap.mem_range_self ψ.toIntLinearMap _⟩ : LinearMap.range ψ.toIntLinearMap)) := by
      refine LinearIndependent.of_comp (LinearMap.range ψ.toIntLinearMap).subtype ?_
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have := congrFun hg i
      rw [Finset.sum_apply, Finset.sum_eq_single i] at this
      · simp only [Function.comp_apply, Submodule.subtype_apply, Pi.smul_apply, hψ,
          toMul_ofMul, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
        exact this.resolve_right fun h0 ↦ hfv i (toAdd_eq_zero.1 h0)
      · intro j _ hji
        simp only [Function.comp_apply, Submodule.subtype_apply, Pi.smul_apply, hψ,
          toMul_ofMul, smul_eq_mul]
        rw [hfw j i.val (fun h ↦ hji (Subtype.ext h).symm), toAdd_one, mul_zero]
      · simp
    simpa using hli.fintype_card_le_finrank
  -- rank–nullity: `#T + (#S_∞ - 1) = #S - 1`
  rw [← LinearMap.finrank_range_add_finrank_ker ψ.toIntLinearMap, hk, hr, hcard, Units.rank]
  have := Fintype.card_pos (α := InfinitePlace K)
  omega

end NumberField

namespace IsGlobalField

variable (K : Type*) [Field K] [IsGlobalField K]

/-- **The `S`-unit theorem**, finite generation: for a finite nonempty set `S ⊇ S_∞` of places of a
global field, `K_Sˣ` is finitely generated. (NSW VIII §3 uses it; proof not in NSW.) For a number
field this is `NumberField.rank_sUnits`; a global field of characteristic `p` has a separable
presentation over `𝔽_p(t)` (`exists_isSeparable_functionField`), for which it is
`FunctionField.rank_sUnits` (here `S_∞ = ∅` and `S ≠ ∅` is needed). -/
-- blueprint: thm:s-unit-theorem
theorem sUnits_fg (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S) (hS₂ : S.Nonempty) :
    Group.FG (sUnits K S) := by
  obtain _ | ⟨p, _, alg, hfin⟩ := IsGlobalField.out (K := K)
  · exact (NumberField.rank_sUnits K S hS₁).1
  -- function fields: a separable presentation over `𝔽_p(t)`
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) K).injective p
  clear hfin alg
  obtain ⟨_, _, _⟩ := exists_isSeparable_functionField K p
  let : Algebra (ZMod p)[X] K :=
    ((algebraMap (RatFunc (ZMod p)) K).comp (algebraMap (ZMod p)[X] _)).toAlgebra
  have : IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) K := .of_algebraMap_eq fun _ ↦ rfl
  exact (FunctionField.rank_sUnits (ZMod p) K S hS₂).1

/-- **The `S`-unit theorem**, rank: for a finite nonempty set `S ⊇ S_∞` of places of a global
field, `K_Sˣ` has rank `#S - 1`, the rank of its free part (its torsion, the roots of unity of `K`,
is not part of this statement). (NSW VIII §3 uses it; proof not in NSW.) For a number field this is
`NumberField.rank_sUnits`; a global field of characteristic `p` has a separable presentation over
`𝔽_p(t)` (`exists_isSeparable_functionField`), for which it is `FunctionField.rank_sUnits` (here
`S_∞ = ∅` and `S ≠ ∅` is needed). -/
-- blueprint: thm:s-unit-theorem
theorem rank_sUnits (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S) (hS₂ : S.Nonempty) :
    Module.finrank ℤ (Additive (sUnits K S)) = S.card - 1 := by
  obtain _ | ⟨p, _, alg, hfin⟩ := IsGlobalField.out (K := K)
  · exact (NumberField.rank_sUnits K S hS₁).2
  -- function fields: a separable presentation over `𝔽_p(t)`
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) K).injective p
  clear hfin alg
  obtain ⟨_, _, _⟩ := exists_isSeparable_functionField K p
  let : Algebra (ZMod p)[X] K :=
    ((algebraMap (RatFunc (ZMod p)) K).comp (algebraMap (ZMod p)[X] _)).toAlgebra
  have : IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) K := .of_algebraMap_eq fun _ ↦ rfl
  exact (FunctionField.rank_sUnits (ZMod p) K S hS₂).2

end IsGlobalField
