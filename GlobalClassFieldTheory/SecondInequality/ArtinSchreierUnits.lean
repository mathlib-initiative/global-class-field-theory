/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.SecondInequality.Chevalley
public import GlobalClassFieldTheory.SecondInequality.ArtinSchreierReciprocity

/-!
# `p`-th powers of `S`-units in characteristic `p`

Let `K` be a global field of characteristic `p`, `S ⊇ S_∞` a finite nonempty set of places and
`v₁` a finite place. There is a precision `N` such that every `S`-unit which lies in
`U_{v₁}^{(N)} K_{v₁}ˣᵖ` is the `p`-th power of an `S`-unit. This is the step (Δ) of the
Artin–Schreier case of the second inequality: it identifies the global elements of the subgroup
of `J_{K,S}` used in the count with the `p`-th powers of the `S`-units.

## Main statements

* `IsGlobalField.exists_eq_sum_pow_mul_pow`: a `p`-basis of a global field of characteristic `p`:
  if `t` is not a `p`-th power, every `z ∈ K` is `∑_{i < p} cᵢᵖ tⁱ`.
* `IsGlobalField.FinitePlace.exists_pow_eq_of_forall_mem_higherUnitGroup_sup`: an element of `Kˣ`
  lying in `U_v^{(k)} K_vˣᵖ` for every `k` is a `p`-th power in `K`.
* `IsGlobalField.index_range_powMonoidHom_sUnits_of_charP`: `[K_Sˣ : K_Sˣᵖ] = p ^ (#S - 1)`.
* `IsGlobalField.exists_mem_map_powMonoidHom_of_mem_higherUnitGroup_sup`: the step (Δ).

## Implementation notes

This file formalises Step 5 (Δ) of the node `thm:second-inequality-artin-schreier` of blueprint
chapter `chap:second-inequality`. In characteristic `p` the subgroup `K_vˣᵖ` is not open, so
`U_v^{(k)} K_vˣᵖ` decreases with `k` without ever reaching `K_vˣᵖ`; the argument is global and
uses one place `v`. With `π ∈ K` a uniformiser at `v`, `K = Kᵖ(π)` (`K` is finite separable over a
rational subfield `𝔽_p(x)`, so `K / Kᵖ(x)` is separable and purely inseparable, `K = Kᵖ(x)`, and
`[K : Kᵖ] = p`), so `z = ∑_{i < p} cᵢᵖ πⁱ`. If `z = u wᵖ` with `u ∈ U_v^{(k)}`, then
`z - wᵖ = (c₀ - w)ᵖ + ∑_{i ≥ 1} cᵢᵖ πⁱ`, a sum of terms whose valuations are pairwise distinct
(their additive valuations are distinct mod `p`), so each term has valuation at most
`v(z - wᵖ) ≤ v(π)ᵏ v(z)`, which forces `cᵢ = 0` for `i ≥ 1` once `k` is large. As
`K_Sˣ / K_Sˣᵖ` is finite (the `S`-unit theorem), one precision `N` works for all `S`-units.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.1); the proof
  is not in NSW

## Tags

`p`-basis, `S`-units, Artin–Schreier, function field
-/

@[expose] public section

open Polynomial IntermediateField ValuativeRel IsDedekindDomain

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The higher unit groups decrease: `U_K^{(n)} ≤ U_K^{(m)}` for `m ≤ n` (local-cft's
`LocalField.higherUnitGroup_succ_le`, iterated). (Not in NSW; bookkeeping for local-cft's
`LocalField.higherUnitGroup`, the twin of `LocalField.poleSubgroup_mono`.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem higherUnitGroup_antitone : Antitone (higherUnitGroup K) :=
  antitone_nat_of_succ_le (higherUnitGroup_succ_le K)

/-- **Terms `uᵖ tⁱ`, `i < p`, have distinct valuations**: if `p` does not divide the valuation of
`t ∈ Kˣ`, two nonzero terms `uᵢᵖ tⁱ`, `u_{i'}ᵖ t^{i'}` with `i, i' < p` of the same valuation
have `i = i'`, as their additive valuations are `p v(uᵢ) + i v(t)` and `p v(u_{i'}) + i' v(t)`.
(Not in NSW; the valuation step of the `p`-basis argument in the Artin–Schreier case of NSW
(8.1.1).) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem eq_of_valuation_pow_mul_pow_eq (p : ℕ) [Fact p.Prime] {t : Kˣ}
    (ht : ¬ (p : ℤ) ∣ addVal K (Additive.ofMul t)) {u : ℕ → K} {i i' : ℕ} (hi : i < p)
    (hi' : i' < p) (hu : u i ≠ 0) (hu' : u i' ≠ 0)
    (h : valuation K (u i ^ p * (t : K) ^ i) = valuation K (u i' ^ p * (t : K) ^ i')) :
    i = i' := by
  have hp := (Fact.out : p.Prime)
  set γ := valuation K (uniformizerUnit K : K)
  have hγ0 : 0 < γ := valuation_uniformizerUnit_pos K
  have hγ1 : γ < 1 := valuation_uniformizerUnit_lt_one K
  have hval (y : Kˣ) : valuation K (y : K) = γ ^ addVal K (Additive.ofMul y) :=
    valuation_eq_zpow_addVal K y
  have key (n : ℕ) (y : K) (hy : y ≠ 0) : valuation K (y ^ p * (t : K) ^ n) =
      γ ^ ((p : ℤ) * addVal K (Additive.ofMul (Units.mk0 y hy)) +
        n * addVal K (Additive.ofMul t)) := by
    have : y ^ p * (t : K) ^ n = ((Units.mk0 y hy ^ p * t ^ n : Kˣ) : K) := by simp
    rw [this, hval, ofMul_mul, ofMul_pow, ofMul_pow, map_add, map_nsmul, map_nsmul, nsmul_eq_mul,
      nsmul_eq_mul]
  rw [key i (u i) hu, key i' (u i') hu'] at h
  have h' := zpow_right_injective₀ hγ0 hγ1.ne h
  -- `p ∣ (i - i') v(t)`, so `p ∣ i - i'`
  have hdvd : (p : ℤ) ∣ ((i : ℤ) - i') * addVal K (Additive.ofMul t) :=
    ⟨addVal K (Additive.ofMul (Units.mk0 (u i') hu')) -
      addVal K (Additive.ofMul (Units.mk0 (u i) hu)), by linear_combination h'⟩
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with h1 | h1
  · have : ((i : ℤ) - i') = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by
      rw [abs_lt]; constructor <;> omega)
    omega
  · exact absurd h1 ht

/-- **The valuation of `∑_{i < p} uᵢᵖ tⁱ` is the largest one of its terms**: if `p` does not divide
the valuation of `t ∈ Kˣ`, every term `u_jᵖ tʲ`, `j < p`, has valuation at most that of the sum
(the nonzero terms have distinct valuations, `LocalField.eq_of_valuation_pow_mul_pow_eq`, so the
largest one is the valuation of the sum, `Valuation.map_sum_eq_of_lt`). (Not in NSW; the
valuation step of the `p`-basis argument in the Artin–Schreier case of NSW (8.1.1).) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem valuation_pow_mul_pow_le_valuation_sum (p : ℕ) [Fact p.Prime] {t : Kˣ}
    (ht : ¬ (p : ℤ) ∣ addVal K (Additive.ofMul t)) (u : ℕ → K) {j : ℕ} (hj : j < p) :
    valuation K (u j ^ p * (t : K) ^ j) ≤
      valuation K (∑ i ∈ Finset.range p, u i ^ p * (t : K) ^ i) := by
  classical
  set g := fun i ↦ valuation K (u i ^ p * (t : K) ^ i)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.range p) g
    ⟨j, Finset.mem_range.2 hj⟩
  rcases eq_or_ne (g i₀) 0 with h0 | h0
  · exact (hmax j (Finset.mem_range.2 hj)).trans (h0.trans_le zero_le)
  have hu₀ : u i₀ ≠ 0 := fun h ↦ h0 (by simp [g, h, zero_pow (Fact.out : p.Prime).ne_zero])
  rw [Valuation.map_sum_eq_of_lt _ hi₀ fun i hi ↦ ?_]
  · exact hmax j (Finset.mem_range.2 hj)
  obtain ⟨hi, hne⟩ := Finset.mem_sdiff.1 hi
  rw [Finset.mem_singleton] at hne
  refine lt_of_le_of_ne (hmax i hi) fun heq ↦ hne ?_
  have hui : u i ≠ 0 := fun h ↦ h0 (by
    simp only [g]; rw [← heq]; simp [h, zero_pow (Fact.out : p.Prime).ne_zero])
  exact eq_of_valuation_pow_mul_pow_eq K p ht (Finset.mem_range.1 hi) (Finset.mem_range.1 hi₀)
    hui hu₀ heq

end LocalField

namespace IsGlobalField

variable {K : Type} [Field K]

/-- **A `p`-basis of a global field of characteristic `p`**: if `t ∈ K` is not a `p`-th power,
every `z ∈ K` is `∑_{i < p} cᵢᵖ tⁱ`, i.e. `K = Kᵖ(t)` and `[K : Kᵖ] = p`. With `k = Kᵖ` and `x` the
image of the variable of a rational subfield `𝔽_p(x)` over which `K` is finite separable
(`IsGlobalField.exists_isSeparable_functionField`), `𝔽_p(x) ⊆ k(x)`, so `K / k(x)` is separable,
and it is purely inseparable (`yᵖ ∈ k`): `K = k(x)` has degree at most `p` over `k`; and
`Xᵖ - tᵖ` is irreducible over `k` (`t ∉ k`), so `k(t)` has degree `p`, `K = k(t)`, and the power
basis of `k(t)` gives the coefficients. (Not in NSW; standard. The `p`-basis step (Δ) of the
Artin–Schreier case of NSW (8.1.1).) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem exists_eq_sum_pow_mul_pow [IsGlobalField K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {t : K} (ht : ∀ y : K, y ^ p ≠ t) (z : K) :
    ∃ c : ℕ → K, z = ∑ i ∈ Finset.range p, c i ^ p * t ^ i := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨_, _, _⟩ := exists_isSeparable_functionField K p
  set F := RatFunc (ZMod p)
  set k : Subfield K := (frobenius K p).fieldRange
  have hk {y : K} : y ∈ k ↔ ∃ d : K, d ^ p = y := by
    simp [k, RingHom.mem_fieldRange, frobenius_def]
  have hpow (y : K) : y ^ p ∈ k := hk.2 ⟨y, rfl⟩
  -- `y` is a root of `Xᵖ - yᵖ ∈ k[X]`
  have hmonic (y : K) : (X ^ p - C ⟨y ^ p, hpow y⟩ : k[X]).Monic := monic_X_pow_sub_C _ hp.ne_zero
  have heval (y : K) : aeval y (X ^ p - C ⟨y ^ p, hpow y⟩ : k[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.2 rfl
  have hint (y : K) : IsIntegral k y := ⟨_, hmonic y, heval y⟩
  obtain ⟨x, hxdef⟩ : ∃ x : K, algebraMap F K RatFunc.X = x := ⟨_, rfl⟩
  -- the image of `F = 𝔽_p(X)` lies in `k⟮x⟯`
  set ψ : (ZMod p)[X] →+* K := (algebraMap F K).comp (algebraMap (ZMod p)[X] F)
  have hψC (c : ZMod p) : ψ (C c) ∈ k := by
    have h : ψ (C c) = ψ (C c) ^ p := by rw [← map_pow, ← map_pow, ZMod.pow_card]
    rw [h]
    exact hpow _
  have hψX : ψ X = x := (congrArg (algebraMap F K) RatFunc.algebraMap_X).trans hxdef
  have hψ (P : (ZMod p)[X]) : ψ P ∈ k⟮x⟯ := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hψX]
      exact mul_mem (IntermediateField.algebraMap_mem _ (⟨_, hψC c⟩ : k))
        (pow_mem (mem_adjoin_simple_self _ x) n)
  have hFx (f : F) : algebraMap F K f ∈ k⟮x⟯ := by
    induction f using RatFunc.induction_on with
    | f P Q _ =>
      rw [map_div₀]
      exact div_mem (hψ P) (hψ Q)
  -- `K / k⟮x⟯` is separable (`K / F` is) and purely inseparable (`yᵖ ∈ k`), so `K = k⟮x⟯`
  set M : IntermediateField F K := Subfield.toIntermediateField (k⟮x⟯.toSubfield) hFx
  have : Algebra.IsSeparable M K := Algebra.isSeparable_tower_top_of_isSeparable F M K
  have : IsPurelyInseparable M K := (isPurelyInseparable_iff_pow_mem M p).2 fun y ↦
    ⟨1, ⟨⟨y ^ p, IntermediateField.algebraMap_mem _ (⟨_, hpow y⟩ : k)⟩, by simp⟩⟩
  have hxtop : k⟮x⟯ = ⊤ := eq_top_iff.2 fun y _ ↦ by
    obtain ⟨m, hm⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable M K y
    rw [← hm]
    exact m.property
  -- `[K : k] ≤ p`
  have : FiniteDimensional k K := by
    have := IntermediateField.adjoin.finiteDimensional (hint x)
    exact Module.Finite.equiv ((IntermediateField.equivOfEq hxtop).trans
      IntermediateField.topEquiv).toLinearEquiv
  have hKp : Module.finrank k (⊤ : IntermediateField k K) ≤ p := by
    rw [← hxtop, IntermediateField.adjoin.finrank (hint x)]
    have h1 := minpoly.min k x (hmonic x) (heval x)
    have h2 := natDegree_le_natDegree h1
    rwa [natDegree_X_pow_sub_C] at h2
  -- `[k⟮t⟯ : k] = p`: `Xᵖ - tᵖ` is irreducible over `k`, as `t ∉ k`
  have hirr : Irreducible (X ^ p - C ⟨t ^ p, hpow t⟩ : k[X]) := by
    refine irreducible_X_pow_sub_C_of_prime hp fun b hb ↦ ?_
    obtain ⟨d, hd⟩ := hk.1 b.property
    have hbt : (b : K) = t := frobenius_inj K p (by
      simpa [frobenius_def] using congrArg Subtype.val hb)
    exact ht d (hd.trans hbt)
  have hmin : minpoly k t = X ^ p - C ⟨t ^ p, hpow t⟩ :=
    (minpoly.eq_of_irreducible_of_monic hirr (heval t) (hmonic t)).symm
  have hdeg : (minpoly k t).natDegree = p := by rw [hmin, natDegree_X_pow_sub_C]
  have httop : k⟮t⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_le le_top (by
    rw [IntermediateField.adjoin.finrank (hint t), hdeg]
    exact hKp)
  -- `z = ∑_{i < p} cᵢ tⁱ` with `cᵢ ∈ k`, in the power basis of `k⟮t⟯`
  set pb := IntermediateField.adjoin.powerBasis (hint t)
  have hdim : pb.dim = p := by rw [IntermediateField.adjoin.powerBasis_dim, hdeg]
  set z' : k⟮t⟯ := ⟨z, by rw [httop]; trivial⟩
  have hz := congrArg Subtype.val (pb.basis.sum_repr z')
  rw [PowerBasis.coe_basis, IntermediateField.adjoin.powerBasis_gen] at hz
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at hz
  choose d hd using fun i : Fin pb.dim ↦ hk.1 (pb.basis.repr z' i).property
  refine ⟨fun i ↦ if h : i < pb.dim then d ⟨i, h⟩ else 0, ?_⟩
  rw [show Finset.range p = Finset.range pb.dim by rw [hdim],
    ← Fin.sum_univ_eq_sum_range (fun i ↦ (if h : i < pb.dim then d ⟨i, h⟩ else 0) ^ p * t ^ i)]
  refine hz.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [i.is_lt, ↓reduceDIte]
  rw [hd ⟨i, i.is_lt⟩, Algebra.smul_def, IntermediateField.coe_pow,
    IntermediateField.AdjoinSimple.coe_gen]
  rfl

/-- **A global uniformiser**: at a finite place `v` of a global field `K` there is `π ∈ Kˣ` of
valuation `1` in `K_v` (Mathlib's `HeightOneSpectrum.valuation_exists_uniformizer` for the
valuation ring of `v`, read through local-cft's `LocalField.addVal_eq_neg_log`). (Not in NSW;
bookkeeping.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.exists_addVal_eq_one [IsGlobalField K] (v : FinitePlace K) :
    ∃ π : Kˣ, LocalField.addVal v.completion
      (Additive.ofMul (Units.map (algebraMap K v.completion : K →* v.completion) π)) = 1 := by
  obtain ⟨π, hπ⟩ := v.toHeightOneSpectrum.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hval : Valued.v (algebraMap K v.completion π) = v.toHeightOneSpectrum.valuation K π :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ π
  refine ⟨Units.mk0 π hπ0, ?_⟩
  rw [LocalField.addVal_eq_neg_log
    (HeightOneSpectrum.valuedAdicCompletion_surjective K v.toHeightOneSpectrum),
    Units.coe_map, MonoidHom.coe_ofClass, Units.val_mk0, hval, hπ, WithZero.log_exp, neg_neg]

/-- **A global element that is a local `p`-th power to every precision is a `p`-th power**: for
`K` a global field of characteristic `p`, a finite place `v` and `z ∈ Kˣ` with
`z ∈ U_v^{(k)} K_vˣᵖ` for every `k`, `z = yᵖ` with `y ∈ K`. With `π ∈ K` a uniformiser at `v`
(`IsGlobalField.FinitePlace.exists_addVal_eq_one`; not a `p`-th power, as `p ∤ v(π) = 1`),
`z = ∑_{i < p} cᵢᵖ πⁱ` (`IsGlobalField.exists_eq_sum_pow_mul_pow`); if some `cⱼ ≠ 0`, `j ≥ 1`,
choose `k` with `v(π)ᵏ v(z) < v(cⱼᵖ πʲ)` and `z = u wᵖ`, `u ∈ U_v^{(k)}`: then
`z - wᵖ = (c₀ - w)ᵖ + ∑_{i ≥ 1} cᵢᵖ πⁱ` has valuation at least `v(cⱼᵖ πʲ)`
(`LocalField.valuation_pow_mul_pow_le_valuation_sum`) and at most `v(u - 1) v(z) ≤ v(π)ᵏ v(z)`, a
contradiction; so `z = c₀ᵖ`. (Not in NSW; the step (Δ) of the Artin–Schreier case of NSW
(8.1.1): `K_vˣᵖ` is closed but not open in characteristic `p`.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.exists_pow_eq_of_forall_mem_higherUnitGroup_sup [IsGlobalField K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (v : FinitePlace K) (z : Kˣ)
    (hz : ∀ k : ℕ, Units.map (algebraMap K v.completion : K →* v.completion) z ∈
      LocalField.higherUnitGroup v.completion k ⊔ (powMonoidHom p).range) :
    ∃ y : K, y ^ p = z := by
  have hp := (Fact.out : p.Prime)
  have := v.charP_completion p
  set ι : K →* v.completion := (algebraMap K v.completion : K →* v.completion)
  -- a uniformiser `π ∈ K` at `v`; it is not a `p`-th power
  obtain ⟨π, hπ⟩ := v.exists_addVal_eq_one
  set πv := Units.map ι π
  have ht : ¬ (p : ℤ) ∣ LocalField.addVal v.completion (Additive.ofMul πv) := by
    rw [hπ]
    exact fun h ↦ hp.one_lt.ne' (Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.1 h))
  have hπp (y : K) : y ^ p ≠ π := by
    intro hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact π.ne_zero (by rw [← hy, zero_pow hp.ne_zero])
    have h : πv = Units.map ι (Units.mk0 y hy0) ^ p := Units.ext (by
      simp [πv, ι, ← hy])
    exact ht ⟨_, by rw [h, ofMul_pow, map_nsmul, nsmul_eq_mul]⟩
  -- `z = ∑_{i < p} cᵢᵖ πⁱ`
  obtain ⟨c, hc⟩ := exists_eq_sum_pow_mul_pow p hπp (z : K)
  by_cases hcj : ∀ j ∈ Finset.range p, j ≠ 0 → c j = 0
  · refine ⟨c 0, ?_⟩
    rw [hc, Finset.sum_eq_single 0 (fun j hj hj0 ↦ by rw [hcj j hj hj0, zero_pow hp.ne_zero,
      zero_mul]) (fun h ↦ absurd (Finset.mem_range.2 hp.pos) h), pow_zero, mul_one]
  push Not at hcj
  obtain ⟨j, hj, hj0, hcj⟩ := hcj
  -- `β = v(c_jᵖ πʲ) ≠ 0`, and `γᵏ v(z) < β` for some `k`
  set cv := fun i ↦ ι (c i)
  set β := valuation v.completion (cv j ^ p * (πv : v.completion) ^ j)
  have hβ : β ≠ 0 := by
    refine (Valuation.ne_zero_iff _).2 (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ πv.ne_zero))
    exact (map_ne_zero (algebraMap K v.completion)).2 hcj
  set zv := Units.map ι z
  have hz0 : valuation v.completion (zv : v.completion) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 zv.ne_zero
  obtain ⟨k, hk⟩ := exists_pow_lt₀ (LocalField.valuation_uniformizerUnit_lt_one v.completion)
    (Units.mk0 (β * (valuation v.completion (zv : v.completion))⁻¹)
      (mul_ne_zero hβ (inv_ne_zero hz0)))
  rw [Units.val_mk0] at hk
  -- `z = u wᵖ` in `K_v` with `u ∈ U^{(k)}`
  obtain ⟨u, hu, _, ⟨w, rfl⟩, huw⟩ := Subgroup.mem_sup.1 (hz k)
  rw [powMonoidHom_apply] at huw
  -- `∑_{i < p} uᵢᵖ πⁱ = z - wᵖ` with `u₀ = c₀ - w`, `uᵢ = cᵢ` otherwise
  set u' : ℕ → v.completion := fun i ↦ if i = 0 then cv 0 - (w : v.completion) else cv i
  have hsum : ∑ i ∈ Finset.range p, u' i ^ p * (πv : v.completion) ^ i =
      (zv : v.completion) - (w : v.completion) ^ p := by
    obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
    have hzv : (zv : v.completion) =
        ∑ i ∈ Finset.range p, cv i ^ p * (πv : v.completion) ^ i := by
      simp only [zv, πv, cv, Units.coe_map, MonoidHom.coe_ofClass, ι]
      rw [hc, map_sum]
      simp
    rw [hzv, show Finset.range p = Finset.range (n + 1) by rw [hn], Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp only [u', Nat.add_one_ne_zero, ite_false, ite_true, pow_zero, mul_one, sub_pow_char]
    ring
  have hA := LocalField.valuation_pow_mul_pow_le_valuation_sum v.completion p ht u'
    (Finset.mem_range.1 hj)
  rw [hsum] at hA
  simp only [u', hj0, ite_false] at hA
  -- but `v(z - wᵖ) = v(u - 1) v(wᵖ) ≤ γᵏ v(z) < β`
  have hzw : (zv : v.completion) - (w : v.completion) ^ p =
      ((u : v.completion) - 1) * (w : v.completion) ^ p := by
    rw [← huw, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  have hvz : valuation v.completion (zv : v.completion) =
      valuation v.completion ((w : v.completion) ^ p) := by
    rw [← huw, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, hu.1, one_mul]
  have hlt : valuation v.completion ((zv : v.completion) - (w : v.completion) ^ p) < β := by
    rw [hzw, map_mul, ← hvz]
    calc valuation v.completion ((u : v.completion) - 1) *
          valuation v.completion (zv : v.completion)
        ≤ valuation v.completion (LocalField.uniformizerUnit v.completion : v.completion) ^ k *
            valuation v.completion (zv : v.completion) := mul_le_mul_left hu.2 _
      _ < β := by
        have := mul_lt_mul_of_pos_right hk (pos_iff_ne_zero.2 hz0)
        rwa [mul_assoc, inv_mul_cancel₀ hz0, mul_one] at this
  exact absurd hA (not_le.2 hlt)

/-- `[K_Sˣ : K_Sˣᵖ] = p ^ (#S - 1)` for a global field `K` of characteristic `p` and a finite
nonempty set `S ⊇ S_∞` of places: by the `S`-unit theorem `K_Sˣ` is finitely generated of rank
`#S - 1` (`sUnits_fg`, `rank_sUnits`), so `[K_Sˣ : K_Sˣᵖ] = p ^ (#S - 1) · #K_Sˣ[p]`
(`Subgroup.index_range_powMonoidHom_eq_pow_finrank_mul_card_ker`), and `K_Sˣ` has no `p`-torsion
(`xᵖ = 1` gives `(x - 1)ᵖ = 0`). The characteristic-`p` twin of `index_range_powMonoidHom_sUnits`.
(Not in NSW; the count of the Artin–Schreier case of NSW (8.1.1).) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem index_range_powMonoidHom_sUnits_of_charP [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S) (hS₂ : S.Nonempty) :
    (powMonoidHom p : sUnits K S →* sUnits K S).range.index = p ^ (S.card - 1) := by
  have := sUnits_fg K S hS₁ hS₂
  -- `K_Sˣ` has no `p`-torsion: `xᵖ = 1` forces `(x - 1)ᵖ = 0`
  have hker : (powMonoidHom p : sUnits K S →* sUnits K S).ker = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun u hu ↦ ?_
    rw [MonoidHom.mem_ker, powMonoidHom_apply] at hu
    have h : ((u : Kˣ) : K) ^ p = 1 := by
      simpa using congrArg (fun x : sUnits K S ↦ ((x : Kˣ) : K)) hu
    have h1 : (((u : Kˣ) : K) - 1) ^ p = 0 := by rw [sub_pow_char, h, one_pow, sub_self]
    exact Subtype.ext (Units.ext (sub_eq_zero.1 (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero
      |>.1 h1)))
  rw [Subgroup.index_range_powMonoidHom_eq_pow_finrank_mul_card_ker, rank_sUnits K S hS₁ hS₂,
    hker, Subgroup.card_bot, mul_one]

/-- **(Δ): `S`-units that are local `p`-th powers to high precision at one place**: for a global
field `K` of characteristic `p`, a finite nonempty set `S ⊇ S_∞` of places and a finite place `v`,
there is `N` such that every `S`-unit `z` with `z ∈ U_v^{(N)} K_vˣᵖ` is the `p`-th power of an
`S`-unit. `K_Sˣ / K_Sˣᵖ` is finite (`index_range_powMonoidHom_sUnits_of_charP`); each class
outside `K_Sˣᵖ` has a representative which is not in `U_v^{(k)} K_vˣᵖ` for some `k`
(`IsGlobalField.FinitePlace.exists_pow_eq_of_forall_mem_higherUnitGroup_sup`, and a `p`-th root of
an `S`-unit is an `S`-unit, `pow_mem_sUnits_iff`), and `N` is the largest of these `k`. (Not in
NSW; the step (Δ) of the Artin–Schreier case of NSW (8.1.1).) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem exists_mem_map_powMonoidHom_of_mem_higherUnitGroup_sup [IsGlobalField K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : S.Nonempty) (v : FinitePlace K) :
    ∃ N : ℕ, ∀ z ∈ sUnits K S,
      Units.map (algebraMap K v.completion : K →* v.completion) z ∈
        LocalField.higherUnitGroup v.completion N ⊔ (powMonoidHom p).range →
      z ∈ (sUnits K S).map (powMonoidHom p) := by
  classical
  set P := (powMonoidHom p : sUnits K S →* sUnits K S).range
  set B := fun k : ℕ ↦ LocalField.higherUnitGroup v.completion k ⊔
    (powMonoidHom p : (v.completion)ˣ →* (v.completion)ˣ).range
  set ι := Units.map (algebraMap K v.completion : K →* v.completion)
  have hidx : P.index ≠ 0 := by
    rw [index_range_powMonoidHom_sUnits_of_charP p S hS₁ hS₂]
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : Finite (sUnits K S ⧸ P) := Nat.finite_of_card_ne_zero hidx
  have : Fintype (sUnits K S ⧸ P) := Fintype.ofFinite _
  -- a nontrivial class is not a local `p`-th power at `v` to some precision
  have hk (q : sUnits K S ⧸ P) : ∃ k : ℕ, q.out ∈ P ∨ ι (q.out : Kˣ) ∉ B k := by
    by_contra! h
    obtain ⟨y, hy⟩ := FinitePlace.exists_pow_eq_of_forall_mem_higherUnitGroup_sup p v _
      fun k ↦ (h k).2
    have hy0 : y ≠ 0 := fun h0 ↦ (q.out : Kˣ).ne_zero (by
      rw [← hy, h0, zero_pow (Fact.out : p.Prime).ne_zero])
    have hmem : Units.mk0 y hy0 ∈ sUnits K S := (pow_mem_sUnits_iff
      (Fact.out : p.Prime).ne_zero).1 (by
        rw [show Units.mk0 y hy0 ^ p = (q.out : Kˣ) from Units.ext (by simp [hy])]
        exact (q.out).property)
    exact (h 0).1 ⟨⟨_, hmem⟩, Subtype.ext (Units.ext (by simp [hy]))⟩
  choose k hk using hk
  refine ⟨Finset.univ.sup k, fun z hz hzN ↦ ?_⟩
  set q : sUnits K S ⧸ P := QuotientGroup.mk ⟨z, hz⟩
  -- `q.out = z wᵖ`
  obtain ⟨⟨w, hw⟩, hzw⟩ : (⟨z, hz⟩ : sUnits K S)⁻¹ * q.out ∈ P :=
    QuotientGroup.eq.1 (Quotient.out_eq' q).symm
  rw [powMonoidHom_apply] at hzw
  have hout : (q.out : Kˣ) = z * (w : Kˣ) ^ p := by
    have := congrArg (fun x : sUnits K S ↦ (x : Kˣ)) hzw
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, SubmonoidClass.coe_pow] at this
    rw [this]
    group
  -- `ι (q.out) ∈ B N ⊆ B (k q)`, so `q.out ∈ P`
  have hle : B (Finset.univ.sup k) ≤ B (k q) :=
    sup_le_sup_right (LocalField.higherUnitGroup_antitone v.completion
      (Finset.le_sup (Finset.mem_univ q))) _
  have hBq : ι (q.out : Kˣ) ∈ B (k q) := hle (by
    rw [hout, map_mul, map_pow]
    exact mul_mem hzN (Subgroup.mem_sup_right ⟨_, rfl⟩))
  obtain ⟨⟨y, hy⟩, hyq⟩ := (hk q).resolve_right (not_not.2 hBq)
  refine ⟨y * w⁻¹, mul_mem hy (inv_mem hw), ?_⟩
  have := congrArg (fun x : sUnits K S ↦ (x : Kˣ)) hyq
  simp only [powMonoidHom_apply, SubmonoidClass.coe_pow] at this
  rw [powMonoidHom_apply, mul_pow, this, hout, inv_pow]
  group

end IsGlobalField
