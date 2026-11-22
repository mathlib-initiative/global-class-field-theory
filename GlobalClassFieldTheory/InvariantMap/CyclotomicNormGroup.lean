/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.Place
public import LocalClassFieldTheory.Reciprocity
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral

/-!
# Norm groups of the cyclotomic extensions of `ℚ_p`

For a prime `p`, `r ≥ 0` and `L = ℚ_p(ζ_{p^r})`, the norm group of `L / ℚ_p` is
`N_{L/ℚ_p}(Lˣ) = ⟨p⟩ × (1 + p^r ℤ_p)`: a unit `x = p^k u` of `ℚ_p` (`u ∈ ℤ_pˣ`) is a norm iff
`u ≡ 1 mod p^r`. This is the only ramified input of the route to the reciprocity law over `ℚ`
chosen by task gcft-267 (blueprint `thm:sum-inv-zero-rat`), which never evaluates a ramified local
symbol. The comparison of the completion of `ℚ` at its finite place above `p` with Mathlib's `ℚ_[p]`
transports the result to that completion (`Padic.mem_range_norm_cyclotomic_iff`, in
`InvariantMap/Reciprocity.lean`).

## Main definitions

None: this file only states theorems.

## Main statements

* `Padic.irreducible_cyclotomic_prime_pow`: `Φ_{p^r}` is irreducible over `ℚ_[p]` (Eisenstein).
* `IsCyclotomicExtension.Padic.mem_range_norm_iff`: the norm group of `ℚ_p(ζ_{p^r}) / ℚ_p`.
* `IsGlobalField.FinitePlace.exists_padic_ringEquiv`: the completion of `ℚ` at the finite place
  above `p` is isomorphic to `ℚ_[p]`, compatibly with the valuation and the norm.

On the way: `Nat.Prime.one_add_mul_pow_eq` (the binomial expansion of `(1 + c y)^p` with the inner
binomial coefficients divided by `p`), the `p`-th and `(p - 1)`-th roots of principal units of
`ℤ_[p]` (`PadicInt.exists_one_add_pow_mul_pow_eq`, `PadicInt.exists_pow_pred_eq`,
`PadicInt.exists_pow_totient_eq`, `PadicInt.exists_pow_two_pow_eq`), the index
`[ℤ_pˣ : 1 + p^r ℤ_p] = φ(p^r)` (`PadicInt.card_quotient_ker_units_map_toZModPow`), and
`N_{K(ζ_{2^{n+2}})/K}(2 + i) = 5^{2^n}` (`IsPrimitiveRoot.norm_two_add_pow_eq`).

## Implementation notes

This file formalises the node `thm:cyclotomic-norm-group` of blueprint chapter
`chap:invariant-map` (route of task gcft-267, `rem:lean-conventions` F). The proof is the index
argument of the blueprint sketch, carried out over Mathlib's `ℚ_[p]`, which is a nonarchimedean
local field in Mathlib (`Mathlib.NumberTheory.Padics.LocalField`), so local-cft's finite
reciprocity `LocalField.normResidueMulEquiv` applies to it directly:

* `[ℚ_pˣ : N(Lˣ)] = #Gal(L/ℚ_p) = [L : ℚ_p] = φ(p^r)` (`L / ℚ_p` is abelian, and `Φ_{p^r}` is
  irreducible over `ℚ_[p]`, `Φ_{p^r}(X + 1)` being Eisenstein at `p` over `ℤ_[p]`);
* `H = ⟨p⟩ × (1 + p^r ℤ_p)` has index at most `φ(p^r)`: `ℤ_pˣ / (1 + p^r ℤ_p) ≅ (ℤ/p^r)ˣ` maps onto
  `ℚ_pˣ / H`;
* `H ≤ N(Lˣ)`: `p = N(ζ - 1)` (Mathlib's `IsPrimitiveRoot.sub_one_norm_isPrimePow`), and
  `N(y) = y^{φ(p^r)}` for `y ∈ ℚ_p`. For `p` odd every `u ≡ 1 mod p^r` is a `φ(p^r)`-th power: the
  `(p - 1)`-th roots of `1 + pℤ_p` come from Hensel's lemma, and `(1 + p^k ℤ_p)^p ⊇ 1 + p^{k+1} ℤ_p`
  (`k ≥ 1`) from the fixed point `y = s - p h(y)` of `(1 + p^k y)^p = 1 + p^{k+1} y + p^{k+2} h(y)`
  in the complete ring `ℤ_[p]` (local-cft's `IsAdicComplete.exists_eq_add_mul_eval`). For `p = 2`,
  `r = n + 2`, the same gives `1 + 2^{r+1} ℤ_2 ⊆ (ℤ_2ˣ)^{2^{r-1}}`, and the missing class is that of
  `5^{2^n} = N(2 + i)` (`i = ζ^{2^n}`), which lies in `1 + 2^r ℤ_2` but not in `1 + 2^{r+1} ℤ_2`.
  This replaces the inclusion `N(ℤ_2[ζ]ˣ) ⊆ N(ℤ_2[i]ˣ) ⊆ 1 + 4ℤ_2` and the procyclicity of
  `1 + 4ℤ_2` used by the blueprint sketch.

Working over `ℚ_[p]` rather than over the completion `v.completion` of `ℚ` makes the result
independent of the gateway instance `HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion`
(pending upstream as `upstream/local-cft/0001-adic-completion-local-field`): the transport uses only
Mathlib's isomorphism `Rat.HeightOneSpectrum.adicCompletion.padicEquiv` and this repository's
`HeightOneSpectrum.adicCompletionRingEquiv`.

The `ℤ_[p]` and `ℚ_[p]` lemmas of this file are Mathlib-shaped and recorded as an upstream
suggestion in `dashboard/upstream-suggestions.md` (filed by task gcft-282); the norm-group theorem
itself needs local class field theory, so its natural home is local-cft.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.15) (whose
  proof, for `k = ℚ`, evaluates the local symbols of `ℚ_p(ζ_{p^r}) / ℚ_p` instead; the norm groups
  are not an NSW statement)

## Tags

cyclotomic extension, p-adic numbers, norm group, local reciprocity, Hensel's lemma, Eisenstein
-/

@[expose] public section

open Polynomial

/-- The binomial expansion of `(1 + c y)^p` for a prime `p`, with the inner binomial coefficients
`C(p, j)`, `0 < j < p`, divided by `p`:
`(1 + c y)^p = 1 + p c y + c^p y^p + p ∑_{2 ≤ j < p} (C(p, j) / p) c^j y^j`. (Not in NSW; a step
of `thm:cyclotomic-norm-group`.) -/
-- blueprint: thm:cyclotomic-norm-group
theorem Nat.Prime.one_add_mul_pow_eq {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (c y : R) :
    (1 + c * y) ^ p = 1 + p * c * y + c ^ p * y ^ p +
      p * ∑ j ∈ Finset.Ico 2 p, ((p.choose j / p : ℕ) : R) * c ^ j * y ^ j := by
  rw [add_comm 1, add_pow, Finset.sum_range_succ,
    ← Finset.sum_range_add_sum_Ico _ hp.two_le, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right,
    pow_one, Nat.choose_self, Finset.mul_sum]
  have h : ∀ j ∈ Finset.Ico 2 p, (c * y) ^ j * (p.choose j : R) =
      p * (((p.choose j / p : ℕ) : R) * c ^ j * y ^ j) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hd : (p.choose j : R) = p * ((p.choose j / p : ℕ) : R) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) hj.2)]
    rw [hd]
    ring
  rw [Finset.sum_congr rfl h]
  ring

namespace PadicInt

variable {p : ℕ} [hp : Fact p.Prime]

/-- **`p`-th roots of principal units.** For `k ≥ 1` with `k (p - 1) ≥ 2` (that is, `k ≥ 1` for
`p` odd and `k ≥ 2` for `p = 2`), every element of `1 + p^{k+1} ℤ_p` is the `p`-th power of an
element of `1 + p^k ℤ_p`: `(1 + p^k y)^p = 1 + p^{k+1} y + p^{k+2} h(y)` for a polynomial `h`
(`Nat.Prime.one_add_mul_pow_eq`), and the fixed point `y = s - p h(y)` exists in the complete ring
`ℤ_[p]` (local-cft's `IsAdicComplete.exists_eq_add_mul_eval`). (Not in NSW; a step of
`thm:cyclotomic-norm-group`.) -/
-- blueprint: thm:cyclotomic-norm-group
theorem exists_one_add_pow_mul_pow_eq {k : ℕ} (hk : 1 ≤ k) (hpk : 2 ≤ (p - 1) * k) (s : ℤ_[p]) :
    ∃ y : ℤ_[p], (1 + (p : ℤ_[p]) ^ k * y) ^ p = 1 + (p : ℤ_[p]) ^ (k + 1) * s := by
  set P : ℤ_[p] := (p : ℤ_[p]) with hPdef
  let h : ℤ_[p][X] := C (P ^ (k * p - k - 2)) * X ^ p +
    ∑ j ∈ Finset.Ico 2 p, C (((p.choose j / p : ℕ) : ℤ_[p]) * P ^ (k * j - k - 1)) * X ^ j
  have hP : -P ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [neg_mem_iff, maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨y, hy⟩ := IsAdicComplete.exists_eq_add_mul_eval (IsLocalRing.maximalIdeal ℤ_[p]) h s hP
  refine ⟨y, ?_⟩
  have hkp : k + 2 ≤ k * p := by
    have : (p - 1) * k + k = k * p := by
      have := hp.out.one_le
      rw [← Nat.succ_mul, Nat.sub_one, Nat.succ_pred_eq_of_pos (by omega), mul_comm]
    omega
  have key : (1 + P ^ k * y) ^ p = 1 + P ^ (k + 1) * y + P ^ (k + 2) * h.eval y := by
    rw [hp.out.one_add_mul_pow_eq]
    simp only [h, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum, mul_add,
      Finset.mul_sum, ← hPdef]
    have h1 : (P ^ k) ^ p = P ^ (k + 2) * P ^ (k * p - k - 2) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have h2 : ∀ j ∈ Finset.Ico 2 p, P * (((p.choose j / p : ℕ) : ℤ_[p]) * (P ^ k) ^ j * y ^ j) =
        P ^ (k + 2) * (((p.choose j / p : ℕ) : ℤ_[p]) * P ^ (k * j - k - 1) * y ^ j) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have : k * 2 ≤ k * j := Nat.mul_le_mul_left k hj.1
      have e : P * (P ^ k) ^ j = P ^ (k + 2) * P ^ (k * j - k - 1) := by
        rw [← pow_mul, ← pow_succ', ← pow_add]
        congr 1
        omega
      linear_combination (((p.choose j / p : ℕ) : ℤ_[p]) * y ^ j) * e
    rw [Finset.sum_congr rfl h2, h1]
    ring
  rw [key]
  linear_combination P ^ (k + 1) * hy

/-- **`(p - 1)`-th roots of principal units** (Hensel's lemma): every element of `1 + pℤ_p` is a
`(p - 1)`-th power in `ℤ_[p]`, as `1` is a simple root of `X^{p-1} - 1` modulo `p`. (Not in NSW; a
step of `thm:cyclotomic-norm-group`.) -/
-- blueprint: thm:cyclotomic-norm-group
theorem exists_pow_pred_eq (s : ℤ_[p]) : ∃ y : ℤ_[p], y ^ (p - 1) = 1 + (p : ℤ_[p]) * s := by
  have h1 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
  have hmem : (X ^ (p - 1) - C (1 + (p : ℤ_[p]) * s)).eval 1 ∈
      IsLocalRing.maximalIdeal ℤ_[p] := by
    simp only [eval_sub, eval_pow, eval_X, one_pow, eval_C, sub_add_cancel_left, neg_mem_iff]
    rw [maximalIdeal_eq_span_p]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hunit : IsUnit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[p])
      ((X ^ (p - 1) - C (1 + (p : ℤ_[p]) * s)).derivative.eval 1)) := by
    apply IsUnit.map
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C,
      eval_pow, eval_X, one_pow, mul_one]
    rw [isUnit_iff, norm_natCast_eq_one_iff]
    refine (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h => ?_
    have := Nat.le_of_dvd (by omega) h
    omega
  obtain ⟨y, hy, -⟩ := HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal ℤ_[p])
    (X ^ (p - 1) - C (1 + (p : ℤ_[p]) * s)) (monic_X_pow_sub_C _ (by omega)) 1 hmem hunit
  exact ⟨y, by simpa [sub_eq_zero] using hy⟩

/-- For `p` odd, every element of `1 + p^{n+1} ℤ_p` is a `(p - 1) p^n`-th power in `ℤ_[p]`
(`(p - 1) p^n = φ(p^{n+1})`): by induction on `n`, from `PadicInt.exists_pow_pred_eq` and
`PadicInt.exists_one_add_pow_mul_pow_eq`. (Not in NSW; a step of `thm:cyclotomic-norm-group`.) -/
-- blueprint: thm:cyclotomic-norm-group
theorem exists_pow_totient_eq (hp2 : p ≠ 2) (n : ℕ) (s : ℤ_[p]) :
    ∃ y : ℤ_[p], y ^ ((p - 1) * p ^ n) = 1 + (p : ℤ_[p]) ^ (n + 1) * s := by
  induction n generalizing s with
  | zero => simpa using exists_pow_pred_eq s
  | succ n ih =>
    have h3 : 3 ≤ p := by have := hp.out.two_le; omega
    obtain ⟨y, hy⟩ := exists_one_add_pow_mul_pow_eq (k := n + 1) (by omega)
      ((show 2 ≤ p - 1 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))) s
    obtain ⟨w, hw⟩ := ih y
    exact ⟨w, by rw [pow_succ, ← mul_assoc, pow_mul, hw, hy]⟩

/-- Every element of `1 + 2^{n+3} ℤ_2` is a `2^{n+1}`-th power in `ℤ_[2]` (`2^{n+1} = φ(2^{n+2})`):
by induction on `n`, from `PadicInt.exists_one_add_pow_mul_pow_eq` (for `p = 2`, `k ≥ 2`). (Not in
NSW; a step of `thm:cyclotomic-norm-group`.) -/
-- blueprint: thm:cyclotomic-norm-group
theorem exists_pow_two_pow_eq (n : ℕ) (s : ℤ_[2]) :
    ∃ y : ℤ_[2], y ^ 2 ^ (n + 1) = 1 + 2 ^ (n + 3) * s := by
  induction n generalizing s with
  | zero =>
    obtain ⟨y, hy⟩ := exists_one_add_pow_mul_pow_eq (p := 2) (k := 2) (by omega) (by omega) s
    exact ⟨1 + 2 ^ 2 * y, by simpa using hy⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := exists_one_add_pow_mul_pow_eq (p := 2) (k := n + 3) (by omega)
      (by omega) s
    obtain ⟨w, hw⟩ := ih y
    refine ⟨w, ?_⟩
    rw [pow_succ, pow_mul, hw]
    simpa using hy

/-- `5^{2^n} = 1 + 2^{n+2} β` with `β` a unit of `ℤ_[2]`: `5^{2^n}` lies in `1 + 2^{n+2} ℤ_2` but
not in `1 + 2^{n+3} ℤ_2`. (Not in NSW; a step of `thm:cyclotomic-norm-group`.) -/
-- blueprint: thm:cyclotomic-norm-group
theorem exists_isUnit_five_pow_two_pow (n : ℕ) :
    ∃ β : ℤ_[2], IsUnit β ∧ (5 : ℤ_[2]) ^ 2 ^ n = 1 + 2 ^ (n + 2) * β := by
  induction n with
  | zero => exact ⟨1, isUnit_one, by norm_num⟩
  | succ n ih =>
    obtain ⟨β, hβ, h⟩ := ih
    have hu : IsUnit (1 + (2 : ℤ_[2]) ^ (n + 1) * β) := by
      have : (2 : ℤ_[2]) ^ (n + 1) * β ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
        rw [maximalIdeal_eq_span_p, pow_succ]
        refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_)
        exact_mod_cast Ideal.mem_span_singleton_self _
      have hn : -((2 : ℤ_[2]) ^ (n + 1) * β) ∈ nonunits ℤ_[2] :=
        (IsLocalRing.mem_maximalIdeal _).mp (neg_mem this)
      simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hn
    refine ⟨β * (1 + 2 ^ (n + 1) * β), hβ.mul hu, ?_⟩
    rw [pow_succ, pow_mul, h]
    ring

/-- Two units of `ℤ_[2]` are congruent modulo `2` (the residue field `𝔽_2` has a single nonzero
element). (Not in NSW; a step of `thm:cyclotomic-norm-group`.) -/
-- blueprint: thm:cyclotomic-norm-group
theorem exists_sub_eq_two_mul_of_isUnit {α β : ℤ_[2]} (hα : IsUnit α) (hβ : IsUnit β) :
    ∃ γ, α - β = 2 * γ := by
  have h1 : ∀ z : ℤ_[2], IsUnit z → toZMod z = 1 := by
    intro z hz
    have : toZMod z ≠ 0 := by
      intro h0
      have : z ∈ RingHom.ker (toZMod (p := 2)) := h0
      rw [ker_toZMod, IsLocalRing.mem_maximalIdeal] at this
      exact this hz
    revert this
    generalize toZMod z = t
    decide +revert
  have : α - β ∈ RingHom.ker (toZMod (p := 2)) := by
    rw [RingHom.mem_ker, map_sub, h1 α hα, h1 β hβ, sub_self]
  rw [ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at this
  obtain ⟨γ, hγ⟩ := this
  exact ⟨γ, by rw [← hγ, mul_comm]; norm_num⟩

/-- Reduction modulo `p^r` maps the units of `ℤ_[p]` onto `(ℤ/p^r)ˣ`: a unit of `ℤ/p^r` is the
class of an integer prime to `p`, which is a unit of `ℤ_[p]`. (Not in NSW; a step of
`thm:cyclotomic-norm-group`.) -/
-- blueprint: thm:cyclotomic-norm-group
theorem units_map_toZModPow_surjective (r : ℕ) :
    Function.Surjective
      (Units.map (toZModPow r : ℤ_[p] →+* ZMod (p ^ r)).toMonoidHom) := by
  intro a
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨1, Units.ext (Subsingleton.elim _ _)⟩
  · have hcop : p.Coprime (a : ZMod (p ^ r)).val :=
      ((Nat.coprime_pow_right_iff hr _ _).1 (ZMod.val_coe_unit_coprime a)).symm
    have hu : IsUnit ((a : ZMod (p ^ r)).val : ℤ_[p]) :=
      isUnit_iff.2 (norm_natCast_eq_one_iff.2 hcop)
    refine ⟨hu.unit, Units.ext ?_⟩
    simp

/-- **The index of the principal units of level `r`**: `[ℤ_pˣ : 1 + p^r ℤ_p] = φ(p^r)`, the
quotient being `(ℤ/p^r)ˣ` (`PadicInt.units_map_toZModPow_surjective`). (Not in NSW; a step of
`thm:cyclotomic-norm-group`.) -/
-- blueprint: thm:cyclotomic-norm-group
theorem card_quotient_ker_units_map_toZModPow (r : ℕ) :
    Nat.card (ℤ_[p]ˣ ⧸
      (Units.map (toZModPow r : ℤ_[p] →+* ZMod (p ^ r)).toMonoidHom).ker) =
      (p ^ r).totient := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
    (units_map_toZModPow_surjective r)).toEquiv, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

/-- `x ∈ ℤ_[p]` reduces to `1` modulo `p^r` iff `x ∈ 1 + p^r ℤ_p`. (Not in NSW; a step of
`thm:cyclotomic-norm-group`.) -/
-- blueprint: thm:cyclotomic-norm-group
theorem toZModPow_eq_one_iff (r : ℕ) (x : ℤ_[p]) :
    toZModPow r x = 1 ↔ ∃ s : ℤ_[p], x = 1 + (p : ℤ_[p]) ^ r * s := by
  rw [← sub_eq_zero, ← map_one (toZModPow (p := p) r), ← map_sub, ← RingHom.mem_ker,
    ker_toZModPow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [mul_comm, hs]; ring⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, by ring⟩

/-- `x ∈ ℤ_[p]` reduces to `1` modulo `p^r` iff `‖x - 1‖ ≤ ‖p^r‖`. (Not in NSW; a step of
`thm:cyclotomic-norm-group`.) -/
-- blueprint: thm:cyclotomic-norm-group
theorem toZModPow_eq_one_iff_norm (r : ℕ) (x : ℤ_[p]) :
    toZModPow r x = 1 ↔ ‖(x : ℚ_[p]) - 1‖ ≤ ‖(p : ℚ_[p]) ^ r‖ := by
  rw [← sub_eq_zero, ← map_one (toZModPow (p := p) r), ← map_sub, ← RingHom.mem_ker,
    ker_toZModPow, ← norm_le_pow_iff_mem_span_pow, Padic.norm_p_pow]
  rfl

end PadicInt

namespace Padic

variable {p : ℕ} [hp : Fact p.Prime]

/-- Every unit of `ℚ_[p]` is `p^k u` with `k ∈ ℤ` (its valuation) and `u ∈ ℤ_[p]ˣ`. (Not in NSW; a
step of `thm:cyclotomic-norm-group`.) -/
-- blueprint: thm:cyclotomic-norm-group
theorem exists_eq_zpow_mul_units (x : ℚ_[p]ˣ) :
    ∃ (k : ℤ) (u : ℤ_[p]ˣ), (x : ℚ_[p]) = (p : ℚ_[p]) ^ k * (u : ℤ_[p]) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hu : ‖(x : ℚ_[p]) * (p : ℚ_[p]) ^ (-(x : ℚ_[p]).valuation)‖ = 1 := by
    have hp1 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    rw [norm_mul, norm_eq_zpow_neg_valuation x.ne_zero, norm_p_zpow, neg_neg,
      ← zpow_add₀ hp1, neg_add_cancel, zpow_zero]
  refine ⟨(x : ℚ_[p]).valuation, PadicInt.mkUnits hu, ?_⟩
  rw [PadicInt.mkUnits_eq, zpow_neg, mul_comm, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hp0),
    mul_one]

variable (p) in
/-- **`Φ_{p^r}` is irreducible over `ℚ_[p]`**: `Φ_{p^r}(X + 1)` is Eisenstein at the maximal ideal
of `ℤ_[p]` (its image of Mathlib's `cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt`, the
constant term `Φ_{p^r}(1) = p` not lying in `p²ℤ_p`), hence irreducible over `ℤ_[p]` and, by Gauss's
lemma, over `ℚ_[p]`. (Not in NSW; a step of `thm:cyclotomic-norm-group`: `ℚ_p(ζ_{p^r}) / ℚ_p` has
degree `φ(p^r)`.) -/
-- blueprint: thm:cyclotomic-norm-group
theorem irreducible_cyclotomic_prime_pow (r : ℕ) : Irreducible (cyclotomic (p ^ r) ℚ_[p]) := by
  cases r with
  | zero => simpa using irreducible_X_sub_C (1 : ℚ_[p])
  | succ n =>
    set g : ℤ[X] := (cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1) with hg
    have hgE := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p n
    have hgm : g.Monic := (cyclotomic.monic _ ℤ).comp_X_add_C 1
    set f : ℤ_[p][X] := g.map (Int.castRingHom ℤ_[p]) with hf
    have hfm : f.Monic := hgm.map _
    have hdeg : f.natDegree = g.natDegree := hgm.natDegree_map _
    have hmax : IsLocalRing.maximalIdeal ℤ_[p] = Ideal.span {(p : ℤ_[p])} :=
      PadicInt.maximalIdeal_eq_span_p
    have hE : f.IsEisensteinAt (IsLocalRing.maximalIdeal ℤ_[p]) := by
      refine ⟨?_, fun {i} hi => ?_, ?_⟩
      · rw [hfm.leadingCoeff]
        exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ∘
          (Ideal.eq_top_of_isUnit_mem _ · isUnit_one)
      · rw [hdeg] at hi
        have := hgE.mem hi
        rw [Submodule.mem_span_singleton] at this
        obtain ⟨t, ht⟩ := this
        rw [hf, coeff_map, ← ht, hmax, zsmul_eq_mul, map_mul]
        refine Ideal.mul_mem_left _ _ ?_
        rw [map_natCast]
        exact Ideal.mem_span_singleton_self _
      · have h0 : g.coeff 0 = p := by
          rw [hg, coeff_zero_eq_eval_zero, eval_comp]
          simp [eval_one_cyclotomic_prime_pow]
        rw [hf, coeff_map, h0, map_natCast, hmax, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton]
        rintro ⟨t, ht⟩
        have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
        have : (p : ℤ_[p]) * t = 1 := by
          apply mul_left_cancel₀ hp0
          rw [mul_one, ← mul_assoc, ← pow_two]
          exact ht.symm
        have hu := IsUnit.of_mul_eq_one _ this
        rw [PadicInt.isUnit_iff, PadicInt.norm_p] at hu
        have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
        rw [inv_eq_one] at hu
        linarith
    have hg0 : 0 < g.natDegree := by
      rw [hg, natDegree_comp, natDegree_cyclotomic, ← C_1, natDegree_X_add_C, mul_one]
      exact Nat.totient_pos.2 (pow_pos hp.out.pos _)
    have hirr : Irreducible f := hE.irreducible (IsLocalRing.maximalIdeal.isMaximal _).isPrime
      hfm.isPrimitive (by rw [hdeg]; exact hg0)
    have hirr' := (hfm.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).1 hirr
    have hmap : f.map (algebraMap ℤ_[p] ℚ_[p]) =
        (cyclotomic (p ^ (n + 1)) ℚ_[p]).comp (X + C 1) := by
      rw [hf, map_map, hg, map_comp]
      simp
    rw [hmap] at hirr'
    exact (irreducible_comp_iff.1 hirr').1

end Padic

open IntermediateField in
/-- **The norm of `2 + i`**: for a primitive `2^{n+2}`-th root of unity `ζ` in an extension `L` of
degree `2^{n+1}` of a field `K` of characteristic zero over which `Φ_4` is irreducible,
`N_{L/K}(2 + ζ^{2^n}) = 5^{2^n}`: `i = ζ^{2^n}` is a primitive fourth root of unity, the minimal
polynomial of `2 + i` is `(X - 2)² + 1`, so `N_{K(i)/K}(2 + i) = 5`, and `[L : K(i)] = 2^n`. (Not
in NSW; a step of `thm:cyclotomic-norm-group`, for `p = 2`.) -/
-- blueprint: thm:cyclotomic-norm-group
theorem IsPrimitiveRoot.norm_two_add_pow_eq {K L : Type*} [Field K] [CharZero K] [Field L]
    [Algebra K L] {ζ : L} {n : ℕ} (hζ : IsPrimitiveRoot ζ (2 ^ (n + 2)))
    (hirr : Irreducible (cyclotomic 4 K)) (hfin : Module.finrank K L = 2 ^ (n + 1)) :
    Algebra.norm K (2 + ζ ^ 2 ^ n) = 5 ^ 2 ^ n := by
  have hi : IsPrimitiveRoot (ζ ^ 2 ^ n) 4 :=
    hζ.pow (by positivity) (by rw [pow_add]; norm_num)
  set x : L := ζ ^ 2 ^ n + algebraMap K L 2 with hx
  have h2x : (2 : L) + ζ ^ 2 ^ n = x := by rw [hx, map_ofNat, add_comm]
  have hmin : minpoly K x = (cyclotomic 4 K).comp (X - C 2) := by
    rw [hx, minpoly.add_algebraMap, ← hi.minpoly_eq_cyclotomic_of_irreducible hirr]
  have hint : IsIntegral K x :=
    ((hi.isIntegral (by norm_num)).tower_top).add isIntegral_algebraMap
  have hdeg : (minpoly K x).natDegree = 2 := by
    rw [hmin, natDegree_comp, natDegree_cyclotomic, natDegree_X_sub_C, mul_one]
    decide
  have hcoeff : (minpoly K x).coeff 0 = 5 := by
    have h4 : cyclotomic 4 K = 1 + X ^ 2 := by
      have := cyclotomic_prime_pow_eq_geom_sum (R := K) (n := 1) Nat.prime_two
      norm_num [Finset.sum_range_succ] at this
      exact this
    rw [hmin, coeff_zero_eq_eval_zero, h4]
    simp
    norm_num
  have hgen : Algebra.norm K (AdjoinSimple.gen K x) = 5 := by
    rw [← adjoin.powerBasis_gen hint, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
      adjoin.powerBasis_dim, adjoin.powerBasis_gen hint, minpoly_gen, hdeg, hcoeff]
    norm_num
  have hrank : Module.finrank K⟮x⟯ L = 2 ^ n := by
    have := Module.finrank_mul_finrank K K⟮x⟯ L
    rw [adjoin.finrank hint, hdeg, hfin, pow_succ, mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) this
  rw [h2x, Algebra.norm_eq_norm_adjoin K x, hgen, hrank]

/-- **Norm groups of the cyclotomic extensions of `ℚ_p`**: for a prime `p`, `r ≥ 0` and
`L = ℚ_p(ζ_{p^r})`, a unit `x` of `ℚ_p` is a norm from `L` iff `x = p^k u` with `k ∈ ℤ`, `‖u‖ = 1`
and `‖u - 1‖ ≤ ‖p^r‖`: `N_{L/ℚ_p}(Lˣ) = ⟨p⟩ × (1 + p^r ℤ_p)`. (Not an NSW statement: the only
ramified input of the route to NSW (8.1.15) chosen by task gcft-267.)

Both groups have index `φ(p^r)`: the norm group by local-cft's finite reciprocity
`LocalField.normResidueMulEquiv` (`L / ℚ_p` is abelian of degree `φ(p^r)`,
`Padic.irreducible_cyclotomic_prime_pow`), the other one since `ℤ_pˣ / (1 + p^r ℤ_p) ≅ (ℤ/p^r)ˣ`
maps onto it (`PadicInt.card_quotient_ker_units_map_toZModPow`). And `⟨p⟩ × (1 + p^r ℤ_p)` consists
of norms: `p = N(ζ - 1)`, and `N(y) = y^{φ(p^r)}` for `y ∈ ℚ_p`, where every `u ≡ 1 mod p^r` is a
`φ(p^r)`-th power for `p` odd (`PadicInt.exists_pow_totient_eq`); for `p = 2`, `r = n + 2`, the
elements of `1 + 2^{r+1} ℤ_2` are `2^{r-1}`-th powers (`PadicInt.exists_pow_two_pow_eq`) and the
other class of `1 + 2^r ℤ_2` is that of `5^{2^n} = N(2 + ζ^{2^n})`
(`IsPrimitiveRoot.norm_two_add_pow_eq`, `PadicInt.exists_isUnit_five_pow_two_pow`). -/
-- blueprint: thm:cyclotomic-norm-group
theorem IsCyclotomicExtension.Padic.mem_range_norm_iff (p : ℕ) [hp : Fact p.Prime] (r : ℕ)
    (L : Type) [Field L] [Algebra ℚ_[p] L] [IsCyclotomicExtension {p ^ r} ℚ_[p] L]
    (x : ℚ_[p]ˣ) :
    x ∈ (Units.map (Algebra.norm ℚ_[p] : L →* ℚ_[p])).range ↔
      ∃ (k : ℤ) (u : ℚ_[p]), ‖u‖ = 1 ∧ ‖u - 1‖ ≤ ‖(p : ℚ_[p]) ^ r‖ ∧
        (x : ℚ_[p]) = p ^ k * u := by
  have : FiniteDimensional ℚ_[p] L := IsCyclotomicExtension.finiteDimensional {p ^ r} ℚ_[p] L
  have : IsAbelianGalois ℚ_[p] L := IsCyclotomicExtension.isAbelianGalois {p ^ r} ℚ_[p] L
  have hirr := Padic.irreducible_cyclotomic_prime_pow p r
  have hfin : Module.finrank ℚ_[p] L = (p ^ r).totient := IsCyclotomicExtension.finrank L hirr
  have htot : (p ^ r).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.out.pos _)).ne'
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  set N := (Units.map (Algebra.norm ℚ_[p] : L →* ℚ_[p])).range with hNdef
  -- the norm group has index `[L : ℚ_p] = φ(p ^ r)` (local reciprocity)
  have hNindex : N.index = (p ^ r).totient := by
    rw [← hfin, ← IsGalois.card_aut_eq_finrank, Subgroup.index,
      Nat.card_congr (LocalField.normResidueMulEquiv ℚ_[p] L).toEquiv]
    open scoped IsMulCommutative in
    exact (Nat.card_congr (Group.Abelianization.equivOfComm (H := Gal(L/ℚ_[p]))).toEquiv).symm
  -- norms of elements of `ℚ_p`
  have hnorm (y : ℚ_[p]ˣ) : y ^ (p ^ r).totient ∈ N :=
    ⟨Units.map (algebraMap ℚ_[p] L : ℚ_[p] →* L) y, Units.ext (by simp [hfin])⟩
  -- the subgroup `⟨p⟩ × (1 + p ^ r ℤ_p)`
  let ι : ℤ_[p]ˣ →* ℚ_[p]ˣ := Units.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).toMonoidHom
  have hι (u : ℤ_[p]ˣ) : ((ι u : ℚ_[p]ˣ) : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) := rfl
  let U : Subgroup ℤ_[p]ˣ :=
    (Units.map (PadicInt.toZModPow r : ℤ_[p] →+* ZMod (p ^ r)).toMonoidHom).ker
  have hU (u : ℤ_[p]ˣ) : u ∈ U ↔ PadicInt.toZModPow r (u : ℤ_[p]) = 1 := by
    simp [U, MonoidHom.mem_ker, Units.ext_iff]
  let pu : ℚ_[p]ˣ := Units.mk0 p hp0
  let H : Subgroup ℚ_[p]ˣ := Subgroup.zpowers pu ⊔ U.map ι
  -- a unit of `ℤ_p` which is a `φ(p ^ r)`-th power is a norm
  have hpow (u : ℤ_[p]ˣ) (y : ℤ_[p]) (hy : y ^ (p ^ r).totient = u) : ι u ∈ N := by
    have hy0 : (y : ℚ_[p]) ≠ 0 := by
      rintro h
      rw [PadicInt.coe_eq_zero] at h
      rw [h, zero_pow htot] at hy
      exact u.ne_zero hy.symm
    have he : Units.mk0 (y : ℚ_[p]) hy0 ^ (p ^ r).totient = ι u :=
      Units.ext (by rw [hι, ← hy, Units.val_pow_eq_pow_val, Units.val_mk0, PadicInt.coe_pow])
    exact he ▸ hnorm (Units.mk0 _ hy0)
  -- `H ≤ N`
  have hHN : H ≤ N := by
    by_cases h1 : (p ^ r).totient = 1
    · intro y _
      simpa [h1] using hnorm y
    have hr : r ≠ 0 := by rintro rfl; simp at h1
    have h2 : p ^ r ≠ 2 := by intro h; rw [h] at h1; simp at h1
    refine sup_le ?_ ?_
    · -- `p = N(ζ - 1)`
      rw [Subgroup.zpowers_le]
      have hζ := IsCyclotomicExtension.zeta_spec (p ^ r) ℚ_[p] L
      have hn : Algebra.norm ℚ_[p] (IsCyclotomicExtension.zeta (p ^ r) ℚ_[p] L - 1) = p := by
        rw [hζ.sub_one_norm_isPrimePow (hp.out.isPrimePow.pow hr) hirr h2, Nat.pow_minFac hr,
          hp.out.minFac_eq]
      have hne : IsCyclotomicExtension.zeta (p ^ r) ℚ_[p] L - 1 ≠ 0 :=
        sub_ne_zero.2 (hζ.ne_one (Nat.one_lt_pow hr hp.out.one_lt))
      exact ⟨Units.mk0 _ hne, Units.ext (by simp [pu, hn])⟩
    · rw [Subgroup.map_le_iff_le_comap]
      intro u hu
      rw [Subgroup.mem_comap]
      obtain ⟨s, hs⟩ := (PadicInt.toZModPow_eq_one_iff r _).1 ((hU u).1 hu)
      by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by
          rcases r with _ | _ | r
          · exact absurd rfl hr
          · simp at h2
          · omega⟩
        have htot2 : (2 ^ (n + 2)).totient = 2 ^ (n + 1) := by
          rw [Nat.totient_prime_pow_succ Nat.prime_two]
          simp [pow_succ]
        -- the elements of `1 + 2 ^ (n + 3) ℤ_2` are norms
        have hU3 (v : ℤ_[2]ˣ) (t : ℤ_[2]) (ht : (v : ℤ_[2]) = 1 + 2 ^ (n + 3) * t) :
            ι v ∈ N := by
          obtain ⟨y, hy⟩ := PadicInt.exists_pow_two_pow_eq n t
          exact hpow v y (by rw [htot2, hy, ht])
        -- `5 ^ (2 ^ n) = N(2 + i)` is a norm
        obtain ⟨β, hβ, h5⟩ := PadicInt.exists_isUnit_five_pow_two_pow n
        have hc : IsUnit ((5 : ℤ_[2]) ^ 2 ^ n) := by
          rw [PadicInt.isUnit_iff, norm_pow]
          have : ‖(5 : ℤ_[2])‖ = 1 := by
            rw [show (5 : ℤ_[2]) = ((5 : ℕ) : ℤ_[2]) by norm_num,
              PadicInt.norm_natCast_eq_one_iff]
            norm_num
          rw [this, one_pow]
        have hcN : ι hc.unit ∈ N := by
          have hζ := IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ_[2] L
          have hirr4 : Irreducible (cyclotomic 4 ℚ_[2]) := by
            simpa using Padic.irreducible_cyclotomic_prime_pow 2 2
          have hn := hζ.norm_two_add_pow_eq hirr4 (by rw [hfin, htot2])
          have hne : (2 : L) + IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ_[2] L ^ 2 ^ n ≠ 0 := by
            intro h0
            rw [h0, Algebra.norm_zero] at hn
            exact pow_ne_zero _ (by norm_num) hn.symm
          refine ⟨Units.mk0 _ hne, Units.ext ?_⟩
          rw [hι, IsUnit.unit_spec]
          simp only [Units.coe_map, Units.val_mk0]
          rw [hn, PadicInt.coe_pow]
          rfl
        by_cases hsu : IsUnit s
        · obtain ⟨γ, hγ⟩ := PadicInt.exists_sub_eq_two_mul_of_isUnit hsu hβ
          have hmem : ι (u * hc.unit⁻¹) ∈ N := hU3 _ (γ * (hc.unit⁻¹ : ℤ_[2]ˣ)) (by
            rw [Units.val_mul]
            have hcu : ((hc.unit : ℤ_[2]ˣ) : ℤ_[2]) * ((hc.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) = 1 :=
              Units.mul_inv _
            rw [IsUnit.unit_spec] at hcu
            push_cast at hs
            linear_combination ((hc.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * hs +
              2 ^ (n + 2) * ((hc.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * hγ -
              ((hc.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * h5 + hcu)
          simpa using N.mul_mem hmem hcN
        · have hsm : s ∈ IsLocalRing.maximalIdeal ℤ_[2] := hsu
          rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hsm
          obtain ⟨t, rfl⟩ := hsm
          exact hU3 u t (by rw [hs]; push_cast; ring)
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
        obtain ⟨y, hy⟩ := PadicInt.exists_pow_totient_eq hp2 n s
        refine hpow u y ?_
        rw [Nat.totient_prime_pow_succ hp.out, mul_comm, hy, hs]
  -- `[ℚ_pˣ : H] ≤ φ(p ^ r)`: `ℤ_pˣ / (1 + p ^ r ℤ_p) ↠ ℚ_pˣ / H`
  have hUker : U ≤ ((QuotientGroup.mk' H).comp ι).ker := by
    intro u hu
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact Subgroup.mem_sup_right (Subgroup.mem_map_of_mem ι hu)
  let g := QuotientGroup.lift U ((QuotientGroup.mk' H).comp ι) hUker
  have hg : Function.Surjective g := by
    intro q
    induction q using QuotientGroup.induction_on with | H x => ?_
    obtain ⟨k, u, hx⟩ := Padic.exists_eq_zpow_mul_units x
    refine ⟨QuotientGroup.mk u, ?_⟩
    rw [QuotientGroup.lift_mk, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    have : (ι u)⁻¹ * x = pu ^ k := Units.ext (by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, hι, hx, Units.val_zpow_eq_zpow_val,
        Units.val_mk0]
      have : ((u : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
        rw [Ne, PadicInt.coe_eq_zero]; exact u.ne_zero
      field_simp)
    rw [this]
    exact Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers pu k)
  have hUcard := PadicInt.card_quotient_ker_units_map_toZModPow (p := p) r
  have : Finite (ℤ_[p]ˣ ⧸ U) := Nat.finite_of_card_ne_zero (by rw [hUcard]; exact htot)
  have : Finite (ℚ_[p]ˣ ⧸ H) := Finite.of_surjective g hg
  have hHle : H.index ≤ (p ^ r).totient := hUcard ▸ Nat.card_le_card_of_surjective g hg
  have hH0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  -- `H = N`
  have : N.FiniteIndex := ⟨by rw [hNindex]; exact htot⟩
  have hidx : H.index = N.index := le_antisymm (hNindex ▸ hHle)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hH0) (Subgroup.index_dvd_of_le hHN))
  have hHeq : H = N := Subgroup.eq_of_index_dvd_index hHN (hidx ▸ dvd_refl _)
  -- unfold `H`
  rw [← hHeq, Subgroup.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1 hz
    have h1 := (hU u).1 hu
    have h2 := (PadicInt.toZModPow_eq_one_iff_norm r (u : ℤ_[p])).1 h1
    have h3 : ‖((u : ℤ_[p]) : ℚ_[p])‖ = 1 := PadicInt.norm_def.symm.trans (PadicInt.norm_units u)
    refine ⟨k, (u : ℤ_[p]), h3, h2, ?_⟩
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, hι, Units.val_mk0]
  · rintro ⟨k, u, hu1, hu, hx⟩
    refine ⟨pu ^ k, Subgroup.zpow_mem_zpowers pu k, ι (PadicInt.mkUnits hu1),
      Subgroup.mem_map_of_mem ι ((hU _).2 ?_), Units.ext ?_⟩
    · rw [PadicInt.toZModPow_eq_one_iff_norm]
      simpa using hu
    · rw [Units.val_mul, Units.val_zpow_eq_zpow_val, hι, hx]
      simp [pu]

open IsDedekindDomain in
/-- **The completion of `ℚ` at `p` is `ℚ_[p]`**: for the finite place `v` of `ℚ` above the prime
`p`, there is a ring isomorphism `e : K_v ≃+* ℚ_[p]` comparing the valuation of `K_v` with the
`p`-adic norm, `v(x) ≤ v(y) ↔ ‖e x‖ ≤ ‖e y‖`. The place is `v = (ℤ)_{(q)}` for a height-one prime
`(q)` of `ℤ` (`HeightOneSpectrum.exists_toFinitePlace_eq`), with `q = p` since `v(p) < 1`, and `e`
is Mathlib's `Rat.HeightOneSpectrum.adicCompletion.padicEquiv` (which carries `𝒪_v` onto `ℤ_[p]`)
after `HeightOneSpectrum.adicCompletionRingEquiv` (which preserves the valuations). (Not in NSW;
bookkeeping for `thm:cyclotomic-norm-group`.) -/
-- blueprint: thm:cyclotomic-norm-group
theorem IsGlobalField.FinitePlace.exists_padic_ringEquiv (p : ℕ) [hp : Fact p.Prime]
    (v : IsGlobalField.FinitePlace ℚ) (hv : v.val.valuation (p : ℚ) < 1) :
    ∃ e : v.completion ≃+* ℚ_[p], ∀ x y : v.completion,
      Valued.v x ≤ Valued.v y ↔ ‖e x‖ ≤ ‖e y‖ := by
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.exists_toFinitePlace_eq (R := ℤ) v (fun r => by simp)
  have hq : (Rat.HeightOneSpectrum.primesEquiv w : ℕ) = p := by
    have : Fact (Rat.HeightOneSpectrum.primesEquiv w : ℕ).Prime :=
      ⟨(Rat.HeightOneSpectrum.primesEquiv w).property⟩
    have h1 : w.valuation ℚ (p : ℚ) < 1 := by
      rw [HeightOneSpectrum.coe_toFinitePlace,
        HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at hv
      exact ((Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one).2 hv
    have h2 := (Rat.HeightOneSpectrum.valuation_equiv_padicValuation w).lt_one_iff_lt_one.1 h1
    rw [Rat.padicValuation_natCast, Int.padicValuation_lt_one_iff, Int.natCast_dvd_natCast] at h2
    exact (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.primesEquiv w).property hp.out).1 h2
  subst hq
  set e₂ := Rat.HeightOneSpectrum.adicCompletion.padicEquiv w
  have hint (x : w.adicCompletion ℚ) : Valued.v x ≤ 1 ↔ ‖e₂ x‖ ≤ 1 := by
    have hb := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn w
    rw [← HeightOneSpectrum.mem_adicCompletionIntegers, ← PadicInt.mem_subring_iff]
    refine ⟨fun h => hb.mapsTo h, fun h => ?_⟩
    obtain ⟨x', hx', he⟩ := hb.surjOn h
    rwa [← e₂.injective he]
  have hcmp (a b : w.adicCompletion ℚ) : Valued.v a ≤ Valued.v b ↔ ‖e₂ a‖ ≤ ‖e₂ b‖ := by
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    have hb' : 0 < Valued.v b := (Valuation.pos_iff _).2 hb
    have hb'' : 0 < ‖e₂ b‖ := norm_pos_iff.2 ((map_ne_zero e₂).2 hb)
    rw [← div_le_one₀ hb', ← map_div₀, hint, map_div₀, norm_div, div_le_one₀ hb'']
  refine ⟨(HeightOneSpectrum.adicCompletionRingEquiv ℚ w).symm.toRingEquiv.trans e₂.toRingEquiv,
    fun x y => ?_⟩
  rw [← HeightOneSpectrum.valued_adicCompletionRingEquiv_symm_apply ℚ w x,
    ← HeightOneSpectrum.valued_adicCompletionRingEquiv_symm_apply ℚ w y, hcmp]
  rfl
