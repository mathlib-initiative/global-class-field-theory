/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.SecondInequality.ArtinSchreierNorm
public import GlobalClassFieldTheory.SecondInequality.LocalIndices
public import GlobalClassFieldTheory.IdeleCohomology.GaloisAction

import GlobalClassFieldTheory.Foundations.SUnits

/-!
# The Artin–Schreier reciprocity law

For a global field `K` of characteristic `p`, `b ∈ K` and `x ∈ Kˣ`, the local Artin–Schreier
symbols `[b, x)_v` of local-cft's reciprocity maps at the completions `K_v` sum to zero:
`∑_v [b, x)_v = 0`.

## Main definitions

* `IsGlobalField.FinitePlace.artinSchreierSymbol`: the local symbol `[b, x)_v ∈ 𝔽_p` at a finite
  place.

## Main statements

* `IsGlobalField.FinitePlace.artinSchreierSymbol_of_mem`: the unramified normalisation
  `[b, x)_v = v(x) · Tr_{κ(v)/𝔽_p}(b̄)` for `b` integral at `v`.
* `IsGlobalField.FinitePlace.hasFiniteSupport_artinSchreierSymbol`: finitely many symbols are
  nonzero.
* `IsGlobalField.finsum_artinSchreierSymbol_algebraMap_eq`: for `L / K` finite and `b ∈ K`,
  `∑_w [b, x)_w = ∑_v [b, N_{L/K}(x))_v`.
* `IsGlobalField.finsum_artinSchreierSymbol_eq_zero`: the reciprocity law `∑_v [b, x)_v = 0`.

## Implementation notes

This file formalises Step 3 of the node `thm:second-inequality-artin-schreier` of blueprint
chapter `chap:second-inequality`. The proof needs neither residues nor Riemann–Roch: the local
symbols are norm functorial (`LocalField.artinSchreierSymbol_norm`), so for `b` transcendental
over `𝔽_p` the sum for `K` is the sum for `𝔽_p(t) ≅ 𝔽_p(b) ⊆ K` at `t` and the norm of `x`; on
`𝔽_p(b)` the symbols `[b, Q(b))_v`, `Q ∈ 𝔽_p[X]` monic irreducible, are computed at every place
from the unramified normalisation, `[z, z) = 0` and the conductor bound, and they sum to zero by
the product formula. A constant `b` (algebraic over `𝔽_p`) is integral at every place, and its
symbols are given directly by the unramified normalisation.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.1); the
  reciprocity law for Artin–Schreier symbols is not in NSW (classically it is Schmid's formula and
  the residue theorem)

## Tags

Artin–Schreier symbol, reciprocity law, product formula, function field
-/

@[expose] public section

open IsDedekindDomain ValuativeRel IsLocalRing
open scoped NNReal

namespace LocalField

open Polynomial

section Poles

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- **A monic polynomial at a pole**: for `b` with `v(b) > 1` and a monic `Q ∈ 𝒪_K[X]` of positive
degree `d`, `Q(b) = bᵈ (1 + a b⁻¹ + b⁻² T(b⁻¹))` with `a` the next-to-leading coefficient of `Q` and
`T ∈ 𝒪_K[X]` (`T = divX (divX (reverse Q))`). (Not in NSW; bookkeeping.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem exists_eval_eq_pow_mul_one_add {b : K} (hb : b ≠ 0) {Q : K[X]} (hQ : Q.Monic)
    (hcoeff : ∀ i, valuation K (Q.coeff i) ≤ 1) :
    ∃ T : K[X], (∀ i, valuation K (T.coeff i) ≤ 1) ∧
      Q.eval b = b ^ Q.natDegree * (1 + Q.nextCoeff * b⁻¹ + b⁻¹ ^ 2 * T.eval b⁻¹) := by
  refine ⟨Q.reverse.divX.divX, fun i => ?_, ?_⟩
  · rw [coeff_divX, coeff_divX, coeff_reverse]
    exact hcoeff _
  · have hrev : Q.reverse = C 1 + X * (C Q.nextCoeff + X * Q.reverse.divX.divX) := by
      set T := Q.reverse.divX.divX
      have h1 := X_mul_divX_add Q.reverse
      have h2 := X_mul_divX_add Q.reverse.divX
      rw [coeff_zero_reverse, hQ.leadingCoeff] at h1
      rw [coeff_divX, zero_add, coeff_one_reverse] at h2
      rw [← h1, ← h2]
      ring
    have : Invertible b := invertibleOfNonzero hb
    have h := eval₂_reverse_mul_pow (RingHom.id K) b Q
    rw [hrev] at h
    simp only [eval₂_add, eval₂_C, eval₂_mul, eval₂_X, RingHom.id_apply, invOf_eq_inv] at h
    rw [eval, ← h, ← eval₂_id]
    ring

/-- **The valuation of a monic polynomial at a pole**: for `v(b) > 1` and a monic `Q ∈ 𝒪_K[X]`,
`v_K(Q(b)) = deg Q · v_K(b)` (`LocalField.exists_eval_eq_pow_mul_one_add`). (Not in NSW;
standard.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem addVal_eval_of_one_lt_valuation {b : K} (hb : 1 < valuation K b) {Q : K[X]}
    (hQ : Q.Monic) (hd : 0 < Q.natDegree) (hcoeff : ∀ i, valuation K (Q.coeff i) ≤ 1)
    (hQb : Q.eval b ≠ 0) :
    addVal K (Additive.ofMul (Units.mk0 (Q.eval b) hQb)) =
      Q.natDegree * addVal K (Additive.ofMul (Units.mk0 b
        (fun h => by rw [h, map_zero] at hb; exact not_lt_of_ge zero_le hb))) := by
  have hb0 : b ≠ 0 := fun h => by rw [h, map_zero] at hb; exact not_lt_of_ge zero_le hb
  obtain ⟨T, hT, heval⟩ := exists_eval_eq_pow_mul_one_add K hb0 hQ hcoeff
  have hu1 : valuation K b⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hb
  have ha1 : valuation K Q.nextCoeff ≤ 1 := by rw [nextCoeff_of_natDegree_pos hd]; exact hcoeff _
  have hTu : valuation K (T.eval b⁻¹) ≤ 1 := by
    rw [eval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (hT i) (pow_le_one' hu1.le i)
  have hsmall : valuation K (Q.nextCoeff * b⁻¹ + b⁻¹ ^ 2 * T.eval b⁻¹) < 1 := by
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]; exact (mul_le_of_le_one_left' ha1).trans_lt hu1
    · rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right' hTu).trans_lt (pow_lt_one₀ zero_le hu1 two_ne_zero)
  have hW : 1 + Q.nextCoeff * b⁻¹ + b⁻¹ ^ 2 * T.eval b⁻¹ ≠ 0 := by
    rw [add_assoc]; exact one_add_ne_zero_of_valuation_lt_one K hsmall
  have hWv : valuation K (1 + Q.nextCoeff * b⁻¹ + b⁻¹ ^ 2 * T.eval b⁻¹) = 1 := by
    rw [add_assoc, Valuation.map_one_add_of_lt _ hsmall]
  -- `Q(b) = bᵈ W` with `v(W) = 1`
  have hfac : Units.mk0 (Q.eval b) hQb = Units.mk0 b hb0 ^ Q.natDegree * Units.mk0 _ hW :=
    Units.ext (by rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0,
      Units.val_mk0, heval])
  have hW0 : addVal K (Additive.ofMul (Units.mk0 _ hW)) = 0 := by
    have h := valuation_eq_zpow_addVal K (Units.mk0 _ hW)
    rw [Units.val_mk0, hWv] at h
    exact (zpow_eq_one_iff_right₀ (valuation_uniformizerUnit_pos K).le
      (valuation_uniformizerUnit_lt_one K).ne).1 h.symm
  rw [hfac, ofMul_mul, map_add, hW0, add_zero, ofMul_pow, map_nsmul, nsmul_eq_mul]

variable (p : ℕ) [Fact p.Prime] [CharP K p]

open IsLocalRing in
/-- **The Artin–Schreier symbol of a monic polynomial at a pole**: for a nonarchimedean local field
`K` of characteristic `p`, `b ∈ K` with `v(b) > 1` and a monic `Q ∈ 𝒪_K[X]` of positive degree with
next-to-leading coefficient `a`, `[b, Q(b)) = -v_K(b) · Tr_{𝓀_K/𝔽_p}(ā)`. Write
`Q(b) = bᵈ (1 + a u) w` with `u = b⁻¹` (`LocalField.exists_eval_eq_pow_mul_one_add`) and
`w ∈ 1 + u² 𝒪_K`: `[b, bᵈ) = d [b, b) = 0`, `[b, w) = 0` by the conductor bound, and
`[u⁻¹, 1 + a u) = v_K(u) Tr(ā)` (`LocalField.artinSchreierSymbol_inv_one_add_mul`). (Not in NSW;
the symbols at the poles in the Artin–Schreier reciprocity law.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem artinSchreierSymbol_eval_of_one_lt_valuation {b : K} (hb : 1 < valuation K b)
    {Q : K[X]} (hQ : Q.Monic) (hd : 0 < Q.natDegree) (hcoeff : ∀ i, valuation K (Q.coeff i) ≤ 1)
    (hQb : Q.eval b ≠ 0) :
    haveI : CharP 𝓀[K] p := charP_residueField K p
    letI : Algebra (ZMod p) 𝓀[K] := ZMod.algebra _ _
    artinSchreierSymbol p (localReciprocityMap K) b (Units.mk0 (Q.eval b) hQb) =
      Multiplicative.ofAdd (-addVal K (Additive.ofMul (Units.mk0 b
        (fun h => by rw [h, map_zero] at hb; exact not_lt_of_ge zero_le hb))) •
        Algebra.trace (ZMod p) 𝓀[K] (residue 𝒪[K] ⟨Q.nextCoeff, (Valuation.mem_integer_iff _ _).2
          (by rw [nextCoeff_of_natDegree_pos hd]; exact hcoeff _)⟩)) := by
  have : CharP 𝓀[K] p := charP_residueField K p
  let : Algebra (ZMod p) 𝓀[K] := ZMod.algebra _ _
  have hr := killsLayerNorms_localReciprocityMap K
  have hb0 : b ≠ 0 := fun h => by rw [h, map_zero] at hb; exact not_lt_of_ge zero_le hb
  have ha1 : valuation K Q.nextCoeff ≤ 1 := by rw [nextCoeff_of_natDegree_pos hd]; exact hcoeff _
  obtain ⟨T, hT, heval⟩ := exists_eval_eq_pow_mul_one_add K hb0 hQ hcoeff
  set B : Kˣ := Units.mk0 b hb0
  set u : Kˣ := B⁻¹
  have hu : (u : K) = b⁻¹ := by rw [Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [← hu] at heval
  set d := Q.natDegree
  have hu1 : valuation K (u : K) < 1 := by
    rw [hu, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hb
  have hu0 : 0 < addVal K (Additive.ofMul u) := by
    by_contra! h
    have := valuation_eq_zpow_addVal K u
    have h1 : 1 ≤ valuation K (uniformizerUnit K : K) ^ addVal K (Additive.ofMul u) :=
      one_le_zpow_of_nonpos₀ (valuation_uniformizerUnit_pos K)
        (valuation_uniformizerUnit_lt_one K).le h
    rw [← this] at h1
    exact not_lt_of_ge h1 hu1
  have hBu : addVal K (Additive.ofMul B) = -addVal K (Additive.ofMul u) := by
    rw [ofMul_inv, map_neg, neg_neg]
  set a := Q.nextCoeff
  have hTu : valuation K (T.eval (u : K)) ≤ 1 := by
    rw [eval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (hT i) (pow_le_one' hu1.le i)
  have hau : valuation K (a * u) < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_left' ha1).trans_lt hu1
  set w₁ : Kˣ := Units.mk0 (1 + a * u) (one_add_ne_zero_of_valuation_lt_one K hau)
  have hw₁v : (w₁ : K) = 1 + a * u := rfl
  have hw₁ : valuation K (w₁ : K) = 1 := by
    rw [hw₁v, Valuation.map_one_add_of_lt _ hau]
  have hTu2 : valuation K ((u : K) ^ 2 * T.eval (u : K)) < 1 := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right' hTu).trans_lt (pow_lt_one₀ zero_le hu1 two_ne_zero)
  set W : Kˣ := Units.mk0 (1 + a * u + (u : K) ^ 2 * T.eval (u : K))
    (by
      rw [add_assoc]
      refine one_add_ne_zero_of_valuation_lt_one K ?_
      exact (Valuation.map_add _ _ _).trans_lt (max_lt hau hTu2))
  have hWv : (W : K) = 1 + a * u + (u : K) ^ 2 * T.eval (u : K) := rfl
  have hfac : Units.mk0 (Q.eval b) hQb = B ^ d * (w₁ * (w₁⁻¹ * W)) := by
    rw [mul_inv_cancel_left]
    exact Units.ext (by rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, hWv,
      show (B : K) = b from rfl, heval])
  -- `[b, bᵈ) = 0`
  have hBB : artinSchreierSymbol p (localReciprocityMap K) b (B ^ d) = 1 := by
    rw [map_pow, artinSchreierSymbol_apply_self p _ hr hb0, one_pow]
  -- `[b, w₁⁻¹ W) = 0`: conductor bound
  have hconductor : artinSchreierSymbol p (localReciprocityMap K) b (w₁⁻¹ * W) = 1 := by
    refine artinSchreierSymbol_apply_eq_one_of_valuation_lt_one K p _ hr ?_
    have hw0 : (w₁ : K) ≠ 0 := w₁.ne_zero
    have hbu : b * (u : K) = 1 := by rw [hu, mul_inv_cancel₀ hb0]
    have heq : b * (((w₁⁻¹ * W : Kˣ) : K) - 1) = (u : K) * T.eval (u : K) / w₁ := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, hWv, eq_div_iff hw0, hw₁v]
      rw [hw₁v] at hw0
      field_simp
      linear_combination (↑u * T.eval ↑u) * hbu
    rw [heq, map_div₀, hw₁, div_one, map_mul]
    exact (mul_le_of_le_one_right' hTu).trans_lt hu1
  -- `[b, w₁) = [u⁻¹, 1 + a u) = v(u) Tr(ā)`
  have hbinv : (u : K)⁻¹ = b := by rw [hu, inv_inv]
  have hw₁sym := artinSchreierSymbol_inv_one_add_mul K p hu0 ha1
  rw [hbinv] at hw₁sym
  rw [hfac, map_mul, map_mul, hBB, hconductor, one_mul, mul_one, hw₁sym, hBu, neg_neg]

end Poles

end LocalField

namespace IsGlobalField

section ArtinSchreierReciprocity

variable {K : Type} [Field K] [IsGlobalField K]

omit [IsGlobalField K] in
/-- An element of `K` integral at a finite place `v` has valuation at most `1` in `K_v` for
local-cft's valuation. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.valuation_algebraMap_le_one (v : FinitePlace K) {b : K} (hb : b ∈ v.val) :
    valuation v.completion (algebraMap K v.completion b) ≤ 1 :=
  (ValuativeRel.isEquiv (valuation v.completion) Valued.v).le_one_iff_le_one.2
    ((v.algebraMap_mem_integers_iff b).2 hb)

omit [IsGlobalField K] in
/-- An element of `K` is integral at a finite place `v` iff its image in `K_v` has valuation at
most `1` for local-cft's valuation. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.valuation_algebraMap_le_one_iff (v : FinitePlace K) (b : K) :
    valuation v.completion (algebraMap K v.completion b) ≤ 1 ↔ b ∈ v.val :=
  (ValuativeRel.isEquiv (valuation v.completion) Valued.v).le_one_iff_le_one.trans
    (v.algebraMap_mem_integers_iff b)

/-- A unit of `K` at a finite place `v` has valuation `0` there. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.addVal_eq_zero_of_mem (v : FinitePlace K) {x : Kˣ} (hx : (x : K) ∈ v.val)
    (hx' : ((x⁻¹ : Kˣ) : K) ∈ v.val) :
    LocalField.addVal v.completion
      (Additive.ofMul (Units.map (algebraMap K v.completion : K →* v.completion) x)) = 0 := by
  have h1 := v.valuation_algebraMap_le_one hx
  have h2 := v.valuation_algebraMap_le_one hx'
  have hval : valuation v.completion (algebraMap K v.completion x) = 1 := by
    refine le_antisymm h1 ?_
    rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀] at h2
    by_contra! h
    have h0 : 0 < valuation v.completion (algebraMap K v.completion x) :=
      (Valuation.pos_iff _).2 ((map_ne_zero _).2 x.ne_zero)
    exact (lt_irrefl (1 : ValueGroupWithZero v.completion))
      ((one_lt_inv₀ h0).2 h |>.trans_le h2)
  have h := LocalField.valuation_eq_zpow_addVal v.completion
    (Units.map (algebraMap K v.completion : K →* v.completion) x)
  rw [Units.coe_map, MonoidHom.coe_ofClass, hval] at h
  exact (zpow_eq_one_iff_right₀ (LocalField.valuation_uniformizerUnit_pos v.completion).le
    (LocalField.valuation_uniformizerUnit_lt_one v.completion).ne).1 h.symm

variable (p : ℕ) [Fact p.Prime] [CharP K p]

omit [IsGlobalField K] [Fact p.Prime] in
/-- The completion `K_v` of a field of characteristic `p` has characteristic `p`. -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.charP_completion (v : FinitePlace K) : CharP v.completion p :=
  charP_of_injective_algebraMap (algebraMap K v.completion).injective p

/-- The **local Artin–Schreier symbol** `[b, x)_v ∈ 𝔽_p` at a finite place `v` of a global field
of characteristic `p`: local-cft's symbol `χ_b(rec_{K_v}(x))` of the local reciprocity map of the
completion `K_v`, at the images of `b ∈ K` and `x ∈ Kˣ`. (Not in NSW; the local symbols of the
Artin–Schreier reciprocity law in the Artin–Schreier case of NSW (8.1.1).) -/
-- blueprint: thm:second-inequality-artin-schreier
noncomputable def FinitePlace.artinSchreierSymbol (v : FinitePlace K) (b : K) (x : Kˣ) : ZMod p :=
  haveI := v.charP_completion p
  Multiplicative.toAdd (LocalField.artinSchreierSymbol p
    (LocalField.localReciprocityMap v.completion) (algebraMap K v.completion b)
    (Units.map (algebraMap K v.completion : K →* v.completion) x))

/-- `[b, x y)_v = [b, x)_v + [b, y)_v`. -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.artinSchreierSymbol_mul (v : FinitePlace K) (b : K) (x y : Kˣ) :
    v.artinSchreierSymbol p b (x * y) =
      v.artinSchreierSymbol p b x + v.artinSchreierSymbol p b y := by
  rw [artinSchreierSymbol, artinSchreierSymbol, artinSchreierSymbol, map_mul, map_mul, toAdd_mul]

/-- `[b + b', x)_v = [b, x)_v + [b', x)_v`. -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.artinSchreierSymbol_add (v : FinitePlace K) (b b' : K) (x : Kˣ) :
    v.artinSchreierSymbol p (b + b') x =
      v.artinSchreierSymbol p b x + v.artinSchreierSymbol p b' x := by
  rw [artinSchreierSymbol, artinSchreierSymbol, artinSchreierSymbol, map_add,
    LocalField.artinSchreierSymbol_add, MonoidHom.mul_apply, toAdd_mul]

/-- `[b, b)_v = 0` for `b ≠ 0` (local-cft's `LocalField.artinSchreierSymbol_apply_self`). -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.artinSchreierSymbol_self (v : FinitePlace K) {b : K} (hb : b ≠ 0) :
    v.artinSchreierSymbol p b (Units.mk0 b hb) = 0 := by
  have := v.charP_completion p
  have h := LocalField.artinSchreierSymbol_apply_self p
    (LocalField.localReciprocityMap v.completion)
    (LocalField.killsLayerNorms_localReciprocityMap v.completion)
    ((map_ne_zero (algebraMap K v.completion)).2 hb)
  have he : Units.map (algebraMap K v.completion : K →* v.completion) (Units.mk0 b hb) =
      Units.mk0 (algebraMap K v.completion b) ((map_ne_zero (algebraMap K v.completion)).2 hb) :=
    Units.ext rfl
  rw [artinSchreierSymbol, he, h, toAdd_one]

/-- **The unramified normalisation at a place**: for `b ∈ K` integral at `v`,
`[b, x)_v = v(x) · Tr_{κ(v)/𝔽_p}(b̄)`
(`LocalField.artinSchreierSymbol_localReciprocityMap_of_valuation_le_one` at `K_v`). (Not in NSW;
the local input (U) of the Artin–Schreier reciprocity law.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.artinSchreierSymbol_of_mem (v : FinitePlace K) {b : K} (hb : b ∈ v.val)
    (x : Kˣ) :
    haveI := v.charP_completion p
    haveI : CharP 𝓀[v.completion] p := LocalField.charP_residueField v.completion p
    letI : Algebra (ZMod p) 𝓀[v.completion] := ZMod.algebra _ _
    v.artinSchreierSymbol p b x =
      LocalField.addVal v.completion
          (Additive.ofMul (Units.map (algebraMap K v.completion : K →* v.completion) x)) •
        Algebra.trace (ZMod p) 𝓀[v.completion] (residue 𝒪[v.completion]
          ⟨algebraMap K v.completion b,
            (Valuation.mem_integer_iff _ _).2 (v.valuation_algebraMap_le_one hb)⟩) := by
  have := v.charP_completion p
  rw [artinSchreierSymbol, LocalField.artinSchreierSymbol_localReciprocityMap_of_valuation_le_one
    v.completion p (v.valuation_algebraMap_le_one hb), toAdd_ofAdd]

/-- A unit of `K` is a unit at almost every finite place: `v(y) = 0` for almost all `v`. (Not in
NSW; bookkeeping.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.hasFiniteSupport_addVal (y : Kˣ) :
    (fun v : FinitePlace K ↦ LocalField.addVal v.completion (Additive.ofMul
      (Units.map (algebraMap K v.completion : K →* v.completion) y))).HasFiniteSupport := by
  refine ((FinitePlace.finite_setOf_notMem (y : K)).union (FinitePlace.finite_setOf_notMem
    ((y⁻¹ : Kˣ) : K))).subset fun v hv ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hv (v.addVal_eq_zero_of_mem h.1 h.2)


/-- **The product formula for the normalised valuations**: for a global field `K` of
characteristic `p` and `y ∈ Kˣ`, `∑_v v(y) [κ(v) : 𝔽_p] = 0`. The normalised absolute value is
`|y|_v = #κ(v) ^ (-v(y)) = p ^ (-v(y) [κ(v) : 𝔽_p])` (`LocalField.addVal_eq_neg_log`,
`FinitePlace.natCard_residueField_completion`), `∏_v |y|_v = 1`
(`IdeleGroup.absValue_unitEmbedding`), and `K` has no archimedean place. (NSW VIII §1, the product
formula, before (8.1.26).) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.finsum_addVal_mul_finrank_eq_zero (y : Kˣ) :
    ∑ᶠ v : FinitePlace K,
      (haveI := v.charP_completion p
      haveI : CharP 𝓀[v.completion] p := LocalField.charP_residueField v.completion p
      letI : Algebra (ZMod p) 𝓀[v.completion] := ZMod.algebra _ _
      LocalField.addVal v.completion
          (Additive.ofMul (Units.map (algebraMap K v.completion : K →* v.completion) y)) *
        (Module.finrank (ZMod p) 𝓀[v.completion] : ℤ)) = 0 := by
  have := NumberField.InfinitePlace.isEmpty_of_charP K p
  set n : FinitePlace K → ℤ := fun v ↦
    (haveI := v.charP_completion p
    haveI : CharP 𝓀[v.completion] p := LocalField.charP_residueField v.completion p
    letI : Algebra (ZMod p) 𝓀[v.completion] := ZMod.algebra _ _
    LocalField.addVal v.completion
        (Additive.ofMul (Units.map (algebraMap K v.completion : K →* v.completion) y)) *
      (Module.finrank (ZMod p) 𝓀[v.completion] : ℤ)) with hn
  -- `n` is finitely supported: `y` is a unit at almost every place
  have hnfin : n.HasFiniteSupport := (FinitePlace.hasFiniteSupport_addVal y).subset fun v hv h ↦
    hv (by dsimp only at h; dsimp only [n]; rw [h, zero_mul])
  -- `|y|_v = p ^ (-n v)`
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hv' (v : FinitePlace K) :
      v.normalizedAbs (algebraMap K v.completion (y : K)) = (p : ℝ≥0) ^ (-n v) := by
    have := v.charP_completion p
    have : CharP 𝓀[v.completion] p := LocalField.charP_residueField v.completion p
    let : Algebra (ZMod p) 𝓀[v.completion] := ZMod.algebra _ _
    have hy0 : Valued.v (algebraMap K v.completion y) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 y.ne_zero)
    have hval := LocalField.addVal_eq_neg_log
      (HeightOneSpectrum.valuedAdicCompletion_surjective K v.toHeightOneSpectrum)
      (Units.map (algebraMap K v.completion : K →* v.completion) y)
    have hcard : (Nat.card (IsLocalRing.ResidueField v.val) : ℝ≥0) =
        (p : ℝ≥0) ^ Module.finrank (ZMod p) 𝓀[v.completion] := by
      rw [← natCard_residueField_completion, Module.natCard_eq_pow_finrank (K := ZMod p),
        Nat.card_zmod, Nat.cast_pow]
    rw [FinitePlace.normalizedAbs, WithZeroMulInt.toNNReal_neg_apply _ hy0, hcard, ← zpow_natCast,
      ← zpow_mul]
    congr 1
    dsimp only [n]
    rw [Units.coe_map, MonoidHom.coe_ofClass] at hval
    rw [hval]
    change _ = -(-WithZero.log (Valued.v (algebraMap K v.completion (y : K))) * _)
    ring
  have hv (v : FinitePlace K) :
      Place.normalizedAbs (Sum.inl v) ((IdeleGroup.unitEmbedding K y : AdeleRing K) (Sum.inl v)) =
        (p : ℝ≥0) ^ (-n v) := hv' v
  -- the product formula `∏_v |y|_v = 1`
  have h := congrArg Units.val (IdeleGroup.absValue_unitEmbedding K y)
  rw [IdeleGroup.coe_absValue_apply, Units.val_one] at h
  have h' := (finprod_sum_type (α := FinitePlace K) (β := NumberField.InfinitePlace K)
    (IdeleGroup.hasFiniteMulSupport_normalizedAbs (IdeleGroup.unitEmbedding K y))).symm.trans h
  rw [finprod_of_isEmpty (α := NumberField.InfinitePlace K), mul_one, finprod_congr hv] at h'
  -- `∏_v p ^ (-n v) = p ^ (-∑_v n v)`
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hnfin.toFinset) fun v hv ↦
    Finset.mem_coe.2 ((Set.Finite.mem_toFinset _).2 fun h0 ↦ by
      rw [Function.mem_mulSupport, h0, neg_zero, zpow_zero] at hv
      exact hv rfl)] at h'
  have hprod (s : Finset (FinitePlace K)) :
      ∏ v ∈ s, (p : ℝ≥0) ^ (-n v) = (p : ℝ≥0) ^ (-∑ v ∈ s, n v) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, neg_add,
        zpow_add₀ hp0]
  rw [hprod, zpow_eq_one_iff_right₀ zero_le (by exact_mod_cast (Fact.out : p.Prime).ne_one),
    neg_eq_zero] at h'
  rw [finsum_eq_sum n hnfin, h']

/-- **Sums of local terms controlled by a principal divisor**: if `T_v = -(n_v a)` with
`d n_v = v(y) [κ(v) : 𝔽_p]` for some `y ∈ Kˣ`, `d ≠ 0` and `a ∈ 𝔽_p`, then `∑_v T_v = 0`: `n` is
finitely supported and `d ∑_v n_v = 0` by the product formula
(`FinitePlace.finsum_addVal_mul_finrank_eq_zero`). (Not in NSW; the final count in the
Artin–Schreier reciprocity law.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem finsum_eq_zero_of_forall_eq_neg_mul (y : Kˣ) {d : ℕ} (hd : d ≠ 0) (a : ZMod p)
    (T : FinitePlace K → ZMod p) (n : FinitePlace K → ℤ) (hT : ∀ v, T v = -((n v : ZMod p) * a))
    (hn : ∀ v, (d : ℤ) * n v =
      (haveI := v.charP_completion p
      haveI : CharP 𝓀[v.completion] p := LocalField.charP_residueField v.completion p
      letI : Algebra (ZMod p) 𝓀[v.completion] := ZMod.algebra _ _
      LocalField.addVal v.completion
          (Additive.ofMul (Units.map (algebraMap K v.completion : K →* v.completion) y)) *
        (Module.finrank (ZMod p) 𝓀[v.completion] : ℤ))) :
    ∑ᶠ v, T v = 0 := by
  have hnfin : n.HasFiniteSupport := (FinitePlace.hasFiniteSupport_addVal y).subset fun v hv h ↦
    hv (by
      have h' := hn v
      dsimp only at h h'
      rw [h, zero_mul] at h'
      exact (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hd))
  have hsum : ∑ᶠ v, n v = 0 := by
    have h := FinitePlace.finsum_addVal_mul_finrank_eq_zero p y
    rw [← finsum_congr hn, ← mul_finsum] at h
    exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hd)
  have hcast : ∑ᶠ v, (n v : ZMod p) = ((∑ᶠ v, n v : ℤ) : ZMod p) :=
    (map_finsum (Int.castRingHom (ZMod p)) hnfin).symm
  rw [finsum_congr hT, finsum_neg_distrib, ← finsum_mul, hcast, hsum, Int.cast_zero, zero_mul,
    neg_zero]

/-- **Finitely many local symbols are nonzero**: `[b, x)_v = 0` wherever `b`, `x` and `x⁻¹` are
integral at `v` (`FinitePlace.artinSchreierSymbol_of_mem`), i.e. outside finitely many places
(`FinitePlace.finite_setOf_notMem`). (Not in NSW; the sum `∑_v [b, x)_v` is finite.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.hasFiniteSupport_artinSchreierSymbol (b : K) (x : Kˣ) :
    (fun v : FinitePlace K ↦ v.artinSchreierSymbol p b x).HasFiniteSupport := by
  refine (((FinitePlace.finite_setOf_notMem b).union (FinitePlace.finite_setOf_notMem
    (x : K))).union (FinitePlace.finite_setOf_notMem ((x⁻¹ : Kˣ) : K))).subset fun v hv ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  obtain ⟨⟨hb, hx⟩, hx'⟩ := h
  refine hv ?_
  dsimp only
  rw [v.artinSchreierSymbol_of_mem p hb, v.addVal_eq_zero_of_mem hx hx', zero_smul]

end ArtinSchreierReciprocity

section Norm

variable {K : Type} [Field K] [IsGlobalField K] {L : Type} [Field L] [Algebra K L]
  [IsGlobalField L] [FiniteDimensional K L]

/-- **The norm is the product of the local norms**, at a finite place: for `L / K` finite, `x ∈ L`
and a finite place `v` of `K`, `N_{L/K}(x) = ∏_{w ∣ v} N_{L_w/K_v}(x)` in `K_v`
(`Place.algebraMap_norm_eq_finprod` at `v`, the places of `L` over a finite place being finite).
(NSW VIII §1; bookkeeping between places and finite places.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.algebraMap_norm_eq_finprod (v : FinitePlace K) (x : L) :
    algebraMap K v.completion (Algebra.norm K x) =
      ∏ᶠ w : {w : FinitePlace L // w.comap K = v},
        haveI : w.val.LiesOver v := ⟨congrArg Subtype.val w.property⟩
        Algebra.norm v.completion (algebraMap L w.val.completion x) := by
  have h := Place.algebraMap_norm_eq_finprod (L := L) (Sum.inl v) x
  -- the places of `L` over `inl v` are the `inl w`, `w ∣ v`
  let e : {w : FinitePlace L // w.comap K = v} ≃ {w : Place L // w.comap K = Sum.inl v} :=
    Equiv.ofBijective (fun w => ⟨Sum.inl w.val, congrArg Sum.inl w.property⟩)
      ⟨fun w₁ w₂ h12 => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h12)), by
        rintro ⟨w | w, hw⟩
        · exact ⟨⟨w, Sum.inl_injective hw⟩, rfl⟩
        · exact (Sum.inr_ne_inl hw).elim⟩
  refine h.trans ((finprod_comp_equiv e (M := v.completion)).symm.trans
    (finprod_congr fun w => ?_))
  obtain ⟨w, rfl⟩ := w
  rfl

variable (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p]

/-- **Local symbols and norms, at a place**: for `L / K` finite, a finite place `v` of `K`, `b ∈ K`
and `x ∈ Lˣ`, `∑_{w ∣ v} [b, x)_w = [b, N_{L/K}(x))_v`: `N_{L/K}(x) = ∏_{w ∣ v} N_{L_w/K_v}(x)`
(`FinitePlace.algebraMap_norm_eq_finprod`) and `[b, N_{L_w/K_v}(y))_v = [b, y)_w`
(`LocalField.artinSchreierSymbol_norm`). (Not in NSW; step (iii) of the Artin–Schreier reciprocity
law.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.finsum_artinSchreierSymbol_comap_eq (v : FinitePlace K) (b : K) (x : Lˣ) :
    ∑ᶠ w : {w : FinitePlace L // w.comap K = v}, w.val.artinSchreierSymbol p (algebraMap K L b) x =
      v.artinSchreierSymbol p b (Units.map (Algebra.norm K : L →* K) x) := by
  have : Finite {w : FinitePlace L // w.comap K = v} := (FinitePlace.finite_comap_eq v).to_subtype
  have := Fintype.ofFinite {w : FinitePlace L // w.comap K = v}
  have := v.charP_completion p
  -- `(N x)_v = ∏_{w ∣ v} N_{L_w/K_v}(x_w)` as units of `K_v`
  have hN : Units.map (algebraMap K v.completion : K →* v.completion)
      (Units.map (Algebra.norm K : L →* K) x) =
      ∏ w : {w : FinitePlace L // w.comap K = v},
        haveI : w.val.LiesOver v := ⟨congrArg Subtype.val w.property⟩
        Units.map (Algebra.norm v.completion : w.val.completion →* v.completion)
          (Units.map (algebraMap L w.val.completion : L →* w.val.completion) x) := by
    refine Units.ext ?_
    rw [Units.coe_map, MonoidHom.coe_ofClass, Units.coe_map,
      FinitePlace.algebraMap_norm_eq_finprod v (x : L), finprod_eq_prod_of_fintype,
      Units.coe_prod]
    rfl
  rw [artinSchreierSymbol, hN, map_prod, toAdd_prod, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun w _ => ?_
  have : w.val.LiesOver v := ⟨congrArg Subtype.val w.property⟩
  have := w.val.charP_completion p
  rw [LocalField.artinSchreierSymbol_norm v.completion p w.val.completion, artinSchreierSymbol,
    ← IsScalarTower.algebraMap_apply K v.completion w.val.completion,
    ← IsScalarTower.algebraMap_apply K L w.val.completion]

/-- **Global norm reduction of the Artin–Schreier sums**: for `L / K` finite, `b ∈ K` and `x ∈ Lˣ`,
`∑_w [b, x)_w = ∑_v [b, N_{L/K}(x))_v`: group the places `w` of `L` by `v = w|_K`
(`FinitePlace.finsum_artinSchreierSymbol_comap_eq`). (Not in NSW; step (iii) of the Artin–Schreier
reciprocity law.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem finsum_artinSchreierSymbol_algebraMap_eq (b : K) (x : Lˣ) :
    ∑ᶠ w : FinitePlace L, w.artinSchreierSymbol p (algebraMap K L b) x =
      ∑ᶠ v : FinitePlace K, v.artinSchreierSymbol p b (Units.map (Algebra.norm K : L →* K) x) := by
  classical
  set f := fun w : FinitePlace L => w.artinSchreierSymbol p (algebraMap K L b) x with hfdef
  have hf : f.HasFiniteSupport :=
    FinitePlace.hasFiniteSupport_artinSchreierSymbol p (algebraMap K L b) x
  set S := hf.toFinset
  -- the term of `v` on the right is the sum of the terms of the places `w ∣ v` on the left
  have hg (v : FinitePlace K) : v.artinSchreierSymbol p b (Units.map (Algebra.norm K : L →* K) x) =
      ∑ w ∈ S with w.comap K = v, f w := by
    refine (FinitePlace.finsum_artinSchreierSymbol_comap_eq p v b x).symm.trans ?_
    refine (finsum_subtype_eq_finsum_cond (f := f) (fun w : FinitePlace L => w.comap K = v)).trans
      ?_
    exact finsum_cond_eq_sum_of_cond_iff f fun {w} hw ↦ by
      rw [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨hf.mem_toFinset.2 hw, h⟩, And.right⟩
  rw [finsum_eq_sum f hf, ← Finset.sum_fiberwise_of_maps_to (t := S.image (FinitePlace.comap K))
    (g := FinitePlace.comap K) fun w hw ↦ Finset.mem_image_of_mem _ hw,
    finsum_eq_sum_of_support_subset _ (s := S.image (FinitePlace.comap K)) fun v hv ↦ ?_]
  · exact Finset.sum_congr rfl fun v _ ↦ (hg v).symm
  · rw [Function.mem_support, hg] at hv
    obtain ⟨w, hw, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    exact Finset.mem_image.2 ⟨w, (Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2⟩

end Norm

section ReciprocityLaw

open Polynomial IntermediateField

variable {K : Type} [Field K] [IsGlobalField K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- **Reduction of a polynomial value**: for `b ∈ K` integral at a finite place `v` and
`P ∈ 𝔽_p[X]`, `P(b)` is integral at `v` and its residue in `κ(v)` is `P(b̄)`. (Not in NSW;
bookkeeping.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.exists_residue_eq_aeval [Algebra (ZMod p) K] (v : FinitePlace K) {b : K}
    (hb : b ∈ v.val) (P : (ZMod p)[X]) :
    haveI := v.charP_completion p
    haveI : CharP 𝓀[v.completion] p := LocalField.charP_residueField v.completion p
    letI : Algebra (ZMod p) 𝓀[v.completion] := ZMod.algebra _ _
    ∃ h : algebraMap K v.completion (aeval b P) ∈ 𝒪[v.completion],
      residue 𝒪[v.completion] ⟨_, h⟩ =
        aeval (residue 𝒪[v.completion] ⟨algebraMap K v.completion b,
          (Valuation.mem_integer_iff _ _).2 ((v.valuation_algebraMap_le_one_iff b).2 hb)⟩) P := by
  have := v.charP_completion p
  have : CharP 𝓀[v.completion] p := LocalField.charP_residueField v.completion p
  let : Algebra (ZMod p) 𝓀[v.completion] := ZMod.algebra _ _
  have : CharP 𝒪[v.completion] p := (𝒪[v.completion]).subtype.charP Subtype.val_injective p
  set bv : 𝒪[v.completion] := ⟨algebraMap K v.completion b,
      (Valuation.mem_integer_iff _ _).2 ((v.valuation_algebraMap_le_one_iff b).2 hb)⟩
  -- `P ↦ P(b)` with values in `𝒪_v`
  let χ : (ZMod p)[X] →+* 𝒪[v.completion] := eval₂RingHom (ZMod.castHom dvd_rfl _) bv
  have h1 : (𝒪[v.completion]).subtype.comp χ =
      (algebraMap K v.completion).comp (aeval b : (ZMod p)[X] →ₐ[ZMod p] K).toRingHom :=
    ringHom_ext' (RingHom.ext_zmod _ _) (by simp [χ, bv])
  have h2 : (residue 𝒪[v.completion]).comp χ =
      (aeval (residue 𝒪[v.completion] bv) : (ZMod p)[X] →ₐ[ZMod p] 𝓀[v.completion]).toRingHom :=
    ringHom_ext' (RingHom.ext_zmod _ _) (by simp [χ])
  have hχ : ((χ P : 𝒪[v.completion]) : v.completion) = algebraMap K v.completion (aeval b P) :=
    RingHom.congr_fun h1 P
  refine ⟨hχ ▸ (χ P).property, ?_⟩
  have h3 : (⟨_, hχ ▸ (χ P).property⟩ : 𝒪[v.completion]) = χ P := Subtype.ext hχ.symm
  rw [h3]
  exact RingHom.congr_fun h2 P

/-- At a place where `b` is integral and `P(b)` has a zero or a pole, `b̄` is a root of `P`.
(Not in NSW; bookkeeping.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.aeval_residue_eq_zero_of_addVal_ne_zero [Algebra (ZMod p) K]
    (v : FinitePlace K) {b : K} (hb : b ∈ v.val) (P : (ZMod p)[X]) (hPb : aeval b P ≠ 0)
    (h : LocalField.addVal v.completion (Additive.ofMul
      (Units.map (algebraMap K v.completion : K →* v.completion) (Units.mk0 _ hPb))) ≠ 0) :
    haveI := v.charP_completion p
    haveI : CharP 𝓀[v.completion] p := LocalField.charP_residueField v.completion p
    letI : Algebra (ZMod p) 𝓀[v.completion] := ZMod.algebra _ _
    aeval (residue 𝒪[v.completion] ⟨algebraMap K v.completion b,
      (Valuation.mem_integer_iff _ _).2 ((v.valuation_algebraMap_le_one_iff b).2 hb)⟩) P = 0 := by
  obtain ⟨hP, hres⟩ := v.exists_residue_eq_aeval p hb P
  rw [← hres, residue_eq_zero_iff]
  refine (Valuation.Integer.not_isUnit_iff_valuation_lt_one).2
    (lt_of_le_of_ne ((Valuation.mem_integer_iff _ _).1 hP) fun h1 ↦ h ?_)
  have h3 := LocalField.valuation_eq_zpow_addVal v.completion
    (Units.map (algebraMap K v.completion : K →* v.completion) (Units.mk0 _ hPb))
  rw [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mk0] at h3
  rw [h3] at h1
  exact (zpow_eq_one_iff_right₀ (LocalField.valuation_uniformizerUnit_pos v.completion).le
    (LocalField.valuation_uniformizerUnit_lt_one v.completion).ne).1 h1
/-- The **trace of a root**: for a finite field extension `L / F` and a root `β ∈ L` of a monic
irreducible `Q ∈ F[X]`, `Tr_{L/F}(β) = -[L : F(β)] a` with `a` the next-to-leading coefficient of
`Q`, and `deg Q · [L : F(β)] = [L : F]` (Mathlib's `trace_eq_finrank_mul_minpoly_nextCoeff`, as
`Q` is the minimal polynomial of `β`). (Not in NSW; standard.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem _root_.Algebra.trace_eq_neg_finrank_mul_nextCoeff_of_aeval_eq_zero {F L : Type*} [Field F]
    [Field L] [Algebra F L] [FiniteDimensional F L] {Q : F[X]} (hQ : Q.Monic)
    (hirr : Irreducible Q) {β : L} (hβ : aeval β Q = 0) :
    Algebra.trace F L β = -(Module.finrank F⟮β⟯ L * Q.nextCoeff) ∧
      Q.natDegree * Module.finrank F⟮β⟯ L = Module.finrank F L := by
  have hmin : minpoly F β = Q := (minpoly.eq_of_irreducible_of_monic hirr hβ hQ).symm
  refine ⟨by rw [trace_eq_finrank_mul_minpoly_nextCoeff, hmin, mul_neg], ?_⟩
  rw [← Module.finrank_mul_finrank F F⟮β⟯ L, IntermediateField.adjoin.finrank
    (.of_finite F β), hmin]

/-- **The local symbol at a place where `b` is integral and `b̄` is a root of `Q`**: if `b` is
integral at `v`, `Q ∈ 𝔽_p[X]` is monic irreducible with next-to-leading coefficient `a`, and `b̄`
is a root of `Q` whenever `v(x) ≠ 0`, then `[b, x)_v = -n a` with
`deg Q · n = v(x) [κ(v) : 𝔽_p]`: `[b, x)_v = v(x) Tr_{κ(v)/𝔽_p}(b̄)`
(`FinitePlace.artinSchreierSymbol_of_mem`) and the trace of a root
(`Algebra.trace_eq_neg_finrank_mul_nextCoeff_of_aeval_eq_zero`). (Not in NSW; a step of the
Artin–Schreier reciprocity law.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.exists_artinSchreierSymbol_eq_neg_mul_of_mem [Algebra (ZMod p) K]
    (v : FinitePlace K) {b : K} (hb : b ∈ v.val) {Q : (ZMod p)[X]} (hQ : Q.Monic)
    (hirr : Irreducible Q) (x : Kˣ)
    (hx : LocalField.addVal v.completion (Additive.ofMul
      (Units.map (algebraMap K v.completion : K →* v.completion) x)) ≠ 0 →
      haveI := v.charP_completion p
      haveI : CharP 𝓀[v.completion] p := LocalField.charP_residueField v.completion p
      letI : Algebra (ZMod p) 𝓀[v.completion] := ZMod.algebra _ _
      aeval (residue 𝒪[v.completion] ⟨algebraMap K v.completion b,
        (Valuation.mem_integer_iff _ _).2 ((v.valuation_algebraMap_le_one_iff b).2 hb)⟩) Q = 0) :
    ∃ n : ℤ, v.artinSchreierSymbol p b x = -((n : ZMod p) * Q.nextCoeff) ∧
      (Q.natDegree : ℤ) * n =
        (haveI := v.charP_completion p
        haveI : CharP 𝓀[v.completion] p := LocalField.charP_residueField v.completion p
        letI : Algebra (ZMod p) 𝓀[v.completion] := ZMod.algebra _ _
        LocalField.addVal v.completion
            (Additive.ofMul (Units.map (algebraMap K v.completion : K →* v.completion) x)) *
          (Module.finrank (ZMod p) 𝓀[v.completion] : ℤ)) := by
  have := v.charP_completion p
  have : CharP 𝓀[v.completion] p := LocalField.charP_residueField v.completion p
  let : Algebra (ZMod p) 𝓀[v.completion] := ZMod.algebra _ _
  have : FiniteDimensional (ZMod p) 𝓀[v.completion] := .of_finite
  rw [v.artinSchreierSymbol_of_mem p hb x]
  set m := LocalField.addVal v.completion
    (Additive.ofMul (Units.map (algebraMap K v.completion : K →* v.completion) x))
  by_cases hm : m = 0
  · refine ⟨0, ?_, ?_⟩
    · rw [hm, zero_smul, Int.cast_zero, zero_mul, neg_zero]
    · rw [hm, mul_zero, zero_mul]
  obtain ⟨htr, hdeg⟩ :=
    Algebra.trace_eq_neg_finrank_mul_nextCoeff_of_aeval_eq_zero hQ hirr (hx hm)
  refine ⟨m * Module.finrank (ZMod p)⟮residue 𝒪[v.completion] ⟨algebraMap K v.completion b,
        (Valuation.mem_integer_iff _ _).2 ((v.valuation_algebraMap_le_one_iff b).2 hb)⟩⟯
      𝓀[v.completion], ?_, ?_⟩
  · rw [htr, zsmul_eq_mul]
    push_cast
    ring
  · rw [← hdeg]
    push_cast
    ring

/-- **The local symbol `[b, Q(b))_v` at a pole of `b`**: if `b` is not integral at `v` and
`Q ∈ 𝔽_p[X]` is monic irreducible with next-to-leading coefficient `a`, then
`[b, Q(b))_v = -n a` with `deg Q · n = v(Q(b)) [κ(v) : 𝔽_p]`: here `n = v(b) [κ(v) : 𝔽_p]`, by
`LocalField.artinSchreierSymbol_eval_of_one_lt_valuation` (`[b, Q(b)) = -v(b) Tr(ā)`) and
`LocalField.addVal_eval_of_one_lt_valuation` (`v(Q(b)) = deg Q · v(b)`). (Not in NSW; a step of
the Artin–Schreier reciprocity law.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.exists_artinSchreierSymbol_eq_neg_mul_of_notMem [Algebra (ZMod p) K]
    (v : FinitePlace K) {b : K} (hb : b ∉ v.val) {Q : (ZMod p)[X]} (hQ : Q.Monic)
    (hirr : Irreducible Q) (hQb : aeval b Q ≠ 0) :
    ∃ n : ℤ, v.artinSchreierSymbol p b (Units.mk0 _ hQb) = -((n : ZMod p) * Q.nextCoeff) ∧
      (Q.natDegree : ℤ) * n =
        (haveI := v.charP_completion p
        haveI : CharP 𝓀[v.completion] p := LocalField.charP_residueField v.completion p
        letI : Algebra (ZMod p) 𝓀[v.completion] := ZMod.algebra _ _
        LocalField.addVal v.completion (Additive.ofMul
            (Units.map (algebraMap K v.completion : K →* v.completion) (Units.mk0 _ hQb))) *
          (Module.finrank (ZMod p) 𝓀[v.completion] : ℤ)) := by
  have := v.charP_completion p
  have : CharP 𝓀[v.completion] p := LocalField.charP_residueField v.completion p
  let : Algebra (ZMod p) 𝓀[v.completion] := ZMod.algebra _ _
  have : FiniteDimensional (ZMod p) 𝓀[v.completion] := .of_finite
  have hb1 : 1 < valuation v.completion (algebraMap K v.completion b) :=
    not_le.1 fun h ↦ hb ((v.valuation_algebraMap_le_one_iff b).1 h)
  -- `Q` over `K_v`
  set f := (algebraMap K v.completion).comp (algebraMap (ZMod p) K)
  set Qv := Q.map f
  have hQv : Qv.Monic := hQ.map f
  have hdeg : Qv.natDegree = Q.natDegree := natDegree_map f
  have hd : 0 < Qv.natDegree := hdeg ▸ hirr.natDegree_pos
  have hf (c : ZMod p) : valuation v.completion (f c) ≤ 1 := by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [map_natCast]
    exact (v.valuation_algebraMap_le_one_iff (n : K)).2 (natCast_mem _ n) |>.trans_eq'
      (by rw [map_natCast])
  have hcoeff (i : ℕ) : valuation v.completion (Qv.coeff i) ≤ 1 := by
    rw [coeff_map]; exact hf _
  have heval : Qv.eval (algebraMap K v.completion b) =
      algebraMap K v.completion (aeval b Q) := by
    rw [eval_map, aeval_def, hom_eval₂]
  have hQvb : Qv.eval (algebraMap K v.completion b) ≠ 0 := heval ▸ (_root_.map_ne_zero _).2 hQb
  have hsym := LocalField.artinSchreierSymbol_eval_of_one_lt_valuation v.completion p hb1 hQv hd
    hcoeff hQvb
  have hval := LocalField.addVal_eval_of_one_lt_valuation v.completion hb1 hQv hd hcoeff hQvb
  have hunit : Units.map (algebraMap K v.completion : K →* v.completion) (Units.mk0 _ hQb) =
      Units.mk0 _ hQvb := Units.ext (by simp [heval])
  -- the residue of a constant
  have hres (y : v.completion) (c : ZMod p) (hy : y = f c) (h : valuation v.completion y ≤ 1) :
      residue 𝒪[v.completion] ⟨y, (Valuation.mem_integer_iff _ _).2 h⟩ =
        algebraMap (ZMod p) 𝓀[v.completion] c := by
    subst hy
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
    have : (⟨f n, (Valuation.mem_integer_iff _ _).2 h⟩ : 𝒪[v.completion]) =
        (n : 𝒪[v.completion]) := Subtype.ext (by simp)
    rw [this, map_natCast, map_natCast]
  refine ⟨LocalField.addVal v.completion (Additive.ofMul (Units.mk0 (algebraMap K v.completion b)
      (fun h ↦ by rw [h, map_zero] at hb1; exact not_lt_of_ge zero_le hb1))) *
      Module.finrank (ZMod p) 𝓀[v.completion], ?_, ?_⟩
  · rw [artinSchreierSymbol, hunit, hsym, toAdd_ofAdd, hres _ Q.nextCoeff (nextCoeff_map_eq Q f)
      (by rw [nextCoeff_map_eq]; exact hf _), Algebra.trace_algebraMap, zsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  · rw [hunit, hval, hdeg]
    ring

/-- **The local symbol `[b, Q(b))_v`** for a monic irreducible `Q ∈ 𝔽_p[X]` with next-to-leading
coefficient `a`: `[b, Q(b))_v = -n_v a` with `deg Q · n_v = v(Q(b)) [κ(v) : 𝔽_p]`, at every finite
place `v` (`FinitePlace.exists_artinSchreierSymbol_eq_neg_mul_of_mem` where `b` is integral, `b̄`
being a root of `Q` wherever `v(Q(b)) ≠ 0`;
`FinitePlace.exists_artinSchreierSymbol_eq_neg_mul_of_notMem` at the poles of `b`). (Not in NSW; a
step of the Artin–Schreier reciprocity law.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.exists_artinSchreierSymbol_aeval_eq_neg_mul [Algebra (ZMod p) K]
    (v : FinitePlace K) (b : K) {Q : (ZMod p)[X]} (hQ : Q.Monic) (hirr : Irreducible Q)
    (hQb : aeval b Q ≠ 0) :
    ∃ n : ℤ, v.artinSchreierSymbol p b (Units.mk0 _ hQb) = -((n : ZMod p) * Q.nextCoeff) ∧
      (Q.natDegree : ℤ) * n =
        (haveI := v.charP_completion p
        haveI : CharP 𝓀[v.completion] p := LocalField.charP_residueField v.completion p
        letI : Algebra (ZMod p) 𝓀[v.completion] := ZMod.algebra _ _
        LocalField.addVal v.completion (Additive.ofMul
            (Units.map (algebraMap K v.completion : K →* v.completion) (Units.mk0 _ hQb))) *
          (Module.finrank (ZMod p) 𝓀[v.completion] : ℤ)) := by
  by_cases hb : b ∈ v.val
  · exact v.exists_artinSchreierSymbol_eq_neg_mul_of_mem p hb hQ hirr _
      (v.aeval_residue_eq_zero_of_addVal_ne_zero p hb Q hQb)
  · exact v.exists_artinSchreierSymbol_eq_neg_mul_of_notMem p hb hQ hirr hQb
/-- **The reciprocity law for `Q(b)`, `Q` irreducible**: for `b ∈ K` and a monic irreducible
`Q ∈ 𝔽_p[X]` with `Q(b) ≠ 0`, `∑_v [b, Q(b))_v = 0`: the local symbols are `-n_v a`
(`FinitePlace.exists_artinSchreierSymbol_aeval_eq_neg_mul`) and `∑_v n_v = 0` by the product
formula (`finsum_eq_zero_of_forall_eq_neg_mul`). (Not in NSW; a step of the Artin–Schreier
reciprocity law.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem finsum_artinSchreierSymbol_aeval_eq_zero_of_irreducible [Algebra (ZMod p) K] (b : K)
    {Q : (ZMod p)[X]} (hQ : Q.Monic) (hirr : Irreducible Q) (hQb : aeval b Q ≠ 0) :
    ∑ᶠ v : FinitePlace K, v.artinSchreierSymbol p b (Units.mk0 _ hQb) = 0 := by
  choose n hn hn' using fun v : FinitePlace K ↦
    v.exists_artinSchreierSymbol_aeval_eq_neg_mul p b hQ hirr hQb
  exact finsum_eq_zero_of_forall_eq_neg_mul p (Units.mk0 _ hQb) hirr.natDegree_pos.ne'
    Q.nextCoeff _ n hn hn'

/-- `[b, xⁿ)_v = n [b, x)_v`. -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.artinSchreierSymbol_pow (v : FinitePlace K) (b : K) (x : Kˣ) (n : ℕ) :
    v.artinSchreierSymbol p b (x ^ n) = n • v.artinSchreierSymbol p b x := by
  rw [artinSchreierSymbol, artinSchreierSymbol, map_pow, map_pow, toAdd_pow]

/-- **Constants have trivial symbols**: `[b, c)_v = 0` for `c ∈ 𝔽_pˣ`, as `c ^ (p - 1) = 1` and
`p - 1` is prime to `p`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem FinitePlace.artinSchreierSymbol_algebraMap_zmod [Algebra (ZMod p) K] (v : FinitePlace K)
    (b : K) {c : ZMod p} (hc : c ≠ 0) :
    v.artinSchreierSymbol p b
      (Units.mk0 (algebraMap (ZMod p) K c) ((_root_.map_ne_zero _).2 hc)) = 0 := by
  set u := Units.mk0 (algebraMap (ZMod p) K c) ((_root_.map_ne_zero _).2 hc)
  have hu : u ^ (p - 1) = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow,
      ZMod.pow_card_sub_one_eq_one hc, map_one, Units.val_one])
  have h1 : v.artinSchreierSymbol p b 1 = 0 := by
    have := v.artinSchreierSymbol_mul p b 1 1
    rw [mul_one] at this
    exact left_eq_add.1 this
  have h := v.artinSchreierSymbol_pow p b u (p - 1)
  rw [hu, h1, nsmul_eq_mul, Nat.cast_sub (Fact.out : p.Prime).one_lt.le, ZMod.natCast_self,
    Nat.cast_one, zero_sub, neg_one_mul, eq_comm, neg_eq_zero] at h
  exact h

/-- The sum of the local symbols is additive in `x`: `∑_v [b, x y)_v = ∑_v [b, x)_v + ∑_v [b, y)_v`
(finitely many nonzero terms, `FinitePlace.hasFiniteSupport_artinSchreierSymbol`). -/
-- blueprint: thm:second-inequality-artin-schreier
theorem finsum_artinSchreierSymbol_mul (b : K) (x y : Kˣ) :
    ∑ᶠ v : FinitePlace K, v.artinSchreierSymbol p b (x * y) =
      ∑ᶠ v : FinitePlace K, v.artinSchreierSymbol p b x +
        ∑ᶠ v : FinitePlace K, v.artinSchreierSymbol p b y := by
  rw [← finsum_add_distrib (FinitePlace.hasFiniteSupport_artinSchreierSymbol p b x)
    (FinitePlace.hasFiniteSupport_artinSchreierSymbol p b y)]
  exact finsum_congr fun v ↦ v.artinSchreierSymbol_mul p b x y

/-- **The reciprocity law for `P(b)`**: for `b ∈ K` and `P ∈ 𝔽_p[X]` with `P(b) ≠ 0`,
`∑_v [b, P(b))_v = 0`: by induction on the irreducible factors of `P`, a constant having trivial
symbols (`FinitePlace.artinSchreierSymbol_algebraMap_zmod`) and an irreducible factor being a
constant times a monic irreducible one (`finsum_artinSchreierSymbol_aeval_eq_zero_of_irreducible`).
(Not in NSW; a step of the Artin–Schreier reciprocity law.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem finsum_artinSchreierSymbol_aeval_eq_zero [Algebra (ZMod p) K] (b : K) (P : (ZMod p)[X])
    (hPb : aeval b P ≠ 0) :
    ∑ᶠ v : FinitePlace K, v.artinSchreierSymbol p b (Units.mk0 _ hPb) = 0 := by
  -- constants
  have hconst (c : ZMod p) (hc : aeval b (C c) ≠ 0) :
      ∑ᶠ v : FinitePlace K, v.artinSchreierSymbol p b (Units.mk0 _ hc) = 0 := by
    have hc0 : c ≠ 0 := by rintro rfl; exact hc (by rw [map_zero, map_zero])
    have he : Units.mk0 _ hc = Units.mk0 (algebraMap (ZMod p) K c) ((_root_.map_ne_zero _).2 hc0) :=
      Units.ext (by rw [Units.val_mk0, Units.val_mk0, aeval_C])
    rw [he]
    exact (finsum_congr fun v ↦ v.artinSchreierSymbol_algebraMap_zmod p b hc0).trans finsum_zero
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd (map_zero _) hPb
  | unit u hu =>
    obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.1 hu
    exact hconst c hPb
  | mul P Q hP hQ ih =>
    have hPb₂ : aeval b Q * aeval b P ≠ 0 := by rwa [← map_mul]
    have hQb : aeval b Q ≠ 0 := left_ne_zero_of_mul hPb₂
    have hPb' : aeval b P ≠ 0 := right_ne_zero_of_mul hPb₂
    -- `Q = C (lc Q) * Q₀` with `Q₀` monic irreducible
    have hQ0 : Q ≠ 0 := hQ.ne_zero
    set Q₀ := Q * C Q.leadingCoeff⁻¹
    have hQ₀ : Q₀.Monic := monic_mul_leadingCoeff_inv hQ0
    have hQ₀irr : Irreducible Q₀ := irreducible_mul_leadingCoeff_inv.2 hQ
    have hQeq : Q = C Q.leadingCoeff * Q₀ := by
      rw [mul_comm, mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hQ0), C_1,
        mul_one]
    have hlc : aeval b (C Q.leadingCoeff) ≠ 0 := by
      rw [hQeq, map_mul] at hQb; exact left_ne_zero_of_mul hQb
    have hQ₀b : aeval b Q₀ ≠ 0 := by
      rw [hQeq, map_mul] at hQb; exact right_ne_zero_of_mul hQb
    have hsplit : Units.mk0 _ hPb =
        Units.mk0 _ hlc * Units.mk0 _ hQ₀b * Units.mk0 _ hPb' := by
      refine Units.ext ?_
      simp only [Units.val_mul, Units.val_mk0]
      rw [← map_mul, ← map_mul, ← hQeq]
    rw [hsplit, finsum_artinSchreierSymbol_mul, finsum_artinSchreierSymbol_mul, hconst _ hlc,
      finsum_artinSchreierSymbol_aeval_eq_zero_of_irreducible p b hQ₀ hQ₀irr hQ₀b, ih hPb',
      add_zero, add_zero]

/-- **The reciprocity law on `𝔽_p(b)`**: `∑_v [b, y)_v = 0` for `y = r(b)/s(b) ∈ 𝔽_p(b)ˣ`
(`finsum_artinSchreierSymbol_aeval_eq_zero` for `r` and `s`). (Not in NSW; a step of the
Artin–Schreier reciprocity law.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem finsum_artinSchreierSymbol_eq_zero_of_eq_div [Algebra (ZMod p) K] (b : K) (y : Kˣ)
    {r s : (ZMod p)[X]} (hy : (y : K) = aeval b r / aeval b s) :
    ∑ᶠ v : FinitePlace K, v.artinSchreierSymbol p b y = 0 := by
  have hs : aeval b s ≠ 0 := fun h ↦ y.ne_zero (by rw [hy, h, div_zero])
  have hr : aeval b r ≠ 0 := fun h ↦ y.ne_zero (by rw [hy, h, zero_div])
  have hsplit : Units.mk0 _ hr = y * Units.mk0 _ hs :=
    Units.ext (by rw [Units.val_mul, Units.val_mk0, Units.val_mk0, hy, div_mul_cancel₀ _ hs])
  have h := finsum_artinSchreierSymbol_aeval_eq_zero p b r hr
  rw [hsplit, finsum_artinSchreierSymbol_mul, finsum_artinSchreierSymbol_aeval_eq_zero p b s hs,
    add_zero] at h
  exact h
/-- **The reciprocity law for a constant `b`**: if `b ∈ K` is algebraic over `𝔽_p`, with minimal
polynomial `Q` (next-to-leading coefficient `a`), then `∑_v [b, x)_v = 0`: `b` is integral at
every place and `b̄` is a root of `Q`, so `[b, x)_v = -n_v a` with `deg Q · n_v = v(x) [κ(v) : 𝔽_p]`
(`FinitePlace.exists_artinSchreierSymbol_eq_neg_mul_of_mem`), and the product formula applies
(`finsum_eq_zero_of_forall_eq_neg_mul`). (Not in NSW; a step of the Artin–Schreier reciprocity
law.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem finsum_artinSchreierSymbol_eq_zero_of_isIntegral [Algebra (ZMod p) K] {b : K}
    (hb : IsIntegral (ZMod p) b) (x : Kˣ) :
    ∑ᶠ v : FinitePlace K, v.artinSchreierSymbol p b x = 0 := by
  -- `b` is integral at every place
  have hbv (v : FinitePlace K) : b ∈ v.val :=
    v.val.mem_of_isIntegral (fun s ↦ by
      rw [← ZMod.natCast_zmod_val s, map_natCast]
      exact natCast_mem _ _) hb
  have hroot (v : FinitePlace K) :
      haveI := v.charP_completion p
      haveI : CharP 𝓀[v.completion] p := LocalField.charP_residueField v.completion p
      letI : Algebra (ZMod p) 𝓀[v.completion] := ZMod.algebra _ _
      aeval (residue 𝒪[v.completion] ⟨algebraMap K v.completion b, (Valuation.mem_integer_iff _ _).2
        ((v.valuation_algebraMap_le_one_iff b).2 (hbv v))⟩) (minpoly (ZMod p) b) = 0 := by
    obtain ⟨h, hres⟩ := v.exists_residue_eq_aeval p (hbv v) (minpoly (ZMod p) b)
    have h0 : (⟨_, h⟩ : 𝒪[v.completion]) = 0 := Subtype.ext (by simp [minpoly.aeval])
    rw [h0, map_zero] at hres
    exact hres.symm
  choose n hn hn' using fun v : FinitePlace K ↦
    v.exists_artinSchreierSymbol_eq_neg_mul_of_mem p (hbv v) (minpoly.monic hb)
      (minpoly.irreducible hb) x fun _ ↦ hroot v
  exact finsum_eq_zero_of_forall_eq_neg_mul p x (minpoly.natDegree_pos hb).ne' _ _ n hn hn'

/-- **The reciprocity law for a transcendental `b`**: if `b ∈ K` is transcendental over `𝔽_p`,
then `∑_v [b, x)_v = 0`. With `t ↦ b`, `K` is a finite extension of the global field `𝔽_p(t)`
(`finiteDimensional_adjoin_of_transcendental`), so the sum is that over the places of `𝔽_p(t)` at
`t` and `N_{K/𝔽_p(t)}(x)` (`finsum_artinSchreierSymbol_algebraMap_eq`), which vanishes
(`finsum_artinSchreierSymbol_eq_zero_of_eq_div`: every element of `𝔽_p(t)` is a quotient of
polynomials in `t`). (Not in NSW; a step of the Artin–Schreier reciprocity law.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem finsum_artinSchreierSymbol_eq_zero_of_transcendental [Algebra (ZMod p) K] {b : K}
    (hb : Transcendental (ZMod p) b) (x : Kˣ) :
    ∑ᶠ v : FinitePlace K, v.artinSchreierSymbol p b x = 0 := by
  -- the presentation `𝔽_p(t) ≃ 𝔽_p⟮b⟯ ⊆ K`, `t ↦ b`: finite
  have := finiteDimensional_adjoin_of_transcendental K p hb
  let e := RatFunc.algEquivOfTranscendental b hb
  let : Algebra (RatFunc (ZMod p)) K :=
    ((algebraMap (ZMod p)⟮b⟯ K).comp e.toRingEquiv.toRingHom).toAlgebra
  have he : (algebraMap (RatFunc (ZMod p)) K).comp e.symm.toRingEquiv.toRingHom =
      (RingEquiv.refl K).toRingHom.comp (algebraMap (ZMod p)⟮b⟯ K) :=
    RingHom.ext fun y ↦ congrArg (algebraMap _ K) (e.apply_symm_apply y)
  have : FiniteDimensional (RatFunc (ZMod p)) K := .of_equiv_equiv e.symm.toRingEquiv (.refl K) he
  have hX : algebraMap (RatFunc (ZMod p)) K RatFunc.X = b :=
    RatFunc.algEquivOfTranscendental_X b hb
  have : IsGlobalField (RatFunc (ZMod p)) := of_functionField (ZMod p) (RatFunc (ZMod p))
  have : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  rw [← hX, finsum_artinSchreierSymbol_algebraMap_eq p RatFunc.X x]
  set y := Units.map (Algebra.norm (RatFunc (ZMod p)) : K →* RatFunc (ZMod p)) x
  refine finsum_artinSchreierSymbol_eq_zero_of_eq_div p RatFunc.X y
    (r := (y : RatFunc (ZMod p)).num) (s := (y : RatFunc (ZMod p)).denom) ?_
  rw [RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap, RatFunc.num_div_denom]

/-- **The Artin–Schreier reciprocity law**: for a global field `K` of characteristic `p`, `b ∈ K`
and `x ∈ Kˣ`, the local Artin–Schreier symbols `[b, x)_v` of local-cft's reciprocity maps at the
completions sum to zero: `∑_v [b, x)_v = 0`. For `b` algebraic over `𝔽_p`
(`finsum_artinSchreierSymbol_eq_zero_of_isIntegral`) the symbols are computed by the unramified
normalisation and the product formula; for `b` transcendental
(`finsum_artinSchreierSymbol_eq_zero_of_transcendental`) the norm functoriality of the local
symbols reduces the sum to `𝔽_p(b)`, where the symbols `[b, Q(b))_v` are explicit at every place.
No residues and no Riemann–Roch theorem are used. (Not in NSW; classically Schmid's formula and
the residue theorem. Step 3 of the Artin–Schreier case of NSW (8.1.1).) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem finsum_artinSchreierSymbol_eq_zero (b : K) (x : Kˣ) :
    ∑ᶠ v : FinitePlace K, v.artinSchreierSymbol p b x = 0 := by
  let := ZMod.algebra K p
  by_cases hb : IsIntegral (ZMod p) b
  · exact finsum_artinSchreierSymbol_eq_zero_of_isIntegral p hb x
  · exact finsum_artinSchreierSymbol_eq_zero_of_transcendental p (fun h ↦ hb h.isIntegral) x

end ReciprocityLaw

end IsGlobalField
