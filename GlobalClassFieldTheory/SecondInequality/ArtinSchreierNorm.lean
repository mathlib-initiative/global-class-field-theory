/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.SecondInequality.ArtinSchreierSymbol

/-!
# Norm functoriality of the local Artin–Schreier symbol

For a finite extension `E / F` of nonarchimedean local fields of characteristic `p`, `b ∈ F` and
`y ∈ Eˣ`, the Artin–Schreier symbols of local-cft's reciprocity maps satisfy
`[b, N_{E/F}(y))_F = [b, y)_E`.

## Main statements

* `LocalField.artinSchreierSymbol_inv_one_add_mul`: `[π⁻¹, 1 + c π) = v(π) · Tr_{𝓀/𝔽_p}(c̄)` for
  `v(π) > 0` and `c ∈ 𝒪`.
* `LocalField.artinSchreierSymbol_norm`: `[b, N_{E/F}(y))_F = [b, y)_E`.

## Implementation notes

The kernels of `y ↦ [b, N_{E/F}(y))_F` and of `[b, ·)_E` are nested, so the two families of
characters are proportional with a common factor, which one evaluation determines
(`LocalField.artinSchreierSymbol_norm_eq_of_apply_eq`). If `p ∤ f(E/F)` the evaluation at an
integral `b` and a uniformiser of `E` is
`LocalField.artinSchreierSymbol_norm_of_not_dvd_inertiaDeg`.
For `E / F` unramified the evaluation is at `b = π⁻¹` and `y = 1 + c π`, `π` a uniformiser of `F`:
`N_{E/F}(1 + c π) ≡ 1 + Tr_{E/F}(c) π` modulo `π²`, and `Tr_{E/F}(c)` reduces to
`Tr_{𝓀_E/𝓀_F}(c̄)`. In general `E / F` factors through an unramified extension `F'` of degree
`f(E/F)` (the splitting field of `X ^ (q ^ f) - X`, which splits in `E`), with `f(E/F') = 1`.

This file formalises step (i) of Step 3 of the node `thm:second-inequality-artin-schreier` of
blueprint chapter `chap:second-inequality`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.1); the
  statements here are not in NSW (standard local class field theory)

## Tags

Artin–Schreier symbol, local reciprocity, norm, unramified extension
-/

@[expose] public section

/-- **Expansion of `∏ (1 + aᵢ t)` to second order**: for `aᵢ, t` in a subring `A` of a commutative
ring, `∏_{i ∈ s} (1 + aᵢ t) = 1 + (∑_{i ∈ s} aᵢ) t + t² r` with `r ∈ A`. (Not in NSW; standard:
induction on `s`.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem Finset.exists_mem_prod_one_add_mul_eq {R ι : Type*} [CommRing R] (A : Subring R)
    (s : Finset ι) {a : ι → R} {t : R} (ha : ∀ i ∈ s, a i ∈ A) (ht : t ∈ A) :
    ∃ r ∈ A, ∏ i ∈ s, (1 + a i * t) = 1 + (∑ i ∈ s, a i) * t + t ^ 2 * r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, zero_mem A, by simp⟩
  | insert j s hj ih =>
    obtain ⟨r, hr, hrs⟩ := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have haj := ha j (Finset.mem_insert_self j s)
    refine ⟨r + a j * ∑ i ∈ s, a i + a j * t * r, add_mem (add_mem hr (mul_mem haj
      (sum_mem fun i hi => ha i (Finset.mem_insert_of_mem hi)))) (mul_mem (mul_mem haj ht) hr), ?_⟩
    rw [Finset.prod_insert hj, Finset.sum_insert hj, hrs]
    ring

namespace LocalField

open Polynomial IntermediateField ValuativeRel

section ArtinSchreierNorm

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (p : ℕ) [Fact p.Prime] [CharP K p]

/-- An element of positive valuation is in the maximal ideal: `v(π) < 1` if `v_K(π) > 0`. (Not in
NSW; bookkeeping.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem valuation_lt_one_of_addVal_pos {π : Kˣ} (hπ : 0 < addVal K (Additive.ofMul π)) :
    valuation K (π : K) < 1 := by
  rw [valuation_eq_zpow_addVal]
  exact zpow_lt_one₀ (valuation_uniformizerUnit_pos K) (valuation_uniformizerUnit_lt_one K) hπ

open IsLocalRing in
/-- **The symbol of `π⁻¹` at a principal unit**: for a nonarchimedean local field `K` of
characteristic `p`, `π ∈ Kˣ` with `m = v_K(π) > 0` and `c ∈ 𝒪_K`,
`[π⁻¹, 1 + c π) = m · Tr_{𝓀_K/𝔽_p}(c̄)`. With `z = π⁻¹ + c`, `1 + c π = π z`;
`[π⁻¹, π) = -[π⁻¹, π⁻¹) = 0` and `[π⁻¹, z) = [z, z) - [c, z) = -v_K(z) Tr(c̄) = m Tr(c̄)`
(local-cft's `LocalField.artinSchreierSymbol_apply_self` and the unramified normalisation
`LocalField.artinSchreierSymbol_localReciprocityMap_of_valuation_le_one`). (Not in NSW; the
evaluation in the unramified case of the norm functoriality of the Artin–Schreier symbol, and the
symbols at the poles in the Artin–Schreier reciprocity law.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem artinSchreierSymbol_inv_one_add_mul {π : Kˣ} (hπ : 0 < addVal K (Additive.ofMul π))
    {c : K} (hc : valuation K c ≤ 1) :
    haveI : CharP 𝓀[K] p := charP_residueField K p
    letI : Algebra (ZMod p) 𝓀[K] := ZMod.algebra _ _
    artinSchreierSymbol p (localReciprocityMap K) (π : K)⁻¹
        (Units.mk0 (1 + c * π) (one_add_ne_zero_of_valuation_lt_one K (by
          rw [map_mul]
          exact (mul_le_of_le_one_left' hc).trans_lt (valuation_lt_one_of_addVal_pos K hπ)))) =
      Multiplicative.ofAdd (addVal K (Additive.ofMul π) •
        Algebra.trace (ZMod p) 𝓀[K] (residue 𝒪[K] ⟨c, (Valuation.mem_integer_iff _ _).2 hc⟩)) := by
  have : CharP 𝓀[K] p := charP_residueField K p
  let : Algebra (ZMod p) 𝓀[K] := ZMod.algebra _ _
  have hr := killsLayerNorms_localReciprocityMap K
  have hπ1 := valuation_lt_one_of_addVal_pos K hπ
  have hπ0 : (π : K) ≠ 0 := π.ne_zero
  -- `z = π⁻¹ + c ≠ 0`, with `v_K(z) = -v_K(π)`
  have hvz : valuation K ((π : K)⁻¹ + c) = valuation K ((π : K)⁻¹) := by
    refine Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt hc ?_)
    rw [map_inv₀]
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hπ0) |>.2 hπ1
  have hz0 : (π : K)⁻¹ + c ≠ 0 := by
    intro h
    rw [h, map_zero, eq_comm, map_inv₀, inv_eq_zero, Valuation.zero_iff] at hvz
    exact hπ0 hvz
  set z : Kˣ := Units.mk0 _ hz0
  have hzval : addVal K (Additive.ofMul z) = -addVal K (Additive.ofMul π) := by
    -- `z = π⁻¹ (1 + c π)` and `1 + c π` is a unit of `𝒪_K`
    have h1 : valuation K ((z : K) * π) = 1 := by
      rw [map_mul, Units.val_mk0, hvz, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).2 hπ0)]
    have h2 := valuation_eq_zpow_addVal K (z * π)
    rw [Units.val_mul, h1, ofMul_mul, map_add] at h2
    have h3 : addVal K (Additive.ofMul z) + addVal K (Additive.ofMul π) = 0 :=
      (zpow_eq_one_iff_right₀ (valuation_uniformizerUnit_pos K).le
        (valuation_uniformizerUnit_lt_one K).ne).1 h2.symm
    linarith
  -- `1 + c π = π z`
  have hfac : Units.mk0 (1 + c * π) (one_add_ne_zero_of_valuation_lt_one K (by
      rw [map_mul]; exact (mul_le_of_le_one_left' hc).trans_lt hπ1)) = π * z := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mk0, Units.val_mk0, mul_add, mul_inv_cancel₀ hπ0]
    ring
  -- `[π⁻¹, π) = 0`
  have hππ : artinSchreierSymbol p (localReciprocityMap K) (π : K)⁻¹ π = 1 := by
    have h := artinSchreierSymbol_apply_self p (localReciprocityMap K) hr (inv_ne_zero hπ0)
    have hinv : Units.mk0 ((π : K)⁻¹) (inv_ne_zero hπ0) = π⁻¹ := Units.ext (by simp)
    rw [hinv, map_inv, inv_eq_one] at h
    exact h
  -- `[π⁻¹, z) = [z, z) - [c, z) = v_K(π) Tr(c̄)`
  have hπz : artinSchreierSymbol p (localReciprocityMap K) (π : K)⁻¹ z =
      Multiplicative.ofAdd (addVal K (Additive.ofMul π) •
        Algebra.trace (ZMod p) 𝓀[K] (residue 𝒪[K] ⟨c, (Valuation.mem_integer_iff _ _).2 hc⟩)) := by
    have hsplit : (π : K)⁻¹ = (z : K) + -c := by rw [Units.val_mk0]; ring
    have hzz := artinSchreierSymbol_apply_self p (localReciprocityMap K) hr z.ne_zero
    rw [Units.mk0_val] at hzz
    have hcneg : valuation K (-c) ≤ 1 := by rwa [Valuation.map_neg]
    have hcz := artinSchreierSymbol_localReciprocityMap_of_valuation_le_one K p hcneg z
    rw [hsplit, artinSchreierSymbol_add, MonoidHom.mul_apply, hzz, one_mul, hcz, hzval]
    congr 1
    have hres : residue 𝒪[K] ⟨-c, (Valuation.mem_integer_iff _ _).2 hcneg⟩ =
        -residue 𝒪[K] ⟨c, (Valuation.mem_integer_iff _ _).2 hc⟩ := by
      rw [← map_neg]
      rfl
    rw [hres, map_neg, neg_smul, smul_neg, neg_neg]
  rw [hfac, map_mul, hππ, one_mul, hπz]

section Galois

variable (L : Type) [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L]

omit [CharP K p] in
/-- **Traces of integers are integers**: for a finite Galois extension `L / K` of local fields and
`c ∈ 𝒪_L`, `Tr_{L/K}(c) ∈ 𝒪_K` (it is `∑_σ σ c`, and `Gal(L/K)` preserves `𝒪_L`). (Not in NSW;
standard.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem valuation_trace_le_one [IsGalois K L] {c : L} (hc : valuation L c ≤ 1) :
    valuation K (Algebra.trace K L c) ≤ 1 := by
  set c' : 𝒪[L] := ⟨c, (Valuation.mem_integer_iff _ _).2 hc⟩
  have h : algebraMap K L (Algebra.trace K L c) = ((∑ σ : Gal(L/K), σ • c' : 𝒪[L]) : L) := by
    rw [trace_eq_sum_automorphisms, AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [← Valuation.HasExtension.val_map_le_one_iff (vR := valuation K) (vA := valuation L), h]
  exact (∑ σ : Gal(L/K), σ • c').property

omit [CharP K p] in
/-- **The norm of `1 + c t` to second order**: for a finite Galois extension `L / K` of local
fields, `t ∈ 𝒪_K` and `c ∈ 𝒪_L`, `N_{L/K}(1 + c t) = 1 + Tr_{L/K}(c) t + t² r` with `r ∈ 𝒪_K`:
the norm is `∏_σ (1 + σ(c) t)` (`Algebra.norm_eq_prod_automorphisms`), expanded by
`Finset.exists_mem_prod_one_add_mul_eq` in `𝒪_L`. (Not in NSW; standard.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem exists_norm_one_add_mul_eq_add_trace_mul [IsGalois K L] {t : K} (ht : valuation K t ≤ 1)
    {c : L} (hc : valuation L c ≤ 1) :
    ∃ r : K, valuation K r ≤ 1 ∧
      Algebra.norm K (1 + c * algebraMap K L t) = 1 + Algebra.trace K L c * t + t ^ 2 * r := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact ⟨0, by simp, by simp⟩
  set c' : 𝒪[L] := ⟨c, (Valuation.mem_integer_iff _ _).2 hc⟩
  have htL : algebraMap K L t ∈ 𝒪[L] := by
    rw [Valuation.mem_integer_iff, Valuation.HasExtension.val_map_le_one_iff (vR := valuation K)
      (vA := valuation L)]
    exact ht
  -- `N(1 + c t) = ∏_σ (1 + σ(c) t) = 1 + (∑_σ σ c) t + t² R`, `R ∈ 𝒪_L`
  obtain ⟨R, hR, hRe⟩ := Finset.exists_mem_prod_one_add_mul_eq 𝒪[L] (Finset.univ : Finset Gal(L/K))
    (a := fun σ => σ c) (fun σ _ => (σ • c').property) htL
  have hN : algebraMap K L (Algebra.norm K (1 + c * algebraMap K L t)) =
      algebraMap K L (1 + Algebra.trace K L c * t) + algebraMap K L t ^ 2 * R := by
    rw [Algebra.norm_eq_prod_automorphisms, map_add, map_one, map_mul,
      trace_eq_sum_automorphisms]
    simp only [map_add, map_one, map_mul, AlgEquiv.commutes]
    exact hRe
  -- `R` comes from `r = (N(1 + c t) - 1 - Tr(c) t) / t² ∈ 𝒪_K`
  set r : K := (Algebra.norm K (1 + c * algebraMap K L t) - (1 + Algebra.trace K L c * t)) / t ^ 2
  have hrR : algebraMap K L r = R := by
    have ht2 : algebraMap K L t ^ 2 ≠ 0 := pow_ne_zero 2 ((_root_.map_ne_zero _).2 ht0)
    rw [map_div₀, map_sub, hN, map_pow, add_sub_cancel_left, mul_div_cancel_left₀ _ ht2]
  refine ⟨r, ?_, ?_⟩
  · rw [← Valuation.HasExtension.val_map_le_one_iff (vR := valuation K) (vA := valuation L), hrR]
    exact hR
  · simp only [r]
    field_simp
    ring

omit [CharP K p] in
open IsLocalRing in
/-- **The residue of a trace in an unramified extension**: for `L / K` unramified and `c ∈ 𝒪_L`,
`Tr_{L/K}(c)` reduces to `Tr_{𝓀_L/𝓀_K}(c̄)`: `Tr_{L/K}(c) = ∑_σ σ c`, and reduction
`Gal(L/K) → Gal(𝓀_L/𝓀_K)` is bijective (local-cft's
`LocalField.IsUnramified.galResidueHom_bijective`).
(Not in NSW; standard.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem residue_trace_of_isUnramified [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (h : IsUnramified K L) {c : L} (hc : valuation L c ≤ 1) :
    haveI := h.isGalois
    residue 𝒪[K] ⟨Algebra.trace K L c, (Valuation.mem_integer_iff _ _).2
        (valuation_trace_le_one K L hc)⟩ =
      Algebra.trace 𝓀[K] 𝓀[L] (residue 𝒪[L] ⟨c, (Valuation.mem_integer_iff _ _).2 hc⟩) := by
  have := h.isGalois
  set c' : 𝒪[L] := ⟨c, (Valuation.mem_integer_iff _ _).2 hc⟩
  apply (algebraMap 𝓀[K] 𝓀[L]).injective
  rw [trace_eq_sum_automorphisms, IsLocalRing.ResidueField.algebraMap_residue]
  have h1 : algebraMap 𝒪[K] 𝒪[L] ⟨Algebra.trace K L c, (Valuation.mem_integer_iff _ _).2
      (valuation_trace_le_one K L hc)⟩ = ∑ σ : Gal(L/K), σ • c' := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact trace_eq_sum_automorphisms c
  rw [h1, map_sum]
  exact Finset.sum_nbij (galResidueHom K L) (fun _ _ => Finset.mem_univ _)
    h.galResidueHom_bijective.1.injOn
    (fun τ _ => ⟨_, Finset.mem_univ _, (h.galResidueHom_bijective.2 τ).choose_spec⟩)
    (fun σ _ => rfl)

end Galois

open IsLocalRing in
/-- **Norm functoriality of the Artin–Schreier symbol for unramified extensions**: for `L / K`
unramified, `[b, N_{L/K}(y))_K = [b, y)_L`. One evaluation suffices
(`LocalField.artinSchreierSymbol_norm_eq_of_apply_eq`): at `b₀ = π⁻¹`, `π = π_K` (a uniformiser of
`L`), and `y₀ = 1 + c π` with `c ∈ 𝒪_L`, `Tr_{𝓀_L/𝔽_p}(c̄) = 1`, the right side is `Tr(c̄) = 1`
(`LocalField.artinSchreierSymbol_inv_one_add_mul`); on the left
`N_{L/K}(y₀) = (1 + Tr_{L/K}(c) π) u` with `u ∈ U_K^{(2)}`
(`LocalField.exists_norm_one_add_mul_eq_add_trace_mul`), killed by `[π⁻¹, ·)` (conductor bound),
and `[π⁻¹, 1 + Tr_{L/K}(c) π)_K = Tr_{𝓀_K/𝔽_p}(Tr_{𝓀_L/𝓀_K}(c̄)) = Tr_{𝓀_L/𝔽_p}(c̄)`
(`LocalField.residue_trace_of_isUnramified`). (Not in NSW; step (i) of the Artin–Schreier
reciprocity law in the Artin–Schreier case of NSW (8.1.1).) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem artinSchreierSymbol_norm_of_isUnramified (L : Type) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [FiniteDimensional K L] (h : IsUnramified K L) (b : K) (y : Lˣ) :
    haveI : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    artinSchreierSymbol p (localReciprocityMap K) b (Units.map (Algebra.norm K : L →* K) y) =
      artinSchreierSymbol p (localReciprocityMap L) (algebraMap K L b) y := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have := h.isGalois
  have : CharP 𝓀[K] p := charP_residueField K p
  let : Algebra (ZMod p) 𝓀[K] := ZMod.algebra _ _
  have : CharP 𝓀[L] p := charP_residueField L p
  let : Algebra (ZMod p) 𝓀[L] := ZMod.algebra _ _
  have : IsScalarTower (ZMod p) 𝓀[K] 𝓀[L] :=
    IsScalarTower.of_algebraMap_eq fun z => RingHom.congr_fun (RingHom.ext_zmod
      (algebraMap (ZMod p) 𝓀[L]) ((algebraMap 𝓀[K] 𝓀[L]).comp (algebraMap (ZMod p) 𝓀[K]))) z
  have : Finite 𝓀[L] := inferInstance
  have : Module.Finite 𝓀[K] 𝓀[L] := Module.Finite.of_finite
  have hr := killsLayerNorms_localReciprocityMap K
  -- `c ∈ 𝒪_L` with `Tr_{𝓀_L/𝔽_p}(c̄) = 1`
  obtain ⟨t, ht⟩ := Algebra.trace_surjective (ZMod p) 𝓀[L] 1
  obtain ⟨c, rfl⟩ := residue_surjective t
  have hc : valuation L (c : L) ≤ 1 := (Valuation.mem_integer_iff _ _).1 c.property
  -- `π = π_K`, a uniformiser of `L` as well
  set π := uniformizerUnit K
  have hπK : addVal K (Additive.ofMul π) = 1 := addVal_uniformizerUnit K
  have hπL := IsUnramified.addVal_uniformizerUnit K L h
  set πL := Units.map (algebraMap K L : K →* L) π
  have hπ1 := valuation_lt_one_of_addVal_pos K (hπK.symm ▸ one_pos)
  have hπ0 : (π : K) ≠ 0 := π.ne_zero
  -- `y₀ = 1 + c π`
  have hy₀ : valuation L ((c : L) * (πL : L)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' hc).trans_lt
      (valuation_lt_one_of_addVal_pos L (hπL.symm ▸ one_pos))
  set y₀ : Lˣ := Units.mk0 (1 + (c : L) * πL) (one_add_ne_zero_of_valuation_lt_one L hy₀)
  have hbinv : algebraMap K L (π : K)⁻¹ = (πL : L)⁻¹ := by rw [map_inv₀]; rfl
  -- the right side: `[π⁻¹, y₀)_L = Tr(c̄) = 1`
  have hR : artinSchreierSymbol p (localReciprocityMap L) (algebraMap K L (π : K)⁻¹) y₀ =
      Multiplicative.ofAdd 1 := by
    rw [hbinv, ← ht, ← one_smul ℤ (Algebra.trace (ZMod p) 𝓀[L] _), ← hπL]
    exact artinSchreierSymbol_inv_one_add_mul L p (hπL.symm ▸ one_pos) hc
  -- the left side: `N(y₀) = (1 + Tr(c) π) u`, `u ∈ U^{(2)}`
  obtain ⟨r, hr1, hrN⟩ := exists_norm_one_add_mul_eq_add_trace_mul K L hπ1.le hc
  have hT := valuation_trace_le_one K L hc
  have hTπ : valuation K (Algebra.trace K L (c : L) * π) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' hT).trans_lt hπ1
  set w : Kˣ := Units.mk0 (1 + Algebra.trace K L (c : L) * π)
    (one_add_ne_zero_of_valuation_lt_one K hTπ)
  have hw1 : valuation K (w : K) = 1 := by
    rw [Units.val_mk0, Valuation.map_one_add_of_lt _ hTπ]
  set u : Kˣ := Units.map (Algebra.norm K : L →* K) y₀ * w⁻¹
  have hNu : Units.map (Algebra.norm K : L →* K) y₀ = w * u := by
    simp only [u]
    rw [mul_comm, inv_mul_cancel_right]
  have hu : artinSchreierSymbol p (localReciprocityMap K) (π : K)⁻¹ u = 1 := by
    refine artinSchreierSymbol_apply_eq_one_of_valuation_lt_one K p _ hr ?_
    have hu' : (u : K) - 1 = (π : K) ^ 2 * r / w := by
      have hw0 : (w : K) ≠ 0 := w.ne_zero
      have hwv : (w : K) = 1 + Algebra.trace K L (c : L) * π := rfl
      have hNv : ((Units.map (Algebra.norm K : L →* K) y₀ : Kˣ) : K) =
          1 + Algebra.trace K L (c : L) * π + π ^ 2 * r := hrN
      simp only [u, Units.val_mul, Units.val_inv_eq_inv_val, hNv]
      rw [eq_div_iff hw0, sub_mul, mul_assoc, inv_mul_cancel₀ hw0, hwv]
      ring
    rw [hu', map_mul, map_div₀, hw1, div_one, map_mul, map_pow, map_inv₀]
    calc (valuation K (π : K))⁻¹ * (valuation K (π : K) ^ 2 * valuation K r)
        = valuation K (π : K) * valuation K r := by
          field_simp [(Valuation.ne_zero_iff _).2 hπ0]
      _ ≤ valuation K (π : K) := mul_le_of_le_one_right' hr1
      _ < 1 := hπ1
  have hL : artinSchreierSymbol p (localReciprocityMap K) (π : K)⁻¹
      (Units.map (Algebra.norm K : L →* K) y₀) = Multiplicative.ofAdd 1 := by
    rw [hNu, map_mul, hu, mul_one, artinSchreierSymbol_inv_one_add_mul K p (hπK.symm ▸ one_pos) hT,
      hπK, one_smul, residue_trace_of_isUnramified K L h hc, Algebra.trace_trace, ht]
  refine artinSchreierSymbol_norm_eq_of_apply_eq K p L (b₀ := (π : K)⁻¹) (y₀ := y₀) ?_
    (hL.trans hR.symm) b y
  rw [hR, Ne, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
  exact one_ne_zero

omit [CharP K p] in
/-- **Towers of valuative extensions**: for finite extensions `K ⊆ L ⊆ E` of a nonarchimedean local
field `K` whose valuative relations both extend that of `K`, `E` is a valuative extension of `L`.
Both relations are those of the norm (`LocalField.valuativeRel_eq_valuativeRelOfFinite`), and
`N_{E/K}(x) = N_{L/K}(x) ^ [E : L]` for `x ∈ L`. (Not in NSW; bookkeeping for local-cft's
extended valuations. Dependency-change candidate for local-cft.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem valuativeExtension_of_isScalarTower (L E : Type) [Field L] [ValuativeRel L] [Algebra K L]
    [ValuativeExtension K L] [FiniteDimensional K L] [Field E] [ValuativeRel E] [Algebra K E]
    [ValuativeExtension K E] [FiniteDimensional K E] [Algebra L E] [IsScalarTower K L E] :
    ValuativeExtension L E := by
  have : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite K L E
  have hL := valuativeRel_eq_valuativeRelOfFinite K L ‹ValuativeRel L› ‹ValuativeExtension K L›
  have hE := valuativeRel_eq_valuativeRelOfFinite K E ‹ValuativeRel E› ‹ValuativeExtension K E›
  subst hL hE
  let := valuativeRelOfFinite K L
  let := valuativeRelOfFinite K E
  refine ⟨fun {x y} => ?_⟩
  have hn : Module.finrank L E ≠ 0 := Module.finrank_pos.ne'
  have hN (z : L) : Algebra.norm K (algebraMap L E z) = Algebra.norm K z ^ Module.finrank L E := by
    rw [← Algebra.norm_norm (S := L), Algebra.norm_algebraMap, map_pow]
  rw [vle_valuativeRelOfFinite_iff, vle_valuativeRelOfFinite_iff, hN, hN,
    (valuation K).vle_iff_le, (valuation K).vle_iff_le, map_pow, map_pow,
    pow_le_pow_iff_left₀ zero_le zero_le hn]

omit [CharP K p] in
open IsLocalRing in
/-- **`X ^ (q ^ f) - X` splits in `E`**: for a finite extension `E / K` of nonarchimedean local
fields with `f = f(E/K)` and `q = #𝓀_K`, every residue class of `E` (`#𝓀_E = q ^ f`) lifts to a
root of `X ^ (q ^ f) - X` (local-cft's `LocalField.exists_pow_eq_self_sub_mem`), and these `q ^ f`
roots are distinct. (Not in NSW; standard. The argument of local-cft's
`LocalField.IsUnramified.isSplittingField`, without the unramifiedness.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem splits_X_pow_card_pow_inertiaDeg_sub_X (E : Type) [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra K E] [ValuativeExtension K E]
    [FiniteDimensional K E] :
    ((X ^ (Nat.card 𝓀[K] ^ inertiaDeg K E) - X : K[X]).map (algebraMap K E)).Splits := by
  classical
  have hn : 0 < inertiaDeg K E := by
    have hef := ramificationIdx_mul_inertiaDeg K E
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, mul_zero] at hef
    exact Module.finrank_pos.ne' hef.symm
  set q := Nat.card 𝓀[K]
  set n := inertiaDeg K E
  have hq : 1 < q := Finite.one_lt_card
  have hN1 : 1 < q ^ n := Nat.one_lt_pow hn.ne' hq
  have hN : ((q ^ n : ℕ) : 𝒪[E]) ∈ 𝓂[E] := by
    rw [Nat.cast_pow]
    exact Ideal.pow_mem_of_mem _ (natCast_card_residueField_mem_maximalIdeal K E) _ hn
  have hcardE : Nat.card 𝓀[E] = q ^ n := natCard_residueField_eq_pow_inertiaDeg K E
  -- every residue class lifts to a root of `X ^ (q ^ n) - X`
  have hlift : ∀ a : 𝓀[E], ∃ x : 𝒪[E], x ^ (q ^ n) = x ∧ residue 𝒪[E] x = a := by
    intro a
    obtain ⟨a₀, rfl⟩ := residue_surjective a
    have ha : residue 𝒪[E] a₀ ^ (q ^ n) = residue 𝒪[E] a₀ := by
      have := Fintype.ofFinite 𝓀[E]
      rw [← hcardE, Nat.card_eq_fintype_card]
      exact FiniteField.pow_card _
    obtain ⟨x, hx, hxa⟩ := exists_pow_eq_self_sub_mem E hN a₀
      (by rw [← residue_eq_zero_iff, map_sub, map_pow, ha, sub_self])
    refine ⟨x, hx, ?_⟩
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact hxa
  choose t ht hres using hlift
  set P : E[X] := (X ^ (q ^ n) - X : K[X]).map (algebraMap K E) with hPdef
  have hP : P = X ^ (q ^ n) - X := by simp [P]
  have hP0 : P ≠ 0 := hP ▸ (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hN1)).ne_zero
  have hroots : ∀ a, ((t a : 𝒪[E]) : E) ∈ P.roots.toFinset := by
    intro a
    rw [Multiset.mem_toFinset, mem_roots hP0, hP, IsRoot.def, eval_sub, eval_pow, eval_X,
      sub_eq_zero]
    exact congrArg Subtype.val (ht a)
  rw [splits_iff_card_roots]
  refine le_antisymm (card_roots' P) ?_
  have hPdeg : P.natDegree = Nat.card 𝓀[E] := by
    rw [hP, Polynomial.natDegree_X_pow_sub_X hN1, hcardE]
  rw [hPdeg]
  have hinj : Function.Injective (fun a : 𝓀[E] => (⟨_, hroots a⟩ : P.roots.toFinset)) := by
    intro a b hab
    have : t a = t b := Subtype.ext (by simpa using congrArg Subtype.val hab)
    rw [← hres a, ← hres b, this]
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card (α := P.roots.toFinset), Fintype.card_coe] at this
  exact this.trans (Multiset.toFinset_card_le _)

/-- **Norm functoriality of the Artin–Schreier symbol**: for a finite extension `E / K` of
nonarchimedean local fields of characteristic `p`, `b ∈ K` and `y ∈ Eˣ`,
`[b, N_{E/K}(y))_K = [b, y)_E` for local-cft's symbols of the local reciprocity maps. `E / K`
factors through an unramified extension `L` of degree `f = f(E/K)`: the splitting field of
`X ^ (q ^ f) - X` (local-cft's `LocalField.exists_isSplittingField_finrank_eq`), which embeds into
`E`
(`LocalField.splits_X_pow_card_pow_inertiaDeg_sub_X`), with `f(E/L) = 1`. Then
`N_{E/K} = N_{L/K} ∘ N_{E/L}`, the unramified case
(`LocalField.artinSchreierSymbol_norm_of_isUnramified`) for `L / K` and the case `p ∤ f`
(`LocalField.artinSchreierSymbol_norm_of_not_dvd_inertiaDeg`) for `E / L`. (Not in NSW; standard
local class field theory, step (i) of the Artin–Schreier reciprocity law in the Artin–Schreier case
of NSW (8.1.1).) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem artinSchreierSymbol_norm (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra K E] [ValuativeExtension K E] [FiniteDimensional K E]
    (b : K) (y : Eˣ) :
    haveI : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
    artinSchreierSymbol p (localReciprocityMap K) b (Units.map (Algebra.norm K : E →* K) y) =
      artinSchreierSymbol p (localReciprocityMap E) (algebraMap K E b) y := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have hf : inertiaDeg K E ≠ 0 := by
    have hef := ramificationIdx_mul_inertiaDeg K E
    intro h0
    rw [h0, mul_zero] at hef
    exact Module.finrank_pos.ne' hef.symm
  -- the unramified extension `L / K` of degree `f`, embedded in `E`
  obtain ⟨L, _, _, hsplit, hfin⟩ := exists_isSplittingField_finrank_eq K hf
  have := hsplit
  have : FiniteDimensional K L :=
    IsSplittingField.finiteDimensional L (X ^ (Nat.card 𝓀[K] ^ inertiaDeg K E) - X : K[X])
  let := valuativeRelOfFinite K L
  let := ValuativeRel.topologicalSpace L
  have : IsNonarchimedeanLocalField L := isNonarchimedeanLocalField_of_finite K L
  have : ValuativeExtension K L := valuativeExtension_valuativeRelOfFinite K L
  have hunr : IsUnramified K L := isUnramified_of_isSplittingField K L (by rwa [hfin])
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  let φ : L →ₐ[K] E := IsSplittingField.lift L (X ^ (Nat.card 𝓀[K] ^ inertiaDeg K E) - X : K[X])
    (splits_X_pow_card_pow_inertiaDeg_sub_X K E)
  let : Algebra L E := φ.toRingHom.toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite K L E
  have : ValuativeExtension L E := valuativeExtension_of_isScalarTower K L E
  -- `f(E/L) = 1`
  have hfEL : inertiaDeg L E = 1 := by
    have h := inertiaDeg_tower K L E
    rw [(isUnramified_iff_inertiaDeg_eq_finrank K L).1 hunr, hfin] at h
    exact (Nat.mul_eq_left hf).1 h.symm
  have hnorm : Units.map (Algebra.norm K : E →* K) y =
      Units.map (Algebra.norm K : L →* K) (Units.map (Algebra.norm L : E →* L) y) :=
    Units.ext (by simp only [Units.coe_map]; exact Algebra.norm_norm.symm)
  rw [hnorm, artinSchreierSymbol_norm_of_isUnramified K p L hunr,
    artinSchreierSymbol_norm_of_not_dvd_inertiaDeg L p E (by rw [hfEL]; exact
      (Fact.out : p.Prime).not_dvd_one), ← IsScalarTower.algebraMap_apply]

end ArtinSchreierNorm

end LocalField
