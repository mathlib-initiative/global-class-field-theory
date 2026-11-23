/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.IdeleNorm
public import GlobalClassFieldTheory.SecondInequality.KummerTheory
public import LocalClassFieldTheory.Existence.Kummer

/-!
# Kummer extensions and `n`-th powers of local fields

For a nonarchimedean local field `K_v` with `n` invertible in its residue field and `μ_n ⊆ K_v`,
the Kummer extension `K_v(a^{1/n})` is unramified iff `a ∈ 𝒪_vˣ K_vˣⁿ`, and trivial iff
`a ∈ K_vˣⁿ`. The index of the `n`-th powers is `[K_vˣ : K_vˣⁿ] = n · #μ_n(K_v) / |n|_v`, which also
holds at the archimedean places with the normalised absolute values.

## Main definitions

None: this file only states theorems.

## Main statements

* `LocalField.isUnramified_kummer_iff`, `LocalField.finrank_kummer_eq_one_iff`.
* `LocalField.index_range_powMonoidHom`, `IsGlobalField.Place.index_range_powMonoidHom`.

## Implementation notes

This file formalises the nodes `thm:kummer-unramified-criterion` and `thm:local-pow-index` of
blueprint chapter `chap:second-inequality`. Both are dependency-change candidates for local-cft
(which proves the finiteness of `[K_vˣ : K_vˣⁿ]`, `LocalField.finiteIndex_range_powMonoidHom`).
The Kummer extension `K_v(a^{1/n})` is `Field.kummerExtension` of `⟨a⟩ K_vˣⁿ` inside `K_vˢᵉᵖ`, with
local-cft's extended valuative relation `LocalField.valuativeRelOfFinite`. The normalised
absolute value `|n|_v = q^{-v(n)}` is written through the residue field cardinality and
`LocalField.addVal`.

The place-level statement `IsGlobalField.Place.index_range_powMonoidHom` is proved place by place.
At a finite place it is the local statement (`IsGlobalField.FinitePlace.index_range_powMonoidHom`):
the residue field `𝓀[K_v]` of local-cft's valuative relation on `K_v` has the cardinality of the
residue field `κ(v)` of the place (`IsGlobalField.FinitePlace.natCard_residueField_completion`),
and local-cft's normalised valuation is `-log` of Mathlib's `Valued.v`
(`LocalField.addVal_eq_neg_log`, a statement about any local field, also used for the ray class
groups in `GlobalClassFieldTheory.IdealTheoretic.CongruenceSubgroup`). At an infinite place it is
an explicit computation in `ℝ` (`Real.index_range_powMonoidHom`, `Real.natCard_rootsOfUnity`) and
`ℂ` (`IsAlgClosed.range_powMonoidHom_eq_top`, `Complex.card_rootsOfUnity`), transported along
`K_w ≅ ℝ` or `K_w ≅ ℂ` (`MulEquiv.index_range_powMonoidHom`,
`NumberField.InfinitePlace.Completion.index_range_powMonoidHom`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.; not in NSW as
  stated (standard). For nonarchimedean `K_v` the index of `n`-th powers is Tate's local
  Euler–Poincaré formula (7.3.1) for `μ_n`, with `H¹(K_v, μ_n) ≅ K_vˣ / K_vˣⁿ` and
  `#H²(K_v, μ_n) = n` (7.1.8)(ii); it is proved here (and in local-cft) without cohomology.

## Tags

Kummer extension, unramified, local field, index of powers
-/

@[expose] public noncomputable section

open ValuativeRel

namespace LocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Unramified Kummer extensions of local fields**: for `n` invertible in the residue field and
`μ_n ⊆ K_v`, `K_v(a^{1/n}) / K_v` is unramified iff `a ∈ 𝒪_vˣ K_vˣⁿ`. (Not in NSW; standard.)
Pending dependency change: the proposal `upstream/local-cft/0002-kummer-unramified-criterion/`
adds the criterion to local-cft for any `L = K_v(α)` with `αⁿ = a`
(`LocalField.isUnramified_iff_of_pow_eq_of_adjoin_eq_top`); this declaration stays `sorry` until
the pin bump, which proves it from that theorem and `K_v(a^{1/n}) = K_v(α)` (the proposal's README
spells out the adoption diff). -/
-- blueprint: thm:kummer-unramified-criterion
theorem isUnramified_kummer_iff (n : ℕ) [HasEnoughRootsOfUnity K n]
    (hn : valuation K (n : K) = 1) (a : Kˣ)
    [FiniteDimensional K (Field.kummerExtension K (SeparableClosure K)
      (Subgroup.closure {a} ⊔ (powMonoidHom n).range) n)] :
    letI := valuativeRelOfFinite K (Field.kummerExtension K (SeparableClosure K)
      (Subgroup.closure {a} ⊔ (powMonoidHom n).range) n)
    haveI := valuativeExtension_valuativeRelOfFinite K (Field.kummerExtension K (SeparableClosure K)
      (Subgroup.closure {a} ⊔ (powMonoidHom n).range) n)
    (IsUnramified K (Field.kummerExtension K (SeparableClosure K)
        (Subgroup.closure {a} ⊔ (powMonoidHom n).range) n) ↔
      a ∈ (valuation K).valuationSubring.unitGroup ⊔ (powMonoidHom n).range) :=
  sorry

/-- `K_v(a^{1/n}) = K_v` iff `a ∈ K_vˣⁿ` (for `n` invertible in the residue field and
`μ_n ⊆ K_v`). Pending dependency change: the proposal
`upstream/local-cft/0002-kummer-unramified-criterion/` adds `K(α) = K ↔ a ∈ Kˣⁿ` for `αⁿ = a`
(`IntermediateField.adjoin_simple_eq_bot_iff_mem_range_powMonoidHom`, any field `K ⊇ μ_n`); this
declaration stays `sorry` until the pin bump, which proves it from that theorem. -/
-- blueprint: thm:kummer-unramified-criterion
theorem finrank_kummer_eq_one_iff (n : ℕ) [HasEnoughRootsOfUnity K n]
    (hn : valuation K (n : K) = 1) (a : Kˣ) :
    Module.finrank K (Field.kummerExtension K (SeparableClosure K)
        (Subgroup.closure {a} ⊔ (powMonoidHom n).range) n) = 1 ↔
      a ∈ (powMonoidHom n : Kˣ →* Kˣ).range :=
  sorry

/-- **Index of `n`-th powers**: for `n` invertible in `K_v`,
`[K_vˣ : K_vˣⁿ] = n · #μ_n(K_v) / |n|_v = n · #μ_n(K_v) · q^{v(n)}`. (Not in NSW; standard.
Proved in local-cft by the dependency-change proposal `upstream/local-cft/0003-local-pow-index`,
with this exact statement; this sorried copy is deleted at the pin bump.) -/
-- blueprint: thm:local-pow-index
theorem index_range_powMonoidHom (n : ℕ) (hn : (n : K) ≠ 0) :
    (powMonoidHom n : Kˣ →* Kˣ).range.index =
      n * Nat.card (rootsOfUnity n K) *
        Nat.card (IsLocalRing.ResidueField (valuation K).integer) ^
          (addVal K (Additive.ofMul (Units.mk0 (n : K) hn))).toNat :=
  sorry

open scoped WithZero in
/-- The normalised valuation of a nonarchimedean local field `F` is `-log v` for any compatible
surjective `v : Valuation F ℤᵐ⁰` (for `K_P`: Mathlib's `Valued.v`). Both are additive; by
local-cft's `LocalField.valuation_eq_zpow_addVal`, `v(y) = v(ϖ) ^ v_F(y)` for the chosen uniformiser
`ϖ`, and `v(ϖ) = exp (-1)` since an element of valuation `exp (-1)` exists and `v(ϖ) ≤ 1`. (Not in
NSW; standard.) -/
-- blueprint: thm:local-pow-index
theorem addVal_eq_neg_log {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {v : Valuation F ℤᵐ⁰} [v.Compatible]
    (hv : Function.Surjective v) (x : Fˣ) :
    LocalField.addVal F (Additive.ofMul x) = -WithZero.log (v x) := by
  -- `v` and the canonical valuation of `F` define the same order
  have hle (a b : F) : v a ≤ v b ↔ valuation F a ≤ valuation F b := by
    rw [← Valuation.Compatible.vle_iff_le, ← Valuation.Compatible.vle_iff_le]
  -- `v y = v(ϖ) ^ v_F(y)` for the chosen uniformiser `ϖ` of `F`
  have hpow (y : Fˣ) :
      v y = v (LocalField.uniformizerUnit F) ^ LocalField.addVal F (Additive.ofMul y) := by
    rw [← map_zpow₀, ← Units.val_zpow_eq_zpow_val]
    have h := LocalField.valuation_eq_zpow_addVal F y
    rw [← map_zpow₀, ← Units.val_zpow_eq_zpow_val] at h
    exact le_antisymm ((hle _ _).2 h.le) ((hle _ _).2 h.ge)
  -- `ϖ ∈ 𝒪[F]`, so `v ϖ ≤ 1`
  have hϖ1 : v (LocalField.uniformizerUnit F) ≤ 1 := by
    rw [← map_one v, hle, map_one]
    exact (IsDiscreteValuationRing.exists_irreducible 𝒪[F]).choose.property
  -- `v ϖ = exp (-1)`: an element of valuation `exp (-1)` has valuation `v(ϖ) ^ k`
  obtain ⟨t, ht⟩ := hv (WithZero.exp (-1))
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact WithZero.exp_ne_zero (ht.symm.trans (map_zero v))
  have hϖ0 : v (LocalField.uniformizerUnit F) ≠ 0 := by simp
  have hm := hpow (Units.mk0 t ht0)
  rw [Units.val_mk0, ht, ← WithZero.exp_log hϖ0, ← WithZero.exp_zsmul, WithZero.exp_inj,
    smul_eq_mul] at hm
  have hϖ : v (LocalField.uniformizerUnit F) = WithZero.exp (-1) := by
    rw [← WithZero.exp_log hϖ0, WithZero.exp_inj]
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one ((mul_comm _ _).trans hm.symm) with h | h
    · rw [← WithZero.exp_log hϖ0, h, ← WithZero.exp_zero, WithZero.exp_le_exp] at hϖ1
      exact absurd hϖ1 (by norm_num)
    · exact h
  rw [hpow, hϖ, ← WithZero.exp_zsmul, WithZero.log_exp, smul_eq_mul, mul_neg_one, neg_neg]

end LocalField

namespace IsGlobalField.FinitePlace

open IsDedekindDomain

variable {K : Type} [Field K] [IsGlobalField K]

/-- The residue field of the completion `K_v` at a finite place `v` (for local-cft's valuative
relation: `𝓀[K_v]`, the residue field of `𝒪[K_v]`) has the cardinality of the residue field `κ(v)`
of the discrete valuation ring `v`: `𝒪[K_v]` is Mathlib's `adicCompletionIntegers` (the two
valuations of `K_v` are equivalent), whose residue field is `v ⧸ 𝔪_v`
(`HeightOneSpectrum.residueFieldEquivAdicCompletion`). (Not in NSW; bookkeeping.) -/
-- blueprint: thm:local-pow-index
theorem natCard_residueField_completion (v : FinitePlace K) :
    Nat.card 𝓀[v.completion] = Nat.card (IsLocalRing.ResidueField v.val) := by
  have hle (x : v.completion) : valuation v.completion x ≤ 1 ↔ Valued.v x ≤ 1 :=
    (ValuativeRel.isEquiv _ _).le_one_iff_le_one
  let e : 𝒪[v.completion] ≃+* v.integers :=
    { toFun x := ⟨x, (hle x).1 x.property⟩
      invFun x := ⟨x, (hle x).2 x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl }
  exact Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv e).trans
    (HeightOneSpectrum.residueFieldEquivAdicCompletion K v.toHeightOneSpectrum).symm).toEquiv

/-- **Index of `n`-th powers at a finite place**: `[K_vˣ : K_vˣⁿ] = n · #μ_n(K_v) / |n|_v` for
`n` invertible in `K`. This is local-cft's `LocalField.index_range_powMonoidHom` at the local field
`K_v`, `n · #μ_n(K_v) · q^{v(n)}` with `q = #𝓀[K_v] = #κ(v)`
(`natCard_residueField_completion`), since `|n|_v = q^{-v(n)}`: local-cft's normalised valuation
is `-log` of the valuation of `K_v` (`LocalField.addVal_eq_neg_log`). (Not in NSW; standard.) -/
-- blueprint: thm:local-pow-index
theorem index_range_powMonoidHom (v : FinitePlace K) (n : ℕ) (hn : (n : K) ≠ 0) :
    ((powMonoidHom n : (v.completion)ˣ →* (v.completion)ˣ).range.index : ℝ) =
      n * Nat.card (rootsOfUnity n v.completion) / (v.normalizedAbs (n : v.completion) : ℝ) := by
  have hn' : (n : v.completion) ≠ 0 := by
    rw [← map_natCast (algebraMap K v.completion)]
    exact (map_ne_zero _).2 hn
  -- `v(n) = -log |n|_v`, and `v(n) ≥ 0` as `n ∈ 𝒪_v`
  have hval := LocalField.addVal_eq_neg_log
    (HeightOneSpectrum.valuedAdicCompletion_surjective K v.toHeightOneSpectrum) (Units.mk0 _ hn')
  rw [Units.val_mk0] at hval
  have hle : Valued.v (n : v.completion) ≤ 1 := natCast_mem v.integers n
  have h0 : Valued.v (n : v.completion) ≠ 0 := (Valuation.ne_zero_iff _).2 hn'
  have hnonneg : 0 ≤ LocalField.addVal v.completion (Additive.ofMul (Units.mk0 _ hn')) := by
    rw [hval, Left.nonneg_neg_iff, ← WithZero.log_one]
    exact (WithZero.log_le_log h0 one_ne_zero).2 hle
  rw [LocalField.index_range_powMonoidHom v.completion n hn', natCard_residueField_completion,
    FinitePlace.normalizedAbs, WithZeroMulInt.toNNReal_neg_apply _ h0]
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, hval, zpow_neg, ← div_eq_mul_inv]

end IsGlobalField.FinitePlace

/-- The index of the `n`-th powers is invariant under isomorphisms of commutative groups:
`[G : Gⁿ] = [H : Hⁿ]` for `G ≃* H`. (Not in NSW; standard.) -/
-- blueprint: thm:local-pow-index
theorem MulEquiv.index_range_powMonoidHom {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (n : ℕ) :
    (powMonoidHom n : G →* G).range.index = (powMonoidHom n : H →* H).range.index := by
  rw [← Subgroup.index_map_equiv _ e]
  congr 1
  ext y
  simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply, MonoidHom.coe_ofClass]
  refine ⟨?_, fun ⟨z, hz⟩ ↦
    ⟨e.symm z ^ n, ⟨e.symm z, rfl⟩, by rw [map_pow, e.apply_symm_apply, hz]⟩⟩
  rintro ⟨_, ⟨z, rfl⟩, rfl⟩
  exact ⟨e z, (map_pow e z n).symm⟩

namespace Real

/-- In `ℝ` every root of unity is `±1`: `μ_n(ℝ) ≤ μ_2(ℝ)` for `n ≠ 0`, as `|ζ|ⁿ = 1` forces
`|ζ| = 1`. (Not in NSW; standard.) -/
-- blueprint: thm:local-pow-index
theorem rootsOfUnity_le_rootsOfUnity_two {n : ℕ} (hn : n ≠ 0) :
    rootsOfUnity n ℝ ≤ rootsOfUnity 2 ℝ := by
  intro ζ hζ
  rw [mem_rootsOfUnity] at hζ ⊢
  have h1 : |(ζ : ℝ)| = 1 := by
    refine (pow_eq_one_iff_of_nonneg (abs_nonneg _) hn).1 ?_
    rw [← abs_pow, ← Units.val_pow_eq_pow_val, hζ, Units.val_one, abs_one]
  exact Units.ext (by rw [Units.val_pow_eq_pow_val, ← sq_abs, h1, one_pow, Units.val_one])

/-- `#μ_n(ℝ) = gcd(n, 2)` for `n ≠ 0`: `μ_n(ℝ) = μ_n(ℝ) ∩ μ_2(ℝ) = μ_{gcd(n, 2)}(ℝ)`, and `-1` is a
primitive square root of unity. (Not in NSW; standard.) -/
-- blueprint: thm:local-pow-index
protected theorem natCard_rootsOfUnity {n : ℕ} (hn : n ≠ 0) :
    Nat.card (rootsOfUnity n ℝ) = n.gcd 2 := by
  rw [← inf_eq_left.2 (rootsOfUnity_le_rootsOfUnity_two hn), rootsOfUnity_inf_rootsOfUnity]
  rcases Nat.even_or_odd n with he | ho
  · rw [Nat.gcd_eq_right (even_iff_two_dvd.1 he)]
    exact (IsPrimitiveRoot.neg_one 0 two_ne_zero.symm).card_rootsOfUnity
  · rw [ho.coprime_two_right.gcd_eq_one, rootsOfUnity_one, Subgroup.card_bot]

/-- `[ℝˣ : ℝˣⁿ] = gcd(n, 2)` for `n ≠ 0`: the `n`-th powers are the positive reals for `n` even
(of index `2`: exactly one of `x`, `-x` is positive) and all of `ℝˣ` for `n` odd. (Not in NSW;
standard.) -/
-- blueprint: thm:local-pow-index
theorem index_range_powMonoidHom {n : ℕ} (hn : n ≠ 0) :
    (powMonoidHom n : ℝˣ →* ℝˣ).range.index = n.gcd 2 := by
  -- every `x ≥ 0` is an `n`-th power
  have hroot {x : ℝ} (hx : 0 ≤ x) : (x ^ (n⁻¹ : ℝ)) ^ n = x := Real.rpow_inv_natCast_pow hx hn
  rcases Nat.even_or_odd n with he | ho
  · rw [Nat.gcd_eq_right (even_iff_two_dvd.1 he), Subgroup.index_eq_two_iff]
    have hmem (x : ℝˣ) : x ∈ (powMonoidHom n : ℝˣ →* ℝˣ).range ↔ 0 < (x : ℝ) := by
      refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦
        ⟨Units.mk0 _ (Real.rpow_pos_of_pos hx (n⁻¹ : ℝ)).ne', ?_⟩⟩
      · rw [← hy, powMonoidHom_apply, Units.val_pow_eq_pow_val]
        exact he.pow_pos y.ne_zero
      · exact Units.ext (by rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0,
          hroot hx.le])
    refine ⟨-1, fun b ↦ ?_⟩
    rw [hmem, hmem, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one, neg_pos]
    rcases b.ne_zero.lt_or_gt with h | h
    · exact Or.inl ⟨h, h.not_gt⟩
    · exact Or.inr ⟨h, h.not_gt⟩
  · rw [ho.coprime_two_right.gcd_eq_one, Subgroup.index_eq_one, MonoidHom.range_eq_top]
    intro x
    -- `x = y ^ n` with `y = ±|x|^{1/n}`, `n` being odd
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y ^ n = x := by
      rcases le_total 0 (x : ℝ) with h | h
      · exact ⟨_, hroot h⟩
      · exact ⟨-(-(x : ℝ)) ^ (n⁻¹ : ℝ), by rw [ho.neg_pow, hroot (neg_nonneg.2 h), neg_neg]⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact x.ne_zero (by rw [← hy, zero_pow hn])
    exact ⟨Units.mk0 y hy0, Units.ext (by rw [powMonoidHom_apply, Units.val_pow_eq_pow_val,
      Units.val_mk0, hy])⟩

end Real

/-- In an algebraically closed field every unit is an `n`-th power (`n ≠ 0`): `kˣⁿ = kˣ`. (Not in
NSW; standard.) -/
-- blueprint: thm:local-pow-index
theorem IsAlgClosed.range_powMonoidHom_eq_top (k : Type*) [Field k] [IsAlgClosed k] {n : ℕ}
    (hn : n ≠ 0) : (powMonoidHom n : kˣ →* kˣ).range = ⊤ := by
  rw [MonoidHom.range_eq_top]
  intro x
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : k) (Nat.pos_of_ne_zero hn)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact x.ne_zero (by rw [← hy, zero_pow hn])
  exact ⟨Units.mk0 y hy0, Units.ext (by rw [powMonoidHom_apply, Units.val_pow_eq_pow_val,
    Units.val_mk0, hy])⟩

namespace NumberField.InfinitePlace.Completion

open scoped NNReal

variable {K : Type*} [Field K] (w : InfinitePlace K)

/-- `‖n‖ = n` in the completion `K_w` at an infinite place: `K_w → ℂ` is an isometry
(`isometry_extensionEmbedding`). (Not in NSW; standard.) -/
-- blueprint: thm:local-pow-index
protected theorem norm_natCast (n : ℕ) : ‖(n : w.Completion)‖ = n := by
  have h := (AddMonoidHomClass.isometry_iff_norm _).1 (isometry_extensionEmbedding w) n
  rw [map_natCast, Complex.norm_natCast] at h
  exact h.symm

/-- **Index of `n`-th powers at an infinite place**: `[K_wˣ : K_wˣⁿ] = n · #μ_n(K_w) / |n|_w` for
`n ≠ 0`, with the normalised absolute value `|x|_w = ‖x‖^{m_w}`. At a real place `K_w ≅ ℝ` and
`[ℝˣ : ℝˣⁿ] = #μ_n(ℝ) = gcd(n, 2)`, `|n|_w = n`; at a complex place `K_w ≅ ℂ` and
`[ℂˣ : ℂˣⁿ] = 1 = n · n / n²`. (Not in NSW; standard.) -/
-- blueprint: thm:local-pow-index
theorem index_range_powMonoidHom {n : ℕ} (hn : n ≠ 0) :
    ((powMonoidHom n : (w.Completion)ˣ →* (w.Completion)ˣ).range.index : ℝ) =
      n * Nat.card (rootsOfUnity n w.Completion) /
        ((‖(n : w.Completion)‖₊ ^ w.mult : ℝ≥0) : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [NNReal.coe_pow, coe_nnNorm, Completion.norm_natCast]
  rcases w.isReal_or_isComplex with hw | hw
  · let e := ringEquivRealOfIsReal hw
    rw [MulEquiv.index_range_powMonoidHom (Units.mapEquiv e.toMulEquiv) n,
      Real.index_range_powMonoidHom hn,
      Nat.card_congr (e.toMulEquiv.restrictRootsOfUnity n).toEquiv, Real.natCard_rootsOfUnity hn,
      InfinitePlace.mult, ite_eq_left hw, pow_one, mul_div_cancel_left₀ _ hn']
  · let e := ringEquivComplexOfIsComplex hw
    have : NeZero n := ⟨hn⟩
    rw [MulEquiv.index_range_powMonoidHom (Units.mapEquiv e.toMulEquiv) n,
      IsAlgClosed.range_powMonoidHom_eq_top ℂ hn, Subgroup.index_top,
      Nat.card_congr (e.toMulEquiv.restrictRootsOfUnity n).toEquiv, Complex.card_rootsOfUnity,
      InfinitePlace.mult, ite_eq_right (InfinitePlace.not_isReal_iff_isComplex.2 hw),
      Nat.cast_one, ← sq, div_self (pow_ne_zero 2 hn')]

end NumberField.InfinitePlace.Completion

namespace IsGlobalField.Place

/-- **Index of `n`-th powers at every place**: `[K_vˣ : K_vˣⁿ] = n · #μ_n(K_v) / |n|_v` with the
normalised absolute value (at infinite places: `gcd(n, 2)` for `ℝ`, `1` for `ℂ`). At a finite place
this is local-cft's formula at the local field `K_v` (`FinitePlace.index_range_powMonoidHom`), at
an infinite place an explicit computation in `ℝ` and `ℂ`
(`NumberField.InfinitePlace.Completion.index_range_powMonoidHom`). (Not in NSW as stated: for
finite `v` it is Tate's local Euler–Poincaré formula (7.3.1) for `μ_n`, with
`H¹(K_v, μ_n) ≅ K_vˣ / K_vˣⁿ` and `#H²(K_v, μ_n) = n` (7.1.8)(ii); proved here without
cohomology.) -/
-- blueprint: thm:local-pow-index
theorem index_range_powMonoidHom {K : Type} [Field K] [IsGlobalField K] (v : Place K) (n : ℕ)
    (hn : (n : K) ≠ 0) :
    ((powMonoidHom n : (v.completion)ˣ →* (v.completion)ˣ).range.index : ℝ) =
      n * Nat.card (rootsOfUnity n v.completion) / (v.normalizedAbs (n : v.completion) : ℝ) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn Nat.cast_zero
  rcases v with v | w
  · exact v.index_range_powMonoidHom n hn
  · exact NumberField.InfinitePlace.Completion.index_range_powMonoidHom w hn0

end IsGlobalField.Place
