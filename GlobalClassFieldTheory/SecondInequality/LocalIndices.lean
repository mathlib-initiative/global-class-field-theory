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

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.; not in NSW
  (standard)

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

end LocalField

namespace IsGlobalField.Place

/-- **Index of `n`-th powers at every place**: `[K_vˣ : K_vˣⁿ] = n · #μ_n(K_v) / |n|_v` with the
normalised absolute value (at infinite places: `gcd(n, 2)` for `ℝ`, `1` for `ℂ`). -/
-- blueprint: thm:local-pow-index
theorem index_range_powMonoidHom {K : Type} [Field K] [IsGlobalField K] (v : Place K) (n : ℕ)
    (hn : (n : K) ≠ 0) :
    ((powMonoidHom n : (v.completion)ˣ →* (v.completion)ˣ).range.index : ℝ) =
      n * Nat.card (rootsOfUnity n v.completion) / (v.normalizedAbs (n : v.completion) : ℝ) :=
  sorry

end IsGlobalField.Place
