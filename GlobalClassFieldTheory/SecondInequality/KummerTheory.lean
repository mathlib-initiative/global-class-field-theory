/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-!
# Non-cyclic Kummer theory

Let `n` be invertible in a field `K` containing the `n`-th roots of unity, `Ω` a separably closed
extension of `K`, and `Kˣⁿ ≤ Δ ≤ Kˣ` with `Δ / Kˣⁿ` finite. The Kummer extension
`K(Δ^{1/n}) ⊆ Ω` is finite abelian of exponent dividing `n`, the Kummer pairing
`Gal(K(Δ^{1/n})/K) × Δ → μ_n`, `(σ, a) ↦ σ(α)/α` for `αⁿ = a`, is perfect, so
`Gal(K(Δ^{1/n})/K) ≅ Hom(Δ/Kˣⁿ, μ_n)` and `[K(Δ^{1/n}) : K] = [Δ : Kˣⁿ]`, and every finite abelian
extension of exponent dividing `n` arises this way. Mathlib has the cyclic case
(`isCyclic_tfae`, `autEquivRootsOfUnity`).

## Main definitions

* `Field.kummerExtension`: `K(Δ^{1/n})` inside `Ω`.
* `Field.kummerPairing`: the Kummer pairing.
* `Field.kummerGalEquiv`: `Gal(K(Δ^{1/n})/K) ≃* Hom(Δ/Kˣⁿ, μ_n)`.

## Main statements

* `Field.isGalois_kummerExtension`, `Field.isAbelianGalois_kummerExtension`.
* `Field.kummerPairing_spec`, `Field.kummerPairing_nondegenerate`.
* `Field.finrank_kummerExtension`, `Field.exists_kummerExtension_eq`.

## Implementation notes

This file formalises the nodes `def:kummer-pairing`, `thm:kummer-galois-abelian` and
`thm:kummer-correspondence` of blueprint chapter `chap:second-inequality` (hard node 4). The Kummer
pairing is `sorry`-valued data pinned by `Field.kummerPairing_spec` (`σ α = ⟨σ, a⟩ α` whenever
`αⁿ = a`); the hypotheses of the non-cyclic theory are recorded as explicit binders.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (6.2.2) (cyclic
  case); the general statement is standard

## Tags

Kummer theory, Kummer extension, Kummer pairing, roots of unity
-/

@[expose] public noncomputable section

namespace Field

variable (K : Type*) [Field K] (Ω : Type*) [Field Ω] [Algebra K Ω]

/-- The **Kummer extension** `K(Δ^{1/n}) ⊆ Ω`: the subfield generated over `K` by all `α ∈ Ω` with
`αⁿ ∈ Δ`. -/
-- blueprint: def:kummer-pairing
def kummerExtension (Δ : Subgroup Kˣ) (n : ℕ) : IntermediateField K Ω :=
  IntermediateField.adjoin K {α : Ω | ∃ a ∈ Δ, α ^ n = algebraMap K Ω (a : K)}

/-- The **Kummer pairing** `Gal(K(Δ^{1/n})/K) × Δ → μ_n`, `(σ, a) ↦ σ(α)/α` for any `α` with
`αⁿ = a` (bimultiplicative and independent of `α`). Pinned by `Field.kummerPairing_spec`. (NSW
VII §2 uses Kummer theory; statement standard.) -/
-- blueprint: def:kummer-pairing
def kummerPairing (Δ : Subgroup Kˣ) (n : ℕ) [HasEnoughRootsOfUnity K n] :
    Gal(kummerExtension K Ω Δ n/K) →* (Δ →* rootsOfUnity n K) :=
  sorry

/-- The defining property of the Kummer pairing: `σ(α) = ⟨σ, a⟩ · α` whenever `αⁿ = a`. -/
-- blueprint: def:kummer-pairing
theorem kummerPairing_spec (Δ : Subgroup Kˣ) (n : ℕ) [HasEnoughRootsOfUnity K n]
    (hn : (n : K) ≠ 0) (σ : Gal(kummerExtension K Ω Δ n/K)) (a : Δ)
    (α : kummerExtension K Ω Δ n) (hα : α ^ n = algebraMap K _ ((a : Kˣ) : K)) :
    σ α = algebraMap K _ (((kummerPairing K Ω Δ n σ a : Kˣ)) : K) * α :=
  sorry

/-- For `n` invertible in `K`, `μ_n ⊆ K`, `Ω` separably closed and `Kˣⁿ ≤ Δ` with `Δ/Kˣⁿ` finite,
`K(Δ^{1/n}) / K` is a finite Galois extension. (Hard node 4 (a).) -/
-- blueprint: thm:kummer-galois-abelian
theorem isGalois_kummerExtension [IsSepClosed Ω] (Δ : Subgroup Kˣ) (n : ℕ)
    [HasEnoughRootsOfUnity K n] (hn : (n : K) ≠ 0) (hΔ : (powMonoidHom n).range ≤ Δ)
    (hfin : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex) :
    FiniteDimensional K (kummerExtension K Ω Δ n) ∧ IsGalois K (kummerExtension K Ω Δ n) :=
  sorry

/-- `K(Δ^{1/n}) / K` is abelian of exponent dividing `n`. (Hard node 4 (a).) -/
-- blueprint: thm:kummer-galois-abelian
theorem isAbelianGalois_kummerExtension [IsSepClosed Ω] (Δ : Subgroup Kˣ) (n : ℕ)
    [HasEnoughRootsOfUnity K n] (hn : (n : K) ≠ 0) (hΔ : (powMonoidHom n).range ≤ Δ)
    (hfin : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex) :
    IsAbelianGalois K (kummerExtension K Ω Δ n) ∧
      Monoid.exponent Gal(kummerExtension K Ω Δ n/K) ∣ n :=
  sorry

/-- **The Kummer pairing is nondegenerate**: its left kernel is trivial and its right kernel is
`Kˣⁿ`. (Hard node 4 (b), (c).) -/
-- blueprint: thm:kummer-correspondence
theorem kummerPairing_nondegenerate [IsSepClosed Ω] (Δ : Subgroup Kˣ) (n : ℕ)
    [HasEnoughRootsOfUnity K n] (hn : (n : K) ≠ 0) (hΔ : (powMonoidHom n).range ≤ Δ)
    (hfin : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex) :
    (∀ σ, (∀ a, kummerPairing K Ω Δ n σ a = 1) → σ = 1) ∧
      ∀ a : Δ, (∀ σ, kummerPairing K Ω Δ n σ a = 1) ↔ (a : Kˣ) ∈ (powMonoidHom n).range :=
  sorry

/-- `Gal(K(Δ^{1/n})/K) ≅ Hom(Δ/Kˣⁿ, μ_n)`, induced by the Kummer pairing. (Hard node 4.) -/
-- blueprint: thm:kummer-correspondence
def kummerGalEquiv [IsSepClosed Ω] (Δ : Subgroup Kˣ) (n : ℕ) [HasEnoughRootsOfUnity K n]
    (hn : (n : K) ≠ 0) (hΔ : (powMonoidHom n).range ≤ Δ)
    (hfin : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex) :
    Gal(kummerExtension K Ω Δ n/K) ≃*
      (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ →* rootsOfUnity n K) :=
  MulEquiv.ofBijective
    ({ toFun := fun σ => QuotientGroup.lift _ (kummerPairing K Ω Δ n σ) sorry
       map_one' := sorry
       map_mul' := sorry } : Gal(kummerExtension K Ω Δ n/K) →*
        (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ →* rootsOfUnity n K))
    sorry

/-- `[K(Δ^{1/n}) : K] = [Δ : Kˣⁿ]`. (Hard node 4 (d).) -/
-- blueprint: thm:kummer-correspondence
theorem finrank_kummerExtension [IsSepClosed Ω] (Δ : Subgroup Kˣ) (n : ℕ)
    [HasEnoughRootsOfUnity K n] (hn : (n : K) ≠ 0) (hΔ : (powMonoidHom n).range ≤ Δ)
    (hfin : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex) :
    Module.finrank K (kummerExtension K Ω Δ n) =
      ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).index :=
  sorry

/-- Every finite abelian extension `L ⊆ Ω` of `K` of exponent dividing `n` is the Kummer extension
of `Δ = Lˣⁿ ∩ Kˣ`. (Hilbert 90 for the cyclic subextensions.) -/
-- blueprint: thm:kummer-correspondence
theorem exists_kummerExtension_eq [IsSepClosed Ω] (n : ℕ) [HasEnoughRootsOfUnity K n]
    (hn : (n : K) ≠ 0) (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L]
    (hL : Monoid.exponent Gal(L/K) ∣ n) :
    L = kummerExtension K Ω
      ((powMonoidHom n : Lˣ →* Lˣ).range.comap (Units.map (algebraMap K L : K →* L))) n :=
  sorry

end Field
