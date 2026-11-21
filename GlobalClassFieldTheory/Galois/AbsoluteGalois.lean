/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Galois.DecompositionGroup
public import LocalClassFieldTheory.Foundations.Layers

/-!
# Absolute Galois groups of global fields and their decomposition subgroups

For a global field `K` and an open subgroup `U` of `G_K = Gal(Kˢᵉᵖ/K)`, the fixed field `F_U` is a
global field. For a place `v` of `K`, a `K`-embedding `Kˢᵉᵖ → K_vˢᵉᵖ` over `K → K_v` defines, by
restriction, a continuous injective homomorphism `G_{K_v} → G_K` whose image is the decomposition
group of the induced place of `Kˢᵉᵖ` (NSW (8.1.5): `(k̄)_𝔭 = (k_𝔭)‾`, Krasner).

## Main definitions

* `IsGlobalField.Place.sepClosureEmbedding`: the chosen `K`-embedding `Kˢᵉᵖ → K_vˢᵉᵖ`.
* `IsGlobalField.Place.absoluteGaloisEmbedding`: `G_{K_v} →ₜ* G_K`.

## Main statements

* `SeparableClosure.isGlobalField_fixedField`: fixed fields of open subgroups are global fields.
* `IsGlobalField.Place.absoluteGaloisEmbedding_apply`: the embedding is restriction along
  `sepClosureEmbedding`.
* `IsGlobalField.Place.range_absoluteGaloisEmbedding`: injectivity and the image at finite places.

## Implementation notes

This file formalises the nodes `thm:fixed-field-global` (blueprint chapter `chap:formation-module`)
and `def:decomposition-embedding` (blueprint chapter `chap:reciprocity`). The embedding is
`sorry`-valued data pinned by `absoluteGaloisEmbedding_apply`. At a finite place `v`, the induced
place of `Kˢᵉᵖ` is described by its valuation ring `{x | ι x is integral over 𝒪_v}`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1,
  (8.1.5), (8.1.6)

## Tags

absolute Galois group, decomposition group, separable closure, Krasner
-/

@[expose] public noncomputable section

open IntermediateField

namespace SeparableClosure

/-- For a global field `K` and an open subgroup `U ≤ G_K`, the fixed field `F_U` is a global field:
it is finite over `K` (`SeparableClosure.finiteDimensional_fixedField`). (NSW VIII §1.) -/
-- blueprint: thm:fixed-field-global
instance isGlobalField_fixedField (K : Type) [Field K] [IsGlobalField K]
    (U : OpenSubgroup Gal(SeparableClosure K/K)) :
    IsGlobalField (fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
  haveI := SeparableClosure.finiteDimensional_fixedField K U
  IsGlobalField.of_finiteDimensional K _

end SeparableClosure

namespace IsGlobalField.Place

variable {K : Type} [Field K]

/-- The chosen `K`-embedding `ι : Kˢᵉᵖ → K_vˢᵉᵖ` over `K → K_v` (Mathlib's `IsSepClosed.lift`). -/
def sepClosureEmbedding (v : Place K) :
    SeparableClosure K →ₐ[K] SeparableClosure v.completion :=
  IsSepClosed.lift

/-- The **decomposition embedding** `G_{K_v} →ₜ* G_K` at a place `v`: `τ ↦ ι⁻¹ ∘ τ ∘ ι` for the
embedding `ι = sepClosureEmbedding v` (the image `ι(Kˢᵉᵖ)` is normal over `K`, hence stable under
`G_{K_v}`). Pinned by `absoluteGaloisEmbedding_apply`. (NSW (8.1.5), (8.1.6).) -/
-- blueprint: def:decomposition-embedding
def absoluteGaloisEmbedding (v : Place K) :
    Gal(SeparableClosure v.completion/v.completion) →ₜ* Gal(SeparableClosure K/K) :=
  sorry

/-- The decomposition embedding is restriction along `ι = sepClosureEmbedding v`:
`ι (absoluteGaloisEmbedding v τ x) = τ (ι x)`. -/
-- blueprint: def:decomposition-embedding
theorem absoluteGaloisEmbedding_apply (v : Place K)
    (τ : Gal(SeparableClosure v.completion/v.completion)) (x : SeparableClosure K) :
    v.sepClosureEmbedding (absoluteGaloisEmbedding v τ x) = τ (v.sepClosureEmbedding x) :=
  sorry

/-- The decomposition embedding is injective (Krasner: `Kˢᵉᵖ` is dense in `K_vˢᵉᵖ`, NSW (8.1.6)),
and at a finite place `v` its image is the decomposition group of the induced place of `Kˢᵉᵖ`,
whose valuation ring is `{x | ι x is integral over 𝒪_v}`. -/
-- blueprint: def:decomposition-embedding
theorem range_absoluteGaloisEmbedding [IsGlobalField K] (v : Place K) :
    Function.Injective (absoluteGaloisEmbedding v) ∧
      ∀ w : FinitePlace K, v = Sum.inl w →
        Set.range (absoluteGaloisEmbedding (Sum.inl w)) =
          {σ : Gal(SeparableClosure K/K) | ∀ x : SeparableClosure K,
            IsIntegral w.integers
                (show SeparableClosure w.completion from sepClosureEmbedding (Sum.inl w) (σ x)) ↔
              IsIntegral w.integers
                (show SeparableClosure w.completion from sepClosureEmbedding (Sum.inl w) x)} :=
  sorry

end IsGlobalField.Place
