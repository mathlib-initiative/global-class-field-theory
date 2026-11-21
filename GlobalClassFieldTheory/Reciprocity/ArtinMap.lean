/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.FormationModule.Basic
public import GlobalClassFieldTheory.InvariantMap.Reciprocity

/-!
# The Artin reciprocity map

For a global field `K`, CFT_clean's reciprocity homomorphism of the global formation module gives
the Artin map `C_K → G_Kᵃᵇ` (NSW (8.1.23)): it has dense image and kernel the universal norms. For a
finite Galois `L / K` it induces the global reciprocity law `C_K / N_{L/K} C_L ≃ Gal(L/K)ᵃᵇ`, given
by the product of the local norm residue symbols, sending uniformisers at unramified places to
Frobenius elements; it is compatible with local reciprocity at every place. Global Tate–Nakayama
duality is CFT_clean's profinite duality for the global formation module.

## Main definitions

* `IsGlobalField.artinMap`: `C_K →* G_Kᵃᵇ`.
* `IsGlobalField.universalNormSubgroup`: `⋂_L N_{L/K} C_L`.
* `IsGlobalField.IdeleClassGroup.normResidueMulEquiv`: `C_K / N_{L/K} C_L ≃* Gal(L/K)ᵃᵇ`.
* `IsGlobalField.tateNakayamaDuality`: global Tate–Nakayama duality.

## Main statements

* `IsGlobalField.denseRange_artinMap`, `IsGlobalField.artinMap_eq_one_iff`.
* `IsGlobalField.IdeleClassGroup.normResidueMulEquiv_mk`: the global symbol is the product of the
  local symbols (NSW (8.1.11)).
* `IsGlobalField.IdeleClassGroup.normResidueMulEquiv_uniformizer`: uniformisers map to Frobenius.
* `IsGlobalField.artinMap_ofCompletion`, `IsGlobalField.artinMap_ofCompletion_infinite`:
  local–global compatibility.

## Implementation notes

This file formalises the nodes `def:artin-map`, `thm:artin-map-dense`, `thm:artin-map-ker`,
`thm:finite-artin`, `thm:finite-artin-local`, `thm:finite-artin-frobenius`, `thm:artin-map-local`
and `def:tate-nakayama-global` of blueprint chapter `chap:reciprocity`. `artinMap` and
`tateNakayamaDuality` are explicit (they mirror local-cft's `LocalField.localReciprocityMap` and
`LocalField.tateNakayamaDuality`); the finite reciprocity isomorphism is `sorry`-valued data pinned
by `normResidueMulEquiv_mk`. The decomposition embedding `G_{K_v} → G_K` is abelianised through
CFT_clean's `ContinuousCohomology.profiniteAbelianization.lift`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (3.1.9), (8.1.11),
  (8.1.22), (8.1.23), (8.1.26)

## Tags

Artin map, reciprocity, norm residue symbol, Frobenius, Tate–Nakayama
-/

@[expose] public noncomputable section

open CategoryTheory ClassFieldTheory ContinuousCohomology

namespace IsGlobalField

variable (K : Type) [Field K] [IsGlobalField K]

/-- The **Artin map** `C_K →* G_Kᵃᵇ`: `ClassFieldTheory.recMul` for the global formation module,
precomposed with `C_K ≅ C^{G_K}` (`SeparableClosure.ideleClassRepInvariantsEquiv`). (NSW (8.1.23):
`rec : C_k → G_kᵃᵇ`.) -/
-- blueprint: def:artin-map
def artinMap :
    IdeleClassGroup K →* profiniteAbelianization Gal(SeparableClosure K/K) where
  toFun x := recMul (formationModule K)
    ((SeparableClosure.ideleClassRepInvariantsEquiv K).symm (Additive.ofMul x))
  map_one' := by simp [recMul]
  map_mul' x y := by simp [recMul]

/-- Unfolding `IsGlobalField.artinMap`: it is `ClassFieldTheory.recMul` at the invariant
`x ∈ C^{G_K}`. -/
-- blueprint: def:artin-map
theorem artinMap_apply (x : IdeleClassGroup K) :
    artinMap K x = recMul (formationModule K)
      ((SeparableClosure.ideleClassRepInvariantsEquiv K).symm (Additive.ofMul x)) := by
  simp only [artinMap, MonoidHom.coe_mk, OneHom.coe_mk]

/-- The Artin map has dense image. (NSW (8.1.23).) -/
-- blueprint: thm:artin-map-dense
theorem denseRange_artinMap : DenseRange (artinMap K) :=
  sorry

/-- The **universal norms** `⋂_L N_{L/K} C_L ≤ C_K`, over the finite Galois extensions `L / K`
inside `Kˢᵉᵖ`. -/
-- blueprint: thm:artin-map-ker
def universalNormSubgroup : Subgroup (IdeleClassGroup K) :=
  ⨅ (L : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K L)
    (_ : IsGalois K L),
    haveI := IsGlobalField.of_finiteDimensional K L
    (IdeleClassGroup.norm K L).range

/-- **Kernel of the Artin map**: `artinMap K x = 1` iff `x` is a universal norm. (NSW (8.1.23).) -/
-- blueprint: thm:artin-map-ker
theorem artinMap_eq_one_iff (x : IdeleClassGroup K) :
    artinMap K x = 1 ↔ x ∈ universalNormSubgroup K :=
  sorry

variable {K}

/-- **Finite global reciprocity**: for `L / K` finite Galois, `C_K / N_{L/K} C_L ≃* Gal(L/K)ᵃᵇ`,
induced by `ClassFieldTheory.finiteRec` for the class module `C_L` and the fundamental class
`inv⁻¹(1/n)`. Pinned by `normResidueMulEquiv_mk`. (NSW (8.1.23), the global reciprocity law.) -/
-- blueprint: thm:finite-artin
def IdeleClassGroup.normResidueMulEquiv (L : Type) [Field L] [Algebra K L] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] :
    IdeleClassGroup K ⧸ (IdeleClassGroup.norm K L).range ≃* Group.Abelianization Gal(L/K) :=
  sorry

/-- **The global symbol is the product of the local symbols**: the image of `α ∈ J_K` under
`C_K → C_K / N_{L/K} C_L ≃ Gal(L/K)ᵃᵇ` is `(α, L/K) = ∏_v (α_v, L_w/K_v)`. (NSW (8.1.11),
(8.1.23).) -/
-- blueprint: thm:finite-artin-local
theorem IdeleClassGroup.normResidueMulEquiv_mk (L : Type) [Field L] [Algebra K L]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] (α : IdeleGroup K) :
    IdeleClassGroup.normResidueMulEquiv L (QuotientGroup.mk (QuotientGroup.mk α)) =
      IdeleGroup.normResidueSymbol K L α :=
  sorry

/-- **Frobenius elements**: for `L / K` abelian, `w` a finite place of `L` over `v` with `v`
unramified in `L`, and `π_v ∈ K_vˣ` a uniformiser, the class of `π_v ∈ C_K` maps to `Frob_w` (which
depends only on `v`). (NSW VIII §3 and (8.1.26): the sign of the Frobenius,
`rem:lean-conventions`, item 10.) -/
-- blueprint: thm:finite-artin-frobenius
theorem IdeleClassGroup.normResidueMulEquiv_uniformizer (L : Type) [Field L] [Algebra K L]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] [IsMulCommutative Gal(L/K)]
    (w : FinitePlace L) (hw : (w.comap K).IsUnramifiedIn L) (π : ((w.comap K).completion)ˣ)
    (hπ : LocalField.addVal (w.comap K).completion (Additive.ofMul π) = 1) :
    IdeleClassGroup.normResidueMulEquiv L
        (QuotientGroup.mk (IdeleClassGroup.ofCompletion K (Sum.inl (w.comap K)) π)) =
      Group.Abelianization.of (w.frobenius K) :=
  sorry

/-- The decomposition embedding `G_{K_v} → G_K`, abelianised. -/
def Place.absoluteGaloisEmbeddingAb (v : Place K) :
    profiniteAbelianization Gal(SeparableClosure v.completion/v.completion) →*
      profiniteAbelianization Gal(SeparableClosure K/K) :=
  profiniteAbelianization.lift
    ((profiniteAbelianization.mk _).comp (Place.absoluteGaloisEmbedding v).toMonoidHom)
    ((profiniteAbelianization.continuous_mk _).comp (Place.absoluteGaloisEmbedding v).continuous)

/-- **Local–global compatibility of the Artin map** at a finite place `v`:
`artinMap K ∘ ι_v = (G_{K_v} → G_K)ᵃᵇ ∘ localReciprocityMap K_v` on `K_vˣ`. (NSW (8.1.11),
(8.1.23); hard node 7.) -/
-- blueprint: thm:artin-map-local
theorem artinMap_ofCompletion (v : FinitePlace K) (x : (v.completion)ˣ) :
    artinMap K (IdeleClassGroup.ofCompletion K (Sum.inl v) x) =
      Place.absoluteGaloisEmbeddingAb (Sum.inl v)
        (LocalField.localReciprocityMap v.completion x) :=
  sorry

/-- **Local–global compatibility of the Artin map** at a real place `v`: the image of `x ∈ K_vˣ`
is the image of the element of `G_{K_v}` (of order at most two) which is trivial iff `x > 0` (the
sign map). (NSW (8.1.11), (8.1.23).) -/
-- blueprint: thm:artin-map-local
theorem artinMap_ofCompletion_infinite (v : NumberField.InfinitePlace K) (hv : v.IsReal)
    (x : (v.Completion)ˣ) (τ : Gal(SeparableClosure v.Completion/v.Completion))
    (hτ : τ = 1 ↔ 0 < NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hv x) :
    artinMap K (IdeleClassGroup.ofCompletion K (Sum.inr v) x) =
      Place.absoluteGaloisEmbeddingAb (Sum.inr v) (profiniteAbelianization.mk _ τ) :=
  sorry

variable (K)

/-- **Global Tate–Nakayama duality**: for a finitely generated `ℤ`-free discrete `G_K`-module `A`
and `i ∈ ℤ`, `Ĥⁱ(G_K, Hom(A, C)) ≃ Ĥ²⁻ⁱ(G_K, A)^∨` (CFT_clean's `nakayamaTateProfinite` for the global
formation module). (NSW (3.1.9) applied to (8.1.22).) -/
-- blueprint: def:tate-nakayama-global
def tateNakayamaDuality (A : Rep ℤ Gal(SeparableClosure K/K)) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (i : ℤ) :
    letI := homTateTopologyAll A hA (formationModule K) i
    letI := aSideTopology A (2 - i)
    ContinuousAddEquiv (tateProfinite ((Rep.ihom A).obj (SeparableClosure.ideleClassRep K)) i)
      (Additive (PontryaginDual (Multiplicative (tateProfinite A (2 - i))))) :=
  nakayamaTateProfinite A hA (formationModule K) i

end IsGlobalField
