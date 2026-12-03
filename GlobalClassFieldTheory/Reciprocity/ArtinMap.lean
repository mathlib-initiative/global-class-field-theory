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
* `IsGlobalField.IdeleClassGroup.fundamentalClass`: the fundamental class
  `u_{L/K} = inv⁻¹(1/[L:K]) ∈ H²(Gal(L/K), C_L)`.
* `IsGlobalField.IdeleClassGroup.quotientRangeNormMulEquiv`: `C_K / N_{L/K} C_L ≃* A` induced by a
  surjection `H⁰(Gal(L/K), C_L) → A` with kernel the norms.
* `IsGlobalField.IdeleClassGroup.normResidueMulEquiv`: `C_K / N_{L/K} C_L ≃* Gal(L/K)ᵃᵇ`.
* `IsGlobalField.tateNakayamaDuality`: global Tate–Nakayama duality.

## Main statements

* `IsGlobalField.denseRange_artinMap`, `IsGlobalField.artinMap_eq_one_iff`: the Artin map has
  dense image and kernel the universal norms (NSW (8.1.23)).
* `SeparableClosure.mem_normImage_ideleClassRep_iff`: the norms from the layer `C^U` of the idèle
  class module are the idèlic norms from `F_U`
  (`SeparableClosure.coe_layerNorm_quotientIdeleClassHom`: the layer norm of `C` is the idèlic
  norm).
* `IsGlobalField.IdeleClassGroup.isClassModule_galRep`: `C_L` is a class module for `Gal(L/K)`
  (NSW (8.1.12), (8.1.21)).
* `IsGlobalField.IdeleClassGroup.char_normResidueMulEquiv_eq_inv_cup`: the cup-product formula
  `χ((x, L/K)) = inv_{L/K}(x ∪ δχ)`, which characterises `normResidueMulEquiv`.
* `IsGlobalField.IdeleClassGroup.normResidueMulEquiv_mk`: the global symbol is the product of the
  local symbols (NSW (8.1.11)).
* `IsGlobalField.IdeleClassGroup.normResidueMulEquiv_uniformizer`: uniformisers map to Frobenius.
  On the way: `IsGlobalField.Place.map_restrictGal_localSymbol_eq` (the local symbol, read in
  `Gal(L/K)ᵃᵇ`, does not depend on the place over `v`) and
  `IsGlobalField.IdeleGroup.normResidueSymbol_ofCompletion` (the idèlic symbol of `ι_v x` is the
  local symbol of `x`).
* `IsGlobalField.artinMap_ofCompletion`, `IsGlobalField.artinMap_ofCompletion_infinite`:
  local–global compatibility.
* `IsGlobalField.map_abelianizedProj_artinMap`: on the finite layer `G_K/U ≃ Gal(F_U/K)` the Artin
  map is the finite reciprocity isomorphism `IdeleClassGroup.normResidueMulEquiv`; on the way,
  `IsGlobalField.IdeleClassGroup.map_fundamentalClass_eq_fundamentalClassLayer` (the layer bridge
  carries `u_{F_U/K}` to the fundamental class of the layer).
* `IsGlobalField.Place.map_restrictGal_localSymbol_of_isReal`: at a real place the local symbol is
  `τ ∈ G_{K_v}` restricted along any `K`-embedding `L → K_vˢᵉᵖ`; on the way,
  `NumberField.InfinitePlace.Completion.apply_algEquiv_eq_conj_of_isReal` (the nontrivial
  automorphism of `K_vˢᵉᵖ` is complex conjugation).
* `IsGlobalField.Place.map_restrictGal_localSymbol_inl_of_mk_eq_localReciprocityMap`: at a finite
  place the local symbol of `x` is a lift `τ ∈ G_{K_v}` of `rec_{K_v}(x)`, restricted along any
  `K`-embedding `L → K_vˢᵉᵖ`; on the way,
  `LocalField.normResidueMulEquiv_eq_of_mk_eq_localReciprocityMap` (local-cft's norm residue symbol
  of a finite Galois `E / F` is `τ` restricted along any `F`-embedding `E → Fˢᵉᵖ`).

## Implementation notes

This file formalises the nodes `def:artin-map`, `thm:artin-map-dense`, `thm:artin-map-ker`,
`thm:finite-artin`, `thm:finite-artin-local`, `thm:finite-artin-frobenius`, `thm:artin-map-local`
and `def:tate-nakayama-global` of blueprint chapter `chap:reciprocity`. `artinMap` and
`tateNakayamaDuality` are explicit (they mirror local-cft's `LocalField.localReciprocityMap` and
`LocalField.tateNakayamaDuality`), and `denseRange_artinMap` is CFT_clean's `rec_denseRange` read
through the bijection `C_K ≅ C^{G_K}` (as local-cft's `LocalField.denseRange_localReciprocityMap`).
The decomposition embedding `G_{K_v} → G_K` is abelianised through CFT_clean's
`ContinuousCohomology.profiniteAbelianization.lift`.

The finite reciprocity isomorphism `normResidueMulEquiv` is local-cft's construction of
`LocalField.normResidueMulEquiv` for the class module `C_L` (`isClassModule_galRep`: `H¹ = 0` and
`H²` cyclic of order `[L : L^H]` on every subgroup `H`, the class field axioms for `L / L^H`):
CFT_clean's reciprocity homomorphism `finiteRec` of `C_L` at a cocycle representing the
fundamental class `u_{L/K} = inv⁻¹(1/n)`, precomposed with `C_K ≅ C_L^G = H⁰(G, C_L)`
(`galRepInvariantsEquiv`). Its kernel on `C_K` is `N_{L/K} C_L` because the norm `N_G = ∏_σ σ` of
`C_L` is the idèlic norm followed by the injective `C_K → C_L`
(`IdeleClassGroup.map_norm_eq_prod_automorphisms`, `H0Iso_inv_mem_normSubmodule_iff`). The
isomorphism is built by `quotientRangeNormMulEquiv` over an ABSTRACT surjection
`f : H⁰(G, C_L) → A` with kernel the norms and only then applied to `finiteRec`: with `finiteRec`
inlined, as in local-cft's one-piece definition, every defeq check of the kernel and bijectivity
proofs that compares `finiteRec`-terms not syntactically equal (a `MonoidHom` coercion against a
`LinearMap` one, two instance paths to the same `0`) unfolds `finiteRec`, 5 to 20 s of kernel time
each, about 46 s for the definition (the cost of the in-repo copy
`ClassFieldTheory.unitsNormResidueMulEquiv` of local-cft's body, measured); over a variable `f`
the same proofs check in milliseconds. For the same reason the unfolding of `normResidueMulEquiv`
in `normResidueMulEquiv_mk_eq_finiteRec` is an equation of isomorphisms (`rfl`), not of their
values. The definition does not depend on the cocycle (`normResidueMulEquiv_mk_eq_finiteRec`), and
it is characterised by the cup-product formula `char_normResidueMulEquiv_eq_inv_cup`
(local-cft's `ClassFieldTheory.hOneQModZIsoHom_finiteRec_H0Iso_inv` for `I = inv_{L/K}`).

The product formula `normResidueMulEquiv_mk` (NSW (8.1.11)) is read off this characterisation:
the characters separate the points of `Gal(L/K)ᵃᵇ`, and on a character `χ` the global symbol of
the class of `α ∈ J_K` and the idèlic symbol `(α, L/K)` are both `inv_{L/K}(α ∪ δχ)`
(`IdeleGroup.char_normResidueSymbol_eq_inv_cup` for the latter), the cup class in `H²(G, C_L)` being
the image of the one in `H²(G, J_L)`, which has the same invariant
(`IdeleClassGroup.inv_map_ideles`).

The Frobenius formula `normResidueMulEquiv_uniformizer` is read off the product formula: the class
of a uniformiser `π_v` is that of the idèle `ι_v π_v` (`π_v` at `v`, `1` elsewhere), whose idèlic
symbol is the one local symbol `(π_v, L_w/K_v)` (`IdeleGroup.normResidueSymbol_ofCompletion`), and
at a place with `e(w|v) = 1` the local symbol of `x` is `Frob_w ^ v(x)`
(`Place.map_restrictGalComap_localSymbolComap_inl`, local-cft's
`LocalField.normResidueMulEquiv_unramified`). The idèlic symbol takes its factor at `v` at the
place `Place.over L v`; the image of a local symbol in `Gal(L/K)ᵃᵇ` does not depend on the place
over `v` (`Place.map_restrictGal_localSymbol_eq`: on a character `χ` it is the local invariant of
`ι_v x ∪ δχ`, and the local invariants at the places over `v` agree). The proof does not use that
`L / K` is abelian; the statement keeps NSW's hypothesis, the one finding of `#lint` here
(`unusedArguments`).

The kernel of the Artin map is CFT_clean's `rec_ker` for the global formation module (the kernel
of `rec` is the group of universal norms `N_{G_K} C = ⋂_U N_{G_K/U} C^U`), read through the layer
bridge as local-cft's `LocalField.localReciprocityMap_eq_one_iff` is: the bridge
`C_{F_U} ≅ C^U` (`SeparableClosure.quotientIdeleClassHom`) is equivariant along
`G_K/U ≃* Gal(F_U/K)`, so the layer norm of `C` is the norm `∏_σ σ` of the `Gal(F_U/K)`-module
`C_{F_U}`, which is the idèlic norm `N_{F_U/K}` followed by `C_K → C_{F_U}`
(`IdeleClassGroup.map_norm_eq_prod_automorphisms`); and the `F_U` are the finite Galois
extensions of `K` inside `Kˢᵉᵖ` (`mem_universalNormSubgroup_iff`). The identity
`∏_σ σ w = N_{F_U/K}(w)` in `C_{F_U}` is a term-mode composite of the two equations (as a
`rw` chain it costs about 48k heartbeats, as a term under 1k).

The local–global compatibility at a real place, `artinMap_ofCompletion_infinite`, is read on the
finite layers `G_K/U ≃* Gal(F_U/K)`, which separate the points of `G_Kᵃᵇ`. On a layer the Artin map
is the global norm residue symbol (`map_abelianizedProj_artinMap`, the global form of
`LocalField.map_abelianizedProj_localReciprocityMap`): both are CFT_clean's `finiteRec`, transported
along the layer bridge `SeparableClosure.quotientIdeleClassHom`, which carries the global
fundamental class to the layer fundamental class, the layer invariant of `⊤/U` being
`inv_{F_U/F_⊤}` and `[F_⊤ : K] = 1`. At the idèle `x ∈ K_vˣ` the global symbol is the local symbol
at `v` (`normResidueMulEquiv_mk`, `IdeleGroup.normResidueSymbol_ofCompletion`), computed through
complex embeddings: the nontrivial automorphism of `K_vˢᵉᵖ` is complex conjugation for every
`K_v`-embedding `K_vˢᵉᵖ → ℂ`, so `τ`, restricted to `F_U` along `Kˢᵉᵖ → K_vˢᵉᵖ`, is the
conjugation of a complex embedding of `F_U` over `v`, conjugate in `Gal(F_U/K)` to that of the
place `w ∣ v` of the local symbol. Elaboration, as measured: the coercions
`↑(IdeleClassGroup.inv _ _ _)` are compared at reducible transparency (as in
`GlobalClassFieldTheory.FormationModule.Basic`; about 240 s at default transparency); equations
between applications that differ only in their arguments (`(formationModule K).inv` against
`layerInv`, two `finiteRec` terms whose implicit groups are defeq) are split by `DFunLike.congr`,
a direct `rfl` or `exact` making the unifier unfold the applications (about 380 s and 46 s); and
`Sum.inr v` has type `FinitePlace K ⊕ InfinitePlace K`, not the semireducible `Place K`, so `rw`
(motive not type correct at `implicit` transparency) and instance search (`Place.liesOver_over`,
the algebra of `SeparableClosure (Place.completion (Sum.inr v))`) fail on terms at `Sum.inr v`:
those steps are `Eq.trans` chains, with the instances passed explicitly.

The local–global compatibility at a finite place, `artinMap_ofCompletion`, follows the same route
at a lift `τ ∈ G_{K_v}` of `rec_{K_v}(x)`: on the layer `U` both sides are the local symbol
`(x, L_w/K_v)` at the chosen place `w ∣ v`, read in `Gal(F_U/K)ᵃᵇ`, the right side by
`Place.map_restrictGal_localSymbol_inl_of_mk_eq_localReciprocityMap`. For a `K_v`-embedding
`j : L_w → K_vˢᵉᵖ`, local-cft's symbol `(x, L_w/K_v)` is the class of `j⁻¹ τ j`
(`LocalField.normResidueMulEquiv_eq_of_mk_eq_localReciprocityMap`: on the layer of the fixing group
`V` of `j(L_w)` the local reciprocity map is the norm residue symbol of `F_V / K_v`,
`LocalField.map_abelianizedProj_localReciprocityMap`, and `L_w ⊆ F_V` along `j` is a tower,
`LocalField.map_galoisRestrictHom_normResidueMulEquiv`), whose restriction to `F_U` is conjugate in
`Gal(F_U/K)` to `τ` restricted along `Kˢᵉᵖ → K_vˢᵉᵖ`, the two `K`-embeddings of the normal `F_U`
into `K_vˢᵉᵖ` differing by an automorphism (Mathlib's `AlgHom.restrictNormal'`). In the local step
the instances of `F_V` are inlined (term-mode `haveI`, as in the statement of
`map_abelianizedProj_localReciprocityMap`): as `have`-bound hypotheses the kernel spends about 8 s
comparing the two norm residue symbols of `F_V / K_v`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., I §2, I §9,
  III §1, (3.1.3), (3.1.6), (3.1.8) (Remark 5), (3.1.9), (7.2.11), (7.2.12), (7.2.17), VIII §1,
  (8.1.5), (8.1.11), (8.1.12), (8.1.21), (8.1.22), (8.1.23), (8.1.26)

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

/-- The Artin map has dense image. (NSW (8.1.23): `rec : C_k → G_kᵃᵇ` "has a dense image", by
NSW III §1, Remark 5 after (3.1.8), for the class formation of (8.1.22).) As `x ↦ x` is a bijection
`C_K → C^{G_K}` (`SeparableClosure.ideleClassRepInvariantsEquiv`), the range of `artinMap K` is
that of `ClassFieldTheory.recMul (formationModule K)`, which is dense
(`ClassFieldTheory.rec_denseRange`); the global analogue of local-cft's
`LocalField.denseRange_localReciprocityMap`. -/
-- blueprint: thm:artin-map-dense
theorem denseRange_artinMap : DenseRange (artinMap K) := by
  -- `x ↦ x` is a bijection `C_K → C^{G_K}`, so `artinMap` has the range of CFT_clean's `recMul`
  have hs : Function.Surjective fun x : IdeleClassGroup K =>
      (SeparableClosure.ideleClassRepInvariantsEquiv K).symm (Additive.ofMul x) :=
    (SeparableClosure.ideleClassRepInvariantsEquiv K).symm.surjective.comp Additive.ofMul.surjective
  -- Express `artinMap K` as a composition (definitionally) to avoid a fragile `Function.comp_def`
  -- rewrite whose motive abstracts the dependent subtype `↥(separableClosure K _)`.
  have key : artinMap K = recMul (formationModule K) ∘
      fun x : IdeleClassGroup K =>
        (SeparableClosure.ideleClassRepInvariantsEquiv K).symm (Additive.ofMul x) :=
    funext (artinMap_apply K)
  rw [DenseRange, key, hs.range_comp]
  exact rec_denseRange (formationModule K)

/-- The **universal norms** `⋂_L N_{L/K} C_L ≤ C_K`, over the finite Galois extensions `L / K`
inside `Kˢᵉᵖ`. -/
-- blueprint: thm:artin-map-ker
def universalNormSubgroup : Subgroup (IdeleClassGroup K) :=
  ⨅ (L : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K L)
    (_ : IsGalois K L),
    haveI := IsGlobalField.of_finiteDimensional K L
    (IdeleClassGroup.norm K L).range

/-- The universal norms are the norms from all the layers: `⋂_L N_{L/K} C_L = ⋂_U N_{F_U/K} C_{F_U}`
over the open normal subgroups `U ⊴ G_K`, as the finite Galois `L / K` inside `Kˢᵉᵖ` are exactly
the fixed fields `F_U` (Krull's Galois correspondence: local-cft's
`SeparableClosure.exists_openNormalSubgroup_coe_eq`, Mathlib's
`InfiniteGalois.fixedField_fixingSubgroup`). (NSW VIII §1, after (8.1.23): the intersection
`⋂_K N_{K|k} C_K`, over the layers of `G_K`; the global analogue of local-cft's
`LocalField.mem_universalNormSubgroup_iff`.) -/
-- blueprint: thm:artin-map-ker
theorem mem_universalNormSubgroup_iff (x : IdeleClassGroup K) :
    x ∈ universalNormSubgroup K ↔ ∀ U : OpenNormalSubgroup Gal(SeparableClosure K/K),
      x ∈ (IdeleClassGroup.norm K
        (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)))).range := by
  simp only [universalNormSubgroup, Subgroup.mem_iInf]
  refine ⟨fun h U ↦ h _ _ (SeparableClosure.isGalois_fixedField K U), fun h L _ _ ↦ ?_⟩
  -- `L = F_U` for `U` the fixing subgroup of `L`, open and normal as `L / K` is finite Galois
  obtain ⟨U, hU⟩ := SeparableClosure.exists_openNormalSubgroup_coe_eq K L
  obtain rfl : IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)) = L := by
    rw [hU, InfiniteGalois.fixedField_fixingSubgroup]
  exact h U

open Classical in
/-- **The layer norm of `C` is the idèlic norm**: for an open normal `U ⊴ G_K` and `w ∈ C_{F_U}`,
the layer norm `N_{G_K/U}` (CFT_clean's `ClassFieldTheory.layerNorm`) of the image of `w` in `C^U`
(the layer bridge `SeparableClosure.quotientIdeleClassHom`) is `N_{F_U/K}(w) ∈ C_K = C^{G_K}`
(`SeparableClosure.ideleClassRepInvariantsEquiv`). The bridge is equivariant along
`G_K/U ≃* Gal(F_U/K)`, so it carries the norm `∏_σ σ` of the `Gal(F_U/K)`-module `C_{F_U}` to the
layer norm (Mathlib's `Rep.norm_comm_apply`, the sum reindexed along the isomorphism); that norm
is `N_{F_U/K}` followed by `C_K → C_{F_U}`
(`IsGlobalField.IdeleClassGroup.map_norm_eq_prod_automorphisms`, the corestriction formula
`IsGlobalField.IdeleClassGroup.norm_map_eq_prod_smul` for `K' = F_U`), and `C_K → C_{F_U} → C`
(the `U`-layer) is `C_K → C_{F_{G_K}} → C` (the `G_K`-layer;
`IsGlobalField.IdeleClassGroup.map_comp`, `Module.DirectLimit.of_f`). (NSW VIII §1, implicit in
`⋂_K N_{K|k} C_K = N_{G_k} C` after (8.1.23): under `C^U = C_{F_U}`, the norm `N_{G/U} : C^U → C^G`
is `N_{F_U/K} : C_{F_U} → C_K`; mirrors local-cft's
`SeparableClosure.coe_layerNorm_quotientUnitsHom`.) -/
-- blueprint: thm:artin-map-ker
theorem _root_.SeparableClosure.coe_layerNorm_quotientIdeleClassHom
    (U : OpenNormalSubgroup Gal(SeparableClosure K/K))
    (w : IdeleClassGroup (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)))) :
    ((layerNorm (SeparableClosure.ideleClassRep K) U
        ((SeparableClosure.quotientIdeleClassHom K U).hom (Additive.ofMul w)) :
          Rep.quotientToInvariants (SeparableClosure.ideleClassRep K)
            (U : Subgroup Gal(SeparableClosure K/K))) : SeparableClosure.ideleClassRep K) =
      ((SeparableClosure.ideleClassRepInvariantsEquiv K).symm (Additive.ofMul
        (IdeleClassGroup.norm K
          (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))) w)) :
            SeparableClosure.ideleClassRep K) := by
  have := SeparableClosure.isGalois_fixedField K U
  -- `quotientIdeleClassHom` is equivariant, so it carries the norm of the `G_K/U`-module `C_{F_U}`
  -- to the layer norm
  have h1 : layerNorm (SeparableClosure.ideleClassRep K) U
      ((SeparableClosure.quotientIdeleClassHom K U).hom (Additive.ofMul w)) = _ :=
    Rep.norm_comm_apply (SeparableClosure.quotientIdeleClassHom K U) (Additive.ofMul w)
  -- the norm of the `G_K/U`-module `C_{F_U}` is that of the `Gal(F_U/K)`-module `C_{F_U}`,
  -- reindexed along `G_K/U ≃* Gal(F_U/K)`
  have h2 : (Rep.res (InfiniteGalois.normalAutEquivQuotient
      (⟨(U : Subgroup Gal(SeparableClosure K/K)), U.toOpenSubgroup.isClosed⟩ :
        ClosedSubgroup Gal(SeparableClosure K/K))).toMonoidHom
        (IdeleClassGroup.galRep K
          (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))))).ρ.norm =
      (IdeleClassGroup.galRep K
        (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)))).ρ.norm :=
    (InfiniteGalois.normalAutEquivQuotient
      (⟨(U : Subgroup Gal(SeparableClosure K/K)), U.toOpenSubgroup.isClosed⟩ :
        ClosedSubgroup Gal(SeparableClosure K/K))).toEquiv.sum_comp fun σ ↦
          (IdeleClassGroup.galRep K
            (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)))).ρ σ
  -- `∏_σ σ w` is the image of `N_{F_U/K}(w)` in `C_{F_U}`
  have h3 : (IdeleClassGroup.galRep K
      (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)))).ρ.norm
        (Additive.ofMul w) = Additive.ofMul (IdeleClassGroup.map K _ (IdeleClassGroup.norm K
          (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))) w)) :=
    Additive.toMul.injective ((Representation.norm_ofMulDistribMulAction_eq
      (Additive.ofMul w)).trans (IdeleClassGroup.map_norm_eq_prod_automorphisms K _ w).symm)
  -- `C_K → C_{F_U} → C` (the `U`-layer) is `C_K → C_{F_{G_K}} → C` (the `G_K`-layer)
  have h : ((U : OpenNormalSubgroup Gal(SeparableClosure K/K)) :
      Subgroup Gal(SeparableClosure K/K)) ≤ (SeparableClosure.topOpenNormal K :
        OpenNormalSubgroup Gal(SeparableClosure K/K)) := fun _ _ ↦ trivial
  let := SeparableClosure.fixedFieldAlgebra K h
  have := SeparableClosure.isScalarTower_fixedField K h
  have := SeparableClosure.finiteDimensional_fixedField_of_le K U.toOpenSubgroup h
  refine (congrArg (fun z : Rep.quotientToInvariants (SeparableClosure.ideleClassRep K)
    (U : Subgroup Gal(SeparableClosure K/K)) ↦ (z : SeparableClosure.ideleClassRep K)) h1).trans ?_
  refine (congrArg (fun f ↦ ((SeparableClosure.quotientIdeleClassHom K U).hom
    (f (Additive.ofMul w)) : SeparableClosure.ideleClassRep K)) h2).trans ?_
  refine (congrArg (fun z ↦ ((SeparableClosure.quotientIdeleClassHom K U).hom z :
    SeparableClosure.ideleClassRep K)) h3).trans ?_
  exact (congrArg (Module.DirectLimit.of ℤ _ (SeparableClosure.ideleClassLayer K)
    (SeparableClosure.ideleClassTransition K) (OrderDual.toDual U))
      (congrArg Additive.ofMul (DFunLike.congr_fun (IdeleClassGroup.map_comp K
        (IntermediateField.fixedField ((SeparableClosure.topOpenNormal K :
          OpenNormalSubgroup Gal(SeparableClosure K/K)) : Subgroup Gal(SeparableClosure K/K)))
        (M := IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))))
          _).symm)).trans
    (Module.DirectLimit.of_f (hij := OrderDual.toDual_le.2 fun _ _ ↦ trivial))

/-- An invariant `v ∈ C^{G_K} = C_K` is a norm from the layer `C^U` of an open normal `U ⊴ G_K`
(CFT_clean's `ClassFieldTheory.normImage`) iff it is an idèlic norm from the fixed field:
`N_{G_K/U}(C^U) = N_{F_U/K} C_{F_U}` in `C_K`. Every element of `C^U` comes from `C_{F_U}`
(`SeparableClosure.bijective_quotientIdeleClassHom`, NSW VIII §1: `C^U = C_{F_U}`), and its layer
norm is its idèlic norm (`SeparableClosure.coe_layerNorm_quotientIdeleClassHom`). (NSW VIII §1,
after (8.1.23): the layer `N_{G_k/U} C^U = N_{F_U|k} C_{F_U}` of `⋂_K N_{K|k} C_K = N_{G_k} C`;
mirrors local-cft's `SeparableClosure.mem_normImage_unitsRep_iff`.) -/
-- blueprint: thm:artin-map-ker
theorem _root_.SeparableClosure.mem_normImage_ideleClassRep_iff
    (U : OpenNormalSubgroup Gal(SeparableClosure K/K))
    (v : classInv (SeparableClosure.ideleClassRep K)) :
    (v : SeparableClosure.ideleClassRep K) ∈ normImage (SeparableClosure.ideleClassRep K) U ↔
      Additive.toMul (SeparableClosure.ideleClassRepInvariantsEquiv K v) ∈
        (IdeleClassGroup.norm K
          (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)))).range := by
  obtain ⟨x, rfl⟩ : ∃ x : IdeleClassGroup K,
      (SeparableClosure.ideleClassRepInvariantsEquiv K).symm (Additive.ofMul x) = v :=
    ⟨Additive.toMul (SeparableClosure.ideleClassRepInvariantsEquiv K v), by simp⟩
  rw [AddEquiv.apply_symm_apply, toMul_ofMul, normImage, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, hy⟩
    -- `y ∈ C^U` is the image of some `w ∈ C_{F_U}`, whose layer norm is `N_{F_U/K}(w) ∈ C_K`
    obtain ⟨w, rfl⟩ := (SeparableClosure.bijective_quotientIdeleClassHom K U).2 y
    exact ⟨Additive.toMul w, Additive.ofMul.injective
      ((SeparableClosure.ideleClassRepInvariantsEquiv K).symm.injective (Subtype.ext
        ((SeparableClosure.coe_layerNorm_quotientIdeleClassHom K U (Additive.toMul w)).symm.trans
          hy)))⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨(SeparableClosure.quotientIdeleClassHom K U).hom (Additive.ofMul w), rfl⟩,
      SeparableClosure.coe_layerNorm_quotientIdeleClassHom K U w⟩

/-- **Kernel of the Artin map**: `artinMap K x = 1` iff `x` is a universal norm. (NSW (8.1.23).)

NSW VIII §1, after (8.1.23): the kernel of `rec : C_k → G_kᵃᵇ` is the group of universal norms
`⋂_K N_{K|k} C_K = N_{G_k} C`. The kernel of the reciprocity homomorphism of a formation module is
its group of universal norms `N_G C` (NSW III §1, Remark 5 after (3.1.8); CFT_clean's `rec_ker`),
the elements that are norms from every layer `C^U`, `U ⊴ G_K` open normal (NSW I §9;
`ClassFieldTheory.mem_universalNorms`). On the layer of `U` the norms from `C^U` in
`C^{G_K} = C_K` are the idèlic norms from `F_U`
(`SeparableClosure.mem_normImage_ideleClassRep_iff`: the layer norm of `C` is the idèlic norm),
and the `F_U` are the finite Galois extensions of `K` in `Kˢᵉᵖ` (`mem_universalNormSubgroup_iff`).
(As local-cft's `LocalField.localReciprocityMap_eq_one_iff`.) -/
-- blueprint: thm:artin-map-ker
theorem artinMap_eq_one_iff (x : IdeleClassGroup K) :
    artinMap K x = 1 ↔ x ∈ universalNormSubgroup K := by
  -- CFT_clean's `rec_ker`: `rec(v) = 0` iff `v` is a norm from every layer `C^U`
  rw [artinMap_apply, recMul, toMul_eq_one, rec_ker, mem_universalNorms,
    mem_universalNormSubgroup_iff]
  -- on each layer, the norms from `C^U` in `C_K` are the idèlic norms from `F_U`
  refine forall_congr' fun U ↦ ?_
  rw [SeparableClosure.mem_normImage_ideleClassRep_iff, AddEquiv.apply_symm_apply, toMul_ofMul]

/-- **The idèle classes form a class module**: for `L / K` finite Galois and every subgroup
`H ≤ Gal(L/K)`, `Ĥ¹(H, C_L) = 0` and `Ĥ²(H, C_L)` is cyclic of order `#H`. Along the restriction
isomorphism `H ≃* Gal(L/L^H)` (Mathlib's `IntermediateField.subgroupEquivAlgEquiv`), under which the
Galois action on `C_L` does not depend on the base (`IdeleClassGroup.restrictScalars_smul`), these
are the class field axioms for the extension `L / L^H` of global fields
(`IsGlobalField.of_finiteDimensional`): `H¹(Gal(L/L^H), C_L) = 0` (NSW (8.1.12);
`IdeleClassGroup.isZero_groupCohomology_one_res`) and
`inv_{L/L^H} : H²(Gal(L/L^H), C_L) ≃ (1/[L:L^H])ℤ/ℤ` (NSW (8.1.21); `IdeleClassGroup.inv`), with
`[L : L^H] = #H` (Mathlib's `IntermediateField.finrank_fixedField_eq_card`) and CFT_clean's
`cyclicTargetAddEquivZMod`. (NSW (3.1.3) for the finite layer `L / K` of the class formation of
NSW (8.1.22); the global analogue of local-cft's `LocalField.isClassModule_units`.) -/
-- blueprint: thm:finite-artin
theorem IdeleClassGroup.isClassModule_galRep (L : Type) [Field L] [Algebra K L]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] :
    TateCohomology.IsClassModule (IdeleClassGroup.galRep K L) := by
  intro H
  -- `H = Gal(L/L^H)`, `L^H` a global field
  have := IsGlobalField.of_finiteDimensional K (IntermediateField.fixedField H)
  -- `H•(H, C_L) ≅ H•(Gal(L/L^H), C_L)`, by the identity of `C_L`
  let e := groupCohomology.mapIso (IntermediateField.subgroupEquivAlgEquiv H)
    (B := Rep.res H.subtype (IdeleClassGroup.galRep K L))
    (A := IdeleClassGroup.galRep (IntermediateField.fixedField H) L) (LinearEquiv.refl ℤ _)
    (fun σ => LinearMap.ext fun x => congrArg Additive.ofMul
      (IdeleClassGroup.restrictScalars_smul K (IntermediateField.subgroupEquivAlgEquiv H σ)
        x.toMul))
  refine ⟨(IdeleClassGroup.isZero_groupCohomology_one_res K L H).of_iso
    (TateCohomology.tateCohomologyIsoGroupCohomology _ 1), ⟨?_⟩⟩
  -- `Ĥ²(H, C_L) ≅ H²(Gal(L/L^H), C_L) ≃ (1/[L:L^H])ℤ/ℤ ≃ ℤ/[L:L^H]`, and `[L : L^H] = #H`
  exact ((TateCohomology.tateCohomologyIsoGroupCohomology _ 2 ≪≫ e 2).toLinearEquiv.toAddEquiv.trans
    ((IdeleClassGroup.inv (IntermediateField.fixedField H) L).trans
      (cyclicTargetAddEquivZMod Module.finrank_pos.ne'))).trans
    (ZMod.ringEquivCongr (IntermediateField.finrank_fixedField_eq_card H)).toAddEquiv

/-- The **fundamental class** `u_{L/K} = inv_{L/K}⁻¹(1/[L:K]) ∈ H²(Gal(L/K), C_L)`, the class of
invariant `1/[L:K]` (`IdeleClassGroup.inv`). (NSW III §1, the fundamental class of the class
formation of NSW (8.1.22) for `L / K`; the global analogue of local-cft's
`LocalField.fundamentalClass`.) -/
-- blueprint: thm:finite-artin
def IdeleClassGroup.fundamentalClass (L : Type) [Field L] [Algebra K L] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] : groupCohomology (IdeleClassGroup.galRep K L) 2 :=
  (IdeleClassGroup.inv K L).symm ⟨cyclicGen (Module.finrank K L), AddSubgroup.mem_zmultiples _⟩

/-- `u_{L/K}` (as a Tate class) is a fundamental class of the class module `C_L`, a generator of
`Ĥ²(Gal(L/K), C_L)`: `inv_{L/K}` is an isomorphism onto `(1/[L:K])ℤ/ℤ`, which `1/[L:K]` generates
(`ClassFieldTheory.isFundamentalClass_symm_cyclicGen` for `I = inv_{L/K}`). (NSW (3.1.3).) -/
-- blueprint: thm:finite-artin
theorem IdeleClassGroup.isFundamentalClass_fundamentalClass (L : Type) [Field L] [Algebra K L]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] :
    TateCohomology.IsFundamentalClass (IdeleClassGroup.galRep K L)
      ((TateCohomology.tateCohomologyIsoGroupCohomology (IdeleClassGroup.galRep K L) 2).inv.hom
        (IdeleClassGroup.fundamentalClass K L)) :=
  isFundamentalClass_symm_cyclicGen _ (IdeleClassGroup.inv K L)

/-- **The norms of the class module `C_L` are the idèlic norms**: for `x ∈ C_K`, read in
`H⁰(Gal(L/K), C_L) = C_L^{Gal(L/K)}` (`IdeleClassGroup.galRepInvariantsEquiv`, Mathlib's
`groupCohomology.H0Iso`), `x` lies in the image `N_G C_L` of the norm `H₀(G, C_L) → H⁰(G, C_L)`
(CFT_clean's `ClassFieldTheory.normSubmodule`) iff `x ∈ N_{L/K} C_L`. The norm `N_G = ∏_σ σ` of
`C_L` is the idèlic norm `N_{L/K} : C_L → C_K` followed by `C_K → C_L`
(`IdeleClassGroup.map_norm_eq_prod_automorphisms`), which is injective
(`IdeleClassGroup.map_injective`). (NSW VIII §1: `Ĥ⁰(G, C_L) = C_K / N_{L/K} C_L`; the global
analogue of local-cft's `ClassFieldTheory.finiteRec_ofAlgebraAutOnUnits_H0Iso_inv_eq_zero_iff`.) -/
-- blueprint: thm:finite-artin
theorem IdeleClassGroup.H0Iso_inv_mem_normSubmodule_iff (L : Type) [Field L] [Algebra K L]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] (x : IdeleClassGroup K) :
    (groupCohomology.H0Iso (IdeleClassGroup.galRep K L)).inv.hom
        ((IdeleClassGroup.galRepInvariantsEquiv K L).symm (Additive.ofMul x)) ∈
          ClassFieldTheory.normSubmodule (IdeleClassGroup.galRep K L) ↔
      x ∈ (IdeleClassGroup.norm K L).range := by
  -- CFT_clean's Tate API binds `Fintype` through `Fintype.ofFinite`
  let : Fintype Gal(L/K) := Fintype.ofFinite _
  have hinj : Function.Injective (groupCohomology.H0Iso (IdeleClassGroup.galRep K L)).inv.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  -- the norm `N_G = ∑_σ σ` of `C_L` is `N_{L/K}` followed by `C_K → C_L`
  have hN (a : Additive (IdeleClassGroup L)) : (IdeleClassGroup.galRep K L).ρ.norm a =
      Additive.ofMul (IdeleClassGroup.map K L (IdeleClassGroup.norm K L (Additive.toMul a))) := by
    apply Additive.toMul.injective
    rw [IdeleClassGroup.map_norm_eq_prod_automorphisms]
    exact Representation.norm_ofMulDistribMulAction_eq a
  rw [ClassFieldTheory.normSubmodule, LinearMap.mem_range]
  constructor
  · rintro ⟨z, hz⟩
    -- `z ∈ H₀(G, C_L)` is the class of some `y ∈ C_L`, and `N_G y = x` in `C_L`
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective
      ((Rep.coinvariantsMk ℤ _).app (IdeleClassGroup.galRep K L))).1 inferInstance
        ((groupHomology.H0Iso (IdeleClassGroup.galRep K L)).hom.hom z)
    have hz' : (TateCohomology.tateH0Norm (IdeleClassGroup.galRep K L)).hom z =
        (groupCohomology.H0Iso (IdeleClassGroup.galRep K L)).inv.hom
          ((TateCohomology.normCoinvariantsToInvariants (IdeleClassGroup.galRep K L)).hom
            (((Rep.coinvariantsMk ℤ _).app (IdeleClassGroup.galRep K L)).hom y)) := by
      rw [hy]
      rfl
    rw [hz'] at hz
    have hval := congrArg Subtype.val (hinj hz)
    rw [TateCohomology.normCoinvariantsToInvariants_coinvariantsMk,
      IdeleClassGroup.galRepInvariantsEquiv_symm_apply] at hval
    exact ⟨Additive.toMul y, IdeleClassGroup.map_injective K L
      (congrArg Additive.toMul ((hN y).symm.trans hval))⟩
  · rintro ⟨y, rfl⟩
    -- `N_{L/K} y` is the norm of the class of `y ∈ C_L` in `H₀(G, C_L)`
    refine ⟨(groupHomology.H0Iso (IdeleClassGroup.galRep K L)).inv.hom
      (((Rep.coinvariantsMk ℤ _).app (IdeleClassGroup.galRep K L)).hom (Additive.ofMul y)), ?_⟩
    rw [TateCohomology.tateH0Norm_eq_H0Iso_comp, ModuleCat.comp_apply, ModuleCat.comp_apply,
      Iso.inv_hom_id_apply]
    congr 1
    exact Subtype.ext ((TateCohomology.normCoinvariantsToInvariants_coinvariantsMk _ _).trans
      (hN _))

variable {K}

/-- **`C_K / N_{L/K} C_L` read through `H⁰(Gal(L/K), C_L)`**: a homomorphism
`f : H⁰(Gal(L/K), C_L) → A` onto a commutative group `A` (written additively) whose kernel is the
norm group `N_G C_L` induces `C_K / N_{L/K} C_L ≃* A`, `x ↦ f(x)` for `x ∈ C_K = C_L^G = H⁰(G, C_L)`
(`IdeleClassGroup.galRepInvariantsEquiv`, Mathlib's `groupCohomology.H0Iso`): its kernel on `C_K`
is `N_{L/K} C_L` (`IdeleClassGroup.H0Iso_inv_mem_normSubmodule_iff`) and it is onto with `f`. At
CFT_clean's `finiteRec` this is `IdeleClassGroup.normResidueMulEquiv`. (NSW I §2 and VIII §1:
`Ĥ⁰(G, C_L) = C_L^G / N_G C_L = C_K / N_{L/K} C_L`.)

The map `f` is a variable on purpose: with CFT_clean's `finiteRec` inlined, the kernel checks of
the kernel and bijectivity proofs unfold `finiteRec` (5 to 20 s each); over a variable `f` they
take milliseconds (module docstring, Implementation notes). -/
-- blueprint: thm:finite-artin
def IdeleClassGroup.quotientRangeNormMulEquiv (L : Type) [Field L] [Algebra K L]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] {A : Type} [CommGroup A]
    (f : groupCohomology.H0 (IdeleClassGroup.galRep K L) ⟶ ModuleCat.of ℤ (Additive A))
    (hf : LinearMap.ker f.hom = ClassFieldTheory.normSubmodule (IdeleClassGroup.galRep K L))
    (hs : Function.Surjective f.hom) :
    IdeleClassGroup K ⧸ (IdeleClassGroup.norm K L).range ≃* A :=
  -- `C_K ≅ C_L^G ≅ H⁰(G, C_L) → A`
  let φ : Additive (IdeleClassGroup K) →+ Additive A :=
    (f.hom.toAddMonoidHom.comp
        (groupCohomology.H0Iso (IdeleClassGroup.galRep K L)).inv.hom.toAddMonoidHom).comp
      (IdeleClassGroup.galRepInvariantsEquiv K L).symm.toAddMonoidHom
  -- the kernel of `φ` is exactly the norm group
  have hker (x : IdeleClassGroup K) : MonoidHom.toAdditive.symm φ x = 1 ↔
      x ∈ (IdeleClassGroup.norm K L).range :=
    toMul_eq_one.trans (LinearMap.mem_ker.symm.trans ((SetLike.ext_iff.1 hf _).trans
      (IdeleClassGroup.H0Iso_inv_mem_normSubmodule_iff K L x)))
  MulEquiv.ofBijective
    (QuotientGroup.lift _ (MonoidHom.toAdditive.symm φ) fun x hx => (hker x).2 hx)
    ⟨(injective_iff_map_eq_one _).2 fun q => QuotientGroup.induction_on q fun x hx =>
        (QuotientGroup.eq_one_iff x).2 ((hker x).1 hx),
      fun a => by
        -- `f` is onto, and `C_K ≅ C_L^G ≅ H⁰(G, C_L)`
        obtain ⟨h, hh⟩ := hs (Additive.ofMul a)
        refine ⟨QuotientGroup.mk (Additive.toMul (IdeleClassGroup.galRepInvariantsEquiv K L
          ((groupCohomology.H0Iso (IdeleClassGroup.galRep K L)).hom.hom h))), ?_⟩
        have hφ : φ (IdeleClassGroup.galRepInvariantsEquiv K L
            ((groupCohomology.H0Iso (IdeleClassGroup.galRep K L)).hom.hom h)) =
              Additive.ofMul a := by
          change f.hom ((groupCohomology.H0Iso _).inv.hom
            ((IdeleClassGroup.galRepInvariantsEquiv K L).symm
              (IdeleClassGroup.galRepInvariantsEquiv K L
                ((groupCohomology.H0Iso (IdeleClassGroup.galRep K L)).hom.hom h)))) = _
          rw [AddEquiv.symm_apply_apply, ModuleCat.inv_hom_apply]
          exact hh
        exact congrArg Additive.toMul hφ⟩

/-- On the class of `x ∈ C_K`, `IdeleClassGroup.quotientRangeNormMulEquiv f` is `f` at
`x ∈ C_L^G = H⁰(G, C_L)`. (By construction.) -/
-- blueprint: thm:finite-artin
theorem IdeleClassGroup.quotientRangeNormMulEquiv_mk (L : Type) [Field L] [Algebra K L]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] {A : Type} [CommGroup A]
    (f : groupCohomology.H0 (IdeleClassGroup.galRep K L) ⟶ ModuleCat.of ℤ (Additive A))
    (hf : LinearMap.ker f.hom = ClassFieldTheory.normSubmodule (IdeleClassGroup.galRep K L))
    (hs : Function.Surjective f.hom) (x : IdeleClassGroup K) :
    IdeleClassGroup.quotientRangeNormMulEquiv L f hf hs (QuotientGroup.mk x) =
      Additive.toMul (α := A) (f.hom ((groupCohomology.H0Iso (IdeleClassGroup.galRep K L)).inv.hom
        ((IdeleClassGroup.galRepInvariantsEquiv K L).symm (Additive.ofMul x)))) :=
  rfl

/-- **Finite global reciprocity**: for `L / K` finite Galois, `C_K / N_{L/K} C_L ≃* Gal(L/K)ᵃᵇ`,
induced by `ClassFieldTheory.finiteRec` for the class module `C_L` and the fundamental class
`inv⁻¹(1/n)`. On the class of an idèle it is the product of the local symbols
(`normResidueMulEquiv_mk`). (NSW (8.1.23), the global reciprocity law.)

The construction is local-cft's `LocalField.normResidueMulEquiv` for the class module `C_L`
(`IdeleClassGroup.isClassModule_galRep`): CFT_clean's reciprocity homomorphism `finiteRec` of `C_L`
at a cocycle representing the fundamental class `u_{L/K}` (`IdeleClassGroup.fundamentalClass`),
precomposed with `C_K ≅ C_L^G = H⁰(G, C_L)`; its kernel is the norm group (CFT_clean's
`finiteRec_ker`, `IdeleClassGroup.H0Iso_inv_mem_normSubmodule_iff`) and it is onto (CFT_clean's
`finiteRec_surjective`), so it induces the isomorphism
(`IdeleClassGroup.quotientRangeNormMulEquiv`). It does not depend on the cocycle
(`normResidueMulEquiv_mk_eq_finiteRec`) and is characterised by the cup-product formula
`char_normResidueMulEquiv_eq_inv_cup`. (NSW (3.1.6) for the class module `C_L`.) -/
-- blueprint: thm:finite-artin
def IdeleClassGroup.normResidueMulEquiv (L : Type) [Field L] [Algebra K L] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] :
    IdeleClassGroup K ⧸ (IdeleClassGroup.norm K L).range ≃* Group.Abelianization Gal(L/K) :=
  letI : DecidableEq Gal(L/K) := Classical.decEq _
  -- a cocycle `c` representing `u_{L/K}`
  have hc := (ModuleCat.epi_iff_surjective
    (groupCohomology.H2π (IdeleClassGroup.galRep K L))).1 inferInstance
      (IdeleClassGroup.fundamentalClass K L)
  have hγ : TateCohomology.IsFundamentalClass (IdeleClassGroup.galRep K L)
      (TateCohomology.tateClassOfCocycle (IdeleClassGroup.galRep K L) hc.choose) := by
    rw [TateCohomology.tateClassOfCocycle, hc.choose_spec]
    exact IdeleClassGroup.isFundamentalClass_fundamentalClass K L
  -- `C_K ≅ C_L^G ≅ H⁰(G, C_L) → Gal(L/K)ᵃᵇ`, with kernel the norms, onto
  IdeleClassGroup.quotientRangeNormMulEquiv L
    (finiteRec _ hc.choose (IdeleClassGroup.isClassModule_galRep K L) hγ)
    (finiteRec_ker _ _ _ hγ) (finiteRec_surjective _ _ _ hγ)

/-- `normResidueMulEquiv L` at `x ∈ C_K` is CFT_clean's `finiteRec` of the class module `C_L` at
any cocycle `c` representing the fundamental class `u_{L/K}`, for any decidable equality on
`Gal(L/K)`, evaluated at `x ∈ C_L^G = H⁰(G, C_L)`: the definition uses one such cocycle, and
`finiteRec` depends only on the class of the cocycle (`ClassFieldTheory.finiteRec_eq_of_H2π_eq`).
(Not in NSW; bookkeeping: the reciprocity isomorphism depends only on the fundamental class. The
global analogue of `LocalField.normResidueMulEquiv_mk_eq_finiteRec`.) -/
-- blueprint: thm:finite-artin
theorem IdeleClassGroup.normResidueMulEquiv_mk_eq_finiteRec (L : Type) [Field L] [Algebra K L]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] [DecidableEq Gal(L/K)]
    (c : groupCohomology.cocycles₂ (IdeleClassGroup.galRep K L))
    (hc : (groupCohomology.H2π (IdeleClassGroup.galRep K L)).hom c =
      IdeleClassGroup.fundamentalClass K L)
    (hγ : TateCohomology.IsFundamentalClass (IdeleClassGroup.galRep K L)
      (TateCohomology.tateClassOfCocycle (IdeleClassGroup.galRep K L) c))
    (x : IdeleClassGroup K) :
    IdeleClassGroup.normResidueMulEquiv L (QuotientGroup.mk x) =
      Additive.toMul (α := Group.Abelianization Gal(L/K))
        ((finiteRec (IdeleClassGroup.galRep K L) c (IdeleClassGroup.isClassModule_galRep K L)
          hγ).hom ((groupCohomology.H0Iso (IdeleClassGroup.galRep K L)).inv.hom
            ((IdeleClassGroup.galRepInvariantsEquiv K L).symm (Additive.ofMul x)))) := by
  obtain rfl : ‹DecidableEq Gal(L/K)› = Classical.decEq _ := Subsingleton.elim _ _
  have hc' := (ModuleCat.epi_iff_surjective
    (groupCohomology.H2π (IdeleClassGroup.galRep K L))).1 inferInstance
      (IdeleClassGroup.fundamentalClass K L)
  have hγ' : TateCohomology.IsFundamentalClass (IdeleClassGroup.galRep K L)
      (TateCohomology.tateClassOfCocycle (IdeleClassGroup.galRep K L) hc'.choose) := by
    rw [TateCohomology.tateClassOfCocycle, hc'.choose_spec]
    exact IdeleClassGroup.isFundamentalClass_fundamentalClass K L
  -- the definition, at the cocycle `hc'.choose` it chooses (an equation of isomorphisms: read at
  -- an element, the kernel would unfold `finiteRec` on both sides)
  have hdef : IdeleClassGroup.normResidueMulEquiv L = IdeleClassGroup.quotientRangeNormMulEquiv L
      (@finiteRec _ _ _ (Classical.decEq _) (IdeleClassGroup.galRep K L) hc'.choose
        (IdeleClassGroup.isClassModule_galRep K L) hγ')
      (@finiteRec_ker _ _ _ (Classical.decEq _) _ _ _ hγ')
      (@finiteRec_surjective _ _ _ (Classical.decEq _) _ _ _ hγ') :=
    rfl
  rw [hdef, IdeleClassGroup.quotientRangeNormMulEquiv_mk,
    @ClassFieldTheory.finiteRec_eq_of_H2π_eq _ _ _ (Classical.decEq _) _ _ _
      (IdeleClassGroup.isClassModule_galRep K L) hγ' hγ (hc'.choose_spec.trans hc.symm)]

/-- **The cup-product formula for the global norm residue symbol**: for `x ∈ C_K`, read as
`a ∈ C_L^{Gal(L/K)}`, and a character `χ ∈ H¹(Gal(L/K), ℚ/ℤ)`, `χ((x, L/K)) = inv_{L/K}(a ∪ δχ)`,
where `a ∪ δχ` is the image of `δχ ∈ H²(Gal(L/K), ℤ)` under `ℤ → C_L`, `m ↦ aᵐ`. This is local-cft's
`ClassFieldTheory.hOneQModZIsoHom_finiteRec_H0Iso_inv` for `I = inv_{L/K}`, normalised by
`inv(u_{L/K}) = 1/[L:K] = 1/#Gal(L/K)`, at any cocycle representing `u_{L/K}`
(`normResidueMulEquiv_mk_eq_finiteRec`). As the characters separate the points of `Gal(L/K)ᵃᵇ`
(`TateCohomology.eq_of_hOneQModZIsoHom_apply_eq`), it characterises `normResidueMulEquiv`. (NSW
(8.1.23), with the characterisation of the reciprocity isomorphism of NSW (7.2.12) for the global
class formation; the global analogue of `LocalField.char_normResidueMulEquiv_eq_inv_cup`.) -/
-- blueprint: thm:finite-artin
theorem IdeleClassGroup.char_normResidueMulEquiv_eq_inv_cup (L : Type) [Field L] [Algebra K L]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] (x : IdeleClassGroup K)
    (a : (IdeleClassGroup.galRep K L).ρ.invariants)
    (ha : (a : IdeleClassGroup.galRep K L) = Additive.ofMul (IdeleClassGroup.map K L x))
    (χ : groupCohomology (TateCohomology.QZMod (G := Gal(L/K))) 1) :
    (TateCohomology.hOneQModZIsoHom Gal(L/K)).hom.hom χ
        (Additive.ofMul (IdeleClassGroup.normResidueMulEquiv L (QuotientGroup.mk x))) =
      (QuotientAddGroup.quotientAddEquivOfEq
          (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))).symm
        (IdeleClassGroup.inv K L ((groupCohomology.map (MonoidHom.id _)
          (Rep.intHomOfInvariant _ a) 2).hom
            ((TateCohomology.hTwoZIsoHOneQModZ _).inv.hom χ)) : QModZ) := by
  let : DecidableEq Gal(L/K) := Classical.decEq _
  let E := QuotientAddGroup.quotientAddEquivOfEq
    (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))
  -- `I = inv_{L/K}`, read in `ℚ ⧸ span ℤ {1}`
  let I : groupCohomology (IdeleClassGroup.galRep K L) 2 →+ ℚ ⧸ Submodule.span ℤ {(1 : ℚ)} :=
    E.symm.toAddMonoidHom.comp
      ((cyclicTarget _).subtype.comp (IdeleClassGroup.inv K L).toAddMonoidHom)
  -- a cocycle `c` representing `u_{L/K}`
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective
    (groupCohomology.H2π (IdeleClassGroup.galRep K L))).1 inferInstance
      (IdeleClassGroup.fundamentalClass K L)
  have hγ : TateCohomology.IsFundamentalClass (IdeleClassGroup.galRep K L)
      (TateCohomology.tateClassOfCocycle (IdeleClassGroup.galRep K L) c) := by
    rw [TateCohomology.tateClassOfCocycle, hc]
    exact IdeleClassGroup.isFundamentalClass_fundamentalClass K L
  -- `I` is normalised at the fundamental class: `inv(u_{L/K}) = 1/[L:K] = 1/#Gal(L/K)`
  have hI : I ((groupCohomology.H2π (IdeleClassGroup.galRep K L)).hom c) =
      Submodule.Quotient.mk ((1 : ℚ) / Nat.card Gal(L/K)) := by
    rw [hc]
    change E.symm (IdeleClassGroup.inv K L (IdeleClassGroup.fundamentalClass K L) : QModZ) = _
    rw [IdeleClassGroup.fundamentalClass, AddEquiv.apply_symm_apply,
      IsGalois.card_aut_eq_finrank]
    rfl
  -- `a` is the invariant `x ∈ C_L^G`
  obtain rfl : a = (IdeleClassGroup.galRepInvariantsEquiv K L).symm (Additive.ofMul x) :=
    Subtype.ext ha
  rw [IdeleClassGroup.normResidueMulEquiv_mk_eq_finiteRec L c hc hγ, ofMul_toMul]
  exact hOneQModZIsoHom_finiteRec_H0Iso_inv (IdeleClassGroup.galRep K L) c
    (IdeleClassGroup.isClassModule_galRep K L) hγ I hI _ χ

/-- **The global symbol is the product of the local symbols**: the image of `α ∈ J_K` under
`C_K → C_K / N_{L/K} C_L ≃ Gal(L/K)ᵃᵇ` is `(α, L/K) = ∏_v (α_v, L_w/K_v)`. (NSW (8.1.11),
(8.1.23).)

The characters of `Gal(L/K)` separate the points of `Gal(L/K)ᵃᵇ` (local-cft's
`TateCohomology.eq_of_hOneQModZIsoHom_apply_eq`), and on a character `χ` both sides are
`inv_{L/K}(α ∪ δχ)`: the left side by the cup-product characterisation of the global symbol
(`char_normResidueMulEquiv_eq_inv_cup`) at the class `[α] ∈ C_K`, read in `C_L^G`, the right side
by NSW (8.1.11) (`IdeleGroup.char_normResidueSymbol_eq_inv_cup`) at `α ∈ J_K`, read in `J_L^G`.
The two cup classes correspond: `[α] ∪ δχ ∈ H²(G, C_L)` is the image of `α ∪ δχ ∈ H²(G, J_L)`,
as `ℤ → C_L`, `m ↦ [α]ᵐ`, is `m ↦ αᵐ` followed by `J_L → C_L` (`Rep.intHomOfInvariant_comp`), and
`inv_{L/K}(c̄) = inv_{L/K}(c)` for `c ∈ H²(G, J_L)` (`IdeleClassGroup.inv_map_ideles`, NSW
(8.1.21)). -/
-- blueprint: thm:finite-artin-local
theorem IdeleClassGroup.normResidueMulEquiv_mk (L : Type) [Field L] [Algebra K L]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] (α : IdeleGroup K) :
    IdeleClassGroup.normResidueMulEquiv L (QuotientGroup.mk (QuotientGroup.mk α)) =
      IdeleGroup.normResidueSymbol K L α := by
  -- `α ∈ J_K`, read in `J_L^G`, and its class `[α] ∈ C_K`, read in `C_L^G`
  set a := (IdeleGroup.galRepInvariantsEquiv K L).symm (Additive.ofMul α)
  set b := (IdeleClassGroup.galRepInvariantsEquiv K L).symm
    (Additive.ofMul (QuotientGroup.mk α : IdeleClassGroup K))
  -- `ℤ → J_L → C_L`, `m ↦ αᵐ ↦ [α]ᵐ`, is `m ↦ [α]ᵐ`
  have hab : (Rep.intHomOfInvariant _ b : Rep.trivial ℤ Gal(L/K) ℤ ⟶
      (IdeleClassGroup.shortComplex K L).X₃) =
      Rep.intHomOfInvariant (IdeleClassGroup.shortComplex K L).X₂ a ≫
        (IdeleClassGroup.shortComplex K L).g :=
    (Rep.intHomOfInvariant_comp a _ b rfl).symm
  -- so `[α] ∪ y` is the image of `α ∪ y` under `H²(G, J_L) → H²(G, C_L)`: the same invariant
  have key (y : groupCohomology (Rep.trivial ℤ Gal(L/K) ℤ) 2) :
      IdeleClassGroup.inv K L
          ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ b) 2).hom y) =
        IdeleGroup.inv K L
          ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom y) := by
    have h := congrArg (fun f ↦ ((groupCohomology.functor ℤ Gal(L/K) 2).map f).hom y) hab
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact (congrArg (IdeleClassGroup.inv K L) h).trans (IdeleClassGroup.inv_map_ideles K L _)
  -- the characters separate the points of `Gal(L/K)ᵃᵇ`; on `χ` both sides are `inv(α ∪ δχ)`
  refine Additive.ofMul.injective (TateCohomology.eq_of_hOneQModZIsoHom_apply_eq fun χ ↦ ?_)
  rw [IdeleClassGroup.char_normResidueMulEquiv_eq_inv_cup L (QuotientGroup.mk α) b rfl χ,
    IdeleGroup.char_normResidueSymbol_eq_inv_cup K L α a rfl χ, key]

/-- **The local symbol, read in `Gal(L/K)ᵃᵇ`, does not depend on the place over `v`**: for
`x ∈ K_vˣ` and places `w, w'` of `L` over `v`, the local symbols `(x, L_w/K_v)` and
`(x, L_{w'}/K_v)`, mapped into `Gal(L/K)ᵃᵇ` through `Gal(L_w/K_v) ≅ G_w ≤ Gal(L/K)`
(`Place.restrictGal`), agree. The characters of `Gal(L/K)` separate the points of `Gal(L/K)ᵃᵇ`
(local-cft's `TateCohomology.eq_of_hOneQModZIsoHom_apply_eq`), and on a character `χ` the two
sides are the local invariants at `w` and at `w'` of `α ∪ δχ` for the idèle `α = ι_v x` (`x` at
`v`, `1` elsewhere), whose component at `v` is `x`
(`IdeleGroup.char_localSymbol_eq_inv_localComponent`, NSW (7.2.12) at a place, as in the proof of
(8.1.11)); the local invariants of a class at the places over `v` agree
(`IdeleGroup.inv_localComponent_eq`). (Not in NSW, which writes `(α_𝔭, K_𝔓|k_𝔭)` for one prime
`𝔓 ∣ 𝔭` before (8.1.11); bookkeeping for the place `Place.over L v` that the idèlic symbol
`IdeleGroup.normResidueSymbol` chooses. The local form of
`IsGlobalField.map_restrictGal_localSymbol_eq`, which is stated for global units.) -/
-- blueprint: thm:finite-artin-frobenius
theorem Place.map_restrictGal_localSymbol_eq {L : Type} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (v : Place K) (w w' : Place L) [hw : w.LiesOver v]
    [hw' : w'.LiesOver v] (x : (v.completion)ˣ) :
    Group.Abelianization.map (Place.restrictGal v w) (Place.localSymbol v w x) =
      Group.Abelianization.map (Place.restrictGal v w') (Place.localSymbol v w' x) := by
  -- `x` is the component at `v` of the idèle `α = ι_v x ∈ J_K`, read in `J_L^G`
  set α := IdeleGroup.ofCompletion K v x
  have hx : IdeleGroup.component K v α = x := IdeleGroup.component_ofCompletion_self v x
  set a := (IdeleGroup.galRepInvariantsEquiv K L).symm (Additive.ofMul α)
  have ha : (a : IdeleGroup.galRep K L) = Additive.ofMul (IdeleGroup.map K L α) :=
    IdeleGroup.galRepInvariantsEquiv_symm_apply K L _
  -- the characters separate the points of `Gal(L/K)ᵃᵇ`; on `χ` the two sides are the local
  -- invariants of `α ∪ δχ` at `w` and at `w'`, which agree
  refine Additive.ofMul.injective (TateCohomology.eq_of_hOneQModZIsoHom_apply_eq fun χ ↦ ?_)
  rw [← hx, IdeleGroup.char_localSymbol_eq_inv_localComponent α a ha χ v w,
    IdeleGroup.char_localSymbol_eq_inv_localComponent α a ha χ v w']
  exact congrArg _ (IdeleGroup.inv_localComponent_eq v w' w _)

/-- **The idèlic symbol of a local element**: for `x ∈ K_vˣ` and a place `w ∣ v`, the idèlic norm
residue symbol of `ι_v x ∈ J_K` (`x` at `v`, `1` elsewhere) is the local symbol `(x, L_w/K_v)`,
mapped into `Gal(L/K)ᵃᵇ`. In `(ι_v x, L/K) = ∏_u ((ι_v x)_u, L_{w_u}/K_u)` the factors at `u ≠ v`
are symbols of `1` (`IdeleGroup.component_ofCompletion_of_ne`), and the factor at `v`, taken at the
place `Place.over L v` of the definition, is the one at `w`
(`Place.map_restrictGal_localSymbol_eq`). (NSW VIII §1 before (8.1.11):
`(α, K|k) = ∏_𝔭 (α_𝔭, K_𝔓|k_𝔭)`.) -/
-- blueprint: thm:finite-artin-frobenius
theorem IdeleGroup.normResidueSymbol_ofCompletion {L : Type} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (v : Place K) (w : Place L) [h : w.LiesOver v]
    (x : (v.completion)ˣ) :
    IdeleGroup.normResidueSymbol K L (IdeleGroup.ofCompletion K v x) =
      Group.Abelianization.map (Place.restrictGal v w) (Place.localSymbol v w x) :=
  (finprod_eq_single _ v fun u hu ↦ by
    rw [IdeleGroup.component_ofCompletion_of_ne hu, map_one, map_one]).trans (by
    rw [IdeleGroup.component_ofCompletion_self]
    exact Place.map_restrictGal_localSymbol_eq v (Place.over L v) w x)

/-- **Frobenius elements**: for `L / K` abelian, `w` a finite place of `L` over `v` with `v`
unramified in `L`, and `π_v ∈ K_vˣ` a uniformiser, the class of `π_v ∈ C_K` maps to `Frob_w` (which
depends only on `v`). (NSW VIII §3 and (8.1.26): the sign of the Frobenius,
`rem:lean-conventions`, item 10.)

The class of `π_v` is the class of the idèle `ι_v π_v`, whose global symbol is its idèlic symbol
(`normResidueMulEquiv_mk`, NSW (8.1.11), (8.1.23)), the local symbol `(π_v, L_w/K_v)` mapped into
`Gal(L/K)ᵃᵇ` (`IdeleGroup.normResidueSymbol_ofCompletion`). As `e(w|v) = 1`, `L_w / K_v` is
unramified and local-cft's `LocalField.normResidueMulEquiv_unramified` gives
`(π_v, L_w/K_v) = Frob_{L_w/K_v} ^ v(π_v)`, which restricts to `Frob_w ^ v(π_v)`
(`Place.map_restrictGalComap_localSymbolComap_inl`, the global Frobenius being by definition the
restriction of the local one, `thm:frobenius-compare`); and `v(π_v) = 1`
(`FinitePlace.addVal_eq_ord`). The proof does not use that `L / K` is abelian: for every finite
Galois `L / K` the image of `Frob_w` in `Gal(L/K)ᵃᵇ` is that of `π_v`, for every `w ∣ v`. -/
-- blueprint: thm:finite-artin-frobenius
theorem IdeleClassGroup.normResidueMulEquiv_uniformizer (L : Type) [Field L] [Algebra K L]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] [IsMulCommutative Gal(L/K)]
    (w : FinitePlace L) (hw : (w.comap K).IsUnramifiedIn L) (π : ((w.comap K).completion)ˣ)
    (hπ : LocalField.addVal (w.comap K).completion (Additive.ofMul π) = 1) :
    IdeleClassGroup.normResidueMulEquiv L
        (QuotientGroup.mk (IdeleClassGroup.ofCompletion K (Sum.inl (w.comap K)) π)) =
      Group.Abelianization.of (w.frobenius K) := by
  -- the class of `π` is that of the idèle `ι_v π`, whose symbol is the local symbol at `w`
  refine ((IdeleClassGroup.normResidueMulEquiv_mk L
    (IdeleGroup.ofCompletion K (Sum.inl (w.comap K)) π)).trans
    (IdeleGroup.normResidueSymbol_ofCompletion (Sum.inl (w.comap K)) (Sum.inl w)
      (h := Place.liesOver_comap (Sum.inl w)) π)).trans ?_
  -- `L_w / K_v` is unramified: the local symbol is `Frob_w ^ v(π)`, and `v(π) = 1`
  refine (Place.map_restrictGalComap_localSymbolComap_inl K w (hw w rfl) π).trans ?_
  rw [← FinitePlace.addVal_eq_ord, hπ, zpow_one]

/-- The decomposition embedding `G_{K_v} → G_K`, abelianised: the continuous homomorphism
`G_{K_v}ᵃᵇ → G_Kᵃᵇ` induced by `Place.absoluteGaloisEmbedding v` (CFT_clean's
`ContinuousCohomology.profiniteAbelianization.lift`), `τ ↦ ι⁻¹ τ ι` on representatives. (NSW
(8.1.5): `G(k̄_𝔭|k_𝔭) → G(k̄|k)`, followed by the abelianization.) -/
-- blueprint: thm:artin-map-local
def Place.absoluteGaloisEmbeddingAb (v : Place K) :
    profiniteAbelianization Gal(SeparableClosure v.completion/v.completion) →*
      profiniteAbelianization Gal(SeparableClosure K/K) :=
  profiniteAbelianization.lift
    ((profiniteAbelianization.mk _).comp (Place.absoluteGaloisEmbedding v).toMonoidHom)
    ((profiniteAbelianization.continuous_mk _).comp (Place.absoluteGaloisEmbedding v).continuous)

end IsGlobalField

namespace SeparableClosure

open IntermediateField

variable (K : Type) [Field K] [IsGlobalField K]

/-- `G_K = Gal(Kˢᵉᵖ/K)`. -/
local notation "G_K" => Gal(SeparableClosure K/K)

open Classical in
/-- On the layer `⊤/V` (`V ⊴ G_K` open), the layer bridge
`H²(Gal(F_V/F_⊤), C_{F_V}) → Ĥ²(⊤/V, C^V)` after the restriction
`H²(Gal(F_V/K), C_{F_V}) → H²(Gal(F_V/F_⊤), C_{F_V})` is the quotient bridge
`H²(Gal(F_V/K), C_{F_V}) → H²(G_K/V, C^V)` followed by the reindexing
`H²(G_K/V, C^V) ≅ Ĥ²(⊤/V, C^V)` (CFT_clean's `ClassFieldTheory.wholeGroupLayerIso`): both are
induced by `σ ↦ σ|_{F_V}` (`SeparableClosure.galoisRestrictHom_comp_layerMulEquiv_top`) and the
inclusion `C_{F_V} ⊆ C`, through the layer of the open normal core of `V`
(`SeparableClosure.of_openNormalCore_map_self`) and through that of `V` (Mathlib's
`Module.DirectLimit.of_f`). (Not in NSW; bookkeeping for the layer bridge. The idèle class
analogue of `SeparableClosure.galoisUnitsMap_comp_map_layerCoeffUnitsHom_top`.) -/
-- blueprint: thm:artin-map-local
theorem galoisMap_comp_map_layerCoeffIdeleClassHom_top (V : OpenNormalSubgroup G_K) :
    letI := fixedFieldAlgebra K
      (show (V : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
    haveI : IsScalarTower K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
    haveI := isGalois_fixedField K V
    IsGlobalField.IdeleClassGroup.galoisMap K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) (fixedField (V : Subgroup G_K)) 2 ≫
      groupCohomology.map (layerMulEquiv K ⊤ V.toOpenSubgroup le_top).toMonoidHom
        (layerCoeffIdeleClassHom K ⊤ V.toOpenSubgroup le_top) 2 =
      groupCohomology.map (InfiniteGalois.normalAutEquivQuotient
          (⟨(V : Subgroup G_K), V.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
          (quotientIdeleClassHom K V) 2 ≫
        (wholeGroupLayerIso (ideleClassRep K) V.toOpenSubgroup).inv := by
  let := fixedFieldAlgebra K
    (show (V : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
  have : IsScalarTower K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
      (fixedField (V : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
  have := isGalois_fixedField K V
  refine ((groupCohomology.map_comp _ _ _ _ 2).symm.trans
    (groupCohomology.map_congr (galoisRestrictHom_comp_layerMulEquiv_top K V) ?_ 2)).trans
    (groupCohomology.map_comp _ _ _ _ 2)
  -- the coefficient maps: `x ∈ C_{F_V}` through the layer of the open normal core, and of `V`
  refine LinearMap.ext fun y => Subtype.ext ?_
  exact (of_openNormalCore_map_self K V.toOpenSubgroup (Additive.toMul y)).trans
    (Module.DirectLimit.of_f (hij := fun _ hg => openNormalCore_le K V.toOpenSubgroup hg))

/-- **The layer bridge on `⊤/V` against the quotient bridge**: for an open normal `V ⊴ G_K` and
`z ∈ H²(Gal(F_V/K), C_{F_V})`, the class `z` carried to `H²(G_K/V, C^V)` by the quotient bridge,
then to `Ĥ²(⊤/V, C^V)` by the reindexing `ClassFieldTheory.wholeGroupLayerIso`, is read by the
layer bridge `SeparableClosure.layerCohH2IdeleClassIso` as the restriction of `z` to
`Gal(F_V/F_⊤)` (`galoisMap_comp_map_layerCoeffIdeleClassHom_top` at a point, local-cft's
`ModuleCat.hom_apply_eq_of_inv_comp_eq`). (Not in NSW; bookkeeping for the layer bridge. The idèle
class analogue of `SeparableClosure.layerCohH2UnitsIso_wholeGroupLayerIso_map`.) -/
-- blueprint: thm:artin-map-local
theorem layerCohH2IdeleClassIso_wholeGroupLayerIso_map (V : OpenNormalSubgroup G_K)
    (z : groupCohomology
      (IsGlobalField.IdeleClassGroup.galRep K (fixedField (V : Subgroup G_K))) 2) :
    letI := fixedFieldAlgebra K
      (show (V : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
    haveI : IsScalarTower K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
    haveI := isGalois_fixedField K V
    (layerCohH2IdeleClassIso K ⊤ V.toOpenSubgroup le_top).hom.hom
      ((wholeGroupLayerIso (ideleClassRep K) V.toOpenSubgroup).inv.hom
        ((groupCohomology.map (InfiniteGalois.normalAutEquivQuotient
          (⟨(V : Subgroup G_K), V.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
          (quotientIdeleClassHom K V) 2).hom z)) =
      (IsGlobalField.IdeleClassGroup.galoisMap K
        (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) (fixedField (V : Subgroup G_K)) 2).hom z := by
  let := fixedFieldAlgebra K
    (show (V : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
  have : IsScalarTower K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
      (fixedField (V : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
  have := isGalois_fixedField K V
  exact ModuleCat.hom_apply_eq_of_inv_comp_eq (Iso.refl _)
    (layerCohH2IdeleClassIso K ⊤ V.toOpenSubgroup le_top)
    ((Category.id_comp _).trans (galoisMap_comp_map_layerCoeffIdeleClassHom_top K V).symm) z

open Classical in
/-- For an open normal `U ⊴ G_K` and `x ∈ C_K`, the quotient bridge `C_{F_U} ↪ C^U`
(`quotientIdeleClassHom`, the inclusion of the `U`-layer) sends `x`, read in
`C_{F_U}^{Gal(F_U/K)}` (`IsGlobalField.IdeleClassGroup.galRepInvariantsEquiv`), to `x`, read in
`C^{G_K}` (`SeparableClosure.ideleClassRepInvariantsEquiv`, through the layer of `G_K`):
`C_K → C_{F_{G_K}} → C_{F_U}` is `C_K → C_{F_U}` (`IsGlobalField.IdeleClassGroup.map_comp`) and the
layers are compatible (Mathlib's `Module.DirectLimit.of_f`). (NSW VIII §1, `C_K = C^{G_K}` inside
`C_{F_U} = C^U`; bookkeeping.) -/
-- blueprint: thm:artin-map-local
theorem quotientIdeleClassHom_galRepInvariantsEquiv_symm (U : OpenNormalSubgroup G_K)
    (x : IsGlobalField.IdeleClassGroup K) :
    (quotientIdeleClassHom K U).hom
        ((IsGlobalField.IdeleClassGroup.galRepInvariantsEquiv K
          (fixedField (U : Subgroup G_K))).symm (Additive.ofMul x)).val =
      ((ClassFieldTheory.fixedInvariantsEquiv (ideleClassRep K) (U : Subgroup G_K)).symm
        ((ideleClassRepInvariantsEquiv K).symm (Additive.ofMul x))).val := by
  -- `x` enters `C` through the layer of `G_K`, and through that of `U` via `C_K → C_{F_U}`
  have h : ((U : OpenNormalSubgroup G_K) : Subgroup G_K) ≤
      (topOpenNormal K : OpenNormalSubgroup G_K) := fun _ _ => trivial
  let := fixedFieldAlgebra K h
  have := isScalarTower_fixedField K h
  have := finiteDimensional_fixedField_of_le K U.toOpenSubgroup h
  have key : Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
      (OrderDual.toDual U)
        (Additive.ofMul (IsGlobalField.IdeleClassGroup.map K (fixedField (U : Subgroup G_K)) x)) =
      Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
        (OrderDual.toDual (topOpenNormal K))
        (Additive.ofMul (IsGlobalField.IdeleClassGroup.map K
          (fixedField ((topOpenNormal K : OpenNormalSubgroup G_K) : Subgroup G_K)) x)) := by
    rw [← DFunLike.congr_fun (IsGlobalField.IdeleClassGroup.map_comp K
      (fixedField ((topOpenNormal K : OpenNormalSubgroup G_K) : Subgroup G_K))
      (M := fixedField (U : Subgroup G_K))) x]
    exact Module.DirectLimit.of_f (R := ℤ) (G := ideleClassLayer K) (f := ideleClassTransition K)
      (i := OrderDual.toDual (topOpenNormal K)) (hij := OrderDual.toDual_le_toDual.2 h)
      (x := Additive.ofMul (IsGlobalField.IdeleClassGroup.map K
        (fixedField ((topOpenNormal K : OpenNormalSubgroup G_K) : Subgroup G_K)) x))
  exact Subtype.ext key

end SeparableClosure

namespace IsGlobalField

open IntermediateField

variable (K : Type) [Field K] [IsGlobalField K]

/-- `G_K = Gal(Kˢᵉᵖ/K)`. -/
local notation "G_K" => Gal(SeparableClosure K/K)

/-- `inv_{L/K'} ∘ res = inv_{L/K}` for an extension `K' / K` of degree `1`:
`IdeleClassGroup.inv_res` (NSW (8.1.21)) with `[K' : K] = 1`. (Not in NSW; bookkeeping. The idèle
class analogue of `LocalField.coe_inv_galoisUnitsMap_of_finrank_eq_one`.) -/
-- blueprint: thm:artin-map-local
theorem IdeleClassGroup.coe_inv_galoisMap_of_finrank_eq_one (K' L : Type) [Field K'] [Field L]
    [Algebra K K'] [Algebra K L] [Algebra K' L] [IsScalarTower K K' L] [IsGlobalField K']
    [IsGlobalField L] [FiniteDimensional K K'] [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional K' L] [IsGalois K' L] (hK' : Module.finrank K K' = 1)
    (x : groupCohomology (IdeleClassGroup.galRep K L) 2) :
    (IdeleClassGroup.inv K' L ((IdeleClassGroup.galoisMap K K' L L 2).hom x) : QModZ) =
      IdeleClassGroup.inv K L x := by
  rw [IdeleClassGroup.inv_res K K' L x, hK', one_smul]

open SeparableClosure in
/-- The invariant map of the layer `⊤/V` of the global formation module is the invariant map of
`F_V / K`: `inv_{F_V/F_⊤}(res z) = inv_{F_V/K}(z)`, the fixed field `F_⊤` of `⊤` being a copy of `K`
(`[F_⊤ : K] = 1`). The final step is checked at reducible transparency: at default transparency
the unifier compares the coercions `↑(IdeleClassGroup.inv _ _ _)` by unfolding them (about 240 s
measured; module docstring of `GlobalClassFieldTheory.FormationModule.Basic`). (Not in NSW;
bookkeeping for the formation module. The idèle class analogue of
`LocalField.coe_inv_galoisUnitsMap_top`.) -/
-- blueprint: thm:artin-map-local
theorem IdeleClassGroup.coe_inv_galoisMap_top (V : OpenNormalSubgroup G_K)
    (z : groupCohomology (IdeleClassGroup.galRep K (fixedField (V : Subgroup G_K))) 2) :
    letI := fixedFieldAlgebra K
      (show (V : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
    haveI : IsScalarTower K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
    haveI := isGalois_fixedField K V
    haveI := (isGalois_fixedField_of_normal K ⊤ V.toOpenSubgroup le_top).1
    haveI := (isGalois_fixedField_of_normal K ⊤ V.toOpenSubgroup le_top).2
    (IdeleClassGroup.inv (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
      (fixedField (V : Subgroup G_K))
      ((IdeleClassGroup.galoisMap K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
        (fixedField (V : Subgroup G_K)) (fixedField (V : Subgroup G_K)) 2).hom z) : QModZ) =
      IdeleClassGroup.inv K (fixedField (V : Subgroup G_K)) z := by
  let := fixedFieldAlgebra K
    (show (V : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
  have : IsScalarTower K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
      (fixedField (V : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
  have := isGalois_fixedField K V
  have := (isGalois_fixedField_of_normal K ⊤ V.toOpenSubgroup le_top).1
  have := (isGalois_fixedField_of_normal K ⊤ V.toOpenSubgroup le_top).2
  have := finiteDimensional_fixedField K (⊤ : OpenSubgroup G_K)
  -- `[F_⊤ : K] = [G_K : ⊤] = 1`
  have h : Module.finrank K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K)) = 1 := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      InfiniteGalois.fixingSubgroup_fixedField ⟨((⊤ : OpenSubgroup G_K) : Subgroup G_K),
        (⊤ : OpenSubgroup G_K).isClosed⟩]
    exact Subgroup.index_top
  with_reducible exact IdeleClassGroup.coe_inv_galoisMap_of_finrank_eq_one K _ _ h z

open SeparableClosure in
/-- **The fundamental classes of the layers**: for an open normal `U ⊴ G_K`, the quotient bridge
(`G_K/U ≃* Gal(F_U/K)`, `C_{F_U} = C^U`) carries the global fundamental class `u_{F_U/K}`
(`IdeleClassGroup.fundamentalClass`) to the fundamental class
`γ_U = inv_{G_K/U}⁻¹(1/[G_K : U])` of the layer `U` of the global formation module: its layer
invariant is `inv_{F_U/F_⊤}(res u_{F_U/K}) = inv_{F_U/K}(u_{F_U/K}) = 1/[F_U : K] = 1/[G_K : U]`
(`coe_layerInv_apply`, `SeparableClosure.layerCohH2IdeleClassIso_wholeGroupLayerIso_map`,
`IdeleClassGroup.coe_inv_galoisMap_top`). The formation module's `inv` is unfolded to `layerInv`
by `DFunLike.congr rfl rfl` (a plain `rfl` takes about 380 s, the unifier unfolding the
applications instead of comparing their arguments), and the chain of invariants is checked at
reducible transparency (`IdeleClassGroup.coe_inv_galoisMap_top`). (Not in NSW; bookkeeping for the
formation module. The idèle class analogue of
`LocalField.map_fundamentalClass_eq_fundamentalClassLayer`.) -/
-- blueprint: thm:artin-map-local
theorem IdeleClassGroup.map_fundamentalClass_eq_fundamentalClassLayer
    (U : OpenNormalSubgroup G_K) :
    (groupCohomology.map (InfiniteGalois.normalAutEquivQuotient
        (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
      (quotientIdeleClassHom K U) 2).hom
        (IdeleClassGroup.fundamentalClass K (fixedField (U : Subgroup G_K))) =
      fundamentalClassLayer (formationModule K) U.toOpenSubgroup := by
  rw [fundamentalClassLayer_eq, AddEquiv.eq_symm_apply]
  apply Subtype.ext
  rw [invLayer_apply, coe_cyclicTarget_cast]
  let := fixedFieldAlgebra K
    (show (U : Subgroup G_K) ≤ ((⊤ : OpenSubgroup G_K) : Subgroup G_K) from le_top)
  have : IsScalarTower K (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K))
      (fixedField (U : Subgroup G_K)) := .of_algebraMap_eq fun _ => rfl
  have := isGalois_fixedField K U
  have := (isGalois_fixedField_of_normal K ⊤ U.toOpenSubgroup le_top).1
  have := (isGalois_fixedField_of_normal K ⊤ U.toOpenSubgroup le_top).2
  -- the layer invariant is the global invariant of `F_U / F_⊤` of the bridged class
  have h1 := coe_layerInv_apply K ⊤ U.toOpenSubgroup le_top
    ((wholeGroupLayerIso (ideleClassRep K) U.toOpenSubgroup).inv.hom
      ((groupCohomology.map (InfiniteGalois.normalAutEquivQuotient
        (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
        (quotientIdeleClassHom K U) 2).hom
          (IdeleClassGroup.fundamentalClass K (fixedField (U : Subgroup G_K)))))
  -- the bridged class is the restriction of `u_{F_U/K}`
  have h3 := congrArg (fun t => (IdeleClassGroup.inv
    (fixedField ((⊤ : OpenSubgroup G_K) : Subgroup G_K)) (fixedField (U : Subgroup G_K)) t :
      QModZ))
    (layerCohH2IdeleClassIso_wholeGroupLayerIso_map K U
      (IdeleClassGroup.fundamentalClass K (fixedField (U : Subgroup G_K))))
  -- `inv_{F_U/K}(u_{F_U/K}) = 1/[F_U : K] = 1/[G_K : U]`
  have hU : Module.finrank K (fixedField (U : Subgroup G_K)) = (U : Subgroup G_K).index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      InfiniteGalois.fixingSubgroup_fixedField ⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩]
  have h4 : (IdeleClassGroup.inv K (fixedField (U : Subgroup G_K))
      (IdeleClassGroup.fundamentalClass K (fixedField (U : Subgroup G_K))) : QModZ) =
        cyclicGen (U : Subgroup G_K).index := by
    rw [IdeleClassGroup.fundamentalClass, AddEquiv.apply_symm_apply]
    exact congrArg cyclicGen hU
  -- the formation module's `inv` on `⊤/U` is `layerInv`
  have h0 (z : groupCohomology (Rep.quotientToInvariants (ideleClassRep K)
      (U.toOpenSubgroup : Subgroup G_K)) 2) :
      (formationModule K).inv ⊤ U.toOpenSubgroup le_top
        ((wholeGroupLayerIso (ideleClassRep K) U.toOpenSubgroup).toLinearEquiv.toAddEquiv.symm z) =
        layerInv K ⊤ U.toOpenSubgroup le_top
          ((wholeGroupLayerIso (ideleClassRep K) U.toOpenSubgroup).inv.hom z) :=
    DFunLike.congr rfl rfl
  rw [h0]
  with_reducible
    exact h1.trans (h3.trans ((IdeleClassGroup.coe_inv_galoisMap_top K U _).trans h4))

/-- The image of the Artin map in `(G_K/U)ᵃᵇ` is CFT_clean's finite-layer reciprocity map
`ClassFieldTheory.recLayerHom` of the global formation module at the invariant `x ∈ C_K = C^{G_K}`.
(Not in NSW; unfolding `artinMap` and CFT_clean's `ClassFieldTheory.rec`, the projective limit of
the `recLayerHom`.) -/
-- blueprint: thm:artin-map-local
theorem abelianizedProj_artinMap_eq_recLayerHom (U : OpenNormalSubgroup G_K)
    (x : IdeleClassGroup K) :
    profiniteAbelianization.abelianizedProj _ U (artinMap K x) =
      Additive.toMul (recLayerHom (formationModule K) U
        ((SeparableClosure.ideleClassRepInvariantsEquiv K).symm (Additive.ofMul x))) := by
  rw [artinMap_apply,
    ← ContinuousCohomology.profiniteAbelianization.toAbelianizedLimit_val_apply,
    toAbelianizedLimit_recMul, recToLimit_apply_val]

open SeparableClosure groupCohomology TateCohomology in
/-- **The Artin map on a finite layer is the finite reciprocity isomorphism**: for an open normal
`U ⊴ G_K` with fixed field `F_U`, the image of `artinMap K x` in `(G_K/U)ᵃᵇ`, carried to
`Gal(F_U/K)ᵃᵇ` by `G_K/U ≃* Gal(F_U/K)`, is `IdeleClassGroup.normResidueMulEquiv F_U x`. Both are
CFT_clean's finite reciprocity map, of the layer class module `C^U` at the layer fundamental class
(`ClassFieldTheory.recLayerHom`, `abelianizedProj_artinMap_eq_recLayerHom`) and of `C_{F_U}` at
`u_{F_U/K}` (`IdeleClassGroup.normResidueMulEquiv_mk_eq_finiteRec`); the layer bridge
`SeparableClosure.quotientIdeleClassHom` is a compatible pair carrying `u_{F_U/K}` to the layer
fundamental class (`IdeleClassGroup.map_fundamentalClass_eq_fundamentalClassLayer`) and `x ∈ C_K` to
`x` (`SeparableClosure.quotientIdeleClassHom_galRepInvariantsEquiv_symm`), along which `finiteRec`
is transported (`ClassFieldTheory.map_recLayerHom_of_compatiblePair`). The two `finiteRec` terms
differ in their implicit group (`Gal(F_U/K)` against the codomain of
`InfiniteGalois.normalAutEquivQuotient`, a defeq projection); they are matched argument by argument
(`DFunLike.congr`): a single `exact` takes about 46 s, the unifier unfolding the applications. (NSW
(8.1.23): the reciprocity map `rec_k : C_k → G(k̄|k)ᵃᵇ` of the class formation is the projective
limit of the finite reciprocity isomorphisms `C_k/N_{L|k}C_L ≅ G(L|k)ᵃᵇ`. Not in NSW in this form:
the compatibility of CFT_clean's and this repository's constructions of finite reciprocity; the
global analogue of `LocalField.map_abelianizedProj_localReciprocityMap`.) -/
-- blueprint: thm:artin-map-local
theorem map_abelianizedProj_artinMap (U : OpenNormalSubgroup G_K) (x : IdeleClassGroup K) :
    Group.Abelianization.map (InfiniteGalois.normalAutEquivQuotient
        (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
      (profiniteAbelianization.abelianizedProj _ U (artinMap K x)) =
      IdeleClassGroup.normResidueMulEquiv (fixedField (U : Subgroup G_K)) (QuotientGroup.mk x) := by
  have : IsIso (quotientIdeleClassHom K U) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_quotientIdeleClassHom K U)
  have := isGalois_fixedField K U
  -- a cocycle `c₂` representing `u_{F_U/K}`
  obtain ⟨c₂, hc₂⟩ := (ModuleCat.epi_iff_surjective
    (H2π (IdeleClassGroup.galRep K (fixedField (U : Subgroup G_K))))).1 inferInstance
    (IdeleClassGroup.fundamentalClass K (fixedField (U : Subgroup G_K)))
  have hγ₂ : IsFundamentalClass (IdeleClassGroup.galRep K (fixedField (U : Subgroup G_K)))
      (tateClassOfCocycle _ c₂) := by
    rw [tateClassOfCocycle, hc₂]
    exact IdeleClassGroup.isFundamentalClass_fundamentalClass K _
  -- the layer fundamental cocycle has the class of the transported `c₂`
  have hc : (H2π _).hom (fundamentalCocycleLayer (formationModule K) U.toOpenSubgroup) =
      (groupCohomology.map (InfiniteGalois.normalAutEquivQuotient
        (⟨(U : Subgroup G_K), U.toOpenSubgroup.isClosed⟩ : ClosedSubgroup G_K)).toMonoidHom
        (quotientIdeleClassHom K U) 2).hom ((H2π _).hom c₂) :=
    (fundamentalCocycleLayer_H2π _ _).trans
      ((IdeleClassGroup.map_fundamentalClass_eq_fundamentalClassLayer K U).symm.trans
        (congrArg _ hc₂.symm))
  let : DecidableEq Gal(fixedField (U : Subgroup G_K)/K) := Classical.decEq _
  rw [abelianizedProj_artinMap_eq_recLayerHom,
    IdeleClassGroup.normResidueMulEquiv_mk_eq_finiteRec _ c₂ hc₂ hγ₂ x]
  refine (map_recLayerHom_of_compatiblePair (formationModule K) U _ (quotientIdeleClassHom K U) c₂
    (IdeleClassGroup.isClassModule_galRep K _) hγ₂ hc _ _
    (quotientIdeleClassHom_galRepInvariantsEquiv_symm K U x)).trans ?_
  exact DFunLike.congr rfl (DFunLike.congr rfl rfl)

end IsGlobalField

namespace NumberField.InfinitePlace.Completion

variable {K : Type*} [Field K] {v : InfinitePlace K}

/-- At a real place `v`, `K_vˢᵉᵖ = K_v(j)` for a square root `j` of `-1`: for a ring homomorphism
`ψ : K_vˢᵉᵖ → ℂ` extending `K_v → ℂ` with `ψ(j) = ±i`, every `α ∈ K_vˢᵉᵖ` is `a + b j` with
`a, b ∈ K_v`, the real and imaginary parts of `ψ(α)` being values of `K_v ≅ ℝ`
(`surjective_extensionEmbeddingOfIsReal`) and `ψ` injective. (Not in NSW; the archimedean case of
NSW (8.1.5), trivial there.) -/
-- blueprint: thm:artin-map-local
theorem exists_eq_algebraMap_add_algebraMap_mul (hv : v.IsReal)
    (ψ : SeparableClosure v.Completion →+* ℂ)
    (hψ : ∀ a, ψ (algebraMap v.Completion _ a) = extensionEmbedding v a)
    {j : SeparableClosure v.Completion} (hj : ψ j = Complex.I ∨ ψ j = -Complex.I)
    (α : SeparableClosure v.Completion) :
    ∃ a b : v.Completion, α = algebraMap v.Completion _ a + algebraMap v.Completion _ b * j := by
  obtain ⟨a, ha⟩ := surjective_extensionEmbeddingOfIsReal hv (ψ α).re
  obtain ⟨b, hb⟩ := surjective_extensionEmbeddingOfIsReal hv (ψ α).im
  -- `ψ` is real on `K_v`
  have hψr (s : ℝ) (c : v.Completion) (hc : extensionEmbeddingOfIsReal hv c = s) :
      ψ (algebraMap v.Completion _ c) = (s : ℂ) := by
    rw [hψ, ← extensionEmbeddingOfIsReal_apply hv, hc]
  rcases hj with hj | hj
  · refine ⟨a, b, ψ.injective ?_⟩
    rw [map_add, map_mul, hψr _ a ha, hψr _ b hb, hj, Complex.re_add_im]
  · refine ⟨a, -b, ψ.injective ?_⟩
    rw [map_add, map_mul, hψr _ a ha, hψr (-(ψ α).im) (-b) (by rw [map_neg, hb]), hj,
      Complex.ofReal_neg, neg_mul_neg, Complex.re_add_im]

/-- **The nontrivial automorphism of `K_vˢᵉᵖ` is complex conjugation**: at a real place `v`, for
a ring homomorphism `ψ : K_vˢᵉᵖ → ℂ` extending `K_v → ℂ` and `τ ≠ 1` in `Gal(K_vˢᵉᵖ/K_v)`,
`ψ(τ α) = conj(ψ α)`. A square root `j` of `-1` generates `K_vˢᵉᵖ` over `K_v ≅ ℝ`
(`exists_eq_algebraMap_add_algebraMap_mul`), so `τ j = -j`, and `ψ(j) = ±i`. (Not in NSW, where
`G(ℂ|ℝ)` is generated by complex conjugation by definition; here `K_vˢᵉᵖ` is an abstract separable
closure of `K_v`.) -/
-- blueprint: thm:artin-map-local
theorem apply_algEquiv_eq_conj_of_isReal (hv : v.IsReal)
    (ψ : SeparableClosure v.Completion →+* ℂ)
    (hψ : ∀ a, ψ (algebraMap v.Completion _ a) = extensionEmbedding v a)
    {τ : Gal(SeparableClosure v.Completion/v.Completion)} (hτ : τ ≠ 1)
    (α : SeparableClosure v.Completion) :
    ψ (τ α) = starRingEnd ℂ (ψ α) := by
  have : CharZero (SeparableClosure v.Completion) := RingHom.charZero ψ
  -- a square root `j` of `-1` in `K_vˢᵉᵖ`, sent to `±i`
  obtain ⟨j, hj⟩ := IsSepClosed.exists_pow_nat_eq (-1 : SeparableClosure v.Completion) 2
  have hψj : ψ j = Complex.I ∨ ψ j = -Complex.I := by
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    rw [← map_pow, hj, map_neg, map_one, Complex.I_sq]
  have hrep := exists_eq_algebraMap_add_algebraMap_mul hv ψ hψ hψj
  -- `τ j = -j`, as `τ ≠ 1` and `K_vˢᵉᵖ = K_v(j)`
  have hτj : τ j = -j := by
    have h2 : τ j ^ 2 = j ^ 2 := by rw [← map_pow, hj, map_neg, map_one]
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 h2).resolve_left fun h ↦ hτ (AlgEquiv.ext fun β ↦ ?_)
    obtain ⟨a, b, rfl⟩ := hrep β
    rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, h, AlgEquiv.one_apply]
  have hconj : starRingEnd ℂ (ψ j) = -ψ j := by
    rcases hψj with h | h <;> rw [h] <;> simp
  have hreal (c : v.Completion) : starRingEnd ℂ (ψ (algebraMap v.Completion _ c)) =
      ψ (algebraMap v.Completion _ c) := by
    rw [hψ, ← extensionEmbeddingOfIsReal_apply hv, Complex.conj_ofReal]
  obtain ⟨a, b, rfl⟩ := hrep α
  rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hτj, map_add, map_mul, map_neg,
    map_add, map_mul, map_add, map_mul, hreal, hreal, hconj, mul_neg]

end NumberField.InfinitePlace.Completion

namespace IsGlobalField.Place

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- **The local symbol at a real place, through a decomposition embedding**: for a finite Galois
`L / K`, a real place `v` of `K`, a place `w ∣ v` of `L`, `x ∈ K_vˣ` and `τ ∈ Gal(K_vˢᵉᵖ/K_v)`
with `τ = 1 ↔ x > 0`, the local symbol `(x, L_w/K_v)` mapped into `Gal(L/K)ᵃᵇ` is the class of
`σ = ι⁻¹ τ ι ∈ Gal(L/K)` for any `K`-embedding `ι : L → K_vˢᵉᵖ`.

For `x > 0`, `τ = 1` and `σ = 1`, and `x` is a local norm
(`IsRamified.normResidueMulEquiv_mk_eq_one_iff`; `G_w = 1` if `w` is real). For `x < 0`, `τ` acts
as complex conjugation for any `K_v`-embedding `ψ : K_vˢᵉᵖ → ℂ`
(`apply_algEquiv_eq_conj_of_isReal`), so `σ` is the conjugation of the complex embedding `ψ ∘ ι` of
`L`; this embedding and that of `w` both extend the real embedding of `v`, so they differ by some
`g ∈ Gal(L/K)` (Mathlib's `ComplexEmbedding.exists_comp_symm_eq_of_comp_eq`), and `g σ g⁻¹` is
the conjugation of `w` (`ComplexEmbedding.IsConj.comp`). The local symbol lies in
`G_w` (`decompositionGroupMulEquivGal`), whose elements are `1` and that conjugation
(`mem_stabilizer_mk_iff`); it is `1` only if `w` is real (`x < 0` is not a norm from `ℂ`), and then
`σ = 1` too (`IsConj.isUnramified_mk_iff`). So the local symbol is `g σ g⁻¹`, whose class is that of
`σ`. (NSW (7.2.17), (8.1.11); deviation: `ι` is arbitrary, the conjugate places over `v` giving
conjugate decomposition groups.) -/
-- blueprint: thm:artin-map-local
theorem map_restrictGal_localSymbol_of_isReal [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (v : InfinitePlace K) (hv : v.IsReal) (w : Place L) [w.LiesOver (Sum.inr v)]
    (x : (v.Completion)ˣ) (τ : Gal(SeparableClosure v.Completion/v.Completion))
    (hτ : τ = 1 ↔ 0 < extensionEmbeddingOfIsReal hv x)
    (ι : L →ₐ[K] SeparableClosure v.Completion) (σ : Gal(L/K))
    (hσ : ∀ y, ι (σ y) = τ (ι y)) :
    Group.Abelianization.map (restrictGal (Sum.inr v) w) (localSymbol (Sum.inr v) w x) =
      Group.Abelianization.of σ := by
  -- `w` is an infinite place of `L` over `v`
  rcases w with w | w
  · exact absurd (LiesOver.comap_eq (w := (Sum.inl w : Place L)) (v := Sum.inr v))
      Sum.inl_ne_inr
  obtain rfl : w.comap (algebraMap K L) = v :=
    Sum.inr_injective (LiesOver.comap_eq (w := (Sum.inr w : Place L)) (v := Sum.inr v))
  -- the local symbol, as an element `s` of the decomposition group `G_w`
  set s : Gal(L/K) := restrictGalComap K (Sum.inr w)
    (normResidueMulEquiv (w.comap (algebraMap K L)) w (QuotientGroup.mk x)) with hs_def
  have hloc : Group.Abelianization.map (restrictGal (Sum.inr (w.comap (algebraMap K L)))
      (Sum.inr w)) (localSymbol (Sum.inr (w.comap (algebraMap K L))) (Sum.inr w) x) =
        Group.Abelianization.of s :=
    rfl
  have hs : s ∈ MulAction.stabilizer Gal(L/K) w :=
    ((decompositionGroupMulEquivGal w).symm _).property
  have hs1 : s = 1 ↔ normResidueMulEquiv (w.comap (algebraMap K L)) w (QuotientGroup.mk x) = 1 :=
    (restrictGalComap_injective K (Sum.inr w)).eq_iff' (map_one _)
  rw [hloc]
  by_cases hx : 0 < extensionEmbeddingOfIsReal hv x
  · -- `x > 0`: `τ = 1`, so `σ = 1`, and `x` is a local norm
    have hσ1 : σ = 1 := AlgEquiv.ext fun y ↦ ι.toRingHom.injective
      ((hσ y).trans (by rw [hτ.2 hx]; rfl))
    have hs1' : s = 1 := by
      rcases w.isUnramified_or_isRamified K with hw | hw
      · simpa [hw.stabilizer_eq_bot] using hs
      · exact hs1.2 ((IsRamified.normResidueMulEquiv_mk_eq_one_iff hw x).2 hx)
    rw [hσ1, hs1']
  · -- `x < 0`: `τ ≠ 1` acts as complex conjugation, through a `K_v`-embedding `ψ : K_vˢᵉᵖ → ℂ`
    have hτ1 : τ ≠ 1 := fun h ↦ hx (hτ.1 h)
    let : Algebra (w.comap (algebraMap K L)).Completion ℂ := (extensionEmbedding _).toAlgebra
    let ψ : SeparableClosure (w.comap (algebraMap K L)).Completion →ₐ[
      (w.comap (algebraMap K L)).Completion] ℂ := IsAlgClosed.lift
    have hψ (a : (w.comap (algebraMap K L)).Completion) :
        ψ.toRingHom (algebraMap _ _ a) = extensionEmbedding _ a :=
      ψ.commutes a
    -- `σ` is the complex conjugation of the embedding `φ = ψ ∘ ι : L → ℂ`
    let φ : L →+* ℂ := ψ.toRingHom.comp ι.toRingHom
    have hφσ : ComplexEmbedding.IsConj φ σ := by
      refine RingHom.ext fun y ↦ ?_
      rw [ComplexEmbedding.conjugate_coe_eq]
      exact ((congrArg ψ.toRingHom (hσ y)).trans
        (apply_algEquiv_eq_conj_of_isReal hv ψ.toRingHom hψ hτ1 (ι y))).symm
    -- `φ` and the embedding of `w` both extend the real embedding of `v = w|_K`
    have hφK : φ.comp (algebraMap K L) = (w.comap (algebraMap K L)).embedding := by
      refine RingHom.ext fun a ↦ ?_
      have h1 : ι (algebraMap K L a) = algebraMap (w.comap (algebraMap K L)).Completion
          (SeparableClosure (w.comap (algebraMap K L)).Completion)
            (algebraMap K (w.comap (algebraMap K L)).Completion a) :=
        (ι.commutes a).trans (IsScalarTower.algebraMap_apply _ _ _ a)
      refine (congrArg ψ.toRingHom h1).trans ?_
      rw [hψ, AbsoluteValue.Completion.algebraMap_def, extensionEmbedding_coe,
        WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply]
      rfl
    have hwK : w.embedding.comp (algebraMap K L) = (w.comap (algebraMap K L)).embedding := by
      have h1 : InfinitePlace.mk (w.embedding.comp (algebraMap K L)) =
          w.comap (algebraMap K L) := by
        rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
      rcases InfinitePlace.embedding_mk_eq (w.embedding.comp (algebraMap K L)) with h | h <;>
        rw [h1] at h
      · exact h.symm
      · -- `v` is real: its embedding is its own conjugate
        rw [← ComplexEmbedding.involutive_conjugate K (w.embedding.comp (algebraMap K L)), ← h]
        exact ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hv)
    -- so `φ = w.embedding ∘ g` for some `g ∈ Gal(L/K)`, and `g σ g⁻¹` is the conjugation of `w`
    obtain ⟨g, hg⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := K) φ
      w.embedding (hφK.trans hwK.symm)
    have hconj : ComplexEmbedding.IsConj w.embedding (g.symm⁻¹ * σ * g.symm) :=
      hg ▸ hφσ.comp g.symm
    -- `s` is that conjugation: it lies in `G_w`, and it is trivial only if `w` is real
    have hs' : s = 1 ∨ ComplexEmbedding.IsConj w.embedding s :=
      (InfinitePlace.mem_stabilizer_mk_iff w.embedding s).1
        (by rw [InfinitePlace.mk_embedding]; exact hs)
    have hseq : s = g.symm⁻¹ * σ * g.symm := by
      rcases hs' with h1 | hc
      · have hw : w.IsUnramified K := by
          by_contra hw
          exact hx ((IsRamified.normResidueMulEquiv_mk_eq_one_iff hw x).1 (hs1.1 h1))
        rw [h1, eq_comm, ← hconj.isUnramified_mk_iff, InfinitePlace.mk_embedding]
        exact hw
      · exact hc.ext hconj
    rw [hseq, map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]

end IsGlobalField.Place

namespace LocalField

open IntermediateField

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **The local reciprocity map on a finite Galois extension, along an embedding**: for a finite
Galois extension `E / F` of a nonarchimedean local field, `x ∈ Fˣ`, a lift `τ ∈ G_F` of
`rec_F(x) ∈ G_Fᵃᵇ` (`LocalField.localReciprocityMap`) and an `F`-embedding `j : E → Fˢᵉᵖ`, the norm
residue symbol `(x, E/F)` is the class of the restriction `ρ = j⁻¹ τ j ∈ Gal(E/F)`. The image `j(E)`
is finite Galois over `F`, so its fixing subgroup `U ≤ G_F` is open and normal (local-cft's
`SeparableClosure.exists_openNormalSubgroup_coe_eq`) and `j(E)` lies in the fixed field `F_U`; on
the layer `G_F/U ≃ Gal(F_U/F)` the local reciprocity map is the norm residue symbol of `F_U / F`
(`LocalField.map_abelianizedProj_localReciprocityMap`), and `(x, E/F)` is its image under the
restriction `Gal(F_U/F)ᵃᵇ → Gal(E/F)ᵃᵇ` along `j` (norm residue symbols in towers,
`LocalField.map_galoisRestrictHom_normResidueMulEquiv`), which sends the class of `τ|_{F_U}` to that
of `ρ`. The instances of `F_U` are inlined (term-mode `haveI`, and in the statement of the layer
step), so that they agree syntactically with those of `map_abelianizedProj_localReciprocityMap`: as
`have`-bound hypotheses they cost about 8 s of kernel type checking. (NSW (7.2.11) and (3.1.8),
Remark 5: `( , k)` is the projective limit of the `( , K|k)`; for an abstract `E` with an embedding
into `Fˢᵉᵖ`, not in NSW in this form. Dependency-change candidate for local-cft, next to
`LocalField.map_abelianizedProj_localReciprocityMap`.) -/
-- blueprint: thm:artin-map-local
theorem normResidueMulEquiv_eq_of_mk_eq_localReciprocityMap (E : Type) [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] {x : Fˣ} {τ : Gal(SeparableClosure F/F)}
    (hτ : profiniteAbelianization.mk _ τ = localReciprocityMap F x)
    (j : E →ₐ[F] SeparableClosure F) {ρ : Gal(E/F)} (hρ : ∀ y, j (ρ y) = τ (j y)) :
    normResidueMulEquiv F E (QuotientGroup.mk x) = Group.Abelianization.of ρ := by
  -- the image `j(E)`, finite Galois over `F`, is the fixed field of an open normal `U ≤ G_F`
  have : FiniteDimensional F j.fieldRange := j.equivFieldRange.toLinearEquiv.finiteDimensional
  have : IsGalois F j.fieldRange := .of_algEquiv j.equivFieldRange
  obtain ⟨U, hU⟩ := SeparableClosure.exists_openNormalSubgroup_coe_eq F j.fieldRange
  -- `j` lands in `F_U`
  have hj (y : E) : j y ∈ fixedField (U : Subgroup Gal(SeparableClosure F/F)) := by
    refine (mem_fixedField_iff _ _).2 fun σ hσ ↦ ?_
    rw [hU] at hσ
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ (j y) ⟨y, rfl⟩
  -- the image of `rec_F(x) = τ` in `Gal(F_U/F)ᵃᵇ` is `(x, F_U/F)`
  have h₁ : haveI := SeparableClosure.finiteDimensional_fixedField F U.toOpenSubgroup
      haveI := SeparableClosure.isGalois_fixedField F U
      normResidueMulEquiv F (fixedField (U : Subgroup Gal(SeparableClosure F/F)))
        (QuotientGroup.mk x) = Group.Abelianization.of
          (AlgEquiv.restrictNormalHom (fixedField (U : Subgroup Gal(SeparableClosure F/F))) τ) := by
    rw [← map_abelianizedProj_localReciprocityMap F U x, ← hτ]
    rfl
  -- `(x, E/F)` is the image of `(x, F_U/F)` along `j : E → F_U`, and `τ|_{F_U}` restricts to `ρ`
  exact haveI := SeparableClosure.finiteDimensional_fixedField F U.toOpenSubgroup
    haveI := SeparableClosure.isGalois_fixedField F U
    letI : Algebra E (fixedField (U : Subgroup Gal(SeparableClosure F/F))) :=
      (j.toRingHom.codRestrict _ hj).toAlgebra
    haveI : IsScalarTower F E (fixedField (U : Subgroup Gal(SeparableClosure F/F))) :=
      .of_algebraMap_eq fun a ↦ Subtype.ext (j.commutes a).symm
    (map_galoisRestrictHom_normResidueMulEquiv F E _ x).symm.trans
      ((congrArg (Group.Abelianization.map _) h₁).trans
        (congrArg Group.Abelianization.of (AlgEquiv.ext fun y ↦ j.injective
          ((congrArg Subtype.val (AlgEquiv.restrictNormal_commutes
            ((AlgEquiv.restrictNormalHom (fixedField (U : Subgroup Gal(SeparableClosure F/F)))
              τ).restrictScalars F) E y)).trans
            ((AlgEquiv.restrictNormalHom_apply _ τ _).trans (hρ y).symm)))))

end LocalField

namespace IsGlobalField.Place

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- **The local symbol at a finite place, through a decomposition embedding**: for a finite Galois
`L / K`, a finite place `v` of `K`, a place `w ∣ v` of `L`, `x ∈ K_vˣ`, a lift `τ ∈ G_{K_v}` of
`rec_{K_v}(x)` (`LocalField.localReciprocityMap`) and any `K`-embedding `ι : L → K_vˢᵉᵖ`, the local
symbol `(x, L_w/K_v)` mapped into `Gal(L/K)ᵃᵇ` is the class of `σ = ι⁻¹ τ ι ∈ Gal(L/K)`.

At a finite place `w ∣ v` the local symbol is local-cft's norm residue symbol of `L_w / K_v`
restricted to `L` (`Place.map_restrictGal_localSymbol_inl`). For a `K_v`-embedding
`j : L_w → K_vˢᵉᵖ` (Mathlib's `IsSepClosed.lift`) it is the class of `ρ = j⁻¹ τ j ∈ Gal(L_w/K_v)`
(`LocalField.normResidueMulEquiv_eq_of_mk_eq_localReciprocityMap`), whose restriction `ρ'` to `L`
is `ι'⁻¹ τ ι'` for the embedding `ι' : L → L_w → K_vˢᵉᵖ`. As `L / K` is normal, `ι' = ι ∘ g` for
some `g ∈ Gal(L/K)` (Mathlib's `AlgHom.restrictNormal'`), so `g ρ' = σ g`, and `ρ'` and `σ` have the
same class in `Gal(L/K)ᵃᵇ`. (NSW (7.2.11), (8.1.5), (8.1.11); deviation: `ι` is arbitrary, the
conjugate places over `v` giving conjugate decomposition groups. The finite-place counterpart of
`Place.map_restrictGal_localSymbol_of_isReal`.) -/
-- blueprint: thm:artin-map-local
theorem map_restrictGal_localSymbol_inl_of_mk_eq_localReciprocityMap [IsGlobalField K]
    [FiniteDimensional K L] [IsGalois K L] (v : FinitePlace K) (w : Place L)
    [w.LiesOver (Sum.inl v)] (x : (v.completion)ˣ)
    (τ : Gal(SeparableClosure v.completion/v.completion))
    (hτ : profiniteAbelianization.mk _ τ = LocalField.localReciprocityMap v.completion x)
    (ι : L →ₐ[K] SeparableClosure v.completion) (σ : Gal(L/K)) (hσ : ∀ y, ι (σ y) = τ (ι y)) :
    Group.Abelianization.map (restrictGal (Sum.inl v) w) (localSymbol (Sum.inl v) w x) =
      Group.Abelianization.of σ := by
  -- `w` is a finite place of `L` over `v`
  rcases w with w | w
  swap
  · exact absurd (LiesOver.comap_eq (w := (Sum.inr w : Place L)) (v := Sum.inl v))
      Sum.inr_ne_inl
  have hv : w.comap K = v :=
    Sum.inl_injective (LiesOver.comap_eq (w := (Sum.inl w : Place L)) (v := Sum.inl v))
  have : w.LiesOver v := ⟨congrArg Subtype.val hv⟩
  have : IsGalois v.completion w.completion := by
    obtain rfl := hv
    exact FinitePlace.isGalois_completion K w
  -- the local symbol is local-cft's norm residue symbol of `L_w / K_v`, restricted to `L`
  rw [map_restrictGal_localSymbol_inl v w x]
  -- for a `K_v`-embedding `j : L_w → K_vˢᵉᵖ`, it is the restriction `ρ` of `τ` to `L_w` along `j`
  let j : w.completion →ₐ[v.completion] SeparableClosure v.completion := IsSepClosed.lift
  let : Algebra w.completion (SeparableClosure v.completion) := j.toRingHom.toAlgebra
  have : IsScalarTower v.completion w.completion (SeparableClosure v.completion) :=
    .of_algebraMap_eq fun a ↦ (j.commutes a).symm
  have hρ (y : w.completion) : j (τ.restrictNormal w.completion y) = τ (j y) :=
    AlgEquiv.restrictNormal_commutes τ w.completion y
  rw [LocalField.normResidueMulEquiv_eq_of_mk_eq_localReciprocityMap v.completion w.completion hτ j
    hρ, Group.Abelianization.map_of]
  -- `ρ' = ρ|_L` is `τ` restricted to `L` along `ι' : L → L_w → K_vˢᵉᵖ`
  set ρ' := groupCohomology.galoisRestrictHom K v.completion L w.completion
    (τ.restrictNormal w.completion)
  let ι' : L →ₐ[K] SeparableClosure v.completion :=
    (j.restrictScalars K).comp (IsScalarTower.toAlgHom K L w.completion)
  have hρ' (y : L) : ι' (ρ' y) = τ (ι' y) :=
    (congrArg j (AlgEquiv.restrictNormal_commutes
      ((τ.restrictNormal w.completion).restrictScalars K) L y)).trans (hρ _)
  -- `ι' = ι ∘ g` for some `g ∈ Gal(L/K)`, `L / K` being normal
  let : Algebra L (SeparableClosure v.completion) := ι.toRingHom.toAlgebra
  have : IsScalarTower K L (SeparableClosure v.completion) :=
    .of_algebraMap_eq fun a ↦ (ι.commutes a).symm
  set g := ι'.restrictNormal' L
  have hg (y : L) : ι (g y) = ι' y := ι'.restrictNormal_commutes L y
  -- so `g ρ' = σ g`, and `ρ'` and `σ` have the same class in `Gal(L/K)ᵃᵇ`
  have hgρ : g * ρ' = σ * g := AlgEquiv.ext fun y ↦ ι.injective <|
    (hg _).trans ((hρ' y).trans ((congrArg τ (hg y)).symm.trans (hσ (g y)).symm))
  rw [eq_inv_mul_of_mul_eq hgρ, map_mul, map_mul, map_inv, mul_comm (Group.Abelianization.of σ),
    inv_mul_cancel_left]

end IsGlobalField.Place

namespace IsGlobalField

variable {K : Type} [Field K] [IsGlobalField K]

/-- **Local–global compatibility of the Artin map** at a finite place `v`:
`artinMap K ∘ ι_v = (G_{K_v} → G_K)ᵃᵇ ∘ localReciprocityMap K_v` on `K_vˣ`. (NSW (8.1.11),
(8.1.23); hard node 7.)

Both sides are compared on the finite layers `(G_K/U)ᵃᵇ ≃* Gal(F_U/K)ᵃᵇ`, which separate the
points of `G_Kᵃᵇ` (CFT_clean's `toAbelianizedLimit_injective`), at a lift `τ ∈ G_{K_v}` of
`rec_{K_v}(x)`. There the Artin map is the global norm residue symbol
(`map_abelianizedProj_artinMap`), at `x` the product of the local symbols
(`IdeleClassGroup.normResidueMulEquiv_mk`), of which only the one at `v` is nontrivial
(`IdeleGroup.normResidueSymbol_ofCompletion`); and the image of `τ` is `τ` restricted to `F_U`
along `ι : Kˢᵉᵖ → K_vˢᵉᵖ` (`Place.absoluteGaloisEmbedding_apply`), which the local symbol is
(`Place.map_restrictGal_localSymbol_inl_of_mk_eq_localReciprocityMap`). The instance at
`Sum.inl v` is passed explicitly, as at real places (`artinMap_ofCompletion_infinite`). -/
-- blueprint: thm:artin-map-local
theorem artinMap_ofCompletion (v : FinitePlace K) (x : (v.completion)ˣ) :
    artinMap K (IdeleClassGroup.ofCompletion K (Sum.inl v) x) =
      Place.absoluteGaloisEmbeddingAb (Sum.inl v)
        (LocalField.localReciprocityMap v.completion x) := by
  -- a lift `τ ∈ G_{K_v}` of `rec_{K_v}(x)`
  obtain ⟨τ, hτ⟩ := profiniteAbelianization.mk_surjective _
    (LocalField.localReciprocityMap v.completion x)
  rw [← hτ]
  -- compare the images in the finite layers `(G_K/U)ᵃᵇ ≃ Gal(F_U/K)ᵃᵇ`
  refine profiniteAbelianization.toAbelianizedLimit_injective _
    (Subtype.ext (funext fun U ↦ ?_))
  refine (InfiniteGalois.normalAutEquivQuotient
    (⟨(U : Subgroup Gal(SeparableClosure K/K)), U.toOpenSubgroup.isClosed⟩ :
      ClosedSubgroup Gal(SeparableClosure K/K))).abelianizationCongr.injective ?_
  -- the left side is the idèlic symbol of `x ∈ K_vˣ ⊆ J_K`: its local symbol at `v`
  refine (map_abelianizedProj_artinMap K U _).trans
    ((IdeleClassGroup.normResidueMulEquiv_mk
      (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)))
        (IdeleGroup.ofCompletion K (Sum.inl v) x)).trans
      ((IdeleGroup.normResidueSymbol_ofCompletion (Sum.inl v)
        (Place.over (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)))
          (Sum.inl v)) (h := Place.liesOver_over (Sum.inl v)) x).trans ?_))
  -- the right side is `τ` restricted to `F_U` along `Kˢᵉᵖ → K_vˢᵉᵖ`
  exact @Place.map_restrictGal_localSymbol_inl_of_mk_eq_localReciprocityMap _ _ _ _ _ _ _ _ v _
    (Place.liesOver_over (Sum.inl v)) x τ hτ
    (AlgHom.comp (C := SeparableClosure v.completion) (Place.sepClosureEmbedding (Sum.inl v))
      (IntermediateField.val _))
    (AlgEquiv.restrictNormalHom _ (Place.absoluteGaloisEmbedding (Sum.inl v) τ)) fun y ↦
      (congrArg (Place.sepClosureEmbedding (Sum.inl v))
        (AlgEquiv.restrictNormal_commutes (Place.absoluteGaloisEmbedding (Sum.inl v) τ) _ y)).trans
          (Place.absoluteGaloisEmbedding_apply (Sum.inl v) τ _)

/-- **Local–global compatibility of the Artin map** at a real place `v`: the image of `x ∈ K_vˣ`
is the image of the element of `G_{K_v}` (of order at most two) which is trivial iff `x > 0` (the
sign map). (NSW (8.1.11), (8.1.23).)

Both sides are compared on the finite layers `(G_K/U)ᵃᵇ ≃* Gal(F_U/K)ᵃᵇ`, which separate the
points of `G_Kᵃᵇ` (CFT_clean's `toAbelianizedLimit_injective`). There the Artin map is the global
norm residue symbol (`map_abelianizedProj_artinMap`), at `x` the product of the local symbols
(`IdeleClassGroup.normResidueMulEquiv_mk`), of which only the one at `v` is nontrivial
(`IdeleGroup.normResidueSymbol_ofCompletion`); and the image of `τ` is `τ` restricted to `F_U`
along `ι : Kˢᵉᵖ → K_vˢᵉᵖ` (`Place.absoluteGaloisEmbedding_apply`), which the local symbol is
(`Place.map_restrictGal_localSymbol_of_isReal`). The instances at `Sum.inr v` are passed
explicitly: the type of `Sum.inr v` is `FinitePlace K ⊕ InfinitePlace K`, not the semireducible
`Place K`, so instance search does not find `Place.liesOver_over (Sum.inr v)`. -/
-- blueprint: thm:artin-map-local
theorem artinMap_ofCompletion_infinite (v : NumberField.InfinitePlace K) (hv : v.IsReal)
    (x : (v.Completion)ˣ) (τ : Gal(SeparableClosure v.Completion/v.Completion))
    (hτ : τ = 1 ↔ 0 < NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hv x) :
    artinMap K (IdeleClassGroup.ofCompletion K (Sum.inr v) x) =
      Place.absoluteGaloisEmbeddingAb (Sum.inr v) (profiniteAbelianization.mk _ τ) := by
  -- compare the images in the finite layers `(G_K/U)ᵃᵇ ≃ Gal(F_U/K)ᵃᵇ`
  refine profiniteAbelianization.toAbelianizedLimit_injective _
    (Subtype.ext (funext fun U ↦ ?_))
  refine (InfiniteGalois.normalAutEquivQuotient
    (⟨(U : Subgroup Gal(SeparableClosure K/K)), U.toOpenSubgroup.isClosed⟩ :
      ClosedSubgroup Gal(SeparableClosure K/K))).abelianizationCongr.injective ?_
  -- the left side is the idèlic symbol of `x ∈ K_vˣ ⊆ J_K`: its local symbol at `v`
  refine (map_abelianizedProj_artinMap K U _).trans
    ((IdeleClassGroup.normResidueMulEquiv_mk
      (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)))
        (IdeleGroup.ofCompletion K (Sum.inr v) x)).trans
      ((IdeleGroup.normResidueSymbol_ofCompletion (Sum.inr v)
        (Place.over (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K)))
          (Sum.inr v)) (h := Place.liesOver_over (Sum.inr v)) x).trans ?_))
  -- the right side is `τ` restricted to `F_U` along `Kˢᵉᵖ → K_vˢᵉᵖ`
  exact @Place.map_restrictGal_localSymbol_of_isReal _ _ _ _ _ _ _ _ v hv _
    (Place.liesOver_over (Sum.inr v)) x τ hτ
    (AlgHom.comp (C := SeparableClosure v.Completion) (Place.sepClosureEmbedding (Sum.inr v))
      (IntermediateField.val _))
    (AlgEquiv.restrictNormalHom _ (Place.absoluteGaloisEmbedding (Sum.inr v) τ)) fun y ↦
      (congrArg (Place.sepClosureEmbedding (Sum.inr v))
        (AlgEquiv.restrictNormal_commutes (Place.absoluteGaloisEmbedding (Sum.inr v) τ) _ y)).trans
          (Place.absoluteGaloisEmbedding_apply (Sum.inr v) τ _)

variable (K)

/-- **Global Tate–Nakayama duality**: for a finitely generated `ℤ`-free discrete `G_K`-module `A`
and `i ∈ ℤ`, `Ĥⁱ(G_K, Hom(A, C)) ≃ Ĥ²⁻ⁱ(G_K, A)^∨` (CFT_clean's `nakayamaTateProfinite` for the
global formation module). (NSW (3.1.9) applied to (8.1.22).) -/
-- blueprint: def:tate-nakayama-global
def tateNakayamaDuality (A : Rep ℤ Gal(SeparableClosure K/K)) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (i : ℤ) :
    letI := homTateTopologyAll A hA (formationModule K) i
    letI := aSideTopology A (2 - i)
    ContinuousAddEquiv (tateProfinite ((Rep.ihom A).obj (SeparableClosure.ideleClassRep K)) i)
      (Additive (PontryaginDual (Multiplicative (tateProfinite A (2 - i))))) :=
  nakayamaTateProfinite A hA (formationModule K) i

end IsGlobalField
