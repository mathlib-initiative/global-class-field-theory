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

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., I §2, I §9,
  III §1, (3.1.3), (3.1.6), (3.1.8) (Remark 5), (3.1.9), (7.2.12), VIII §1, (8.1.11), (8.1.12),
  (8.1.21), (8.1.22), (8.1.23), (8.1.26)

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
  rw [DenseRange, funext (artinMap_apply K), ← Function.comp_def, hs.range_comp]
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
