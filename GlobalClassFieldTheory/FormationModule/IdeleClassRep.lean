/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Galois.AbsoluteGalois
public import GlobalClassFieldTheory.IdeleCohomology.GaloisAction
public import LocalClassFieldTheory.Foundations.Layers

/-!
# The idèle class module `C` of `Kˢᵉᵖ`

For a global field `K` with absolute Galois group `G_K = Gal(Kˢᵉᵖ/K)`, the discrete `G_K`-module
`C = lim→ C_{F_U}` is the directed colimit, over the open normal subgroups `U ⊴ G_K` ordered by
reverse inclusion, of the idèle class groups of the fixed fields `F_U` along the injective
transition maps, `G_K` acting on the `U`-layer through its restriction to `Gal(F_U/K)` (NSW VIII §1:
`C = I / k̄ˣ = lim→ C_K`). It is discrete, with `C^U = C_{F_U}` for every open `U`.

## Main definitions

* `SeparableClosure.ideleClassRep`: `C` as `Rep ℤ Gal(Kˢᵉᵖ/K)`.
* `SeparableClosure.ideleClassRepInvariantsEquiv`: `C^{G_K} ≃+ C_K`.
* `SeparableClosure.ideleClassRepInvariantsEquivFixedField`: `C^U ≃+ C_{F_U}`.

## Main statements

* `SeparableClosure.isDiscrete_ideleClassRep`: `C` is a discrete `G_K`-module.

## Implementation notes

This file formalises the nodes `def:idele-class-rep`, `thm:idele-class-rep-discrete` and
`thm:idele-class-rep-invariants` of blueprint chapter `chap:formation-module`
(`rem:lean-conventions`, item 7). The colimit is Mathlib's `Module.DirectLimit` over
`(OpenNormalSubgroup Gal(Kˢᵉᵖ/K))ᵒᵈ`; the representation is the colimit of the layer actions
(`Module.DirectLimit.map`), with the compatibility and functoriality left as proof obligations.
For an open subgroup `V`, the layer `C_{F_V}` enters `C` through the open normal core of `V`.
The transition maps are `IsGlobalField.IdeleClassGroup.map` over the inclusions of fixed fields
(`SeparableClosure.fixedFieldAlgebra`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1

## Tags

idèle class group, separable closure, absolute Galois group, discrete module, direct limit
-/

@[expose] public noncomputable section

open CategoryTheory IntermediateField ClassFieldTheory

namespace SeparableClosure

variable (K : Type) [Field K] [IsGlobalField K]

/-- `G_K = Gal(Kˢᵉᵖ/K)`. -/
local notation "G_K" => Gal(SeparableClosure K/K)

instance finiteDimensional_fixedField_openNormal (U : OpenNormalSubgroup G_K) :
    FiniteDimensional K (fixedField (U : Subgroup G_K)) :=
  finiteDimensional_fixedField K U.toOpenSubgroup

instance isGlobalField_fixedField_openNormal (U : OpenNormalSubgroup G_K) :
    IsGlobalField (fixedField (U : Subgroup G_K)) :=
  isGlobalField_fixedField K U.toOpenSubgroup

/-- The open normal core of an open subgroup `V ≤ G_K`: an open normal subgroup contained in `V`. -/
def openNormalCore (V : OpenSubgroup G_K) : OpenNormalSubgroup G_K :=
  haveI : (V : Subgroup G_K).FiniteIndex := V.finiteIndex_of_finite_quotient
  { toSubgroup := (V : Subgroup G_K).normalCore
    isOpen' := Subgroup.isOpen_of_isClosed_of_finiteIndex _
      ((V : Subgroup G_K).normalCore_isClosed V.isClosed) }

omit [IsGlobalField K] in
theorem openNormalCore_le (V : OpenSubgroup G_K) :
    ((openNormalCore K V : OpenNormalSubgroup G_K) : Subgroup G_K) ≤ V :=
  Subgroup.normalCore_le _

/-- The whole group `G_K` as an open normal subgroup (its fixed field is `K`). -/
def topOpenNormal : OpenNormalSubgroup G_K where
  toOpenSubgroup := ⊤
  isNormal' := ⟨fun _ _ _ => Set.mem_univ _⟩

/-- The `U`-layer `C_{F_U}` (written additively) of the idèle class module. -/
abbrev ideleClassLayer (U : (OpenNormalSubgroup G_K)ᵒᵈ) : Type :=
  Additive (IsGlobalField.IdeleClassGroup
    (fixedField ((OrderDual.ofDual U : OpenNormalSubgroup G_K) : Subgroup G_K)))

/-- The transition map `C_{F_U} → C_{F_V}` for `V ⊆ U`, induced by the inclusion `F_U ⊆ F_V`. -/
def ideleClassTransition (U V : (OpenNormalSubgroup G_K)ᵒᵈ) (h : U ≤ V) :
    ideleClassLayer K U →ₗ[ℤ] ideleClassLayer K V :=
  letI := fixedFieldAlgebra K (show ((OrderDual.ofDual V : OpenNormalSubgroup G_K) :
    Subgroup G_K) ≤ (OrderDual.ofDual U : OpenNormalSubgroup G_K) from h)
  haveI : FiniteDimensional
      (fixedField ((OrderDual.ofDual U : OpenNormalSubgroup G_K) : Subgroup G_K))
      (fixedField ((OrderDual.ofDual V : OpenNormalSubgroup G_K) : Subgroup G_K)) :=
    FiniteDimensional.right K _ _
  (IsGlobalField.IdeleClassGroup.map _ _).toAdditive.toIntLinearMap

/-- The action of `σ ∈ G_K` on the `U`-layer `C_{F_U}`, through `σ|_{F_U} ∈ Gal(F_U/K)`. -/
def ideleClassLayerAction (σ : G_K) (U : (OpenNormalSubgroup G_K)ᵒᵈ) :
    ideleClassLayer K U →ₗ[ℤ] ideleClassLayer K U :=
  haveI := isGalois_fixedField K (OrderDual.ofDual U)
  let F := fixedField ((OrderDual.ofDual U : OpenNormalSubgroup G_K) : Subgroup G_K)
  (MulDistribMulAction.toMonoidHom (IsGlobalField.IdeleClassGroup F)
    (AlgEquiv.restrictNormal σ F)).toAdditive.toIntLinearMap

open Classical in
/-- **The idèle class module of `Kˢᵉᵖ`**: `C = lim→_U C_{F_U}`, the directed colimit over the open
normal subgroups `U ⊴ G_K` (ordered by reverse inclusion) of the idèle class groups of the fixed
fields along the transition maps, `G_K` acting on the `U`-layer through `Gal(F_U/K)`. (NSW VIII §1:
`C = I / k̄ˣ = lim→ C_K`.) -/
-- blueprint: def:idele-class-rep
def ideleClassRep : Rep ℤ G_K :=
  Rep.of (X := Module.DirectLimit (ideleClassLayer K) (ideleClassTransition K))
    { toFun := fun σ => Module.DirectLimit.map (ideleClassLayerAction K σ) sorry
      map_one' := sorry
      map_mul' := sorry }

/-- `C` is a discrete `G_K`-module: an element of the `U`-layer is fixed by the open subgroup `U`.
(NSW VIII §1: "`I` is a discrete `G_k`-module".) -/
-- blueprint: thm:idele-class-rep-discrete
theorem isDiscrete_ideleClassRep : ContinuousCohomology.IsDiscrete (ideleClassRep K) :=
  sorry

open Classical in
/-- `C^{G_K} = C_K`: the inclusion of `C_K` in the layer of `U = G_K` is an isomorphism onto the
invariants. (NSW VIII §1: `C_K = C^{G_K}`.) -/
-- blueprint: thm:idele-class-rep-invariants
def ideleClassRepInvariantsEquiv :
    classInv (ideleClassRep K) ≃+ Additive (IsGlobalField.IdeleClassGroup K) :=
  (AddEquiv.ofBijective
    ({ toFun := fun x => ⟨Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
          (OrderDual.toDual (topOpenNormal K)) (Additive.ofMul (IsGlobalField.IdeleClassGroup.map K
            (fixedField ((topOpenNormal K : OpenNormalSubgroup G_K) : Subgroup G_K)) x.toMul)),
          sorry⟩
       map_zero' := sorry
       map_add' := sorry } :
      Additive (IsGlobalField.IdeleClassGroup K) →+ classInv (ideleClassRep K))
    sorry).symm

open Classical in
/-- `C^U = C_{F_U}` for every open subgroup `U ≤ G_K`: `C_{F_U}` enters `C` through the layer of the
open normal core `W ≤ U` (via `C_{F_U} → C_{F_W}`), as the `U`-invariants. -/
-- blueprint: thm:idele-class-rep-invariants
def ideleClassRepInvariantsEquivFixedField (U : OpenSubgroup G_K) :
    classInv (Rep.res (U : Subgroup G_K).subtype (ideleClassRep K)) ≃+
      Additive (IsGlobalField.IdeleClassGroup (fixedField (U : Subgroup G_K))) :=
  letI := fixedFieldAlgebra K (openNormalCore_le K U)
  haveI := finiteDimensional_fixedField K U
  haveI : FiniteDimensional (fixedField (U : Subgroup G_K))
      (fixedField ((openNormalCore K U : OpenNormalSubgroup G_K) : Subgroup G_K)) :=
    FiniteDimensional.right K _ _
  (AddEquiv.ofBijective
    ({ toFun := fun x => ⟨Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
          (OrderDual.toDual (openNormalCore K U))
          (Additive.ofMul (IsGlobalField.IdeleClassGroup.map (fixedField (U : Subgroup G_K))
            (fixedField ((openNormalCore K U : OpenNormalSubgroup G_K) : Subgroup G_K)) x.toMul)),
          sorry⟩
       map_zero' := sorry
       map_add' := sorry } :
      Additive (IsGlobalField.IdeleClassGroup (fixedField (U : Subgroup G_K))) →+
        classInv (Rep.res (U : Subgroup G_K).subtype (ideleClassRep K)))
    sorry).symm

end SeparableClosure
