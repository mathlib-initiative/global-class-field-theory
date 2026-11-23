/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Galois.AbsoluteGalois
public import GlobalClassFieldTheory.IdeleCohomology.GaloisAction
public import LocalClassFieldTheory.Foundations.Layers

import Mathlib.RepresentationTheory.Stabilizer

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

* `SeparableClosure.ideleClassRep_ρ_apply_of`: `σ ∈ G_K` acts on the image of the `U`-layer as
  `σ|_{F_U}`.
* `SeparableClosure.ideleClassLayerAction_eq_id_of_mem`: `σ ∈ U` acts trivially on the `U`-layer.
* `SeparableClosure.isDiscrete_ideleClassRep`: `C` is a discrete `G_K`-module.

## Implementation notes

This file formalises the nodes `def:idele-class-rep`, `thm:idele-class-rep-discrete` and
`thm:idele-class-rep-invariants` of blueprint chapter `chap:formation-module`
(`rem:lean-conventions`, item 7). The colimit is Mathlib's `Module.DirectLimit` over
`(OpenNormalSubgroup Gal(Kˢᵉᵖ/K))ᵒᵈ`; the representation is the colimit of the layer actions
(`Module.DirectLimit.map`): they commute with the transition maps
(`SeparableClosure.ideleClassLayerAction_comp_ideleClassTransition`, from the equivariance
`IsGlobalField.IdeleClassGroup.smul_map_eq_map_smul`), and `1` and products act as they should on
every layer (`SeparableClosure.ideleClassLayerAction_one`,
`SeparableClosure.ideleClassLayerAction_mul`: restriction `G_K → Gal(F_U/K)` is a group
homomorphism), so `Module.DirectLimit.map_id` and `Module.DirectLimit.map_comp` give the action
axioms.
Discreteness: every element of `C` is the image of an element `x` of some `U`-layer
(`Module.DirectLimit.exists_of`), and `σ ∈ U` fixes `F_U` pointwise, hence acts trivially on `x`;
so the stabiliser (Mathlib's `Representation.stabilizer`, a subgroup) contains the open subgroup `U`
and is open (`Subgroup.isOpen_mono`). The action on `of U x` is rewritten with
`SeparableClosure.ideleClassRep_ρ_apply_of`, never with `Module.DirectLimit` lemmas: the carrier of
`Rep.of` carries `AddCommGroup.toIntModule`, not `Module.DirectLimit.module`.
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

/-- For an open normal `U ⊴ G_K`, the fixed field `F_U` is finite over `K` (local-cft's
`SeparableClosure.finiteDimensional_fixedField` for `U` as an open subgroup). -/
-- blueprint: def:idele-class-rep
instance finiteDimensional_fixedField_openNormal (U : OpenNormalSubgroup G_K) :
    FiniteDimensional K (fixedField (U : Subgroup G_K)) :=
  finiteDimensional_fixedField K U.toOpenSubgroup

/-- For an open normal `U ⊴ G_K`, the fixed field `F_U` is a global field
(`SeparableClosure.isGlobalField_fixedField` for `U` as an open subgroup). (NSW VIII §1.) -/
-- blueprint: def:idele-class-rep
instance isGlobalField_fixedField_openNormal (U : OpenNormalSubgroup G_K) :
    IsGlobalField (fixedField (U : Subgroup G_K)) :=
  isGlobalField_fixedField K U.toOpenSubgroup

/-- The open normal core of an open subgroup `V ≤ G_K`: an open normal subgroup contained in `V`. -/
-- blueprint: def:idele-class-rep
def openNormalCore (V : OpenSubgroup G_K) : OpenNormalSubgroup G_K :=
  haveI : (V : Subgroup G_K).FiniteIndex := V.finiteIndex_of_finite_quotient
  { toSubgroup := (V : Subgroup G_K).normalCore
    isOpen' := Subgroup.isOpen_of_isClosed_of_finiteIndex _
      ((V : Subgroup G_K).normalCore_isClosed V.isClosed) }

omit [IsGlobalField K] in
/-- The open normal core of an open subgroup `V ≤ G_K` is contained in `V`. -/
-- blueprint: def:idele-class-rep
theorem openNormalCore_le (V : OpenSubgroup G_K) :
    ((openNormalCore K V : OpenNormalSubgroup G_K) : Subgroup G_K) ≤ V :=
  Subgroup.normalCore_le _

/-- The whole group `G_K` as an open normal subgroup (its fixed field is `K`). -/
-- blueprint: def:idele-class-rep
def topOpenNormal : OpenNormalSubgroup G_K where
  toOpenSubgroup := ⊤
  isNormal' := ⟨fun _ _ _ => Set.mem_univ _⟩

/-- The `U`-layer `C_{F_U}` (written additively) of the idèle class module. -/
-- blueprint: def:idele-class-rep
abbrev ideleClassLayer (U : (OpenNormalSubgroup G_K)ᵒᵈ) : Type :=
  Additive (IsGlobalField.IdeleClassGroup
    (fixedField ((OrderDual.ofDual U : OpenNormalSubgroup G_K) : Subgroup G_K)))

/-- The transition map `C_{F_U} → C_{F_V}` for `V ⊆ U`, induced by the inclusion `F_U ⊆ F_V`. -/
-- blueprint: def:idele-class-rep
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
-- blueprint: def:idele-class-rep
def ideleClassLayerAction (σ : G_K) (U : (OpenNormalSubgroup G_K)ᵒᵈ) :
    ideleClassLayer K U →ₗ[ℤ] ideleClassLayer K U :=
  haveI := isGalois_fixedField K (OrderDual.ofDual U)
  let F := fixedField ((OrderDual.ofDual U : OpenNormalSubgroup G_K) : Subgroup G_K)
  (MulDistribMulAction.toMonoidHom (IsGlobalField.IdeleClassGroup F)
    (AlgEquiv.restrictNormal σ F)).toAdditive.toIntLinearMap

/-- The layer actions commute with the transition maps: for `V ⊆ U` open normal and `σ ∈ G_K`,
`σ|_{F_V} (map x) = map (σ|_{F_U} x)` for `x ∈ C_{F_U}`, because `σ|_{F_V}` and `σ|_{F_U}` are
compatible along `F_U ⊆ F_V` (both are `σ` on `F_U ⊆ Kˢᵉᵖ`, Mathlib's
`AlgEquiv.restrictNormal_apply`; `IsGlobalField.IdeleClassGroup.smul_map_eq_map_smul`). This is the
compatibility that lets the layer actions pass to the colimit. (NSW VIII §1, implicit in
"`C = lim→ C_K` is a `G_k`-module".) -/
-- blueprint: def:idele-class-rep
theorem ideleClassLayerAction_comp_ideleClassTransition (σ : G_K)
    (U V : (OpenNormalSubgroup G_K)ᵒᵈ) (h : U ≤ V) :
    ideleClassLayerAction K σ V ∘ₗ ideleClassTransition K U V h =
      ideleClassTransition K U V h ∘ₗ ideleClassLayerAction K σ U := by
  have := isGalois_fixedField K (OrderDual.ofDual U)
  have := isGalois_fixedField K (OrderDual.ofDual V)
  let := fixedFieldAlgebra K (show ((OrderDual.ofDual V : OpenNormalSubgroup G_K) :
    Subgroup G_K) ≤ (OrderDual.ofDual U : OpenNormalSubgroup G_K) from h)
  have : FiniteDimensional
      (fixedField ((OrderDual.ofDual U : OpenNormalSubgroup G_K) : Subgroup G_K))
      (fixedField ((OrderDual.ofDual V : OpenNormalSubgroup G_K) : Subgroup G_K)) :=
    FiniteDimensional.right K _ _
  refine LinearMap.ext fun x => congrArg Additive.ofMul ?_
  exact IsGlobalField.IdeleClassGroup.smul_map_eq_map_smul
    (fun a => Subtype.ext ((AlgEquiv.restrictNormal_apply _ σ _).trans
      (AlgEquiv.restrictNormal_apply _ σ a).symm)) x.toMul

/-- `1 ∈ G_K` acts trivially on every layer: `1|_{F_U} = 1` (Mathlib's
`AlgEquiv.restrictNormalHom` is a group homomorphism). (NSW VIII §1, implicit.) -/
-- blueprint: def:idele-class-rep
theorem ideleClassLayerAction_one (U : (OpenNormalSubgroup G_K)ᵒᵈ) :
    ideleClassLayerAction K 1 U = LinearMap.id := by
  have := isGalois_fixedField K (OrderDual.ofDual U)
  have h : AlgEquiv.restrictNormal (1 : G_K)
      (fixedField ((OrderDual.ofDual U : OpenNormalSubgroup G_K) : Subgroup G_K)) = 1 :=
    map_one (AlgEquiv.restrictNormalHom _)
  refine LinearMap.ext fun x => ?_
  simp [ideleClassLayerAction, h]

/-- The layer actions compose: `(στ)|_{F_U} = σ|_{F_U} τ|_{F_U}` (Mathlib's
`AlgEquiv.restrictNormalHom` is a group homomorphism). (NSW VIII §1, implicit.) -/
-- blueprint: def:idele-class-rep
theorem ideleClassLayerAction_mul (σ τ : G_K) (U : (OpenNormalSubgroup G_K)ᵒᵈ) :
    ideleClassLayerAction K (σ * τ) U =
      ideleClassLayerAction K σ U ∘ₗ ideleClassLayerAction K τ U := by
  have := isGalois_fixedField K (OrderDual.ofDual U)
  have h : AlgEquiv.restrictNormal (σ * τ)
      (fixedField ((OrderDual.ofDual U : OpenNormalSubgroup G_K) : Subgroup G_K)) =
        AlgEquiv.restrictNormal σ _ * AlgEquiv.restrictNormal τ _ :=
    map_mul (AlgEquiv.restrictNormalHom _) σ τ
  refine LinearMap.ext fun x => ?_
  simp [ideleClassLayerAction, h, mul_smul]

open Classical in
/-- **The idèle class module of `Kˢᵉᵖ`**: `C = lim→_U C_{F_U}`, the directed colimit over the open
normal subgroups `U ⊴ G_K` (ordered by reverse inclusion) of the idèle class groups of the fixed
fields along the transition maps, `G_K` acting on the `U`-layer through `Gal(F_U/K)`. (NSW VIII §1:
`C = I / k̄ˣ = lim→ C_K`.) -/
-- blueprint: def:idele-class-rep
def ideleClassRep : Rep ℤ G_K :=
  Rep.of (X := Module.DirectLimit (ideleClassLayer K) (ideleClassTransition K))
    { toFun := fun σ => Module.DirectLimit.map (ideleClassLayerAction K σ)
        (ideleClassLayerAction_comp_ideleClassTransition K σ)
      map_one' := by
        simp only [funext (ideleClassLayerAction_one K)]
        exact Module.DirectLimit.map_id
      map_mul' := fun σ τ => by
        simp only [funext (ideleClassLayerAction_mul K σ τ)]
        exact (Module.DirectLimit.map_comp _ _ _ _).symm }

open Classical in
/-- `σ ∈ G_K` acts on the image in `C` of an element `x` of the `U`-layer `C_{F_U}` as `σ|_{F_U}`
on `x` (`Module.DirectLimit.map_apply_of`). -/
-- blueprint: def:idele-class-rep
@[simp]
theorem ideleClassRep_ρ_apply_of (σ : G_K) (U : (OpenNormalSubgroup G_K)ᵒᵈ)
    (x : ideleClassLayer K U) :
    (ideleClassRep K).ρ σ
        (Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K) U x) =
      Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K) U
        (ideleClassLayerAction K σ U x) :=
  Module.DirectLimit.map_apply_of _ (ideleClassLayerAction_comp_ideleClassTransition K σ) x

/-- An element `σ` of an open normal `U ⊴ G_K` acts trivially on the `U`-layer `C_{F_U}`: it fixes
`F_U` pointwise (Mathlib's `IntermediateField.mem_fixedField_iff`), so `σ|_{F_U} = 1`
(`AlgEquiv.restrictNormal_apply`). This is the half of "`G_K` acts on the `U`-layer through
`G_K/U ≃ Gal(F_U/K)`" that discreteness needs. (NSW VIII §1, implicit in "`I` is a discrete
`G_k`-module".) -/
-- blueprint: thm:idele-class-rep-discrete
theorem ideleClassLayerAction_eq_id_of_mem {σ : G_K} {U : (OpenNormalSubgroup G_K)ᵒᵈ}
    (hσ : σ ∈ ((OrderDual.ofDual U : OpenNormalSubgroup G_K) : Subgroup G_K)) :
    ideleClassLayerAction K σ U = LinearMap.id := by
  have := isGalois_fixedField K (OrderDual.ofDual U)
  have h : AlgEquiv.restrictNormal σ
      (fixedField ((OrderDual.ofDual U : OpenNormalSubgroup G_K) : Subgroup G_K)) = 1 :=
    AlgEquiv.ext fun x => Subtype.ext ((AlgEquiv.restrictNormal_apply _ σ x).trans
      ((mem_fixedField_iff _ _).1 x.property σ hσ))
  refine LinearMap.ext fun x => ?_
  simp [ideleClassLayerAction, h]

/-- `C` is a discrete `G_K`-module: an element of the `U`-layer is fixed by the open subgroup `U`
(`SeparableClosure.ideleClassLayerAction_eq_id_of_mem`), so its stabiliser, a subgroup of `G_K`
(Mathlib's `Representation.stabilizer`), contains `U` and is open. Every element of `C` comes from
some layer (`Module.DirectLimit.exists_of`). (NSW VIII §1: "`I` is a discrete `G_k`-module".) -/
-- blueprint: thm:idele-class-rep-discrete
theorem isDiscrete_ideleClassRep : ContinuousCohomology.IsDiscrete (ideleClassRep K) := by
  classical
  refine (ContinuousCohomology.isDiscrete_iff _).2 fun a => ?_
  obtain ⟨U, x, rfl⟩ := Module.DirectLimit.exists_of (G := ideleClassLayer K)
    (f := ideleClassTransition K) a
  refine Subgroup.isOpen_mono (H₂ := (ideleClassRep K).ρ.stabilizer _)
    (fun σ hσ => Representation.mem_stabilizer.2 ?_) (OrderDual.ofDual U).isOpen
  rw [ideleClassRep_ρ_apply_of, ideleClassLayerAction_eq_id_of_mem K hσ, LinearMap.id_apply]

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
