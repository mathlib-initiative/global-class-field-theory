/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Galois.AbsoluteGalois
public import GlobalClassFieldTheory.IdeleCohomology.GaloisAction
public import LocalClassFieldTheory.Foundations.Layers

import GlobalClassFieldTheory.IdeleCohomology.BaseChange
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
* `SeparableClosure.directedSystem_ideleClassTransition`, `Module.DirectLimit.of_injective`: the
  layers form a directed system along injective transition maps
  (`SeparableClosure.ideleClassTransition_injective`,
  `SeparableClosure.ideleClassTransition_ideleClassTransition`), so each layer embeds in `C`.
* `SeparableClosure.ideleClassLayerAction_eq_id_of_mem`: `σ ∈ U` acts trivially on the `U`-layer.
* `SeparableClosure.isDiscrete_ideleClassRep`: `C` is a discrete `G_K`-module.
* `IsGlobalField.IdeleClassGroup.exists_map_eq_of_forall_smul_eq_of_isScalarTower`: Galois descent
  of idèle classes along an intermediate field `K ⊆ F ⊆ L`, the form of `C_L^{Gal(L/F)} = C_F`
  used on the layers.
* `SeparableClosure.exists_of_topOpenNormal_eq`, `SeparableClosure.exists_of_openNormalCore_eq`:
  every `G_K`-invariant (resp. `U`-invariant) element of `C` comes from `C_K` (resp. `C_{F_U}`).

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
Invariants: `C_K → C` (resp. `C_{F_U} → C`) is the transition map into the layer of `G_K` (resp.
of the open normal core `W` of `U`). It lands in the invariants (`IdeleClassGroup.smul_map`, resp.
`SeparableClosure.ideleClassLayerAction_map_of_mem`) and is injective, the layers embedding in `C`.
An invariant element comes from a layer `V` (below `W`, the open normal subgroups being directed),
where it is fixed by the restrictions to `F_V` of the elements of `G_K` (resp. `U`); every element
of `Gal(F_V/K)` is such a restriction (Mathlib's `AlgEquiv.restrictNormalHom_surjective`), the lift
of one fixing `F_U` lying in `U` by the Galois correspondence for closed subgroups, so Galois
descent for `F_V / K` (resp. `F_V / F_U`, through the base change
`IdeleClassGroup.restrictScalars_smul` of `GlobalClassFieldTheory.IdeleCohomology.BaseChange`, a
proof-only import) applies. The helper statements carry their instances
(`SeparableClosure.isScalarTower_fixedField`,
`SeparableClosure.isScalarTower_fixedField_fixedField`,
`SeparableClosure.finiteDimensional_fixedField_of_le`, the `IsDirectedOrder` instance): elaborated
in place, `Module (fixedField U) (fixedField V)` sends instance search through the
intermediate-field `Module` instances before `Algebra.toModule`, at a cost of tens of thousands of
heartbeats each time.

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

omit [IsGlobalField K] in
/-- The open normal subgroups of `G_K`, ordered by reverse inclusion, are directed: `U ∩ V` lies in
both. (Instance search can reach this through `OrderDual.isDirected_le` and the lattice
`OpenNormalSubgroup.instLatticeOfSeparatelyContinuousMul`, but with the imports of this file it
exhausts the default synthesis budget first; this is the direct instance, used by
`Module.DirectLimit.exists_of` and `Module.DirectLimit.of_injective` on `C`.) -/
-- blueprint: def:idele-class-rep
instance isDirectedOrder_openNormalSubgroup : IsDirectedOrder (OpenNormalSubgroup G_K)ᵒᵈ :=
  ⟨fun U V => ⟨U ⊔ V, le_sup_left, le_sup_right⟩⟩

omit [IsGlobalField K] in
/-- For subgroups `V ≤ U` of `G_K`, the fixed fields form a tower `K ⊆ F_U ⊆ F_V`
(`SeparableClosure.fixedFieldAlgebra`: all the algebra maps are inclusions into `Kˢᵉᵖ`). -/
-- blueprint: def:idele-class-rep
theorem isScalarTower_fixedField {U V : Subgroup G_K} (h : V ≤ U) :
    letI := fixedFieldAlgebra K h
    IsScalarTower K (fixedField U) (fixedField V) :=
  letI := fixedFieldAlgebra K h
  IsScalarTower.of_algebraMap_eq fun _ => rfl

omit [IsGlobalField K] in
/-- For subgroups `W ≤ V ≤ U` of `G_K`, the fixed fields form a tower `F_U ⊆ F_V ⊆ F_W`
(`SeparableClosure.fixedFieldAlgebra`). -/
-- blueprint: def:idele-class-rep
theorem isScalarTower_fixedField_fixedField {U V W : Subgroup G_K} (hVU : V ≤ U) (hWV : W ≤ V) :
    letI := fixedFieldAlgebra K hVU
    letI := fixedFieldAlgebra K hWV
    letI := fixedFieldAlgebra K (hWV.trans hVU)
    IsScalarTower (fixedField U) (fixedField V) (fixedField W) :=
  letI := fixedFieldAlgebra K hVU
  letI := fixedFieldAlgebra K hWV
  letI := fixedFieldAlgebra K (hWV.trans hVU)
  IsScalarTower.of_algebraMap_eq fun _ => rfl

omit [IsGlobalField K] in
/-- For a subgroup `U` and an open subgroup `V ≤ U` of `G_K`, `F_V / F_U` is finite, as `F_V / K`
is (`SeparableClosure.finiteDimensional_fixedField`). -/
-- blueprint: def:idele-class-rep
theorem finiteDimensional_fixedField_of_le {U : Subgroup G_K} (V : OpenSubgroup G_K)
    (h : (V : Subgroup G_K) ≤ U) :
    letI := fixedFieldAlgebra K h
    FiniteDimensional (fixedField U) (fixedField (V : Subgroup G_K)) :=
  letI := fixedFieldAlgebra K h
  haveI := isScalarTower_fixedField K h
  haveI := finiteDimensional_fixedField K V
  FiniteDimensional.right K _ _

/-- The transition maps `C_{F_U} → C_{F_V}` of `C` are injective
(`IsGlobalField.IdeleClassGroup.map_injective`). (NSW VIII §1: `C = lim→ C_K` along injections.) -/
-- blueprint: def:idele-class-rep
theorem ideleClassTransition_injective (U V : (OpenNormalSubgroup G_K)ᵒᵈ) (h : U ≤ V) :
    Function.Injective (ideleClassTransition K U V h) := by
  have h' : ((OrderDual.ofDual V : OpenNormalSubgroup G_K) : Subgroup G_K) ≤
      (OrderDual.ofDual U : OpenNormalSubgroup G_K) := h
  let := fixedFieldAlgebra K h'
  have := finiteDimensional_fixedField_of_le K (OrderDual.ofDual V).toOpenSubgroup h'
  exact fun x y hxy => Additive.toMul.injective
    (IsGlobalField.IdeleClassGroup.map_injective _ _ (congrArg Additive.toMul hxy))

/-- The transition maps of `C` compose: `C_{F_U} → C_{F_V} → C_{F_W}` is `C_{F_U} → C_{F_W}`
(`IsGlobalField.IdeleClassGroup.map_comp` for the tower of fixed fields). (NSW VIII §1: the
`C_K` form a direct system.) -/
-- blueprint: def:idele-class-rep
theorem ideleClassTransition_ideleClassTransition (U V W : (OpenNormalSubgroup G_K)ᵒᵈ)
    (hUV : U ≤ V) (hVW : V ≤ W) (x : ideleClassLayer K U) :
    ideleClassTransition K V W hVW (ideleClassTransition K U V hUV x) =
      ideleClassTransition K U W (hUV.trans hVW) x := by
  have h₁ : ((OrderDual.ofDual V : OpenNormalSubgroup G_K) : Subgroup G_K) ≤
      (OrderDual.ofDual U : OpenNormalSubgroup G_K) := hUV
  have h₂ : ((OrderDual.ofDual W : OpenNormalSubgroup G_K) : Subgroup G_K) ≤
      (OrderDual.ofDual V : OpenNormalSubgroup G_K) := hVW
  let := fixedFieldAlgebra K h₁
  let := fixedFieldAlgebra K h₂
  let := fixedFieldAlgebra K (h₂.trans h₁)
  have := isScalarTower_fixedField_fixedField K h₁ h₂
  have := finiteDimensional_fixedField_of_le K (OrderDual.ofDual V).toOpenSubgroup h₁
  have := finiteDimensional_fixedField_of_le K (OrderDual.ofDual W).toOpenSubgroup h₂
  have := finiteDimensional_fixedField_of_le K (OrderDual.ofDual W).toOpenSubgroup (h₂.trans h₁)
  exact congrArg Additive.ofMul
    (DFunLike.congr_fun (IsGlobalField.IdeleClassGroup.map_comp _ _) x.toMul)

/-- The idèle class groups `C_{F_U}` of the fixed fields of the open normal subgroups of `G_K`
form a directed system along the transition maps: `C_{F_U} → C_{F_U}` is the identity (it is
injective and idempotent, `SeparableClosure.ideleClassTransition_injective`), and the transition
maps compose (`SeparableClosure.ideleClassTransition_ideleClassTransition`). (NSW VIII §1.) -/
-- blueprint: def:idele-class-rep
instance directedSystem_ideleClassTransition :
    DirectedSystem (ideleClassLayer K) fun U V h => ideleClassTransition K U V h where
  map_self U x := ideleClassTransition_injective K U U le_rfl
    (ideleClassTransition_ideleClassTransition K U U U le_rfl le_rfl x)
  map_map _ _ _ hij hjk x := ideleClassTransition_ideleClassTransition K _ _ _ hij hjk x

/-- If the maps of a directed system of modules are injective, so are the canonical maps to its
direct limit: two elements of the `i`-th module identified in the limit are identified at some
later stage (`Module.DirectLimit.exists_eq_of_of_eq`). (Not in NSW; the module analogue of
Mathlib's `Ring.DirectLimit.of_injective`.) -/
-- blueprint: def:idele-class-rep
theorem _root_.Module.DirectLimit.of_injective {R ι : Type*} [Semiring R] [Preorder ι]
    {G : ι → Type*} [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
    {f : ∀ i j, i ≤ j → G i →ₗ[R] G j} [DecidableEq ι] [IsDirectedOrder ι]
    [DirectedSystem G (f · · ·)] (hf : ∀ i j hij, Function.Injective (f i j hij)) (i : ι) :
    Function.Injective (Module.DirectLimit.of R ι G f i) := fun _ _ h =>
  have ⟨_, _, h⟩ := Module.DirectLimit.exists_eq_of_of_eq h
  hf _ _ _ h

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

variable {K} in
omit [IsGlobalField K] in
/-- **Galois descent for idèle classes along an intermediate field.** For `K ⊆ F ⊆ L` with `L / K`
finite Galois, an idèle class `c` of `L` fixed by every `σ ∈ Gal(L/K)` that fixes `F` pointwise
comes from `C_F`: `C_L^{Gal(L/F)} = C_F`
(`IsGlobalField.IdeleClassGroup.exists_map_eq_of_forall_smul_eq` for the Galois extension `L / F`),
where `τ ∈ Gal(L/F)` acts on `C_L` as its image in `Gal(L/K)`
(`IsGlobalField.IdeleClassGroup.restrictScalars_smul`), which fixes `F`. (NSW VIII §1:
`C_K = C^{G_K}`; the form of `thm:idele-class-quotient-invariants` for a field `F` given with an
algebra map rather than as a fixed field.) -/
-- blueprint: thm:idele-class-rep-invariants
theorem _root_.IsGlobalField.IdeleClassGroup.exists_map_eq_of_forall_smul_eq_of_isScalarTower
    {F L : Type} [Field F] [Field L] [Algebra K F] [Algebra K L] [Algebra F L]
    [IsScalarTower K F L] [IsGlobalField F] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] {c : IsGlobalField.IdeleClassGroup L}
    (hc : ∀ σ : Gal(L/K), (∀ a : F, σ (algebraMap F L a) = algebraMap F L a) → σ • c = c) :
    haveI := FiniteDimensional.right K F L
    ∃ x : IsGlobalField.IdeleClassGroup F, IsGlobalField.IdeleClassGroup.map F L x = c := by
  have := FiniteDimensional.right K F L
  have := IsGalois.tower_top_of_isGalois K F L
  exact IsGlobalField.IdeleClassGroup.exists_map_eq_of_forall_smul_eq fun τ =>
    (IsGlobalField.IdeleClassGroup.restrictScalars_smul K τ c).symm.trans (hc _ τ.commutes)

/-- **Descent on a layer.** An element `y` of the `V`-layer `C_{F_V}` fixed by the action of every
`σ ∈ G_K` comes from `C_K`: every `τ ∈ Gal(F_V/K)` is the restriction of some `σ ∈ G_K` (Mathlib's
`AlgEquiv.restrictNormalHom_surjective`), so `y` is `Gal(F_V/K)`-invariant, and
`C_{F_V}^{Gal(F_V/K)} = C_K` (`IsGlobalField.IdeleClassGroup.exists_map_eq_of_forall_smul_eq`).
(NSW VIII §1: `C_K = C^{G_K}`.) -/
-- blueprint: thm:idele-class-rep-invariants
theorem exists_map_eq_of_forall_ideleClassLayerAction_eq (V : (OpenNormalSubgroup G_K)ᵒᵈ)
    (y : ideleClassLayer K V) (hy : ∀ σ : G_K, ideleClassLayerAction K σ V y = y) :
    ∃ x : IsGlobalField.IdeleClassGroup K, IsGlobalField.IdeleClassGroup.map K
      (fixedField ((OrderDual.ofDual V : OpenNormalSubgroup G_K) : Subgroup G_K)) x = y.toMul := by
  have := isGalois_fixedField K (OrderDual.ofDual V)
  refine IsGlobalField.IdeleClassGroup.exists_map_eq_of_forall_smul_eq fun τ => ?_
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (SeparableClosure K) τ
  exact congrArg Additive.toMul (hy σ)

/-- **Descent on a layer, relative form.** For an open subgroup `U` and an open normal `V ≤ U` of
`G_K`, an element `y` of the `V`-layer `C_{F_V}` fixed by the action of every `σ ∈ U` comes from
`C_{F_U}`. A `τ ∈ Gal(F_V/K)` fixing `F_U` is the restriction of some `σ ∈ G_K`
(`AlgEquiv.restrictNormalHom_surjective`), which fixes `F_U`, hence lies in `U` (Galois
correspondence for closed subgroups, Mathlib's `InfiniteGalois.fixingSubgroup_fixedField`), so
`τ y = y`; conclude by Galois descent along `F_U ⊆ F_V`
(`IsGlobalField.IdeleClassGroup.exists_map_eq_of_forall_smul_eq_of_isScalarTower`).
(NSW VIII §1: `C_K = C^{G_K}` for the finite separable extensions `K` of the base.) -/
-- blueprint: thm:idele-class-rep-invariants
theorem exists_map_eq_of_forall_mem_ideleClassLayerAction_eq (U : OpenSubgroup G_K)
    (V : (OpenNormalSubgroup G_K)ᵒᵈ)
    (hVU : ((OrderDual.ofDual V : OpenNormalSubgroup G_K) : Subgroup G_K) ≤ U)
    (y : ideleClassLayer K V)
    (hy : ∀ σ ∈ (U : Subgroup G_K), ideleClassLayerAction K σ V y = y) :
    letI := fixedFieldAlgebra K hVU
    haveI := finiteDimensional_fixedField_of_le K (OrderDual.ofDual V).toOpenSubgroup hVU
    ∃ x : IsGlobalField.IdeleClassGroup (fixedField (U : Subgroup G_K)),
      IsGlobalField.IdeleClassGroup.map _ _ x = y.toMul := by
  let := fixedFieldAlgebra K hVU
  have := isScalarTower_fixedField K hVU
  have := isGalois_fixedField K (OrderDual.ofDual V)
  refine IsGlobalField.IdeleClassGroup.exists_map_eq_of_forall_smul_eq_of_isScalarTower (K := K)
    fun τ hτ => ?_
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (SeparableClosure K) τ
  -- `σ` fixes `F_U`, so it lies in `U`
  refine congrArg Additive.toMul (hy σ ((InfiniteGalois.fixingSubgroup_fixedField
    ⟨(U : Subgroup G_K), U.isClosed⟩).le ((IntermediateField.mem_fixingSubgroup_iff _ _).2
      fun a ha => ?_)))
  exact (AlgEquiv.restrictNormalHom_apply _ σ _).symm.trans (congrArg Subtype.val (hτ ⟨a, ha⟩))

/-- For an open subgroup `U` and an open normal `V ≤ U` of `G_K`, every `σ ∈ U` fixes the image of
`C_{F_U}` in the `V`-layer: `σ|_{F_V}` is compatible with the identity of `F_U`
(`IsGlobalField.IdeleClassGroup.smul_map_eq_map_smul` with `τ = 1`). (NSW VIII §1:
`C_K ⊆ C^{G_K}`.) -/
-- blueprint: thm:idele-class-rep-invariants
theorem ideleClassLayerAction_map_of_mem (U : OpenSubgroup G_K) (V : (OpenNormalSubgroup G_K)ᵒᵈ)
    (hVU : ((OrderDual.ofDual V : OpenNormalSubgroup G_K) : Subgroup G_K) ≤ U) {σ : G_K}
    (hσ : σ ∈ (U : Subgroup G_K))
    (x : IsGlobalField.IdeleClassGroup (fixedField (U : Subgroup G_K))) :
    letI := fixedFieldAlgebra K hVU
    haveI := finiteDimensional_fixedField_of_le K (OrderDual.ofDual V).toOpenSubgroup hVU
    ideleClassLayerAction K σ V (Additive.ofMul (IsGlobalField.IdeleClassGroup.map _ _ x)) =
      Additive.ofMul (IsGlobalField.IdeleClassGroup.map _ _ x) := by
  let := fixedFieldAlgebra K hVU
  have := finiteDimensional_fixedField_of_le K (OrderDual.ofDual V).toOpenSubgroup hVU
  have := isGalois_fixedField K (OrderDual.ofDual V)
  refine congrArg Additive.ofMul ((IsGlobalField.IdeleClassGroup.smul_map_eq_map_smul
    (τ := (1 : Gal(fixedField (U : Subgroup G_K) / fixedField (U : Subgroup G_K))))
    (fun a => Subtype.ext ?_) x).trans (congrArg _ (@one_smul _ _ _
      (IsGlobalField.IdeleClassGroup.instMulDistribMulAction _ _).toMulAction x)))
  exact (AlgEquiv.restrictNormal_apply _ σ _).trans ((mem_fixedField_iff _ _).1 a.property σ hσ)

open Classical in
/-- Every `G_K`-invariant element `c` of `C` is the image of an idèle class of `K` through the
layer of `G_K`: `c` comes from some layer `V` (`Module.DirectLimit.exists_of`), where it is fixed
by the layer actions (`SeparableClosure.ideleClassRep_ρ_apply_of`; the layer embeds in `C`,
`Module.DirectLimit.of_injective`), hence comes from `C_K`
(`SeparableClosure.exists_map_eq_of_forall_ideleClassLayerAction_eq`); and `C_K → C_{F_{G_K}} →
C_{F_V}` is `C_K → C_{F_V}` (`IsGlobalField.IdeleClassGroup.map_comp`). (NSW VIII §1:
`C^{G_K} ⊆ C_K`.) -/
-- blueprint: thm:idele-class-rep-invariants
theorem exists_of_topOpenNormal_eq (c : (ideleClassRep K).V)
    (hc : ∀ σ : G_K, (ideleClassRep K).ρ σ c = c) :
    ∃ x : IsGlobalField.IdeleClassGroup K,
      Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
          (OrderDual.toDual (topOpenNormal K)) (Additive.ofMul (IsGlobalField.IdeleClassGroup.map K
            (fixedField ((topOpenNormal K : OpenNormalSubgroup G_K) : Subgroup G_K)) x)) = c := by
  have hex := Module.DirectLimit.exists_of (R := ℤ) (ι := (OpenNormalSubgroup G_K)ᵒᵈ)
    (G := ideleClassLayer K) (f := ideleClassTransition K) c
  refine hex.elim fun V h => h.elim fun y hy => ?_
  have hx := exists_map_eq_of_forall_ideleClassLayerAction_eq K V y fun σ =>
    Module.DirectLimit.of_injective (ideleClassTransition_injective K) V
      ((ideleClassRep_ρ_apply_of K σ V y).symm.trans ((congrArg _ hy).trans ((hc σ).trans hy.symm)))
  refine hx.elim fun x hx => ⟨x, ?_⟩
  have h : ((OrderDual.ofDual V : OpenNormalSubgroup G_K) : Subgroup G_K) ≤
      (topOpenNormal K : OpenNormalSubgroup G_K) := fun _ _ => trivial
  let := fixedFieldAlgebra K h
  have := isScalarTower_fixedField K h
  have := finiteDimensional_fixedField_of_le K (OrderDual.ofDual V).toOpenSubgroup h
  exact (Module.DirectLimit.of_f (hij := OrderDual.toDual_le.2 fun _ _ => trivial)).symm.trans
    ((congrArg _ (congrArg Additive.ofMul ((DFunLike.congr_fun
      (IsGlobalField.IdeleClassGroup.map_comp K
        (fixedField ((topOpenNormal K : OpenNormalSubgroup G_K) : Subgroup G_K))
        (M := fixedField ((OrderDual.ofDual V : OpenNormalSubgroup G_K) : Subgroup G_K))) x).trans
      hx))).trans hy)

open Classical in
/-- For an open subgroup `U ≤ G_K` with open normal core `W`, every `U`-invariant element `c` of
`C` is the image of an idèle class of `F_U` through the layer of `W`: `c` comes from some layer
`V ≤ W` (`Module.DirectLimit.exists_of`, the open normal subgroups being directed), where it is
fixed by the actions of the `σ ∈ U` (the layer embeds in `C`, `Module.DirectLimit.of_injective`),
hence comes from `C_{F_U}`
(`SeparableClosure.exists_map_eq_of_forall_mem_ideleClassLayerAction_eq`); and
`C_{F_U} → C_{F_W} → C_{F_V}` is `C_{F_U} → C_{F_V}` (`IsGlobalField.IdeleClassGroup.map_comp`).
(NSW VIII §1: `C^U ⊆ C_{F_U}`.) -/
-- blueprint: thm:idele-class-rep-invariants
theorem exists_of_openNormalCore_eq (U : OpenSubgroup G_K) (c : (ideleClassRep K).V)
    (hc : ∀ σ ∈ (U : Subgroup G_K), (ideleClassRep K).ρ σ c = c) :
    letI := fixedFieldAlgebra K (openNormalCore_le K U)
    haveI := finiteDimensional_fixedField_of_le K (openNormalCore K U).toOpenSubgroup
      (openNormalCore_le K U)
    ∃ x : IsGlobalField.IdeleClassGroup (fixedField (U : Subgroup G_K)),
      Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
          (OrderDual.toDual (openNormalCore K U))
          (Additive.ofMul (IsGlobalField.IdeleClassGroup.map (fixedField (U : Subgroup G_K))
            (fixedField ((openNormalCore K U : OpenNormalSubgroup G_K) : Subgroup G_K)) x)) =
        c := by
  -- `c` comes from a layer `V` below the open normal core `W` of `U`
  have hex := Module.DirectLimit.exists_of (R := ℤ) (ι := (OpenNormalSubgroup G_K)ᵒᵈ)
    (G := ideleClassLayer K) (f := ideleClassTransition K) c
  refine hex.elim fun V₀ h => h.elim fun y₀ hy₀ => ?_
  refine (directed_of (· ≤ ·) V₀ (OrderDual.toDual (openNormalCore K U))).elim fun V h => ?_
  have hy : Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K) V
      (ideleClassTransition K V₀ V h.1 y₀) = c := Module.DirectLimit.of_f.trans hy₀
  have h₁ : ((openNormalCore K U : OpenNormalSubgroup G_K) : Subgroup G_K) ≤ U :=
    openNormalCore_le K U
  have h₂ : ((OrderDual.ofDual V : OpenNormalSubgroup G_K) : Subgroup G_K) ≤
      (openNormalCore K U : OpenNormalSubgroup G_K) := fun _ hg => OrderDual.toDual_le.1 h.2 hg
  have hx := exists_map_eq_of_forall_mem_ideleClassLayerAction_eq K U V
    (h₂.trans h₁) _ fun σ hσ => Module.DirectLimit.of_injective
      (ideleClassTransition_injective K) V ((ideleClassRep_ρ_apply_of K σ V _).symm.trans
        ((congrArg _ hy).trans ((hc σ hσ).trans hy.symm)))
  refine hx.elim fun x hx => ⟨x, ?_⟩
  let := fixedFieldAlgebra K h₁
  let := fixedFieldAlgebra K h₂
  let := fixedFieldAlgebra K (h₂.trans h₁)
  have := isScalarTower_fixedField_fixedField K h₁ h₂
  have := finiteDimensional_fixedField_of_le K (openNormalCore K U).toOpenSubgroup h₁
  have := finiteDimensional_fixedField_of_le K (OrderDual.ofDual V).toOpenSubgroup h₂
  have := finiteDimensional_fixedField_of_le K (OrderDual.ofDual V).toOpenSubgroup (h₂.trans h₁)
  exact (Module.DirectLimit.of_f (hij := h.2)).symm.trans
    ((congrArg _ (congrArg Additive.ofMul ((DFunLike.congr_fun
      (IsGlobalField.IdeleClassGroup.map_comp (fixedField (U : Subgroup G_K))
        (fixedField ((openNormalCore K U : OpenNormalSubgroup G_K) : Subgroup G_K))
        (M := fixedField ((OrderDual.ofDual V : OpenNormalSubgroup G_K) : Subgroup G_K))) x).trans
      hx))).trans hy)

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
          (Representation.mem_invariants _ _).2 fun σ => by
            rw [ideleClassRep_ρ_apply_of]
            exact congrArg _ (congrArg Additive.ofMul
              (IsGlobalField.IdeleClassGroup.smul_map _ x.toMul))⟩
       map_zero' := Subtype.ext <|
         (congrArg (Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
            (OrderDual.toDual (topOpenNormal K))) (congrArg Additive.ofMul
              (map_one (IsGlobalField.IdeleClassGroup.map K
                (fixedField ((topOpenNormal K : OpenNormalSubgroup G_K) : Subgroup G_K)))))).trans
          (map_zero _)
       map_add' := fun x y => Subtype.ext <|
         (congrArg (Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
            (OrderDual.toDual (topOpenNormal K))) (congrArg Additive.ofMul
              (map_mul _ x.toMul y.toMul))).trans (map_add _ _ _) } :
      Additive (IsGlobalField.IdeleClassGroup K) →+ classInv (ideleClassRep K))
    (by
      refine ⟨fun x y h => Additive.toMul.injective <| IsGlobalField.IdeleClassGroup.map_injective K
        (fixedField ((topOpenNormal K : OpenNormalSubgroup G_K) : Subgroup G_K)) <|
          congrArg Additive.toMul (Module.DirectLimit.of_injective
            (ideleClassTransition_injective K) _ (congrArg Subtype.val h)), fun c => ?_⟩
      exact (exists_of_topOpenNormal_eq K c.val
        ((Representation.mem_invariants _ _).1 c.property)).elim
          fun x hx => ⟨Additive.ofMul x, Subtype.ext hx⟩)).symm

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
          (Representation.mem_invariants _ _).2 fun σ =>
            (ideleClassRep_ρ_apply_of K σ.val _ _).trans (congrArg _
              (ideleClassLayerAction_map_of_mem K U _ (openNormalCore_le K U) σ.property
                x.toMul))⟩
       map_zero' := Subtype.ext <|
         (congrArg (Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
            (OrderDual.toDual (openNormalCore K U))) (congrArg Additive.ofMul
              (map_one (IsGlobalField.IdeleClassGroup.map (fixedField (U : Subgroup G_K))
                (fixedField ((openNormalCore K U : OpenNormalSubgroup G_K) :
                  Subgroup G_K)))))).trans
          (map_zero _)
       map_add' := fun x y => Subtype.ext <|
         (congrArg (Module.DirectLimit.of ℤ _ (ideleClassLayer K) (ideleClassTransition K)
            (OrderDual.toDual (openNormalCore K U))) (congrArg Additive.ofMul
              (map_mul _ x.toMul y.toMul))).trans (map_add _ _ _) } :
      Additive (IsGlobalField.IdeleClassGroup (fixedField (U : Subgroup G_K))) →+
        classInv (Rep.res (U : Subgroup G_K).subtype (ideleClassRep K)))
    (by
      refine ⟨fun x y h => Additive.toMul.injective <| IsGlobalField.IdeleClassGroup.map_injective
        (fixedField (U : Subgroup G_K))
        (fixedField ((openNormalCore K U : OpenNormalSubgroup G_K) : Subgroup G_K)) <|
          congrArg Additive.toMul (Module.DirectLimit.of_injective
            (ideleClassTransition_injective K) _ (congrArg Subtype.val h)), fun c => ?_⟩
      exact (exists_of_openNormalCore_eq K U c.val fun σ hσ =>
        (Representation.mem_invariants _ _).1 c.property ⟨σ, hσ⟩).elim
          fun x hx => ⟨Additive.ofMul x, Subtype.ext hx⟩)).symm

end SeparableClosure
