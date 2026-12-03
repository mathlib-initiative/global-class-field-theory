/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.LocalFieldAtPlace
public import GlobalClassFieldTheory.Foundations.StrongApproximation
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Topology.Algebra.RestrictedProduct.Units

/-!
# The adèle ring, idèle group and idèle class group of a global field

For a field `K`, `IsGlobalField.AdeleRing K` is ONE restricted product, over all places of `K`, of
the completions `K_v` with respect to the integer rings `𝒪_v` (the whole completion at the
archimedean places), for number fields and function fields alike (`rem:lean-conventions`, item 6
and A). The idèle group is its unit group, and for a global field the idèle class group is the
quotient by the principal idèles (NSW VIII §1: `I_k = ∏'_𝔭 k_𝔭ˣ`, `C_k = I_k / kˣ`).

## Main definitions

* `IsGlobalField.AdeleRing K`, `IsGlobalField.IdeleGroup K`, `IsGlobalField.IdeleClassGroup K`.
* `IsGlobalField.IdeleGroup.unitEmbedding`, `IsGlobalField.IdeleGroup.principalSubgroup`:
  the diagonal embedding `Kˣ → J_K` and its range.
* `IsGlobalField.IdeleClassGroup.ofCompletion`: `K_vˣ → C_K`.
* `NumberField.AdeleRing.isGlobalFieldRingEquiv`,
  `NumberField.IdeleClassGroup.isGlobalFieldMulEquiv`: comparison with Mathlib's number-field
  adèles, built from the explicit maps `NumberField.AdeleRing.toIsGlobalFieldAdeleRing` and
  `NumberField.AdeleRing.ofIsGlobalFieldAdeleRing`.
* `FunctionField.placeEquiv`: the places of a function field are the height-one primes of
  `ringOfIntegers Fq K` and the places over `∞`.
* `FunctionField.adeleRingEquiv`: the function-field adèles as a product.
* `IsGlobalField.IdeleGroup.homeomorphRestrictedProduct`: `J_K` as a restricted product of units.

## Main statements

* `IsGlobalField.IdeleGroup.component_ofCompletion_self`,
  `IsGlobalField.IdeleGroup.component_ofCompletion_of_ne`: the idèle `x ∈ K_vˣ` (at `v`, `1`
  elsewhere) has component `x` at `v` and `1` at every other place.
* `IsGlobalField.AdeleRing.instNontrivial`: the adèle ring of a field with a place is nontrivial
  (a global field has a place, `IsGlobalField.Place.instNonempty`, in
  `GlobalClassFieldTheory.Galois.PlacesOver`).
* `NumberField.AdeleRing.isGlobalFieldRingEquiv_apply`,
  `NumberField.AdeleRing.isGlobalFieldRingEquiv_symm_apply`: the comparison isomorphism
  componentwise; `NumberField.AdeleRing.isGlobalFieldRingEquiv_ofAdicCompletion`,
  `NumberField.AdeleRing.isGlobalFieldRingEquiv_ofCompletion` and their idèle class group
  versions: it is compatible with the embeddings of the completions.
* `IsGlobalField.AdeleRing.instLocallyCompactSpace`: `𝔸_K` is locally compact.
* `IsGlobalField.AdeleRing.discreteTopology_principalSubgroup`,
  `IsGlobalField.AdeleRing.compactSpace_quotient`: `K ⊆ 𝔸_K` is discrete and cocompact; on the way
  `FunctionField.exists_isCompact_forall_exists_sub_mem` (`𝔸_K = K + C` for a compact `C`, for a
  function field, in the target of `FunctionField.adeleRingEquiv`).
* `RestrictedProduct.continuous_unitsEquiv`, `RestrictedProduct.continuous_unitsEquiv_symm`: for a
  restricted product with respect to open submonoids, the canonical isomorphism from its units to
  the restricted product of the unit groups is a homeomorphism.
* `IsGlobalField.IdeleGroup.discreteTopology_principalSubgroup`,
  `IsGlobalField.IdeleGroup.isClosed_principalSubgroup`,
  `IsGlobalField.IdeleClassGroup.instT2Space`: `Kˣ ⊆ J_K` is a discrete closed subgroup and `C_K`
  is Hausdorff; on the way `IsGlobalField.Place.instT2SpaceCompletion` and
  `IsGlobalField.AdeleRing.instT2Space` (the completions and `𝔸_K` are Hausdorff).
* `FunctionField.InfinitePlace.instFinite`: a function field has finitely many places over `∞`.
* `RestrictedProduct.continuous_rng_of_le_principal`: a map into a restricted product whose values
  are all integral on a fixed set `T` with `𝓕 ≤ 𝓟 T` is continuous if its coordinates are.

## Implementation notes

This file formalises the section "Adèles and idèles" of blueprint chapter `chap:foundations`
(nodes `def:idele-class-group`, `thm:nf-adele-ring-equiv`, `def:ff-adele-ring`,
`thm:finite-adele-locally-compact`, `thm:idele-topology`, `thm:adele-discrete-cocompact`).

The number-field comparison `NumberField.AdeleRing.isGlobalFieldRingEquiv` is explicit. Its inverse
`ofIsGlobalFieldAdeleRing` is a `K`-algebra map given by Mathlib's
`RestrictedProduct.mapAlongRingHom` along the injection `v ↦ Sum.inl (toFinitePlace v)` of the
height-one primes of `𝓞 K` into the places, with the inverse completion isomorphisms
`(adicCompletionRingEquiv v)⁻¹` as factor maps; it is continuous by
`RestrictedProduct.mapAlong_continuous`. The forward map `toIsGlobalFieldAdeleRing` reindexes the
finite part along the bijection `NumberField.finitePlaceEquiv` (`Equiv.piCongrLeft`, whose only
computation rule is at the places `toFinitePlace v`, `toIsGlobalFieldAdeleRing_apply_inl`); it is
additive, being inverse to a ring map, hence continuous once it is continuous at `0`, which holds
because on the open set of adèles integral at every finite place it factors through the structure
map `∏_v 𝒪_v → 𝔸_K`. The function-field comparison `FunctionField.adeleRingEquiv` is constructed
explicitly, by reindexing along `FunctionField.placeEquiv` (with `Equiv.piCongrLeft`) through the
completion isomorphisms `HeightOneSpectrum.adicCompletionRingEquiv`, so its pin
`FunctionField.adeleRingEquiv_apply` holds by `rfl`. The three `RestrictedProduct` lemmas hold for
any restricted product; they are stated in the namespace Mathlib would use, directly above their
users (`IsGlobalField.IdeleGroup.homeomorphRestrictedProduct`, `FunctionField.adeleRingEquiv`).

The places are indexed by `IsGlobalField.Place K`, a `def` for `FinitePlace K ⊕ InfinitePlace K`:
instance synthesis does not see through it, so an instance on `Place.completion (Sum.inr w)` (whose
index is elaborated at type `FinitePlace K ⊕ InfinitePlace K`) is not found. Lemmas applied at
such an index therefore name the family explicitly (`(R := fun v : Place K => v.completion)`,
`(M := IsGlobalField.Place.completion)`).

The local compactness `IsGlobalField.AdeleRing.instLocallyCompactSpace` is Mathlib's
`RestrictedProduct.locallyCompactSpace_of_addGroup`. At a finite place `v` it names
`HeightOneSpectrum.instLocallyCompactSpaceAdicCompletion` and
`HeightOneSpectrum.instCompactSpaceAdicCompletionIntegers` for the discrete valuation ring `v`
instead of leaving them to instance search: `LocallyCompactSpace` is also a parent of
`IsNonarchimedeanLocalField`, whose instance at the completions is the still-sorried gateway
`HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion`, and the proof must not depend on
it. For the reason of the previous paragraph, the compactness of `𝒪_v` is elaborated at
`v.integers` (`v : FinitePlace K`) and only then used at the index `Sum.inl v`.

`K ⊆ 𝔸_K` is discrete because an element of `K` integral at every finite place is an algebraic
integer (number fields), resp. one of the finitely many constants (function fields,
`FunctionField.finite_setOf_forall_mem`); the unit balls at the infinite places, resp. the
complement of the finitely many nonzero constants, then cut out `0`. It is cocompact because
`𝔸_K = K + C` for a compact `C`: Mathlib's adèles of a number field
(`NumberField.AdeleRing.exists_isCompact_forall_exists_sub_mem`, from strong approximation and the
lattice `𝒪 K ⊆ K_∞`, in `GlobalClassFieldTheory.Foundations.StrongApproximation`) and the
product `𝔸_K^f × ∏_{w ∣ ∞} K_w` of a function field
(`FunctionField.exists_isCompact_forall_exists_sub_mem`, from strong approximation for the rings of
integers away from and at `∞` and the finiteness of the genus) carry such a `C`, and the comparison
isomorphisms transport it; this is why `IsGlobalField.AdeleRing.compactSpace_quotient` is stated at
the end of the file, after `FunctionField.adeleRingEquiv`. The finiteness of the places over `∞`
(`FunctionField.InfinitePlace.instFinite`) is what makes the components at `∞` a finite adèle of
the ring of integers at infinity, so the function-field half lives here as well.

`Kˣ ⊆ J_K` is discrete because `u ↦ u` is a continuous injection `J_K → 𝔸_K` (Mathlib's topology
on units is induced by `u ↦ (u, u⁻¹)`) carrying it into the discrete `K ⊆ 𝔸_K`; this is why
`IsGlobalField.IdeleGroup.discreteTopology_principalSubgroup` and the two statements built on it
follow `IsGlobalField.AdeleRing.discreteTopology_principalSubgroup`. It is closed, as a discrete
subgroup of the Hausdorff topological group `J_K`, and then `C_K` is Hausdorff (Mathlib's
`QuotientGroup.instT3Space`). The topological-group structures of `J_K` and `C_K` and their local
compactness are Mathlib's instances (units of a topological ring, closed in `𝔸_K × 𝔸_Kᵐᵒᵖ`;
quotient groups), whence the import of `Mathlib.Topology.Algebra.Group.Units`. At a finite place
`IsGlobalField.Place.instT2SpaceCompletion` names Mathlib's
`HeightOneSpectrum.adicCompletion.instIsValuativeTopology` instead of leaving it to instance
search, for the reason given above for `LocallyCompactSpace`: `IsValuativeTopology` is also a
parent of `IsNonarchimedeanLocalField`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1

## Tags

adèle ring, idèle group, idèle class group, restricted product
-/

@[expose] public noncomputable section

open IsDedekindDomain NumberField Polynomial
open scoped RestrictedProduct

namespace IsGlobalField

variable (K : Type*) [Field K]

/-- The *adèle ring* `𝔸_K`: the restricted product over all places `v` of `K` of the completions
`K_v` with respect to the integer rings `𝒪_v` (cofinite filter), with its ring structure and its
restricted-product topology (NSW VIII §1). -/
-- blueprint: def:idele-class-group
def AdeleRing : Type _ :=
  Πʳ v : Place K, [v.completion, v.integers]

namespace AdeleRing

instance : CommRing (AdeleRing K) :=
  inferInstanceAs <| CommRing (Πʳ v : Place K, [v.completion, v.integers])

instance : TopologicalSpace (AdeleRing K) :=
  inferInstanceAs <| TopologicalSpace (Πʳ v : Place K, [v.completion, v.integers])

instance : IsTopologicalRing (AdeleRing K) :=
  inferInstanceAs <| IsTopologicalRing (Πʳ v : Place K, [v.completion, v.integers])

instance : DFunLike (AdeleRing K) (Place K) Place.completion where
  coe a := a.val
  coe_injective _ _ := Subtype.ext

/-- The diagonal embedding `K → 𝔸_K` of a global field: an element of `K` is integral at almost
all places (`IsGlobalField.Place.eventually_algebraMap_mem_integers`). -/
instance [IsGlobalField K] : Algebra K (AdeleRing K) :=
  RingHom.toAlgebra
    { toFun := fun x => ⟨fun v => algebraMap K v.completion x,
        Place.eventually_algebraMap_mem_integers x⟩
      map_one' := Subtype.ext <| funext fun v => map_one (algebraMap K v.completion)
      map_mul' := fun x y => Subtype.ext <| funext fun v => map_mul (algebraMap K v.completion) x y
      map_zero' := Subtype.ext <| funext fun v => map_zero (algebraMap K v.completion)
      map_add' := fun x y =>
        Subtype.ext <| funext fun v => map_add (algebraMap K v.completion) x y }

/-- The adèle ring of a field with a place is nontrivial: `0 ≠ 1` at that place. In particular the
adèle ring of a global field is nontrivial (`Place.instNonempty`). (Not in NSW; standard.) -/
-- blueprint: def:idele-class-group
instance instNontrivial [Nonempty (Place K)] : Nontrivial (AdeleRing K) := by
  obtain ⟨v⟩ := ‹Nonempty (Place K)›
  exact ⟨0, 1, fun h ↦ zero_ne_one (congrArg (fun a : AdeleRing K ↦ a v) h)⟩

/-- The evaluation `𝔸_K → K_v`, `x ↦ x_v`, at a place `v`. -/
-- blueprint: def:idele-class-group
def evalRingHom (v : Place K) : AdeleRing K →+* v.completion :=
  RestrictedProduct.evalRingHom (fun w : Place K => w.completion) v

open Classical in
/-- The embedding `K_v → 𝔸_K`, `x ↦ (x at v, 1 elsewhere)`, as a monoid homomorphism. -/
-- blueprint: def:idele-class-group
def mulSingle (v : Place K) : v.completion →* AdeleRing K where
  toFun x := RestrictedProduct.mulSingle (fun w : Place K => w.integers) v x
  map_one' := RestrictedProduct.mulSingle_one _ v
  map_mul' := RestrictedProduct.mulSingle_mul _ v

end AdeleRing

/-- The *idèle group* `J_K = 𝔸_Kˣ`, with Mathlib's topology on units. -/
-- blueprint: def:idele-class-group
abbrev IdeleGroup : Type _ :=
  (AdeleRing K)ˣ

namespace IdeleGroup

/-- The embedding `K_vˣ → J_K`, `x ↦ (x at v, 1 elsewhere)`. -/
-- blueprint: def:idele-class-group
def ofCompletion (v : Place K) : (v.completion)ˣ →* IdeleGroup K :=
  Units.map (AdeleRing.mulSingle K v)

/-- The component `J_K → K_vˣ`, `α ↦ α_v`, at a place `v`. -/
-- blueprint: def:idele-class-group
def component (v : Place K) : IdeleGroup K →* (v.completion)ˣ :=
  Units.map (AdeleRing.evalRingHom K v).toMonoidHom

variable {K} in
/-- The idèle `x ∈ K_vˣ` (at `v`, `1` elsewhere) has component `x` at `v`. -/
-- blueprint: def:idele-class-group
@[simp]
theorem component_ofCompletion_self (v : Place K) (x : (v.completion)ˣ) :
    component K v (ofCompletion K v x) = x := by
  classical
  exact Units.ext (RestrictedProduct.mulSingle_eq_same (G := Place.completion)
    (fun v : Place K ↦ v.integers) v (x : v.completion))

variable {K} in
/-- The idèle `x ∈ K_vˣ` (at `v`, `1` elsewhere) has component `1` at every other place. -/
-- blueprint: def:idele-class-group
theorem component_ofCompletion_of_ne {u v : Place K} (h : u ≠ v) (x : (v.completion)ˣ) :
    component K u (ofCompletion K v x) = 1 := by
  classical
  exact Units.ext (RestrictedProduct.mulSingle_eq_of_ne (G := Place.completion)
    (fun v : Place K ↦ v.integers) (x : v.completion) h)

/-- The diagonal embedding `Kˣ → J_K` of a global field (the principal idèles). -/
-- blueprint: def:idele-class-group
def unitEmbedding [IsGlobalField K] : Kˣ →* IdeleGroup K :=
  Units.map (algebraMap K (AdeleRing K) : K →* AdeleRing K)

/-- The subgroup `Kˣ ≤ J_K` of principal idèles. -/
-- blueprint: def:idele-class-group
def principalSubgroup [IsGlobalField K] : Subgroup (IdeleGroup K) :=
  (unitEmbedding K).range

end IdeleGroup

/-- The *idèle class group* `C_K = J_K / Kˣ` of a global field (NSW VIII §1). -/
-- blueprint: def:idele-class-group
abbrev IdeleClassGroup [IsGlobalField K] : Type _ :=
  IdeleGroup K ⧸ IdeleGroup.principalSubgroup K

/-- The embedding `K_vˣ → C_K` of the units of a completion. -/
-- blueprint: def:idele-class-group
def IdeleClassGroup.ofCompletion [IsGlobalField K] (v : Place K) :
    (v.completion)ˣ →* IdeleClassGroup K :=
  (QuotientGroup.mk' _).comp (IdeleGroup.ofCompletion K v)

/-- The adèles of a global field are locally compact (NSW VIII §1, citing standard facts). This is
Mathlib's `RestrictedProduct.locallyCompactSpace_of_addGroup`: every completion `K_v` is locally
compact (`HeightOneSpectrum.instLocallyCompactSpaceAdicCompletion` at a finite place, whose discrete
valuation ring has finite quotients, `FinitePlace.instHasFiniteQuotients`; Mathlib's
`InfinitePlace.Completion.locallyCompactSpace` at an infinite place), every `𝒪_v` is open, and
`𝒪_v` is compact at every finite place (`HeightOneSpectrum.instCompactSpaceAdicCompletionIntegers`),
hence at all but the finitely many infinite places (`IsGlobalField.finite_infinitePlace`). -/
-- blueprint: thm:finite-adele-locally-compact
instance AdeleRing.instLocallyCompactSpace [IsGlobalField K] :
    LocallyCompactSpace (AdeleRing K) := by
  -- every completion is locally compact
  have (v : Place K) : LocallyCompactSpace v.completion := by
    rcases v with v | w
    · exact HeightOneSpectrum.instLocallyCompactSpaceAdicCompletion K v.toHeightOneSpectrum
    · exact InfinitePlace.Completion.locallyCompactSpace w
  -- `𝒪_v` is compact at every finite place, and there are finitely many infinite places
  have hc : ∀ᶠ v : Place K in Filter.cofinite, IsCompact (v.integers : Set v.completion) := by
    have := finite_infinitePlace K
    refine Filter.eventually_cofinite.2 ((Set.finite_range Sum.inr).subset ?_)
    rintro (v | w) hv
    · exact (hv (isCompact_iff_compactSpace.2
        (HeightOneSpectrum.instCompactSpaceAdicCompletionIntegers K v.toHeightOneSpectrum) :
          IsCompact (v.integers : Set v.completion))).elim
    · exact ⟨w, rfl⟩
  exact RestrictedProduct.locallyCompactSpace_of_addGroup (fun v : Place K => v.completion) hc

/-- **Units of a restricted product: `unitsEquiv` is continuous.** Let the `R i` be monoids with
topologies and the `B i` open submonoids. The canonical isomorphism `RestrictedProduct.unitsEquiv`,
from the units of `Πʳ i, [R i, B i]` (Mathlib's topology on units, induced by `x ↦ (x, x⁻¹)`) to
the restricted product of the `(R i)ˣ` with respect to the `(B i)ˣ`, is continuous.

Proof: fix a unit `u`, and let `T` be the cofinite set of indices `i` with `u i ∈ (B i)ˣ`. The units
`w` with `w i ∈ B i` and `w⁻¹ i ∈ B i` for all `i ∈ T` form an open neighbourhood of `u` (the `B i`
are open). On it, `unitsEquiv` factors through the restricted product along `𝓟 T`, which carries the
product topology, and each component `w ↦ w i ∈ (R i)ˣ` is continuous. (Not in NSW: one half of
the identification of the idèle topology in NSW VIII §1, stated for any restricted product, in the
namespace Mathlib would use.) -/
-- blueprint: thm:idele-topology
theorem _root_.RestrictedProduct.continuous_unitsEquiv {ι : Type*} {R : ι → Type*}
    [∀ i, Monoid (R i)] [∀ i, TopologicalSpace (R i)] {S : ι → Type*}
    [∀ i, SetLike (S i) (R i)] [∀ i, SubmonoidClass (S i) (R i)] {B : ∀ i, S i}
    (hB : ∀ i, IsOpen (B i : Set (R i))) :
    Continuous (RestrictedProduct.unitsEquiv R (B := B) (𝓕 := Filter.cofinite)) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  -- `T`: the cofinite set of indices at which `u` is a unit of `B i`
  let T : Set ι := {i | u.val i ∈ B i ∧ (u⁻¹).val i ∈ B i}
  have hT : Filter.cofinite ≤ Filter.principal T :=
    Filter.le_principal_iff.2 (RestrictedProduct.unitsEquiv R u).property
  -- `U`: the open neighbourhood of `u` of units which, with their inverses, are integral at `T`
  let W : Set (Πʳ i, [R i, B i]) := {x | ∀ i, i ∈ T → x.val i ∈ B i}
  have hW : IsOpen W := RestrictedProduct.isOpen_forall_imp_mem hB
  let U : Set (Πʳ i, [R i, B i])ˣ := Units.val ⁻¹' W ∩ (fun w => (w⁻¹).val) ⁻¹' W
  have hU : IsOpen U :=
    (hW.preimage Units.continuous_val).inter (hW.preimage Units.continuous_coe_inv)
  refine ContinuousOn.continuousAt ?_ (hU.mem_nhds ⟨fun _ hi => hi.1, fun _ hi => hi.2⟩)
  -- on `U`, `unitsEquiv` factors through the `𝓟 T`-restricted product (product topology)
  let g : U → Πʳ i, [(R i)ˣ, (Submonoid.ofClass (B i)).units]_[Filter.principal T] := fun w =>
    ⟨fun i => RestrictedProduct.unitsEquiv R w.val i,
      fun i hi => ⟨w.property.1 i hi, w.property.2 i hi⟩⟩
  have hg : Continuous g := by
    refine RestrictedProduct.continuous_rng_of_principal.2 (continuous_pi fun i => ?_)
    rw [Units.continuous_iff]
    exact ⟨((RestrictedProduct.continuous_eval i).comp Units.continuous_val).comp
        continuous_subtypeVal,
      ((RestrictedProduct.continuous_eval i).comp Units.continuous_coe_inv).comp
        continuous_subtypeVal⟩
  exact continuousOn_iff_continuous_domRestrict.2
    ((RestrictedProduct.continuous_inclusion hT).comp hg)

/-- **Units of a restricted product: the inverse of `unitsEquiv` is continuous**, for any filter.
A map into the units of a monoid with a topology is continuous iff it is continuous into the monoid
and so is its pointwise inverse (`Units.continuous_iff`). Here these two maps are the
`RestrictedProduct.mapAlong` of the continuous maps `Units.val` and `u ↦ ↑u⁻¹`, which send `(B i)ˣ`
into `B i`. (Not in NSW: the other half of the identification of the idèle topology in NSW VIII §1,
stated for any restricted product, in the namespace Mathlib would use.) -/
-- blueprint: thm:idele-topology
theorem _root_.RestrictedProduct.continuous_unitsEquiv_symm {ι : Type*} {R : ι → Type*}
    [∀ i, Monoid (R i)] [∀ i, TopologicalSpace (R i)] {S : ι → Type*}
    [∀ i, SetLike (S i) (R i)] [∀ i, SubmonoidClass (S i) (R i)] {B : ∀ i, S i}
    {𝓕 : Filter ι} :
    Continuous (RestrictedProduct.unitsEquiv R (B := B) (𝓕 := 𝓕)).symm := by
  rw [Units.continuous_iff]
  exact ⟨RestrictedProduct.mapAlong_continuous (fun i => (R i)ˣ) R id Filter.tendsto_id
      (fun _ u => u.val) (A₁ := fun i => (Submonoid.ofClass (B i)).units) (A₂ := fun i => B i)
      (Filter.Eventually.of_forall fun _ _ hu => hu.1) fun _ => Units.continuous_val,
    RestrictedProduct.mapAlong_continuous (fun i => (R i)ˣ) R id Filter.tendsto_id
      (fun _ u => (u⁻¹ : (R _)ˣ).val) (A₁ := fun i => (Submonoid.ofClass (B i)).units)
      (A₂ := fun i => B i) (Filter.Eventually.of_forall fun _ _ hu => hu.2)
      fun _ => Units.continuous_coe_inv⟩

/-- The unit-group topology on `J_K` is the restricted-product topology of the `K_vˣ` with respect
to the `𝒪_vˣ`: the canonical group isomorphism `RestrictedProduct.unitsEquiv` is a homeomorphism
(NSW VIII §1). Deviation from NSW: NSW gives `I_k = ∏'_𝔭 k_𝔭ˣ` the restricted-product topology by
definition, while here `J_K` is the unit group of `𝔸_K` with Mathlib's topology on units, and this
isomorphism identifies the two. Continuity in both directions is
`RestrictedProduct.continuous_unitsEquiv` (the `𝒪_v` are open in `K_v`) and
`RestrictedProduct.continuous_unitsEquiv_symm`. -/
-- blueprint: thm:idele-topology
def IdeleGroup.homeomorphRestrictedProduct :
    IdeleGroup K ≃ₜ*
      Πʳ v : Place K, [(v.completion)ˣ, (Submonoid.ofClass v.integers).units] :=
  { RestrictedProduct.unitsEquiv (fun v : Place K => v.completion) with
    continuous_toFun := RestrictedProduct.continuous_unitsEquiv Place.isOpen_integers.out
    continuous_invFun := RestrictedProduct.continuous_unitsEquiv_symm }

/-- The diagonal image of a global field `K` in `𝔸_K` is discrete. (NSW VIII §1 refers to standard
texts; proof not in NSW.)

It suffices to find an open neighbourhood `U` of `0` meeting `K` only in `0`. The adèles integral
at every finite place form an open neighbourhood `W` of `0` (the `𝒪_v` are open), and an element of
`K` lies in `W` iff it lies in every finite place (`FinitePlace.algebraMap_mem_integers_iff`).
Number fields: such an element lies in `𝓞 K` (it lies in the localisation at every height-one
prime, `HeightOneSpectrum.mem_integers_of_valuation_le_one`), and `U = W ∩ {|a_w| < 1 for all
infinite w}` meets `K` in the `x ∈ 𝓞 K` with `w(x) < 1` at every infinite place, i.e. in `0`
(Mathlib's `InfinitePlace.one_le_of_lt_one`: the norm of a nonzero integer is at least `1`).
Function fields: the elements of `K` lying in every finite place, the constants, are finitely many
(`FunctionField.finite_setOf_forall_mem`, for a separable presentation
`exists_isSeparable_functionField`), so `U = W` minus their nonzero images, which form a finite,
hence closed, set (`𝔸_K` is Hausdorff). (Deviation from the blueprint's first sketch, a reduction to
`ℚ` and `𝔽_p(t)`: no base change of adèles is needed.) -/
-- blueprint: thm:adele-discrete-cocompact
theorem AdeleRing.discreteTopology_principalSubgroup [IsGlobalField K] :
    DiscreteTopology (algebraMap K (AdeleRing K)).range := by
  -- `W`: the adèles integral at every finite place, an open neighbourhood of `0`
  set W : Set (AdeleRing K) := {a | ∀ v, a v ∈ v.integers}
  have hW : IsOpen W := RestrictedProduct.isOpen_forall_mem Place.isOpen_integers.out
  have hW0 : (0 : AdeleRing K) ∈ W := fun v ↦ zero_mem _
  -- an element of `K` in `W` lies in every finite place
  have hWK (x : K) (hx : algebraMap K (AdeleRing K) x ∈ W) (p : FinitePlace K) : x ∈ p.val :=
    (p.algebraMap_mem_integers_iff x).1 (hx (Sum.inl p))
  -- an open neighbourhood `U` of `0` meeting `K` only in `0`
  obtain ⟨U, hU, hU0, hUK⟩ : ∃ U : Set (AdeleRing K), IsOpen U ∧ (0 : AdeleRing K) ∈ U ∧
      ∀ x : K, algebraMap K (AdeleRing K) x ∈ U → algebraMap K (AdeleRing K) x = 0 := by
    obtain _ | ⟨p, _, alg, hfin⟩ := IsGlobalField.out (K := K)
    · -- number fields: `W` and the open unit balls `B w` at the infinite places
      let B (w : InfinitePlace K) : Set w.Completion := Metric.ball 0 1
      have hc (w : InfinitePlace K) :
          @Continuous (AdeleRing K) w.Completion _ _ fun a ↦ a (Sum.inr w) :=
        RestrictedProduct.continuous_eval (R := fun v : Place K ↦ v.completion) (Sum.inr w)
      refine ⟨W ∩ ⋂ w : InfinitePlace K, (fun a : AdeleRing K ↦ a (Sum.inr w)) ⁻¹' B w,
        hW.inter (isOpen_iInter_of_finite fun w ↦ (hc w).isOpen_preimage _ Metric.isOpen_ball),
        ⟨hW0, Set.mem_iInter.2 fun w ↦ Metric.mem_ball_self one_pos⟩, fun x hx ↦ ?_⟩
      -- `x ∈ 𝓞 K`
      obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x
        fun v ↦ by
          have := hWK x hx.1 (HeightOneSpectrum.toFinitePlace K v)
          rwa [HeightOneSpectrum.coe_toFinitePlace,
            HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
            Valuation.mem_valuationSubring_iff] at this
      -- `w(y) < 1` at every infinite place `w`, so `y = 0`
      have hy (w : InfinitePlace K) : w (algebraMap (𝓞 K) K y) < 1 := by
        have h : ‖algebraMap K w.Completion (algebraMap (𝓞 K) K y)‖ < 1 :=
          mem_ball_zero_iff.1 (Set.mem_iInter.1 hx.2 w)
        rwa [AbsoluteValue.Completion.norm_algebraMap] at h
      by_contra h0
      have hy0 : y ≠ 0 := fun h ↦ h0 (by rw [h, map_zero, map_zero])
      obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
      exact (InfinitePlace.one_le_of_lt_one hy0 fun z _ ↦ hy z).not_gt (hy w)
    · -- function fields: `W` minus the finitely many nonzero constants
      have : CharP K p :=
        charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) K).injective p
      clear hfin alg
      obtain ⟨_, _, _⟩ := exists_isSeparable_functionField K p
      let : Algebra (ZMod p)[X] K :=
        ((algebraMap (RatFunc (ZMod p)) K).comp (algebraMap (ZMod p)[X] _)).toAlgebra
      have : IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) K := .of_algebraMap_eq fun _ ↦ rfl
      have hF := FunctionField.finite_setOf_forall_mem (ZMod p) K
      have (v : Place K) : T1Space v.completion := by
        rcases v with v | w
        · exact inferInstanceAs (T1Space (v.toHeightOneSpectrum.adicCompletion K))
        · exact inferInstanceAs (T1Space w.Completion)
      have : T1Space (AdeleRing K) :=
        inferInstanceAs (T1Space (Πʳ v : Place K, [v.completion, v.integers]))
      refine ⟨W ∩ (algebraMap K (AdeleRing K) '' {x | ∀ v : FinitePlace K, x ∈ v.val} \ {0})ᶜ,
        hW.inter ((hF.image _).sdiff.isClosed.isOpen_compl), ⟨hW0, fun h ↦ h.2 rfl⟩,
        fun x hx ↦ ?_⟩
      by_contra h0
      exact hx.2 ⟨⟨x, hWK x hx.1, rfl⟩, h0⟩
  -- `{0} = U ∩ K` is open in `K`
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have h : ({0} : Set (algebraMap K (AdeleRing K)).range) = Subtype.val ⁻¹' U := by
    ext ⟨_, x, rfl⟩
    rw [Set.mem_singleton_iff, Set.mem_preimage, Subtype.ext_iff, ZeroMemClass.coe_zero]
    exact ⟨fun h ↦ h ▸ hU0, hUK x⟩
  rw [h]
  exact hU.preimage continuous_subtypeVal

/-- The principal idèles form a discrete subgroup of `J_K` (NSW VIII §1: "`kˣ` is a discrete,
closed subgroup"). The topology of `J_K = 𝔸_Kˣ` is induced by `u ↦ (u, u⁻¹)`, so `u ↦ u` is a
continuous injection `J_K → 𝔸_K` (`Units.continuous_val`); it maps the principal idèles into the
diagonal image of `K`, which is discrete (`AdeleRing.discreteTopology_principalSubgroup`), and a
space with a continuous injection into a discrete space is discrete
(`DiscreteTopology.of_continuous_injective`). -/
-- blueprint: thm:idele-topology
theorem IdeleGroup.discreteTopology_principalSubgroup [IsGlobalField K] :
    DiscreteTopology (IdeleGroup.principalSubgroup K) := by
  have := AdeleRing.discreteTopology_principalSubgroup K
  -- `u ↦ u` maps the principal idèles into the diagonal image of `K`
  have hmem (u : IdeleGroup.principalSubgroup K) :
      ((u : IdeleGroup K) : AdeleRing K) ∈ (algebraMap K (AdeleRing K)).range := by
    obtain ⟨x, hx⟩ := u.property
    exact ⟨x, congrArg Units.val hx⟩
  exact DiscreteTopology.of_continuous_injective
    (f := fun u => (⟨_, hmem u⟩ : (algebraMap K (AdeleRing K)).range))
    ((Units.continuous_val.comp continuous_subtypeVal).subtype_mk hmem)
    fun u u' h => Subtype.ext (Units.ext (congrArg Subtype.val h))

/-- The completions of a field at its places are Hausdorff: at a finite place `K_v` carries the
valuative topology of Mathlib's `adicCompletion` (`IsValuativeTopology.instT2Space`), at an
infinite place it is `ℝ` or `ℂ`. (Not in NSW, which takes it for granted; a step towards
`IdeleGroup.isClosed_principalSubgroup`.) -/
-- blueprint: thm:idele-topology
instance Place.instT2SpaceCompletion (v : Place K) : T2Space v.completion := by
  rcases v with v | w
  · exact @IsValuativeTopology.instT2Space v.completion _ _ _
      (HeightOneSpectrum.adicCompletion.instIsValuativeTopology K v.toHeightOneSpectrum)
  · exact inferInstanceAs (T2Space w.Completion)

/-- The adèle ring is Hausdorff, as a restricted product of the Hausdorff completions
(`IsGlobalField.Place.instT2SpaceCompletion`). (Not in NSW, which takes it for granted; a step
towards `IdeleGroup.isClosed_principalSubgroup`.) -/
-- blueprint: thm:idele-topology
instance AdeleRing.instT2Space : T2Space (AdeleRing K) :=
  inferInstanceAs <| T2Space (Πʳ v : Place K, [v.completion, v.integers])

/-- The principal idèles form a closed subgroup of `J_K` (NSW VIII §1: "`kˣ` is a discrete,
closed subgroup"): a discrete subgroup of a Hausdorff topological group is closed
(`Subgroup.isClosed_of_discreteTopology`, with `IdeleGroup.discreteTopology_principalSubgroup`),
and `J_K` is Hausdorff as the unit group of the Hausdorff ring `𝔸_K` (`AdeleRing.instT2Space`). -/
-- blueprint: thm:idele-topology
theorem IdeleGroup.isClosed_principalSubgroup [IsGlobalField K] :
    IsClosed (IdeleGroup.principalSubgroup K : Set (IdeleGroup K)) :=
  have := IdeleGroup.discreteTopology_principalSubgroup K
  Subgroup.isClosed_of_discreteTopology

/-- The idèle class group is Hausdorff (so a Hausdorff locally compact topological group): the
quotient of a topological group by a closed normal subgroup is T3 (`QuotientGroup.instT3Space`),
and `Kˣ` is closed in `J_K` (`IdeleGroup.isClosed_principalSubgroup`). The rest is Mathlib's: the
units of the locally compact Hausdorff ring `𝔸_K` (`AdeleRing.instLocallyCompactSpace`) form a
locally compact topological group, and so does its quotient `C_K` by a normal subgroup. -/
-- blueprint: thm:idele-topology
instance IdeleClassGroup.instT2Space [IsGlobalField K] : T2Space (IdeleClassGroup K) :=
  have := IdeleGroup.isClosed_principalSubgroup K
  inferInstance

end IsGlobalField

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The adèle of `IsGlobalField.AdeleRing K` attached to an adèle `x = (x_∞, x_f)` of Mathlib's
`NumberField.AdeleRing (𝓞 K) K`: its component at the finite place `toFinitePlace v` is the image
`adicCompletionRingEquiv v (x_v)` of the `v`-component, i.e. the finite part is reindexed along the
bijection `NumberField.finitePlaceEquiv` (`Equiv.piCongrLeft`), and its archimedean components are
those of `x_∞`. It is integral at almost all places because the completion isomorphisms match the
integer rings (`adicCompletionRingEquiv_mem_integers_iff`). The underlying map of
`NumberField.AdeleRing.isGlobalFieldRingEquiv`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:nf-adele-ring-equiv
def AdeleRing.toIsGlobalFieldAdeleRing (x : NumberField.AdeleRing (𝓞 K) K) :
    IsGlobalField.AdeleRing K where
  val
    | .inl p => Equiv.piCongrLeft (fun p : IsGlobalField.FinitePlace K => p.completion)
        (finitePlaceEquiv K) (fun v => v.adicCompletionRingEquiv K (x.2 v)) p
    | .inr w => x.1 w
  property := by
    refine Filter.eventually_cofinite.2 <| (((Filter.eventually_cofinite.1
      x.2.cofinite_mem_adicCompletionIntegers).image (HeightOneSpectrum.toFinitePlace K)).image
        Sum.inl).subset ?_
    rintro (p | w) hp
    · obtain ⟨v, rfl⟩ := (finitePlaceEquiv K).surjective p
      refine ⟨_, ⟨v, fun hv => hp ?_, rfl⟩, rfl⟩
      have h := Equiv.piCongrLeft_apply_apply (fun p : IsGlobalField.FinitePlace K => p.completion)
        (finitePlaceEquiv K) (fun v => v.adicCompletionRingEquiv K (x.2 v)) v
      dsimp only
      rw [h]
      exact (HeightOneSpectrum.adicCompletionRingEquiv_mem_integers_iff K v).2 hv
    · exact (hp trivial).elim

/-- The component of `toIsGlobalFieldAdeleRing x` at the finite place `toFinitePlace v` is
`adicCompletionRingEquiv v (x_v)`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:nf-adele-ring-equiv
theorem AdeleRing.toIsGlobalFieldAdeleRing_apply_inl (x : NumberField.AdeleRing (𝓞 K) K)
    (v : HeightOneSpectrum (𝓞 K)) :
    AdeleRing.toIsGlobalFieldAdeleRing K x (Sum.inl (v.toFinitePlace K)) =
      v.adicCompletionRingEquiv K (x.2 v) :=
  Equiv.piCongrLeft_apply_apply (fun p : IsGlobalField.FinitePlace K => p.completion)
    (finitePlaceEquiv K) _ v

/-- The `K`-algebra map `IsGlobalField.AdeleRing K → NumberField.AdeleRing (𝓞 K) K` inverse to
`toIsGlobalFieldAdeleRing`: an adèle `a` goes to its archimedean components and, at a height-one
prime `v`, to `(adicCompletionRingEquiv v)⁻¹ (a_{toFinitePlace v})` (Mathlib's
`RestrictedProduct.mapAlongRingHom` along the injection `v ↦ toFinitePlace v`; the inverse
completion isomorphisms carry the integers to `𝒪_v`). (Not in NSW; bookkeeping.) -/
-- blueprint: thm:nf-adele-ring-equiv
def AdeleRing.ofIsGlobalFieldAdeleRing :
    IsGlobalField.AdeleRing K →ₐ[K] NumberField.AdeleRing (𝓞 K) K where
  __ := (RingHom.prod (RingHom.pi fun w => IsGlobalField.AdeleRing.evalRingHom K (Sum.inr w))
    (RestrictedProduct.mapAlongRingHom (fun v : IsGlobalField.Place K => v.completion)
      (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K) (fun v => Sum.inl (v.toFinitePlace K))
      (Sum.inl_injective.comp (HeightOneSpectrum.toFinitePlace_injective K)).tendsto_cofinite
      (fun v => (v.adicCompletionRingEquiv K).symm.toRingEquiv.toRingHom)
      (Filter.Eventually.of_forall fun v _ hx =>
        (HeightOneSpectrum.adicCompletionRingEquiv_symm_mem_adicCompletionIntegers_iff K v).2 hx)) :
      IsGlobalField.AdeleRing K →+* NumberField.AdeleRing (𝓞 K) K)
  commutes' r := by
    refine Prod.ext (funext fun w => ?_) (FiniteAdeleRing.ext _ fun v => ?_)
    · exact (AbsoluteValue.Completion.algebraMap_def _ r).trans
        (AdeleRing.algebraMap_fst_apply (𝓞 K) K r w).symm
    · exact (v.adicCompletionRingEquiv K).symm.commutes r

/-- `ofIsGlobalFieldAdeleRing` is a left inverse of `toIsGlobalFieldAdeleRing`. (Not in NSW;
bookkeeping.) -/
-- blueprint: thm:nf-adele-ring-equiv
theorem AdeleRing.ofIsGlobalFieldAdeleRing_toIsGlobalFieldAdeleRing
    (x : NumberField.AdeleRing (𝓞 K) K) :
    AdeleRing.ofIsGlobalFieldAdeleRing K (AdeleRing.toIsGlobalFieldAdeleRing K x) = x := by
  refine Prod.ext rfl (FiniteAdeleRing.ext _ fun v => ?_)
  exact (congrArg (v.adicCompletionRingEquiv K).symm
    (AdeleRing.toIsGlobalFieldAdeleRing_apply_inl K x v)).trans
      ((v.adicCompletionRingEquiv K).symm_apply_apply (x.2 v))

/-- `ofIsGlobalFieldAdeleRing` is a right inverse of `toIsGlobalFieldAdeleRing`: every finite place
of `K` is `toFinitePlace v` (`NumberField.finitePlaceEquiv`). (Not in NSW; bookkeeping.) -/
-- blueprint: thm:nf-adele-ring-equiv
theorem AdeleRing.toIsGlobalFieldAdeleRing_ofIsGlobalFieldAdeleRing
    (a : IsGlobalField.AdeleRing K) :
    AdeleRing.toIsGlobalFieldAdeleRing K (AdeleRing.ofIsGlobalFieldAdeleRing K a) = a := by
  refine Subtype.ext <| funext fun
    | .inl p => ?_
    | .inr w => rfl
  obtain ⟨v, rfl⟩ : ∃ v : HeightOneSpectrum (𝓞 K), v.toFinitePlace K = p :=
    (finitePlaceEquiv K).surjective p
  exact (AdeleRing.toIsGlobalFieldAdeleRing_apply_inl K _ v).trans
    ((v.adicCompletionRingEquiv K).apply_symm_apply (a (Sum.inl (v.toFinitePlace K))))

/-- `ofIsGlobalFieldAdeleRing` is continuous: its archimedean part consists of evaluations, and its
finite part is `RestrictedProduct.mapAlong` of the continuous inverse completion isomorphisms.
(Not in NSW; bookkeeping.) -/
-- blueprint: thm:nf-adele-ring-equiv
theorem AdeleRing.continuous_ofIsGlobalFieldAdeleRing :
    Continuous (AdeleRing.ofIsGlobalFieldAdeleRing K) :=
  (continuous_pi (A := fun w : InfinitePlace K => w.Completion) fun w =>
    RestrictedProduct.continuous_eval (R := fun v : IsGlobalField.Place K => v.completion)
      (Sum.inr w)).prodMk
    (RestrictedProduct.mapAlong_continuous (fun v : IsGlobalField.Place K => v.completion)
      (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K) (fun v => Sum.inl (v.toFinitePlace K))
      (Sum.inl_injective.comp (HeightOneSpectrum.toFinitePlace_injective K)).tendsto_cofinite
      (fun v => (v.adicCompletionRingEquiv K).symm)
      (Filter.Eventually.of_forall fun v _ hx =>
        (HeightOneSpectrum.adicCompletionRingEquiv_symm_mem_adicCompletionIntegers_iff K v).2 hx)
      fun v => (v.adicCompletionRingEquiv K).symm.continuous)

/-- `toIsGlobalFieldAdeleRing` is continuous. It is additive (being inverse to the ring map
`ofIsGlobalFieldAdeleRing`), so it suffices to check continuity at `0`; the adèles of
`NumberField.AdeleRing (𝓞 K) K` integral at every finite place form an open neighbourhood of `0`
(the `𝒪_v` are open), on which `toIsGlobalFieldAdeleRing` factors through the structure map
`∏_v 𝒪_v → 𝔸_K` (Mathlib's `RestrictedProduct.isEmbedding_structureMap`) by a map that is
continuous componentwise. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:nf-adele-ring-equiv
theorem AdeleRing.continuous_toIsGlobalFieldAdeleRing :
    Continuous (AdeleRing.toIsGlobalFieldAdeleRing K) := by
  have hadd (x y : NumberField.AdeleRing (𝓞 K) K) :
      AdeleRing.toIsGlobalFieldAdeleRing K (x + y) =
        AdeleRing.toIsGlobalFieldAdeleRing K x + AdeleRing.toIsGlobalFieldAdeleRing K y :=
    calc AdeleRing.toIsGlobalFieldAdeleRing K (x + y)
        = AdeleRing.toIsGlobalFieldAdeleRing K (AdeleRing.ofIsGlobalFieldAdeleRing K
            (AdeleRing.toIsGlobalFieldAdeleRing K x + AdeleRing.toIsGlobalFieldAdeleRing K y)) := by
          rw [map_add, AdeleRing.ofIsGlobalFieldAdeleRing_toIsGlobalFieldAdeleRing,
            AdeleRing.ofIsGlobalFieldAdeleRing_toIsGlobalFieldAdeleRing]
      _ = _ := AdeleRing.toIsGlobalFieldAdeleRing_ofIsGlobalFieldAdeleRing K _
  refine continuous_of_continuousAt_zero
    (AddMonoidHom.mk' (AdeleRing.toIsGlobalFieldAdeleRing K) hadd) ?_
  -- each component is continuous
  have hc (i : IsGlobalField.Place K) :
      Continuous fun x : NumberField.AdeleRing (𝓞 K) K =>
        AdeleRing.toIsGlobalFieldAdeleRing K x i := by
    rcases i with p | w
    · obtain ⟨v, rfl⟩ : ∃ v : HeightOneSpectrum (𝓞 K), v.toFinitePlace K = p :=
        (finitePlaceEquiv K).surjective p
      exact ((v.adicCompletionRingEquiv K).continuous.comp
        ((RestrictedProduct.continuous_eval v).comp continuous_snd)).congr
          fun x => (AdeleRing.toIsGlobalFieldAdeleRing_apply_inl K x v).symm
    · exact (continuous_apply w).comp continuous_fst
  -- `W`: the open neighbourhood of `0` of adèles integral at every finite place
  let W : Set (NumberField.AdeleRing (𝓞 K) K) := {y | ∀ v, y.2 v ∈ v.adicCompletionIntegers K}
  have hW : IsOpen W := (RestrictedProduct.isOpen_forall_mem fun v : HeightOneSpectrum (𝓞 K) =>
    Valued.isOpen_valuationSubring (v.adicCompletion K)).preimage continuous_snd
  refine ContinuousOn.continuousAt ?_ (hW.mem_nhds fun v => zero_mem _)
  rw [continuousOn_iff_continuous_domRestrict]
  -- on `W`, the map factors through `∏_v 𝒪_v`
  have hint (y : W) (i : IsGlobalField.Place K) :
      AdeleRing.toIsGlobalFieldAdeleRing K y i ∈ (i.integers : Set i.completion) := by
    rcases i with p | w
    · obtain ⟨v, rfl⟩ : ∃ v : HeightOneSpectrum (𝓞 K), v.toFinitePlace K = p :=
        (finitePlaceEquiv K).surjective p
      rw [AdeleRing.toIsGlobalFieldAdeleRing_apply_inl]
      exact (HeightOneSpectrum.adicCompletionRingEquiv_mem_integers_iff K v).2 (y.property v)
    · trivial
  exact RestrictedProduct.isEmbedding_structureMap.continuous.comp
    (continuous_pi fun i => ((hc i).comp continuous_subtypeVal).subtype_mk fun y => hint y i)

/-- For a number field `K`, Mathlib's adèle ring `𝔸_K = K_∞ × 𝔸_K^f` is isomorphic, as a
topological `K`-algebra, to `IsGlobalField.AdeleRing K`: reindex the finite part along
`NumberField.finitePlaceEquiv` and the completion isomorphisms
`HeightOneSpectrum.adicCompletionRingEquiv`; the infinite parts agree. The underlying map is
`toIsGlobalFieldAdeleRing`, the inverse the `K`-algebra map `ofIsGlobalFieldAdeleRing`; both are
continuous. Described componentwise by `NumberField.AdeleRing.isGlobalFieldRingEquiv_apply` and
`isGlobalFieldRingEquiv_symm_apply`. (Not in NSW; this is how Mathlib's objects are reused,
`rem:lean-conventions`, item 6.) -/
-- blueprint: thm:nf-adele-ring-equiv
def AdeleRing.isGlobalFieldRingEquiv :
    NumberField.AdeleRing (𝓞 K) K ≃A[K] IsGlobalField.AdeleRing K :=
  { ({ AdeleRing.ofIsGlobalFieldAdeleRing K with
      invFun := AdeleRing.toIsGlobalFieldAdeleRing K
      left_inv := AdeleRing.toIsGlobalFieldAdeleRing_ofIsGlobalFieldAdeleRing K
      right_inv := AdeleRing.ofIsGlobalFieldAdeleRing_toIsGlobalFieldAdeleRing K } :
        IsGlobalField.AdeleRing K ≃ₐ[K] NumberField.AdeleRing (𝓞 K) K).symm with
    continuous_toFun := AdeleRing.continuous_toIsGlobalFieldAdeleRing K
    continuous_invFun := AdeleRing.continuous_ofIsGlobalFieldAdeleRing K }

/-- The componentwise description of `NumberField.AdeleRing.isGlobalFieldRingEquiv`: the component
at the finite place `toFinitePlace v` is `adicCompletionRingEquiv v` of the `v`-component, and the
archimedean components are unchanged. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:nf-adele-ring-equiv
theorem AdeleRing.isGlobalFieldRingEquiv_apply (x : NumberField.AdeleRing (𝓞 K) K) :
    (∀ v : HeightOneSpectrum (𝓞 K),
      (AdeleRing.isGlobalFieldRingEquiv K x (Sum.inl (v.toFinitePlace K)) :
          (v.toFinitePlace K).completion) =
        v.adicCompletionRingEquiv K (x.2 v)) ∧
    ∀ w : InfinitePlace K,
      (AdeleRing.isGlobalFieldRingEquiv K x (Sum.inr w) : w.Completion) = x.1 w :=
  ⟨AdeleRing.toIsGlobalFieldAdeleRing_apply_inl K x, fun _ => rfl⟩

/-- The componentwise description of the inverse of `NumberField.AdeleRing.isGlobalFieldRingEquiv`:
the `v`-component is the inverse completion isomorphism applied to the component at the finite
place `toFinitePlace v`, and the archimedean components are unchanged. (Not in NSW;
bookkeeping.) -/
-- blueprint: thm:nf-adele-ring-equiv
theorem AdeleRing.isGlobalFieldRingEquiv_symm_apply (a : IsGlobalField.AdeleRing K) :
    (∀ v : HeightOneSpectrum (𝓞 K),
      ((AdeleRing.isGlobalFieldRingEquiv K).symm a).2 v =
        (v.adicCompletionRingEquiv K).symm (a (Sum.inl (v.toFinitePlace K)))) ∧
    ∀ w : InfinitePlace K,
      ((AdeleRing.isGlobalFieldRingEquiv K).symm a).1 w = a (Sum.inr w) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- `NumberField.AdeleRing.isGlobalFieldRingEquiv` is compatible with the embeddings of the
completions at the finite places: it sends Mathlib's `AdeleRing.ofAdicCompletion v y` (`y` at `v`,
`1` elsewhere) to `IsGlobalField.AdeleRing.mulSingle` of `adicCompletionRingEquiv v y` at the
finite place `toFinitePlace v`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:nf-adele-ring-equiv
theorem AdeleRing.isGlobalFieldRingEquiv_ofAdicCompletion (v : HeightOneSpectrum (𝓞 K))
    (y : v.adicCompletion K) :
    AdeleRing.isGlobalFieldRingEquiv K (AdeleRing.ofAdicCompletion (𝓞 K) K v y) =
      IsGlobalField.AdeleRing.mulSingle K (Sum.inl (v.toFinitePlace K))
        (v.adicCompletionRingEquiv K y) := by
  classical
  refine Subtype.ext <| funext fun
    | .inl p => ?_
    | .inr w => (Pi.mulSingle_eq_of_ne (M := IsGlobalField.Place.completion)
        (i := Sum.inl (v.toFinitePlace K)) (i' := Sum.inr w) Sum.inr_ne_inl
        (v.adicCompletionRingEquiv K y)).symm
  obtain ⟨v', rfl⟩ : ∃ v' : HeightOneSpectrum (𝓞 K), v'.toFinitePlace K = p :=
    (finitePlaceEquiv K).surjective p
  refine ((AdeleRing.isGlobalFieldRingEquiv_apply K _).1 v').trans ?_
  by_cases h : v' = v
  · subst h
    exact (congrArg (v'.adicCompletionRingEquiv K) (Pi.mulSingle_eq_same v' y)).trans
      (Pi.mulSingle_eq_same (M := IsGlobalField.Place.completion)
        (Sum.inl (v'.toFinitePlace K)) (v'.adicCompletionRingEquiv K y)).symm
  · have h' : (Sum.inl (v'.toFinitePlace K) : IsGlobalField.Place K) ≠
        Sum.inl (v.toFinitePlace K) :=
      fun h' => h (HeightOneSpectrum.toFinitePlace_injective K (Sum.inl_injective h'))
    exact ((congrArg (v'.adicCompletionRingEquiv K) (Pi.mulSingle_eq_of_ne h y)).trans
      (map_one (v'.adicCompletionRingEquiv K))).trans
        (Pi.mulSingle_eq_of_ne (M := IsGlobalField.Place.completion) h'
          (v.adicCompletionRingEquiv K y)).symm

/-- `NumberField.AdeleRing.isGlobalFieldRingEquiv` is compatible with the embeddings of the
completions at the infinite places: it sends Mathlib's `AdeleRing.ofCompletion w y` (`y` at `w`,
`1` elsewhere) to `IsGlobalField.AdeleRing.mulSingle` of `y` at `w`. (Not in NSW;
bookkeeping.) -/
-- blueprint: thm:nf-adele-ring-equiv
theorem AdeleRing.isGlobalFieldRingEquiv_ofCompletion (w : InfinitePlace K) (y : w.Completion) :
    AdeleRing.isGlobalFieldRingEquiv K (AdeleRing.ofCompletion (𝓞 K) K w y) =
      IsGlobalField.AdeleRing.mulSingle K (Sum.inr w) y := by
  classical
  refine Subtype.ext <| funext fun
    | .inl p => ?_
    | .inr w' => ?_
  · obtain ⟨v', rfl⟩ : ∃ v' : HeightOneSpectrum (𝓞 K), v'.toFinitePlace K = p :=
      (finitePlaceEquiv K).surjective p
    exact (((AdeleRing.isGlobalFieldRingEquiv_apply K _).1 v').trans
      (map_one (v'.adicCompletionRingEquiv K))).trans
        (Pi.mulSingle_eq_of_ne (M := IsGlobalField.Place.completion)
          (i := Sum.inr w) (i' := Sum.inl (v'.toFinitePlace K)) Sum.inl_ne_inr y).symm
  · by_cases h : w' = w
    · subst h
      exact (Pi.mulSingle_eq_same w' y).trans
        (Pi.mulSingle_eq_same (M := IsGlobalField.Place.completion) (Sum.inr w') y).symm
    · exact (Pi.mulSingle_eq_of_ne h y).trans
        (Pi.mulSingle_eq_of_ne (M := IsGlobalField.Place.completion) (i := Sum.inr w)
          (i' := Sum.inr w') (fun h' => h (Sum.inr_injective h')) y).symm

/-- For a number field `K`, the isomorphism of adèle rings induces an isomorphism
`NumberField.IdeleClassGroup (𝓞 K) K ≃* IsGlobalField.IdeleClassGroup K` (it maps principal
idèles onto principal idèles, being a `K`-algebra isomorphism). (Not in NSW; this is how Mathlib's
idèle class group is reused, `rem:lean-conventions`, item 6.) -/
-- blueprint: thm:nf-adele-ring-equiv
def IdeleClassGroup.isGlobalFieldMulEquiv :
    NumberField.IdeleClassGroup (𝓞 K) K ≃* IsGlobalField.IdeleClassGroup K :=
  QuotientGroup.congr _ _
    (Units.mapEquiv (AdeleRing.isGlobalFieldRingEquiv K).toAlgEquiv.toMulEquiv) <| by
      rw [IdeleGroup.principalSubgroup, IsGlobalField.IdeleGroup.principalSubgroup,
        MonoidHom.map_range]
      congr 1
      ext x
      exact (AdeleRing.isGlobalFieldRingEquiv K).commutes x

/-- `NumberField.IdeleClassGroup.isGlobalFieldMulEquiv` is compatible with the embeddings of the
units of the completions at the finite places, through `adicCompletionRingEquiv`. (Not in NSW;
bookkeeping.) -/
-- blueprint: thm:nf-adele-ring-equiv
theorem IdeleClassGroup.isGlobalFieldMulEquiv_ofAdicCompletion (v : HeightOneSpectrum (𝓞 K))
    (y : (v.adicCompletion K)ˣ) :
    IdeleClassGroup.isGlobalFieldMulEquiv K (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v y) =
      IsGlobalField.IdeleClassGroup.ofCompletion K (Sum.inl (v.toFinitePlace K))
        (Units.mapEquiv (v.adicCompletionRingEquiv K).toMulEquiv y) :=
  congrArg QuotientGroup.mk (Units.ext (AdeleRing.isGlobalFieldRingEquiv_ofAdicCompletion K v y))

/-- `NumberField.IdeleClassGroup.isGlobalFieldMulEquiv` is compatible with the embeddings of the
units of the completions at the infinite places. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:nf-adele-ring-equiv
theorem IdeleClassGroup.isGlobalFieldMulEquiv_ofCompletion (w : InfinitePlace K)
    (y : (w.Completion)ˣ) :
    IdeleClassGroup.isGlobalFieldMulEquiv K (IdeleClassGroup.ofCompletion (𝓞 K) K w y) =
      IsGlobalField.IdeleClassGroup.ofCompletion K (Sum.inr w) y :=
  congrArg QuotientGroup.mk (Units.ext (AdeleRing.isGlobalFieldRingEquiv_ofCompletion K w y))

end NumberField

namespace FunctionField

variable (Fq K : Type*) [Field Fq] [DecidableEq (RatFunc Fq)] [Field K]
  [Algebra Fq[X] K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
  [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K] [IsGlobalField K]

omit [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K] [IsGlobalField K] in
/-- **A function field has finitely many places over `∞`** (NSW VIII §1, implicit: the set of
places of `K` over the place `∞` of `𝔽_q(t)` is finite). Every height-one prime `w` of
`ringOfIntegersAtInfinity Fq K` lies over a nonzero prime of the discrete valuation ring `𝒪_∞`
(`HeightOneSpectrum.under`, the extension being integral), that is over its maximal ideal, so `w`
contains the uniformiser `t⁻¹`; and only finitely many height-one primes divide the nonzero ideal
`(t⁻¹)` (`Ideal.finite_factors`). -/
-- blueprint: def:ff-adele-ring
instance InfinitePlace.instFinite : Finite (InfinitePlace Fq K) := by
  set A := (RatFunc.inftyValuation Fq).valuationSubring
  have : Algebra.IsIntegral A (ringOfIntegersAtInfinity Fq K) :=
    inferInstanceAs (Algebra.IsIntegral A (integralClosure A K))
  have hlt : RatFunc.inftyValuation Fq RatFunc.X⁻¹ < 1 := by
    rw [map_inv₀, RatFunc.inftyValuation.X]
    simp
  let π : A := ⟨RatFunc.X⁻¹, (Valuation.mem_valuationSubring_iff _ _).2 hlt.le⟩
  have hπ : π ∈ IsLocalRing.maximalIdeal A := by
    rw [ValuationSubring.valuation_lt_one_iff,
      ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one]
    exact hlt
  have hπ0 : algebraMap A (ringOfIntegersAtInfinity Fq K) π ≠ 0 := fun h => by
    have h' : algebraMap (RatFunc Fq) K RatFunc.X⁻¹ = 0 :=
      (congrArg (algebraMap (ringOfIntegersAtInfinity Fq K) K) h).trans (map_zero _)
    simp [RatFunc.X_ne_zero] at h'
  refine Set.finite_univ_iff.mp ((Ideal.finite_factors
    (I := Ideal.span {algebraMap A (ringOfIntegersAtInfinity Fq K) π}) ?_).subset fun w _ => ?_)
  · rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hπ0
  · rw [Set.mem_ofPred_eq, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    have hw : π ∈ (w.under A).asIdeal := IsLocalRing.eq_maximalIdeal (w.under A).isMaximal ▸ hπ
    exact hw

omit [IsGlobalField K] in
/-- **The places of a function field.** For `K / 𝔽_q(t)` finite separable with `𝔽_q` finite, the
height-one primes of `ringOfIntegers Fq K` and the places over `∞` are all the places of `K`
(NSW VIII §1, implicit): `K` has characteristic `p > 0`, so it has no archimedean place
(`NumberField.InfinitePlace.isEmpty_of_charP`, `thm:infinite-place-global`), and its finite places
are the images of the two summands under `toFinitePlace` (`FunctionField.finitePlaceEquiv`). -/
-- blueprint: def:ff-adele-ring
def placeEquiv [Finite Fq] :
    HeightOneSpectrum (ringOfIntegers Fq K) ⊕ InfinitePlace Fq K ≃ IsGlobalField.Place K :=
  have : Fact (ringChar Fq).Prime := ⟨CharP.prime_ringChar Fq⟩
  have : CharP K (ringChar Fq) := charP_of_injective_ringHom
    ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))).injective (ringChar Fq)
  have := NumberField.InfinitePlace.isEmpty_of_charP K (ringChar Fq)
  (finitePlaceEquiv Fq K).trans (Equiv.sumEmpty _ _).symm

omit [IsGlobalField K] in
/-- `placeEquiv` is `toFinitePlace` on the height-one primes of `ringOfIntegers Fq K`. -/
-- blueprint: def:ff-adele-ring
@[simp]
theorem placeEquiv_inl [Finite Fq] (v : HeightOneSpectrum (ringOfIntegers Fq K)) :
    placeEquiv Fq K (.inl v) = .inl (HeightOneSpectrum.toFinitePlace K v) :=
  rfl

omit [IsGlobalField K] in
/-- `placeEquiv` is `toFinitePlace` on the places over `∞`. -/
-- blueprint: def:ff-adele-ring
@[simp]
theorem placeEquiv_inr [Finite Fq] (w : InfinitePlace Fq K) :
    placeEquiv Fq K (.inr w) = .inl (HeightOneSpectrum.toFinitePlace K w) :=
  rfl

/-- **Maps into a restricted product, through a principal factor.** A map `f` into
`Πʳ i, [R i, A i]_[𝓕]` whose values all lie in `A i` for every `i` in a fixed set `T` with
`𝓕 ≤ 𝓟 T` is continuous as soon as each coordinate `x ↦ f x i` is: it factors through
`Πʳ i, [R i, A i]_[𝓟 T]`, which carries the product topology
(`RestrictedProduct.continuous_rng_of_principal_iff_forall`), followed by the continuous inclusion
(`RestrictedProduct.continuous_inclusion`). (Not in NSW: a general fact about restricted products,
in the namespace Mathlib would use; here it gives the continuity of the inverse of
`FunctionField.adeleRingEquiv`.) -/
-- blueprint: def:ff-adele-ring
theorem _root_.RestrictedProduct.continuous_rng_of_le_principal {ι : Type*} {R : ι → Type*}
    {A : (i : ι) → Set (R i)} [∀ i, TopologicalSpace (R i)] {𝓕 : Filter ι} {T : Set ι}
    (hT : 𝓕 ≤ Filter.principal T) {X : Type*} [TopologicalSpace X]
    {f : X → Πʳ i, [R i, A i]_[𝓕]} (hf : ∀ x, ∀ i ∈ T, f x i ∈ A i)
    (hc : ∀ i, Continuous fun x => f x i) : Continuous f :=
  (RestrictedProduct.continuous_inclusion hT).comp
    (RestrictedProduct.continuous_rng_of_principal_iff_forall.2 hc : Continuous fun x =>
      RestrictedProduct.mk (A := A) (f x) (Filter.eventually_principal.2 (hf x)))

/-- **Function-field adèles as a product.** For `K / 𝔽_q(t)` finite separable, the adèle ring over
all places of `K` is isomorphic, as a topological `K`-algebra, to Mathlib's finite adèle ring of
`ringOfIntegers Fq K` times the product of the completions at the places over `∞`. This realises
the "function-field adèle ring over ALL places" of the spec brief and lets function-field proofs
use Mathlib's `FiniteAdeleRing`. Pinned by `FunctionField.adeleRingEquiv_apply`. (NSW VIII §1.)

Construction: the places of `K` are the height-one primes of `ringOfIntegers Fq K` and the
finitely many places over `∞` (`FunctionField.placeEquiv`, `InfinitePlace.instFinite`), and at
each of them the completion is identified with Mathlib's `adicCompletion` by
`HeightOneSpectrum.adicCompletionRingEquiv`, which matches the integer rings. The forward map
takes the components through these isomorphisms; the inverse reassembles a pair along
`placeEquiv` (`Equiv.piCongrLeft`). The forward map is continuous componentwise
(`RestrictedProduct.mapAlong_continuous`); the inverse by the universal property of the
restricted product with parameters (`RestrictedProduct.continuous_dom_prod_right`): on the pairs
integral on a cofinite set `S` of finite places it lands in the adèles integral on the image of
`S` (`RestrictedProduct.continuous_rng_of_le_principal`). -/
-- blueprint: def:ff-adele-ring
def adeleRingEquiv [Finite Fq] :
    IsGlobalField.AdeleRing K ≃A[K]
      FiniteAdeleRing (ringOfIntegers Fq K) K ×
        ((w : FunctionField.InfinitePlace Fq K) → w.adicCompletion K) where
  -- v4.37.0-rc1: `AlgEquiv` dropped `commutes'` (now derived) for a primitive `map_smul'`. Build
  -- `toAlgEquiv` from the component-wise ring equivalence via `AlgEquiv.ofCommutes` (the old
  -- `ofRingEquiv`), reusing the algebra-map compatibility proof; Mathlib derives `map_smul'`.
  -- (Proving `map_smul'` by hand here makes the structure elaboration time out.)
  toAlgEquiv := AlgEquiv.ofCommutes
    { toFun := fun x =>
        (⟨fun v => (v.adicCompletionRingEquiv K).symm (x (Sum.inl (v.toFinitePlace K))),
          ((Sum.inl_injective.comp (HeightOneSpectrum.toFinitePlace_injective K)).tendsto_cofinite
            |>.eventually x.property).mono fun v hv =>
            (HeightOneSpectrum.adicCompletionRingEquiv_symm_mem_adicCompletionIntegers_iff K v).2
              hv⟩,
        fun w => (w.adicCompletionRingEquiv K).symm (x (Sum.inl (w.toFinitePlace K))))
      invFun := fun y =>
        ⟨Equiv.piCongrLeft IsGlobalField.Place.completion (placeEquiv Fq K)
          (Sum.rec (motive := fun i => IsGlobalField.Place.completion (placeEquiv Fq K i))
            (fun v => v.adicCompletionRingEquiv K (y.1 v))
            (fun w => w.adicCompletionRingEquiv K (y.2 w))), by
          rw [Filter.eventually_cofinite]
          refine (((Filter.eventually_cofinite.1 y.1.property).image
            fun v => placeEquiv Fq K (.inl v)).union
            (Set.finite_range fun w => placeEquiv Fq K (.inr w))).subset fun p hp => ?_
          obtain ⟨i, rfl⟩ := (placeEquiv Fq K).surjective p
          rcases i with v | w
          · refine Or.inl ⟨v, fun h => hp ?_, rfl⟩
            exact (congrArg (· ∈ IsGlobalField.Place.integers (placeEquiv Fq K (.inl v)))
              (Equiv.piCongrLeft_apply_apply IsGlobalField.Place.completion (placeEquiv Fq K) _
                (.inl v))).mpr
                  ((HeightOneSpectrum.adicCompletionRingEquiv_mem_integers_iff K v).2 h)
          · exact Or.inr ⟨w, rfl⟩⟩
      left_inv := fun x => Subtype.ext <| _root_.funext fun p => by
        obtain ⟨i, rfl⟩ := (placeEquiv Fq K).surjective p
        refine (Equiv.piCongrLeft_apply_apply _ _ _ i).trans ?_
        rcases i with v | w
        · exact (v.adicCompletionRingEquiv K).apply_symm_apply _
        · exact (w.adicCompletionRingEquiv K).apply_symm_apply _
      right_inv := fun y => by
        refine Prod.ext (FiniteAdeleRing.ext K fun v => ?_) (_root_.funext fun w => ?_)
        · exact (congrArg (v.adicCompletionRingEquiv K).symm
            (Equiv.piCongrLeft_apply_apply _ (placeEquiv Fq K) _ (.inl v))).trans
            ((v.adicCompletionRingEquiv K).symm_apply_apply _)
        · exact (congrArg (w.adicCompletionRingEquiv K).symm
            (Equiv.piCongrLeft_apply_apply _ (placeEquiv Fq K) _ (.inr w))).trans
            ((w.adicCompletionRingEquiv K).symm_apply_apply _)
      map_mul' := fun x y => Prod.ext
        (FiniteAdeleRing.ext K fun v => map_mul (v.adicCompletionRingEquiv K).symm _ _)
        (_root_.funext fun w => map_mul (w.adicCompletionRingEquiv K).symm _ _)
      map_add' := fun x y => Prod.ext
        (FiniteAdeleRing.ext K fun v => map_add (v.adicCompletionRingEquiv K).symm _ _)
        (_root_.funext fun w => map_add (w.adicCompletionRingEquiv K).symm _ _) }
    (fun k => Prod.ext
      (FiniteAdeleRing.ext K fun v => AlgHomClass.commutes (v.adicCompletionRingEquiv K).symm k)
      (_root_.funext fun w => AlgHomClass.commutes (w.adicCompletionRingEquiv K).symm k))
  continuous_toFun := by
    refine .prodMk ?_ (continuous_pi fun w => (w.adicCompletionRingEquiv K).symm.continuous.comp
      (RestrictedProduct.continuous_eval _))
    exact RestrictedProduct.mapAlong_continuous (fun p : IsGlobalField.Place K => p.completion)
      (fun v : HeightOneSpectrum (ringOfIntegers Fq K) => v.adicCompletion K)
      (fun v => Sum.inl (v.toFinitePlace K))
      (Sum.inl_injective.comp (HeightOneSpectrum.toFinitePlace_injective K)).tendsto_cofinite
      (fun v => (v.adicCompletionRingEquiv K).symm)
      (.of_forall fun v _ hx =>
        (HeightOneSpectrum.adicCompletionRingEquiv_symm_mem_adicCompletionIntegers_iff K v).2 hx)
      fun v => (v.adicCompletionRingEquiv K).symm.continuous
  continuous_invFun := by
    refine (RestrictedProduct.continuous_dom_prod_right
      (fun v => Valued.isOpen_valuationSubring (v.adicCompletion K))).2 fun S hS => ?_
    have hT : Filter.cofinite ≤ Filter.principal (placeEquiv Fq K '' (Sum.inl '' S)) := by
      rw [Filter.le_principal_iff, Filter.mem_cofinite]
      refine (((Filter.mem_cofinite.1 (Filter.le_principal_iff.1 hS)).image
        fun v => placeEquiv Fq K (.inl v)).union
        (Set.finite_range fun w => placeEquiv Fq K (.inr w))).subset fun p hp => ?_
      obtain ⟨i, rfl⟩ := (placeEquiv Fq K).surjective p
      rcases i with v | w
      · exact Or.inl ⟨v, fun hv => hp ⟨.inl v, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      · exact Or.inr ⟨w, rfl⟩
    refine RestrictedProduct.continuous_rng_of_le_principal hT ?_ fun p => ?_
    · rintro y _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact (congrArg (· ∈ IsGlobalField.Place.integers (placeEquiv Fq K (.inl v)))
        (Equiv.piCongrLeft_apply_apply IsGlobalField.Place.completion (placeEquiv Fq K) _
          (.inl v))).mpr ((HeightOneSpectrum.adicCompletionRingEquiv_mem_integers_iff K v).2
            (y.1.property hv))
    · obtain ⟨i, rfl⟩ := (placeEquiv Fq K).surjective p
      rcases i with v | w
      · refine (continuous_congr fun y => ?_).2 ((v.adicCompletionRingEquiv K).continuous.comp
          ((RestrictedProduct.continuous_eval v).comp continuous_fst))
        exact Equiv.piCongrLeft_apply_apply _ _ _ _
      · refine (continuous_congr fun y => ?_).2 ((w.adicCompletionRingEquiv K).continuous.comp
          ((continuous_apply w).comp continuous_snd))
        exact Equiv.piCongrLeft_apply_apply _ _ _ _

/-- The componentwise description of `FunctionField.adeleRingEquiv`, through the completion
isomorphisms `HeightOneSpectrum.adicCompletionRingEquiv`. -/
-- blueprint: def:ff-adele-ring
theorem adeleRingEquiv_apply [Finite Fq] (x : IsGlobalField.AdeleRing K) :
    (∀ v : HeightOneSpectrum (ringOfIntegers Fq K),
      (adeleRingEquiv Fq K x).1 v =
        (v.adicCompletionRingEquiv K).symm (x (Sum.inl (v.toFinitePlace K)))) ∧
    ∀ w : FunctionField.InfinitePlace Fq K,
      (adeleRingEquiv Fq K x).2 w =
        (w.adicCompletionRingEquiv K).symm (x (Sum.inl (w.toFinitePlace K))) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- **`𝔸_K / K` is compact for a function field**, in the product of Mathlib's finite adèles of
`ringOfIntegers Fq K` and the completions at the places over `∞` (the target of
`FunctionField.adeleRingEquiv`): some compact `C` has `𝔸_K = K + C`. (NSW VIII §1 refers to standard
texts; proof not in NSW.)

Strong approximation for the ring of integers `R`
(`IsDedekindDomain.FiniteAdeleRing.exists_forall_sub_mem_adicCompletionIntegers`) makes the finite
part integral up to `y₁ ∈ K`. The places over `∞` are the finitely many height-one primes of the
ring of integers at infinity `R_∞` (`InfinitePlace.instFinite`), so strong approximation for `R_∞`
makes the remaining components at `∞` integral up to `y₂ ∈ K`. By the finiteness of the genus
(`finite_quotient_ringOfIntegers_sup_ringOfIntegersAtInfinity`), `y₂ = q + r + s` with `r ∈ R`,
`s ∈ R_∞` and `q` the representative of the class of `y₂` in the finite group `K ⧸ (R + R_∞)`;
then `a - (y₁ + r)` is integral at the finite places and congruent to `q` modulo `𝒪_w` at the
places over `∞`. `C` is the finite union over the classes `q` of these compact sets; `𝒪_w` is
compact, being carried by `HeightOneSpectrum.adicCompletionRingEquiv` onto the integers at the
finite place `toFinitePlace w`. -/
-- blueprint: thm:adele-discrete-cocompact
theorem exists_isCompact_forall_exists_sub_mem [Finite Fq] :
    ∃ C : Set (FiniteAdeleRing (ringOfIntegers Fq K) K ×
        ((w : FunctionField.InfinitePlace Fq K) → w.adicCompletion K)), IsCompact C ∧
      ∀ a, ∃ x : K, a - algebraMap K _ x ∈ C := by
  set H := (ringOfIntegers Fq K).toSubring.toAddSubgroup ⊔
    (ringOfIntegersAtInfinity Fq K).toSubring.toAddSubgroup
  have : Finite (K ⧸ H) := finite_quotient_ringOfIntegers_sup_ringOfIntegersAtInfinity Fq K
  -- `𝒪_w` is compact at the places over `∞`: `adicCompletionRingEquiv` carries it onto the
  -- integers at the finite place `toFinitePlace w`
  have hcpt (w : InfinitePlace Fq K) :
      IsCompact (w.adicCompletionIntegers K : Set (w.adicCompletion K)) := by
    have h : IsCompact ((w.toFinitePlace K).integers : Set (w.toFinitePlace K).completion) :=
      isCompact_iff_compactSpace.2 (HeightOneSpectrum.instCompactSpaceAdicCompletionIntegers K
        (w.toFinitePlace K).toHeightOneSpectrum)
    have he : (w.adicCompletionIntegers K : Set (w.adicCompletion K)) =
        (w.adicCompletionRingEquiv K).toHomeomorph ⁻¹'
          ((w.toFinitePlace K).integers : Set (w.toFinitePlace K).completion) := by
      ext x
      exact (HeightOneSpectrum.adicCompletionRingEquiv_mem_integers_iff K w).symm
    rw [he]
    exact (Homeomorph.isCompact_preimage _).2 h
  -- at the places over `∞`: the translates of `∏_w 𝒪_w` by the representatives of `K ⧸ H`
  let D (c : K ⧸ H) : Set ((w : InfinitePlace Fq K) → w.adicCompletion K) :=
    Set.univ.pi fun w ↦
      {u | u - algebraMap K (w.adicCompletion K) c.out ∈ w.adicCompletionIntegers K}
  have hD (c : K ⧸ H) : IsCompact (D c) := isCompact_univ_pi fun w ↦ by
    have he : {u | u - algebraMap K (w.adicCompletion K) c.out ∈ w.adicCompletionIntegers K} =
        (· + algebraMap K (w.adicCompletion K) c.out) ''
          (w.adicCompletionIntegers K : Set (w.adicCompletion K)) := by
      ext u
      refine ⟨fun hu ↦ ⟨_, hu, sub_add_cancel _ _⟩, ?_⟩
      rintro ⟨o, ho, rfl⟩
      rwa [Set.mem_ofPred_eq, add_sub_cancel_right]
    rw [he]
    exact (hcpt w).image (continuous_id.add continuous_const)
  refine ⟨⋃ c : K ⧸ H, {b : FiniteAdeleRing (ringOfIntegers Fq K) K |
      ∀ v, b v ∈ v.adicCompletionIntegers K} ×ˢ D c,
    isCompact_iUnion fun c ↦
      FiniteAdeleRing.isCompact_setOf_forall_mem_adicCompletionIntegers.prod (hD c),
    fun a ↦ ?_⟩
  -- strong approximation away from `∞`, then at the finitely many places over `∞`
  obtain ⟨y₁, hy₁⟩ := FiniteAdeleRing.exists_forall_sub_mem_adicCompletionIntegers a.1
  obtain ⟨y₂, hy₂⟩ := FiniteAdeleRing.exists_forall_sub_mem_adicCompletionIntegers
    (⟨fun w ↦ a.2 w - algebraMap K (w.adicCompletion K) y₁,
      Filter.eventually_cofinite.2 (Set.toFinite _)⟩ :
        FiniteAdeleRing (ringOfIntegersAtInfinity Fq K) K)
  -- `y₂ = q + r + s` with `q` the representative of its class, `r ∈ R` and `s ∈ R_∞`
  obtain ⟨r, hr, s, hs, hrs⟩ := AddSubgroup.mem_sup.1
    (QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (y₂ : K ⧸ H)))
  refine ⟨y₁ + r, Set.mem_iUnion.2 ⟨(y₂ : K ⧸ H), fun v ↦ ?_, fun w _ ↦ ?_⟩⟩
  · -- the finite places: `a_v - y₁ - r ∈ 𝒪_v`
    obtain ⟨r, rfl⟩ : ∃ r' : ringOfIntegers Fq K, algebraMap _ K r' = r := ⟨⟨r, hr⟩, rfl⟩
    rw [map_add, ← sub_sub]
    refine sub_mem (hy₁ v) ?_
    rw [← IsScalarTower.algebraMap_apply]
    exact v.algebraMap_mem_adicCompletionIntegers r
  · -- the places over `∞`: `a_w - y₁ - r - q = (a_w - y₁ - y₂) + s ∈ 𝒪_w`
    generalize (y₂ : K ⧸ H).out = q at hrs ⊢
    have hy : y₂ = q + (r + s) := by rw [hrs, add_neg_cancel_left]
    have hs' : algebraMap K (w.adicCompletion K) s ∈ w.adicCompletionIntegers K := by
      obtain ⟨s, rfl⟩ : ∃ s' : ringOfIntegersAtInfinity Fq K, algebraMap _ K s' = s :=
        ⟨⟨s, hs⟩, rfl⟩
      rw [← IsScalarTower.algebraMap_apply]
      exact w.algebraMap_mem_adicCompletionIntegers s
    have e : (a - algebraMap K _ (y₁ + r)).2 w = a.2 w - algebraMap K (w.adicCompletion K) y₁ -
        algebraMap K (w.adicCompletion K) r := by
      rw [map_add, ← sub_sub]
      rfl
    have e' : a.2 w - algebraMap K (w.adicCompletion K) y₁ - algebraMap K (w.adicCompletion K) r -
        algebraMap K (w.adicCompletion K) q = a.2 w - algebraMap K (w.adicCompletion K) y₁ -
          algebraMap K (w.adicCompletion K) y₂ + algebraMap K (w.adicCompletion K) s := by
      rw [hy, map_add, map_add]
      ring
    rw [Set.mem_ofPred_eq, e, e']
    exact add_mem (hy₂ w) hs'

end FunctionField

namespace IsGlobalField

variable (K : Type*) [Field K]

/-- `𝔸_K / K` is compact. (NSW VIII §1 refers to standard texts; proof not in NSW.)

It suffices to find a compact `C ⊆ 𝔸_K` with `𝔸_K = K + C`: then `C` maps onto the quotient. For a
number field, `C` is the image under `NumberField.AdeleRing.isGlobalFieldRingEquiv` of the compact
set of `NumberField.AdeleRing.exists_isCompact_forall_exists_sub_mem` (Mathlib's adèles); for a
global field of characteristic `p`, the image under `FunctionField.adeleRingEquiv`, for a
separable presentation over `𝔽_p(t)` (`exists_isSeparable_functionField`), of the compact set of
`FunctionField.exists_isCompact_forall_exists_sub_mem`; both isomorphisms are continuous
`K`-algebra isomorphisms. (Deviation from the blueprint's first sketch, a reduction to `ℚ` and
`𝔽_p(t)` through `𝔸_K ≅ 𝔸_k ⊗_k K`: strong approximation and the lattice of integers at the
infinite places replace the base change of adèles. The statement sits after the comparison
isomorphisms it is proved with.) -/
-- blueprint: thm:adele-discrete-cocompact
theorem AdeleRing.compactSpace_quotient [IsGlobalField K] :
    CompactSpace (AdeleRing K ⧸ (algebraMap K (AdeleRing K)).range.toAddSubgroup) := by
  -- a compact `C` with `𝔸_K = K + C`
  obtain ⟨C, hC, hKC⟩ : ∃ C : Set (AdeleRing K), IsCompact C ∧
      ∀ a, ∃ x : K, a - algebraMap K (AdeleRing K) x ∈ C := by
    obtain _ | ⟨p, _, alg, hfin⟩ := IsGlobalField.out (K := K)
    · -- number fields: transport along `NumberField.AdeleRing.isGlobalFieldRingEquiv`
      obtain ⟨C, hC, hKC⟩ := NumberField.AdeleRing.exists_isCompact_forall_exists_sub_mem K
      set e := NumberField.AdeleRing.isGlobalFieldRingEquiv K
      refine ⟨e '' C, hC.image e.continuous, fun a ↦ ?_⟩
      obtain ⟨x, hx⟩ := hKC (e.symm a)
      refine ⟨x, _, hx, ?_⟩
      rw [map_sub, ContinuousAlgEquiv.apply_symm_apply, AlgHomClass.commutes]
    · -- global fields of characteristic `p`: transport along `FunctionField.adeleRingEquiv`
      have : CharP K p :=
        charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) K).injective p
      clear hfin alg
      classical
      obtain ⟨_, _, _⟩ := exists_isSeparable_functionField K p
      let : Algebra (ZMod p)[X] K :=
        ((algebraMap (RatFunc (ZMod p)) K).comp (algebraMap (ZMod p)[X] _)).toAlgebra
      have : IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) K := .of_algebraMap_eq fun _ ↦ rfl
      obtain ⟨C, hC, hKC⟩ := FunctionField.exists_isCompact_forall_exists_sub_mem (ZMod p) K
      set e := FunctionField.adeleRingEquiv (ZMod p) K
      refine ⟨e.symm '' C, hC.image e.symm.continuous, fun a ↦ ?_⟩
      obtain ⟨x, hx⟩ := hKC (e a)
      refine ⟨x, _, hx, ?_⟩
      rw [map_sub, ContinuousAlgEquiv.symm_apply_apply, AlgHomClass.commutes]
  -- the quotient map is onto from `C`
  have h : QuotientAddGroup.mk '' C =
      (Set.univ : Set (AdeleRing K ⧸ (algebraMap K (AdeleRing K)).range.toAddSubgroup)) := by
    refine Set.eq_univ_of_forall fun c ↦ ?_
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨x, hx⟩ := hKC a
    exact ⟨_, hx, QuotientAddGroup.eq.2 (Subring.mem_toAddSubgroup.2
      (RingHom.mem_range.2 ⟨x, by rw [neg_sub, sub_add_cancel]⟩))⟩
  rw [← isCompact_univ_iff, ← h]
  exact hC.image continuous_quot_mk

end IsGlobalField
