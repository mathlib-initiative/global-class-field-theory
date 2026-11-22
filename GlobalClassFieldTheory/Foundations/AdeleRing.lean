/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.LocalFieldAtPlace
public import Mathlib.NumberTheory.NumberField.AdeleRing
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

* `NumberField.AdeleRing.isGlobalFieldRingEquiv_apply`,
  `NumberField.AdeleRing.isGlobalFieldRingEquiv_symm_apply`: the comparison isomorphism
  componentwise; `NumberField.AdeleRing.isGlobalFieldRingEquiv_ofAdicCompletion`,
  `NumberField.AdeleRing.isGlobalFieldRingEquiv_ofCompletion` and their idèle class group
  versions: it is compatible with the embeddings of the completions.
* `IsGlobalField.AdeleRing.instLocallyCompactSpace`: `𝔸_K` is locally compact.
* `IsGlobalField.AdeleRing.discreteTopology_principalSubgroup`,
  `IsGlobalField.AdeleRing.compactSpace_quotient`: `K ⊆ 𝔸_K` is discrete and cocompact.
* `RestrictedProduct.continuous_unitsEquiv`, `RestrictedProduct.continuous_unitsEquiv_symm`: for a
  restricted product with respect to open submonoids, the canonical isomorphism from its units to
  the restricted product of the unit groups is a homeomorphism.
* `IsGlobalField.IdeleGroup.discreteTopology_principalSubgroup`,
  `IsGlobalField.IdeleGroup.isClosed_principalSubgroup`,
  `IsGlobalField.IdeleClassGroup.instT2Space`.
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

/-- The principal idèles form a discrete subgroup of `J_K` (NSW VIII §1: "`kˣ` is a discrete,
closed subgroup"). -/
-- blueprint: thm:idele-topology
theorem IdeleGroup.discreteTopology_principalSubgroup [IsGlobalField K] :
    DiscreteTopology (IdeleGroup.principalSubgroup K) :=
  sorry

/-- The principal idèles form a closed subgroup of `J_K`. -/
-- blueprint: thm:idele-topology
theorem IdeleGroup.isClosed_principalSubgroup [IsGlobalField K] :
    IsClosed (IdeleGroup.principalSubgroup K : Set (IdeleGroup K)) :=
  sorry

/-- The idèle class group is Hausdorff (so a Hausdorff locally compact topological group). -/
-- blueprint: thm:idele-topology
instance IdeleClassGroup.instT2Space [IsGlobalField K] : T2Space (IdeleClassGroup K) :=
  sorry

/-- The diagonal image of a global field `K` in `𝔸_K` is discrete. (NSW VIII §1 refers to standard
texts; proof not in NSW.) -/
-- blueprint: thm:adele-discrete-cocompact
theorem AdeleRing.discreteTopology_principalSubgroup [IsGlobalField K] :
    DiscreteTopology (algebraMap K (AdeleRing K)).range :=
  sorry

/-- `𝔸_K / K` is compact. (NSW VIII §1 refers to standard texts; proof not in NSW.) -/
-- blueprint: thm:adele-discrete-cocompact
theorem AdeleRing.compactSpace_quotient [IsGlobalField K] :
    CompactSpace (AdeleRing K ⧸ (algebraMap K (AdeleRing K)).range.toAddSubgroup) :=
  sorry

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
  toFun x := (⟨fun v => (v.adicCompletionRingEquiv K).symm (x (Sum.inl (v.toFinitePlace K))),
      ((Sum.inl_injective.comp (HeightOneSpectrum.toFinitePlace_injective K)).tendsto_cofinite
        |>.eventually x.property).mono fun v hv =>
        (HeightOneSpectrum.adicCompletionRingEquiv_symm_mem_adicCompletionIntegers_iff K v).2 hv⟩,
    fun w => (w.adicCompletionRingEquiv K).symm (x (Sum.inl (w.toFinitePlace K))))
  invFun y := ⟨Equiv.piCongrLeft IsGlobalField.Place.completion (placeEquiv Fq K)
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
            (.inl v))).mpr ((HeightOneSpectrum.adicCompletionRingEquiv_mem_integers_iff K v).2 h)
      · exact Or.inr ⟨w, rfl⟩⟩
  left_inv x := Subtype.ext <| _root_.funext fun p => by
    obtain ⟨i, rfl⟩ := (placeEquiv Fq K).surjective p
    refine (Equiv.piCongrLeft_apply_apply _ _ _ i).trans ?_
    rcases i with v | w
    · exact (v.adicCompletionRingEquiv K).apply_symm_apply _
    · exact (w.adicCompletionRingEquiv K).apply_symm_apply _
  right_inv y := by
    refine Prod.ext (FiniteAdeleRing.ext K fun v => ?_) (_root_.funext fun w => ?_)
    · exact (congrArg (v.adicCompletionRingEquiv K).symm
        (Equiv.piCongrLeft_apply_apply _ (placeEquiv Fq K) _ (.inl v))).trans
        ((v.adicCompletionRingEquiv K).symm_apply_apply _)
    · exact (congrArg (w.adicCompletionRingEquiv K).symm
        (Equiv.piCongrLeft_apply_apply _ (placeEquiv Fq K) _ (.inr w))).trans
        ((w.adicCompletionRingEquiv K).symm_apply_apply _)
  map_mul' x y := Prod.ext
    (FiniteAdeleRing.ext K fun v => map_mul (v.adicCompletionRingEquiv K).symm _ _)
    (_root_.funext fun w => map_mul (w.adicCompletionRingEquiv K).symm _ _)
  map_add' x y := Prod.ext
    (FiniteAdeleRing.ext K fun v => map_add (v.adicCompletionRingEquiv K).symm _ _)
    (_root_.funext fun w => map_add (w.adicCompletionRingEquiv K).symm _ _)
  commutes' k := Prod.ext
    (FiniteAdeleRing.ext K fun v => AlgHomClass.commutes (v.adicCompletionRingEquiv K).symm k)
    (_root_.funext fun w => AlgHomClass.commutes (w.adicCompletionRingEquiv K).symm k)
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

end FunctionField
