/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ColimitReflect
public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInflation
public import CFT.RepresentationTheory.Homological.ContCohomology.LowDegree
public import GlobalClassFieldTheory.Foundations.LocalFieldAtPlace
public import LocalClassFieldTheory.TateDuality.AbsoluteGaloisGroupDuality
public import LocalClassFieldTheory.Unramified.MaximalUnramified
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# The restricted product of local cohomology groups

For a global field `K`, a topological `G_K = Aut(K̄/K)`-module `A` and a degree `i`, this file
defines the group `P^i(K, A)` in which the global Poitou–Tate sequence lives: the restricted
product, over all places `v` of `K`, of the local cohomology groups `H^i(K_v, A)` with respect to
the unramified subgroups (Neukirch–Schmidt–Wingberg VIII §6).

For each place `v`, the completion `K_v` has absolute Galois group `G_{K_v}` and the embedding
`K → K_v` induces `G_{K_v} → G_K` (`Field.absoluteGaloisGroup.map`); restricting `A` along it gives
the local module `localRestriction A v`, whose continuous cohomology receives the localisation map
at `v` and into which `ContinuousCohomology.tateShafarevich` is the intersection of the kernels.

At a finite place `v` the unramified classes are those inflated from the unramified quotient
`G_{K_v} ⧸ I_v`, where `I_v = Aut(K̄_v/K_vⁿʳ)` is the inertia subgroup, the automorphisms fixing the
maximal unramified extension `K_vⁿʳ` of the local field `K_v` pointwise; at an archimedean place
every class counts as unramified.

## Main definitions

* `Field.absoluteGaloisGroup.inertiaSubgroup`: the inertia subgroup `I_K = Aut(K̄/Kⁿʳ)` of the
  absolute Galois group of a nonarchimedean local field `K`.
* `ContinuousCohomology.localRestriction`: the restriction of `A` to the decomposition group at `v`.
* `ContinuousCohomology.unramifiedSubgroup`: the unramified classes `H^i_{nr}(K_v, A)`.
* `ContinuousCohomology.restrictedLocalCohomology`: the restricted product `P^i(K, A)`.
* `ContinuousCohomology.restrictedLocalCohomologyZeroEquiv`: `P^0(K, A)` is the full product
  `∏_v H^0(K_v, A)`, as topological groups.

## Main statements

* `Field.absoluteGaloisGroup.mem_inertiaSubgroup_iff`: `σ ∈ I_K` if and only if `σ` fixes `Kⁿʳ`
  pointwise.
* `Field.absoluteGaloisGroup.instNormalInertiaSubgroup`: `I_K` is a normal subgroup of `G_K`.
* `ContinuousCohomology.unramifiedSubgroup_inl`: at a finite place `v`, `H^i_{nr}(K_v, A)` is the
  image of CFT_clean's continuous inflation `H^i(G_{K_v} ⧸ I_v, A^{I_v}) → H^i(G_{K_v}, A)`
  (`ContinuousCohomology.continuousInf`).
* `ContinuousCohomology.unramifiedSubgroup_inr`: at an archimedean place, `H^i_{nr}(K_v, A)` is the
  whole group `H^i(K_v, A)`.
* `ContinuousCohomology.map_comp_zeroIso_hom`: under `H^0(G, X) ≅ X^G`, the map induced on `H^0` by
  a compatible pair `(φ, f)` is `x ↦ f x`.
* `ContinuousCohomology.surjective_continuousInf_zero`: the inflation `H^0(G ⧸ S, X^S) → H^0(G, X)`
  is surjective.
* `ContinuousCohomology.unramifiedSubgroup_zero`: every class of degree `0` is unramified.
* `ContinuousCohomology.compactSpace_restrictedLocalCohomology_zero`: `P^0(K, A)` is compact for a
  finite `A`.
* `ContinuousCohomology.locallyCompactSpace_restrictedLocalCohomology`: `P^i(K, A)` is locally
  compact when the `H^i(K_v, A)` are, the unramified subgroups are open and almost all compact.
* `ContinuousCohomology.instDiscreteTopologyContinuousCohomologyLocalRestriction`: for a discrete
  `A`, every `H^i(K_v, A)` is discrete.
* `ContinuousCohomology.isOpen_unramifiedSubgroup`: for a discrete `A` the unramified subgroups are
  open, so that `P^i(K, A)` is a Hausdorff topological group (Mathlib's `RestrictedProduct`
  instances).

## Implementation notes

The inertia subgroup lives in Mathlib's absolute Galois group `Field.absoluteGaloisGroup K =
Aut(K̄/K)`, the group of `ContinuousCohomology.tateShafarevich`. It is the preimage, under
local-cft's restriction isomorphism `Aut(K̄/K) → Gal(Kˢᵉᵖ/K)`
(`Field.absoluteGaloisGroup.restrictSeparableClosure`), of the fixing subgroup of local-cft's
maximal unramified extension `Kⁿʳ = LocalField.maximalUnramified K Kˢᵉᵖ`: this is NSW's inertia
group `T = G(K̄|Kⁿʳ)`, `K̄` the separable closure, and it is normal because `Kⁿʳ / K` is Galois
(`LocalField.isGalois_maximalUnramified`).

The inflation is Mathlib's `ContinuousCohomology.map` along CFT_clean's quotient map
`QuotientTopGroup.mk I_v : G_{K_v} → G_{K_v} ⧸ I_v` with CFT_clean's coefficient inclusion
`A^{I_v} ↪ A` (`TopRep.inflιapp`), that is CFT_clean's `ContinuousCohomology.continuousInf`, written
out so that the universe of the carrier of `A` stays free, as in the signature of
`ContinuousCohomology.unramifiedSubgroup`: CFT_clean states `continuousInf` with the coefficient
ring, the group and the carrier in one universe. For `A` with carrier in `Type`, the universe of
`ContinuousCohomology.restrictedLocalCohomology`, the two agree by `rfl`
(`ContinuousCohomology.unramifiedSubgroup_inl`).

At an archimedean place the subgroup is the whole group `H^i(K_v, A)`, the convention of the
blueprint node `def:pt-unramified-subgroup`: there are finitely many archimedean places, so the
restricted product does not depend on this choice. The definition does not distinguish the degree
`i`: in degree `0` the inflation is onto, the `G_{K_v} ⧸ I_v`-invariants of `A^{I_v}` being the
`G_{K_v}`-invariants of `A` (`ContinuousCohomology.unramifiedSubgroup_zero`), so that `P^0(K, A)` is
the full product (`ContinuousCohomology.restrictedLocalCohomologyZeroEquiv`). The surjectivity is
read off Mathlib's `H^0(G, X) ≅ X^G` (`ContinuousCohomology.zeroIso`), made natural along a change
of group by `ContinuousCohomology.map_comp_zeroIso_hom`, which generalises CFT_clean's
`ContinuousCohomology.zeroIso_naturality` (the case of the identity of `G`) and follows its proof.

The topology of `P^i(K, A)` is Mathlib's restricted-product topology, the topology of NSW (1.1.12)
when the unramified subgroups are open. For a discrete `A` every `H^i(K_v, A)` is discrete
(CFT_clean's `ContinuousCohomology.discreteTopology_continuousCohomology_of_discrete`, `G_{K_v}`
being compact by local-cft's `Field.absoluteGaloisGroup.instCompactSpace`), so the unramified
subgroups are open (`ContinuousCohomology.isOpen_unramifiedSubgroup`) and Mathlib's instances make
`P^i(K, A)` a Hausdorff topological group. Local compactness is NSW (1.1.13): it needs the
unramified subgroups compact at almost all places, that is finite for a discrete `A` — NSW's local
finiteness theorem (7.2.9) for a finite `A`, not formalised here, hence a hypothesis of
`ContinuousCohomology.locallyCompactSpace_restrictedLocalCohomology`; in degree `0` it holds
outright, `P^0(K, A)` being compact for a finite `A`.

**Deviation from NSW.** NSW's `P^0` takes, at the archimedean places, the modified group
`Ĥ^0(K_v, A) = A^{G_{K_v}} / N_{G_{K_v}} A` instead of `H^0(K_v, A)` (the convention preceding
(8.5.2)), the shape in which the archimedean local duality (7.2.17) and the exactness of the
nine-term sequence (8.6.10) at `P^0` hold. As the blueprint node `def:pt-restricted-product` pins
it, `ContinuousCohomology.restrictedLocalCohomology A 0` is the full product of the `H^0(K_v, A)` at
all places. The two agree for function fields, which have no archimedean place, and in every degree
`i ≥ 1`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I (§1:
  restricted products, (1.1.12), (1.1.13); §2: `H^0(G, A) = A^G`; §5: inflation), Chapter VII (the
  inertia group and unramified cohomology) and Chapter VIII (§5: the groups `P^i`, before (8.5.2);
  §6)

## Tags

Poitou–Tate duality, restricted product, unramified cohomology, inertia group, local field
-/

@[expose] public noncomputable section

open CategoryTheory IsGlobalField
open scoped RestrictedProduct

namespace Field.absoluteGaloisGroup

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The **inertia subgroup** `I_K = Aut(K̄/Kⁿʳ)` of the absolute Galois group `G_K = Aut(K̄/K)` of a
nonarchimedean local field `K`: the automorphisms of `K̄` over `K` fixing the maximal unramified
extension `Kⁿʳ` of `K` pointwise (`Field.absoluteGaloisGroup.mem_inertiaSubgroup_iff`). This is the
inertia group `T = G(K̄|Kⁿʳ)` of Neukirch–Schmidt–Wingberg (Chapter VII), and `G_K ⧸ I_K`, the
Galois group of `Kⁿʳ / K`, is the unramified quotient. It is defined as the preimage, under
local-cft's restriction isomorphism `Aut(K̄/K) → Gal(Kˢᵉᵖ/K)`
(`Field.absoluteGaloisGroup.restrictSeparableClosure`), of the fixing subgroup of local-cft's
maximal unramified extension `Kⁿʳ = LocalField.maximalUnramified K Kˢᵉᵖ`. Deviation from NSW: `K̄`
is Mathlib's algebraic closure, not the separable closure; the restriction isomorphism identifies
the two absolute Galois groups. -/
-- blueprint: def:pt-unramified-subgroup
def inertiaSubgroup : Subgroup (absoluteGaloisGroup K) :=
  (LocalField.maximalUnramified K (SeparableClosure K)).fixingSubgroup.comap
    (restrictSeparableClosure K : absoluteGaloisGroup K →* Gal(SeparableClosure K/K))

/-- An automorphism `σ` of `K̄` over `K` lies in the inertia subgroup if and only if it fixes the
maximal unramified extension `Kⁿʳ ⊆ Kˢᵉᵖ ⊆ K̄` pointwise. -/
-- blueprint: def:pt-unramified-subgroup
theorem mem_inertiaSubgroup_iff (σ : Gal(AlgebraicClosure K/K)) :
    σ ∈ inertiaSubgroup K ↔ ∀ x ∈ LocalField.maximalUnramified K (SeparableClosure K),
      σ (x : AlgebraicClosure K) = x := by
  refine Subgroup.mem_comap.trans <|
    (IntermediateField.mem_fixingSubgroup_iff _ _).trans <| forall₂_congr fun x _ => ?_
  rw [Subtype.ext_iff]
  exact Eq.congr_left (AlgEquiv.restrictNormalHom_apply _ σ x)

/-- The inertia subgroup is normal: `Kⁿʳ / K` is Galois (`LocalField.isGalois_maximalUnramified`),
so its fixing subgroup is normal in `Gal(Kˢᵉᵖ/K)` (`InfiniteGalois.normal_iff_isGalois`), and so is
its preimage in `Aut(K̄/K)`. -/
-- blueprint: def:pt-unramified-subgroup
instance instNormalInertiaSubgroup : (inertiaSubgroup K).Normal :=
  haveI := (InfiniteGalois.normal_iff_isGalois _).2
    (LocalField.isGalois_maximalUnramified K (SeparableClosure K))
  Subgroup.normal_comap _

end Field.absoluteGaloisGroup

namespace ContinuousCohomology

variable {K : Type} [Field K] [IsGlobalField K]

/-- The restriction of a topological `G_K`-module `A` to the decomposition group at a place `v`:
the `Aut(K̄_v/K_v)`-module obtained by restricting the action along the continuous homomorphism
`G_{K_v} → G_K` induced by `K → K_v` (`Field.absoluteGaloisGroup.map`). These are exactly the
modules whose continuous cohomology receives the localisation maps defining
`ContinuousCohomology.tateShafarevich Place.completion A i`. -/
abbrev localRestriction (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (v : Place K) :
    TopRep ℤ (Field.absoluteGaloisGroup v.completion) :=
  TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K v.completion) :
    Field.absoluteGaloisGroup v.completion →* Field.absoluteGaloisGroup K) A

/-- The subgroup `H^i_{nr}(K_v, A) ≤ H^i(K_v, A)` of **unramified classes** at a place `v`: the
image of the inflation from the cohomology of the unramified quotient, with respect to which the
restricted product `P^i(K, A)` is taken (Neukirch–Schmidt–Wingberg VIII §6). At a finite place `v`
it is the image of the inflation `H^i(G_{K_v} ⧸ I_v, A^{I_v}) → H^i(G_{K_v}, A)` from the quotient
by the inertia subgroup `I_v` (`Field.absoluteGaloisGroup.inertiaSubgroup`), which acts trivially on
`A^{I_v}`: the group-pullback along `G_{K_v} → G_{K_v} ⧸ I_v` with the coefficient inclusion
`A^{I_v} ↪ A`, CFT_clean's `ContinuousCohomology.continuousInf`
(`ContinuousCohomology.unramifiedSubgroup_inl`). At an archimedean place it is the whole group
(`ContinuousCohomology.unramifiedSubgroup_inr`), the blueprint's convention: only finitely many
places are archimedean, so the restricted product does not see it. -/
-- blueprint: def:pt-unramified-subgroup
def unramifiedSubgroup (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (i : ℕ) (v : Place K) :
    AddSubgroup (continuousCohomology i (localRestriction A v)) :=
  match v with
  | .inl w =>
    (map (QuotientTopGroup.mk (Field.absoluteGaloisGroup.inertiaSubgroup w.completion))
      (TopRep.inflιapp (Field.absoluteGaloisGroup.inertiaSubgroup w.completion)
        (localRestriction A (.inl w))) i).hom.toAddMonoidHom.range
  | .inr _ => ⊤

/-- At a finite place `v`, the unramified subgroup `H^i_{nr}(K_v, A)` is the image of CFT_clean's
continuous inflation `ContinuousCohomology.continuousInf` from the unramified quotient
`G_{K_v} ⧸ I_v` with coefficients `A^{I_v}`, for `A` with carrier in `Type` (CFT_clean states the
inflation with the coefficient ring, the group and the carrier in one universe). -/
-- blueprint: def:pt-unramified-subgroup
theorem unramifiedSubgroup_inl (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup K)) (i : ℕ)
    (v : FinitePlace K) :
    unramifiedSubgroup A i (.inl v) =
      (continuousInf (G := Field.absoluteGaloisGroup v.completion) (localRestriction A (.inl v)) i
        (Field.absoluteGaloisGroup.inertiaSubgroup v.completion)).hom.toAddMonoidHom.range :=
  rfl

/-- At an archimedean place every class is unramified: the unramified subgroup is the whole group
`H^i(K_v, A)`. -/
-- blueprint: def:pt-unramified-subgroup
@[simp]
theorem unramifiedSubgroup_inr (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (i : ℕ)
    (w : NumberField.InfinitePlace K) : unramifiedSubgroup A i (.inr w) = ⊤ :=
  rfl

/-- The **restricted product** `P^i(K, A) = ∏'_v H^i(K_v, A)` of the local cohomology groups at all
places `v` of `K`, taken with respect to the unramified subgroups `unramifiedSubgroup A i v` along
the cofinite filter: a tuple `(x_v)_v` with `x_v ∈ H^i(K_v, A)` and `x_v` unramified for almost all
`v`. It carries the restricted-product topology and `AddCommGroup` structure of Mathlib's
`RestrictedProduct`, and houses the middle term of the global Poitou–Tate sequence. This is the
group `P^i(G_S, A)` of Neukirch–Schmidt–Wingberg VIII §5 (defined before (8.5.2)) for `S` the set
of all places, used in VIII §6. Deviation from NSW: in degree `0` NSW takes the modified group
`Ĥ^0(K_v, A)` at the archimedean places, this definition `H^0(K_v, A)` at every place, as the
blueprint node pins it; the two agree for function fields and in every degree `i ≥ 1`. -/
-- blueprint: def:pt-restricted-product
abbrev restrictedLocalCohomology (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (i : ℕ) : Type :=
  Πʳ v : Place K, [continuousCohomology i (localRestriction A v), unramifiedSubgroup A i v]

section ZeroIso

universe u v

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- **Naturality of `H^0(G, X) ≅ X^G` along a change of group**: for a continuous homomorphism
`φ : H →ₜ* G` and a morphism `f : res φ X ⟶ Y` of topological `H`-representations (a compatible
pair, Neukirch–Schmidt–Wingberg I §5), Mathlib's `ContinuousCohomology.zeroIso` identifies the map
`map φ f 0 : H^0(G, X) → H^0(H, Y)` with `x ↦ f x` on invariants, `TopRep.invariantsResMap`
(`H^0(G, A) = A^G`, NSW I §2). It generalises CFT_clean's `ContinuousCohomology.zeroIso_naturality`,
the case `φ = id`, and follows its proof: on a `0`-cocycle `σ`, both sides evaluate
`f ∘ σ ∘ φ` at `1 = φ 1`. -/
-- blueprint: def:pt-restricted-product
theorem map_comp_zeroIso_hom {X : TopRep.{v} k G} {Y : TopRep.{v} k H} (φ : H →ₜ* G)
    (f : TopRep.res φ X ⟶ Y) :
    map φ f 0 ≫ (zeroIso Y).hom = (zeroIso X).hom ≫ TopRep.invariantsResMap (φ : H →* G) f := by
  rw [← cancel_epi (π X 0)]
  simp only [map, π, HomologicalComplex.homologyπ_naturality_assoc, π_zeroIso_hom_assoc,
    π_zeroIso_hom]
  ext c
  have hX := congr($(cocycles₀Iso_hom_kerι X).hom c)
  have hY := congr($(cocycles₀Iso_hom_kerι Y).hom
    ((HomologicalComplex.cyclesMap (cochainsMap φ f) 0).hom c))
  have hc := congr($(HomologicalComplex.cyclesMap_i (cochainsMap φ f) 0).hom c)
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply, TopModuleCat.hom_ofHom]
    at hX hY hc ⊢
  have h1 := congr(($(hY.trans hc)).val 1)
  have h2 := congr(($hX).val 1)
  simp only [TopModuleCat.kerι, TopModuleCat.hom_ofHom] at h1 h2
  refine h1.trans ((congrArg (fun x => f.hom x) ?_).trans (congrArg (fun x => f.hom x) h2.symm))
  exact (ContRepresentation.coind₁Res_apply _ _ _ _).trans (congrArg _ (map_one φ))

end ZeroIso

section Inflation

universe u

variable {k G : Type u} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- **Inflation is onto in degree `0`**: for a normal subgroup `S` of `G`, CFT_clean's continuous
inflation `H^0(G ⧸ S, X^S) → H^0(G, X)` (`ContinuousCohomology.continuousInf`; the inflation of
Neukirch–Schmidt–Wingberg I §5) is surjective: under `H^0 = (-)^{invariants}`
(`ContinuousCohomology.map_comp_zeroIso_hom`) it is the inclusion `(X^S)^{G ⧸ S} → X^G`, and a
`G`-invariant vector is `S`-invariant and `G ⧸ S`-invariant. -/
-- blueprint: def:pt-restricted-product
theorem surjective_continuousInf_zero (X : TopRep.{u} k G) (S : Subgroup G) [S.Normal] :
    Function.Surjective (continuousInf X 0 S).hom := by
  intro y
  have key := congr($(map_comp_zeroIso_hom (QuotientTopGroup.mk S) (coeffInf X S)).hom)
  -- the invariant `zeroIso y ∈ X^G` is `S`-invariant, and `G ⧸ S`-invariant in `X^S`
  obtain ⟨b, hb⟩ : ∃ b, (TopRep.invariantsResMap (QuotientTopGroup.mk S : G →* G ⧸ S)
      (coeffInf X S)).hom b = (zeroIso X).hom y := by
    obtain ⟨a, ha⟩ := (zeroIso X).hom y
    refine ⟨⟨⟨a, fun n _ => ha n⟩, fun g => ?_⟩, rfl⟩
    induction g using QuotientGroup.induction_on with
    | H g => exact Subtype.ext (ha g)
  refine ⟨(zeroIso _).inv b, (zeroIso X).toContinuousLinearEquiv.injective ?_⟩
  have := congr($key ((zeroIso _).inv b))
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply, Iso.inv_hom_id_apply] at this
  exact this.trans hb

end Inflation

/-- **Every class of degree `0` is unramified**: `H^0_{nr}(K_v, A) = H^0(K_v, A)` at every place,
the inflation `H^0(G_{K_v} ⧸ I_v, A^{I_v}) → H^0(G_{K_v}, A)` being onto
(`ContinuousCohomology.surjective_continuousInf_zero`) at a finite place, and the unramified
subgroup being the whole group by definition at an archimedean place. Hence `P^0(K, A)` is the full
product (Neukirch–Schmidt–Wingberg VIII §5, before (8.5.2)). -/
-- blueprint: def:pt-restricted-product
theorem unramifiedSubgroup_zero (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup K)) (v : Place K) :
    unramifiedSubgroup A 0 v = ⊤ := by
  rcases v with w | w
  · rw [unramifiedSubgroup_inl]
    exact AddMonoidHom.range_eq_top.2 (surjective_continuousInf_zero _ _)
  · rfl

/-- **`P^0(K, A)` is the full product** `∏_v H^0(K_v, A)`, as topological groups: every class of
degree `0` is unramified (`ContinuousCohomology.unramifiedSubgroup_zero`), so the coercion of the
restricted product into the product is a bijection, continuous by definition of the
restricted-product topology, with continuous inverse through the restricted product along the
filter `⊤`, which carries the product topology (Neukirch–Schmidt–Wingberg VIII §5, before (8.5.2):
the restricted product with respect to the whole groups is the product). -/
-- blueprint: def:pt-restricted-product
def restrictedLocalCohomologyZeroEquiv (A : TopRep ℤ (Field.absoluteGaloisGroup K)) :
    restrictedLocalCohomology A 0 ≃ₜ+
      ((v : Place K) → continuousCohomology 0 (localRestriction A v)) where
  toFun := (↑)
  invFun x := RestrictedProduct.inclusion _ _ le_top
    ⟨x, Filter.Eventually.of_forall fun v => by simp [unramifiedSubgroup_zero]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  continuous_toFun := RestrictedProduct.continuous_coe
  continuous_invFun := (RestrictedProduct.continuous_inclusion _).comp
    (RestrictedProduct.continuous_rng_of_top.2 continuous_id)

/-- **`P^0(K, A)` is compact** for a finite `A` (Neukirch–Schmidt–Wingberg VIII §5, before (8.5.2),
and (8.6.10)): it is the full product of the `H^0(K_v, A)`
(`ContinuousCohomology.restrictedLocalCohomologyZeroEquiv`), each finite, being `A^{G_{K_v}}`
(`ContinuousCohomology.zeroIso`), so compact by Tychonoff. -/
-- blueprint: def:pt-restricted-product
theorem compactSpace_restrictedLocalCohomology_zero (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    [Finite A] : CompactSpace (restrictedLocalCohomology A 0) := by
  have (v : Place K) : Finite (continuousCohomology 0 (localRestriction A v)) :=
    .of_equiv _ (zeroIso (localRestriction A v)).toContinuousLinearEquiv.toEquiv.symm
  exact (restrictedLocalCohomologyZeroEquiv A).toHomeomorph.symm.compactSpace

/-- For a discrete `A`, every local cohomology group `H^i(K_v, A)` is discrete: `G_{K_v}` is compact
(local-cft's `Field.absoluteGaloisGroup.instCompactSpace`) and the coefficients are discrete
(CFT_clean's `ContinuousCohomology.discreteTopology_continuousCohomology_of_discrete`). This is the
discrete topology Neukirch–Schmidt–Wingberg give the cohomology groups of a discrete module
(VIII §5). -/
-- blueprint: def:pt-restricted-product
instance instDiscreteTopologyContinuousCohomologyLocalRestriction
    (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup K)) [DiscreteTopology A] (i : ℕ) (v : Place K) :
    DiscreteTopology (continuousCohomology i (localRestriction A v)) :=
  discreteTopology_continuousCohomology_of_discrete (localRestriction A v) i

/-- For a discrete `A`, the unramified subgroups `H^i_{nr}(K_v, A)` are open, the groups
`H^i(K_v, A)` being discrete: the hypothesis of Neukirch–Schmidt–Wingberg (1.1.12) under which
Mathlib's `RestrictedProduct` instances make `P^i(K, A)` a topological group, Hausdorff as each
`H^i(K_v, A)` is. -/
-- blueprint: def:pt-restricted-product
instance isOpen_unramifiedSubgroup (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup K))
    [DiscreteTopology A] (i : ℕ) :
    Fact (∀ v, IsOpen (unramifiedSubgroup A i v :
      Set (continuousCohomology i (localRestriction A v)))) :=
  ⟨fun _ => isOpen_discrete _⟩

/-- **`P^i(K, A)` is locally compact** when every `H^i(K_v, A)` is locally compact, every
unramified subgroup `H^i_{nr}(K_v, A)` is open and almost all of them are compact
(Neukirch–Schmidt–Wingberg (1.1.13), Mathlib's `RestrictedProduct.locallyCompactSpace_of_addGroup`).
For a discrete `A` the first two conditions hold (`ContinuousCohomology.isOpen_unramifiedSubgroup`)
and the third asks almost all `H^i_{nr}(K_v, A)` to be finite, which for a finite `A` follows from
NSW's local finiteness theorem (7.2.9); in degree `0` the conclusion holds outright
(`ContinuousCohomology.compactSpace_restrictedLocalCohomology_zero`). -/
-- blueprint: def:pt-restricted-product
theorem locallyCompactSpace_restrictedLocalCohomology (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    (i : ℕ) [∀ v, LocallyCompactSpace (continuousCohomology i (localRestriction A v))]
    [Fact (∀ v, IsOpen (unramifiedSubgroup A i v :
      Set (continuousCohomology i (localRestriction A v))))]
    (h : ∀ᶠ v in Filter.cofinite, IsCompact (unramifiedSubgroup A i v :
      Set (continuousCohomology i (localRestriction A v)))) :
    LocallyCompactSpace (restrictedLocalCohomology A i) :=
  RestrictedProduct.locallyCompactSpace_of_addGroup _ h

end ContinuousCohomology
