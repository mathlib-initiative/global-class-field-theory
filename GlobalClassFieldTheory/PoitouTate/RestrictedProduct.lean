/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInflation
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

## Main statements

* `Field.absoluteGaloisGroup.mem_inertiaSubgroup_iff`: `σ ∈ I_K` if and only if `σ` fixes `Kⁿʳ`
  pointwise.
* `Field.absoluteGaloisGroup.instNormalInertiaSubgroup`: `I_K` is a normal subgroup of `G_K`.
* `ContinuousCohomology.unramifiedSubgroup_inl`: at a finite place `v`, `H^i_{nr}(K_v, A)` is the
  image of CFT_clean's continuous inflation `H^i(G_{K_v} ⧸ I_v, A^{I_v}) → H^i(G_{K_v}, A)`
  (`ContinuousCohomology.continuousInf`).
* `ContinuousCohomology.unramifiedSubgroup_inr`: at an archimedean place, `H^i_{nr}(K_v, A)` is the
  whole group `H^i(K_v, A)`.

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
`G_{K_v}`-invariants of `A`, so that `P^0(K, A)` is the full product.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VII (the
  inertia group and unramified cohomology) and Chapter VIII §6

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
`RestrictedProduct`, and houses the middle term of the global Poitou–Tate sequence
(Neukirch–Schmidt–Wingberg VIII §6). -/
-- blueprint: def:pt-restricted-product
abbrev restrictedLocalCohomology (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (i : ℕ) : Type :=
  Πʳ v : Place K, [continuousCohomology i (localRestriction A v), unramifiedSubgroup A i v]

end ContinuousCohomology
