/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Archimedean.InvariantMap
public import GlobalClassFieldTheory.PoitouTate.Localization

/-!
# The global Tate pairing

For a global field `K`, a finite discrete `G_K`-module `A` with Cartier dual `A' = cartierDualSha`,
and `0 ≤ i ≤ 2`, the **global Tate pairing**
`P^i(K, A') × P^{2-i}(K, A) → ℚ/ℤ`, `⟨(x_v), (y_v)⟩ = ∑_v ⟨x_v, y_v⟩_v`, is the (finite) sum over
all places of the local Tate pairings: local-cft's `LocalField.localTatePairingSha` at the finite
places and the archimedean pairing of NSW (7.2.17) at the infinite places
(Neukirch–Schmidt–Wingberg VIII §6). It is nondegenerate, place by place, from local Tate duality
(`LocalField.localTatePairingSha_res_perfect`).

This file builds the pairing:

* the sum of a family of pairings of the factors of two restricted products, which is finite when
  almost every pairing annihilates the two restriction subgroups (`RestrictedProduct.sumPairing`);
* the comparison of Cartier duals at a completion: for a finite `A`, the global Cartier dual
  `Hom(A, K̄ˣ)` restricted to the decomposition group `G_{K_v} = Aut(K̄_v/K_v)` is the local Cartier
  dual `Hom(A, K̄_vˣ)` of the restriction of `A` (`LocalField.resCartierDualShaIso`), through the
  embedding `K̄ → K̄_v` underlying `Field.absoluteGaloisGroup.map`
  (`Field.absoluteGaloisGroup.mapEmbedding`);
* the local Tate pairing at a finite place `v` between the factors of `P^i(K, A')` and
  `P^{2-i}(K, A)` at `v`, that is, on the cohomology of the restrictions of the global modules `A'`
  and `A` (`ContinuousCohomology.localTatePairingFinitePlace`);
* the local Tate pairing at an infinite place `w`, `⟨x, y⟩_w = inv_w(x ∪ y)`: the cup product of
  the group cohomology of the discrete group `G_{K_w}` (`ContinuousCohomology.tatePairingOfInv`),
  followed by the local invariant `inv_w` (`NumberField.InfinitePlace.Completion.brauerInv`: the
  invariant `Complex.invReal` of `ℂ/ℝ` at real places, `0` at complex places)
  (`ContinuousCohomology.localTatePairingInfinitePlace`);
* the finiteness of the sum: at every finite place the unramified classes annihilate each other
  (`ContinuousCohomology.localTatePairingFinitePlace_eq_zero_of_mem_unramifiedSubgroup`, from the
  local statement `LocalField.localTatePairingSha_unramified_eq_zero`, NSW (7.2.15)), and there are
  finitely many archimedean places
  (`ContinuousCohomology.eventually_localTatePairingPlace_eq_zero`).

## Main definitions

* `RestrictedProduct.sumPairing`: the pairing `(x, y) ↦ ∑ᶠ i, B i (x i) (y i)` of two restricted
  products.
* `Field.absoluteGaloisGroup.mapEmbedding f`: the embedding `F̄ → L̄` of algebraic closures over
  `f : F → L` underlying `Field.absoluteGaloisGroup.map f`.
* `Field.absoluteGaloisGroup.unitsRepMap f`: the induced map `F̄ˣ → L̄ˣ`, a morphism of
  `Aut(L̄/L)`-modules.
* `LocalField.resCartierDualShaIso f A`: for `A` finite, the restriction of the Cartier dual of `A`
  along `Field.absoluteGaloisGroup.map f` is the Cartier dual of the restriction of `A`.
* `ContinuousCohomology.isoDiscreteModel X`: a topological representation with the discrete
  topology is isomorphic to the discrete model of its underlying representation.
* `ContinuousCohomology.tatePairingOfInv F inv A i hi`: for a field `F` with discrete absolute
  Galois group, the pairing `H^i(F, A') × H^{2-i}(F, A) → ℚ/ℤ`, `(x, y) ↦ inv(x ∪ y)`.
* `NumberField.InfinitePlace.Completion.algebraicClosureRingEquivComplex w`: the algebraic closure
  of the completion at an infinite place is `ℂ`.
* `NumberField.InfinitePlace.Completion.brauerInv w`: the local invariant
  `H²(G_{K_w}, K̄_wˣ) → ℚ/ℤ` at an infinite place.
* `ContinuousCohomology.localRestrictionCartierDualShaIso`: `H^i(K_v, A') ≅ H^i(K_v, (A|_{K_v})')`.
* `ContinuousCohomology.localTatePairingFinitePlace`,
  `ContinuousCohomology.localTatePairingInfinitePlace`,
  `ContinuousCohomology.localTatePairingPlace`: the local Tate pairing at a finite place, at an
  infinite place, and at every place, between the factors at `v` of `P^i(K, A')` and
  `P^{2-i}(K, A)`.
* `ContinuousCohomology.globalTatePairing`: the global Tate pairing.

## Main statements

* `RestrictedProduct.sumPairing_apply`: the sum pairing is the finite sum of the pairings of the
  coordinates.
* `Field.absoluteGaloisGroup.mapEmbedding_algebraMap`,
  `Field.absoluteGaloisGroup.mapEmbedding_map_apply`: the embedding `F̄ → L̄` extends `f` and is
  equivariant along `Field.absoluteGaloisGroup.map f`.
* `Field.absoluteGaloisGroup.isIso_ihom_map_unitsRepMap`: postcomposition with `F̄ˣ → L̄ˣ` is an
  isomorphism on the homomorphisms out of a finite module.
* `LocalField.resCartierDualShaIso_hom_apply`: the comparison of Cartier duals is postcomposition
  with `F̄ˣ → L̄ˣ`.
* `ContinuousCohomology.continuousInf_naturality`: inflation is natural in the coefficients.
* `NumberField.InfinitePlace.Completion.discreteTopology_absoluteGaloisGroup`: the absolute Galois
  group of the completion at an infinite place is discrete.
* `LocalField.localTatePairingSha_unramified_eq_zero`: unramified classes annihilate each other
  under local Tate duality (NSW (7.2.15)).
* `ContinuousCohomology.eventually_localTatePairingPlace_eq_zero`: almost every local pairing
  annihilates the unramified subgroups, so the sum of the global pairing is finite.
* `ContinuousCohomology.globalTatePairing_apply`: the global pairing is the sum of the local
  pairings.
* `ContinuousCohomology.globalTatePairing_perfect`: nondegeneracy of the global Tate pairing.

## Implementation notes

The factor of `P^i(K, A')` at a place `v` is the cohomology of `localRestriction A' v`, the
GLOBAL Cartier dual `A' = Hom(A, K̄ˣ)` restricted along `G_{K_v} → G_K`, while local-cft's local
Tate pairing `LocalField.localTatePairingSha` (NSW (7.2.6)) pairs the cohomology of the LOCAL
Cartier dual `Hom(A, K̄_vˣ)` of the restricted module. The two modules agree for `A` finite:
postcomposition with the embedding `K̄ˣ → K̄_vˣ` chosen by `Field.absoluteGaloisGroup.map`
(`Field.absoluteGaloisGroup.mapEmbedding`, equivariant by `AlgEquiv.restrictNormal_commutes`) is
injective, and onto because the values of a homomorphism out of `A` are roots of unity, which lie in
the image of the algebraically closed `K̄` (`Polynomial.Splits.mem_range_of_isRoot`). This is the
analogue, along a field extension, of local-cft's `LocalField.cartierDualShaResIso` (along
`Aut(K̄/K) ≃ Gal(Kˢᵉᵖ/K)`), and is built the same way: local-cft's `TateCohomology.resHomRepIso`
(restriction commutes with the internal hom), then postcomposition, then CFT_clean's
`ContinuousCohomology.discreteModelResMap`.

The pairing takes `A` finite and discrete, `[Finite A] [DiscreteTopology A]
(hA : IsDiscrete (TopRep.toRep A))`, the hypotheses of `LocalField.localTatePairingSha` and the
setting of NSW (8.5.1), (8.5.2) and VIII §6. The scaffold had pinned it, and
`ContinuousCohomology.globalTatePairing_perfect`, for every topological `G_K`-module `A`: a type
inhabited by `0`, which only a junk value could have filled; both took these hypotheses at the
review of task gcft-407.

At an infinite place `w` the completion `K_w` is `ℝ` or `ℂ`, its algebraic closure is `ℂ`
(`NumberField.InfinitePlace.Completion.isAlgClosure_complex`, through
`NumberField.InfinitePlace.Completion.extensionEmbedding`) and `G_{K_w}` is finite and discrete, so
its continuous cohomology is its group cohomology (CFT_clean's
`ContinuousCohomology.continuousCohomologyDiscreteModelIso`), which carries CFT_clean's cup product
`groupCohomology.cupHPairing`; on a finite layer this is CFT_clean's profinite cup product, the cup
product of local-cft's pairing at the finite places. NSW (7.2.17) pair the Tate groups; the pairing
here is on the groups `H^i` of which `ContinuousCohomology.restrictedLocalCohomology` is built, the
Tate groups in degrees `1` and `2`, with `H^0 → Ĥ^0` in degree `0`. The archimedean pairing is not
`0` in general: for `K = ℚ`, `A = ℤ/2` and `i = 1`, `⟨-1, χ⟩_∞ = 1/2` for the nontrivial character
`χ` of `G_ℝ`.

The finiteness of the sum, the hypothesis of `RestrictedProduct.sumPairing` (without it the sum
`∑ᶠ` need not be additive, a `finsum` of infinite support being `0`), is NSW (7.2.15): unramified
classes annihilate each other under the local pairing, at every finite place. The comparison of
Cartier duals commutes with inflation (`ContinuousCohomology.continuousInf_naturality`), which
reduces it to the local statement `LocalField.localTatePairingSha_unramified_eq_zero` about
local-cft's pairing. That statement is proved in local-cft by the dependency-change proposal
`upstream/local-cft/0004-unramified-annihilation` (NSW's argument on finite unramified layers) and
is a `sorry` here until the pin bump that adopts it. The pairing is `RestrictedProduct.sumPairing`
of the local pairings (`ContinuousCohomology.globalTatePairing_apply`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I §5
  (compatible pairs), Chapter VII §2 (local duality (7.2.6), unramified classes (7.2.14), (7.2.15),
  the archimedean case (7.2.17)) and Chapter VIII §5–§6

## Tags

Poitou–Tate duality, global Tate pairing, local Tate duality, Cartier dual, restricted product,
archimedean place, cup product
-/

@[expose] public noncomputable section

open CategoryTheory IsGlobalField LocalField
open scoped RestrictedProduct

namespace RestrictedProduct

variable {ι R : Type*} {M N : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
  [AddCommGroup R] {P : ∀ i, AddSubgroup (M i)} {Q : ∀ i, AddSubgroup (N i)}

/-- For a family of pairings `B i : M i →+ N i →+ R` such that `B i` annihilates `P i × Q i` for
almost every `i`, the pairings `B i (x i) (y i)` of the coordinates of `x ∈ Πʳ i, [M i, P i]` and
`y ∈ Πʳ i, [N i, Q i]` vanish for almost every `i`: for almost every `i`, `x i ∈ P i` and
`y i ∈ Q i`. This is the finiteness of the sum of the local pairings in the global pairing of
Neukirch–Schmidt–Wingberg VIII §6, the unramified classes annihilating each other (NSW (7.2.15)). -/
-- blueprint: def:pt-global-pairing
theorem hasFiniteSupport_pairing_apply (B : ∀ i, M i →+ N i →+ R)
    (hB : ∀ᶠ i in Filter.cofinite, ∀ x ∈ P i, ∀ y ∈ Q i, B i x y = 0)
    (x : Πʳ i, [M i, P i]) (y : Πʳ i, [N i, Q i]) :
    Function.HasFiniteSupport fun i => B i (x i) (y i) :=
  Filter.eventually_cofinite.1 <| (hB.and (x.eventually.and y.eventually)).mono
    fun _ h => h.1 _ h.2.1 _ h.2.2

/-- The **sum pairing** of two restricted products: for a family of pairings
`B i : M i →+ N i →+ R` annihilating `P i × Q i` for almost every `i`, the pairing
`Πʳ i, [M i, P i] × Πʳ i, [N i, Q i] → R`, `(x, y) ↦ ∑ᶠ i, B i (x i) (y i)`, a finite sum
(`RestrictedProduct.hasFiniteSupport_pairing_apply`). It is the shape of the global pairing
`P^i(K, A') × P^{2-i}(K, A) → ℚ/ℤ` of Neukirch–Schmidt–Wingberg VIII §6, the sum over all places of
the local pairings, with the unramified subgroups as restriction data. -/
-- blueprint: def:pt-global-pairing
def sumPairing (B : ∀ i, M i →+ N i →+ R)
    (hB : ∀ᶠ i in Filter.cofinite, ∀ x ∈ P i, ∀ y ∈ Q i, B i x y = 0) :
    Πʳ i, [M i, P i] →+ Πʳ i, [N i, Q i] →+ R where
  toFun x :=
    { toFun y := ∑ᶠ i, B i (x i) (y i)
      map_zero' := by simp
      map_add' y y' := by
        simp only [add_apply, map_add]
        exact finsum_add_distrib (hasFiniteSupport_pairing_apply B hB x y)
          (hasFiniteSupport_pairing_apply B hB x y') }
  map_zero' := by ext; simp
  map_add' x x' := by
    ext y
    simp only [add_apply, map_add, AddMonoidHom.add_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact finsum_add_distrib (hasFiniteSupport_pairing_apply B hB x y)
      (hasFiniteSupport_pairing_apply B hB x' y)

/-- The sum pairing is the (finite) sum of the pairings of the coordinates. -/
-- blueprint: def:pt-global-pairing
theorem sumPairing_apply (B : ∀ i, M i →+ N i →+ R)
    (hB : ∀ᶠ i in Filter.cofinite, ∀ x ∈ P i, ∀ y ∈ Q i, B i x y = 0)
    (x : Πʳ i, [M i, P i]) (y : Πʳ i, [N i, Q i]) :
    sumPairing B hB x y = ∑ᶠ i, B i (x i) (y i) :=
  rfl

end RestrictedProduct

namespace Field.absoluteGaloisGroup

section Embedding

variable {F L : Type*} [Field F] [Field L]

/-- The embedding `F̄ → L̄` of algebraic closures over a field homomorphism `f : F → L` that
`Field.absoluteGaloisGroup.map f` restricts along: Mathlib's `IsAlgClosed.lift`, for the
`F`-algebra structure of `L` given by `f`. It identifies `F̄` with the algebraic closure of `f(F)`
in `L̄`; for a completion `L = K_v` of a global field `K` it is the embedding `K̄ → K̄_v` defining
the decomposition group `G_{K_v} → G_K` (Neukirch–Schmidt–Wingberg VIII §1). -/
-- blueprint: def:pt-global-pairing
def mapEmbedding (f : F →+* L) : AlgebraicClosure F →+* AlgebraicClosure L :=
  letI : Algebra F L := f.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] AlgebraicClosure L).toRingHom

/-- The embedding `F̄ → L̄` underlying `map f` extends `f : F → L`
(`AlgHom.commutes` of `IsAlgClosed.lift`). -/
-- blueprint: def:pt-global-pairing
theorem mapEmbedding_algebraMap (f : F →+* L) (c : F) :
    mapEmbedding f (algebraMap F (AlgebraicClosure F) c) =
      algebraMap L (AlgebraicClosure L) (f c) := by
  let : Algebra F L := f.toAlgebra
  exact (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] AlgebraicClosure L).commutes c

/-- **The embedding `F̄ → L̄` is equivariant along `map f`**: for `σ ∈ Aut(L̄/L)` and `x ∈ F̄`, the
image of `x` under the restriction `map f σ ∈ Aut(F̄/F)` is carried to `σ(ι x)` by the embedding
`ι = mapEmbedding f`: `map f σ` is the restriction of `σ` to `ι(F̄)`, normal over `F`
(`AlgEquiv.restrictNormal_commutes`). -/
-- blueprint: def:pt-global-pairing
theorem mapEmbedding_map_apply (f : F →+* L) (σ : Gal(AlgebraicClosure L/L))
    (x : AlgebraicClosure F) :
    mapEmbedding f (DFunLike.coe (F := Gal(AlgebraicClosure F/F)) (map f σ) x) =
      σ (mapEmbedding f x) := by
  let : Algebra F L := f.toAlgebra
  let : Algebra (AlgebraicClosure F) (AlgebraicClosure L) :=
    (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] AlgebraicClosure L).toAlgebra
  exact (congrArg (mapEmbedding f) (map_toFun_apply f σ x)).trans
    (AlgEquiv.restrictNormal_commutes ((AlgEquiv.restrictScalarsHom F) σ) (AlgebraicClosure F) x)

end Embedding

variable {F L : Type} [Field F] [Field L]

/-- The map `F̄ˣ → L̄ˣ` of units of the embedding `F̄ → L̄` underlying `map f`
(`Field.absoluteGaloisGroup.mapEmbedding`), as a morphism of `Aut(L̄/L)`-modules from the
restriction of `F̄ˣ` along `map f` to `L̄ˣ` (`Field.absoluteGaloisGroup.unitsRep`): it is
equivariant as the embedding is (`Field.absoluteGaloisGroup.mapEmbedding_map_apply`). For a
completion `L = K_v` it is the inclusion `K̄ˣ ⊆ K̄_vˣ` of the coefficients of the global and the
local Cartier duals (Neukirch–Schmidt–Wingberg VIII §6). -/
-- blueprint: def:pt-global-pairing
def unitsRepMap (f : F →+* L) :
    Rep.res (map f : absoluteGaloisGroup L →* absoluteGaloisGroup F) (unitsRep F) ⟶
      unitsRep L :=
  ConcreteCategory.ofHom (C := Rep ℤ _)
    ⟨(MonoidHom.toAdditive (Units.map (mapEmbedding f).toMonoidHom) :
        Additive (AlgebraicClosure F)ˣ →+ Additive (AlgebraicClosure L)ˣ).toIntLinearMap,
      fun σ => LinearMap.ext fun y => by
        refine (Additive.toMul (α := (AlgebraicClosure L)ˣ)).apply_eq_iff_eq.1 (Units.ext ?_)
        exact mapEmbedding_map_apply f σ _⟩

/-- `Field.absoluteGaloisGroup.unitsRepMap f` is the embedding `F̄ → L̄` on units. -/
-- blueprint: def:pt-global-pairing
theorem coe_unitsRepMap_apply (f : F →+* L) (y : unitsRep F) :
    ((Additive.toMul ((unitsRepMap f).hom y) : (AlgebraicClosure L)ˣ) : AlgebraicClosure L) =
      mapEmbedding f (Additive.toMul y : (AlgebraicClosure F)ˣ) :=
  rfl

/-- The map `F̄ˣ → L̄ˣ` is injective, as the embedding `F̄ → L̄` is. -/
-- blueprint: def:pt-global-pairing
theorem unitsRepMap_injective (f : F →+* L) : Function.Injective (unitsRepMap f).hom :=
  fun y y' h => Additive.toMul.injective (α := (AlgebraicClosure F)ˣ) <| Units.ext <|
    (mapEmbedding f).injective <| (coe_unitsRepMap_apply f y).symm.trans <|
      (congrArg (fun z : unitsRep L =>
        ((Additive.toMul z : (AlgebraicClosure L)ˣ) : AlgebraicClosure L)) h).trans
        (coe_unitsRepMap_apply f y')

/-- **Every root of unity of `L̄` comes from `F̄`**: an element `x` of `L̄ˣ` with `n • x = 0` for
some `n ≠ 0` is in the image of `F̄ˣ → L̄ˣ`. It is a root of `Xⁿ - 1`, a polynomial which splits
over the algebraically closed `F̄`, so its roots in `L̄` are the images of those in `F̄`
(`Polynomial.Splits.mem_range_of_isRoot`). -/
-- blueprint: def:pt-global-pairing
theorem exists_unitsRepMap_apply_eq (f : F →+* L) {n : ℕ} (hn : n ≠ 0) {x : unitsRep L}
    (hx : n • x = 0) : ∃ y : unitsRep F, (unitsRepMap f).hom y = x := by
  -- the underlying group of `L̄ˣ`
  let u : unitsRep L ≃+ Additive (AlgebraicClosure L)ˣ := AddEquiv.refl _
  have hx' : ((Additive.toMul (u x) : (AlgebraicClosure L)ˣ) : AlgebraicClosure L) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, ← map_nsmul, hx, map_zero, toMul_zero,
      Units.val_one]
  -- `x` is a root of `Xⁿ - 1`, which splits over `F̄`
  have hP : (Polynomial.X ^ n - 1 : Polynomial (AlgebraicClosure F)) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) 1
  have hroot : ((Polynomial.X ^ n - 1 : Polynomial (AlgebraicClosure F)).map
      (mapEmbedding f)).IsRoot
      ((Additive.toMul (u x) : (AlgebraicClosure L)ˣ) : AlgebraicClosure L) := by
    simp [hx']
  obtain ⟨z, hz⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot hP hroot
  have hz0 : z ≠ 0 := fun h0 => (Additive.toMul (u x)).ne_zero (by rw [← hz, h0, map_zero])
  exact ⟨Additive.ofMul (Units.mk0 z hz0),
    u.injective (Additive.toMul.injective (Units.ext ((coe_unitsRepMap_apply f _).trans hz)))⟩

/-- **The homomorphisms from a finite module to `L̄ˣ` come from `F̄ˣ`**: for every finite
`Aut(L̄/L)`-module `B`, postcomposition with `F̄ˣ → L̄ˣ` (`Field.absoluteGaloisGroup.unitsRepMap`)
is an isomorphism `Hom(B, F̄ˣ|_{Aut(L̄/L)}) ≅ Hom(B, L̄ˣ)`. It is injective as `F̄ˣ → L̄ˣ` is, and
surjective as the values of a homomorphism `φ : B → L̄ˣ` are roots of unity (`#B • φ(b) = 0`),
which come from `F̄ˣ` (`Field.absoluteGaloisGroup.exists_unitsRepMap_apply_eq`). This is the
comparison of the Cartier duals of a finite module over a field and over an extension
(Neukirch–Schmidt–Wingberg VIII §6). -/
-- blueprint: def:pt-global-pairing
theorem isIso_ihom_map_unitsRepMap (f : F →+* L) (B : Rep ℤ (absoluteGaloisGroup L)) [Finite B] :
    IsIso ((Rep.ihom B).map (unitsRepMap f)) := by
  -- postcomposition with `F̄ˣ → L̄ˣ` is injective
  have : Mono ((Rep.ihom B).map (unitsRepMap f)) :=
    (Rep.mono_iff_injective _).2 fun φ ψ h =>
      LinearMap.ext fun a => unitsRepMap_injective f (LinearMap.congr_fun h a)
  -- every `φ : B → L̄ˣ` takes values in the image of `F̄ˣ`, and factors through it
  have : Epi ((Rep.ihom B).map (unitsRepMap f)) := by
    refine (Rep.epi_iff_surjective _).2 fun (φ : B →ₗ[ℤ] unitsRep L) => ?_
    let i := (unitsRepMap f).hom.toLinearMap
    have hmem (a : B) : φ a ∈ LinearMap.range i := by
      obtain ⟨y, hy⟩ := exists_unitsRepMap_apply_eq f (Nat.card_pos.ne' : Nat.card B ≠ 0)
        (x := φ a) (by rw [← map_nsmul, card_nsmul_eq_zero', map_zero])
      exact ⟨y, hy⟩
    refine ⟨(LinearEquiv.ofInjective i (unitsRepMap_injective f)).symm.toLinearMap ∘ₗ
      φ.codRestrict _ hmem, LinearMap.ext fun a => ?_⟩
    exact LinearEquiv.ofInjective_symm_apply (f := i) (h := unitsRepMap_injective f) ⟨φ a, hmem a⟩
  exact isIso_of_mono_of_epi _

end Field.absoluteGaloisGroup

namespace LocalField

variable {F L : Type} [Field F] [Field L]

/-- **Restriction commutes with the Cartier dual, on representations**: for a field homomorphism
`f : F → L` and a finite topological `Aut(F̄/F)`-module `A`, the restriction of
`Hom(A, F̄ˣ)` along `Field.absoluteGaloisGroup.map f` is `Hom(A|_{Aut(L̄/L)}, L̄ˣ)`: restriction
commutes with the internal hom (local-cft's `TateCohomology.resHomRepIso`), and postcomposition
with `F̄ˣ → L̄ˣ` (`Field.absoluteGaloisGroup.unitsRepMap`) is an isomorphism on the homomorphisms
out of a finite module (`Field.absoluteGaloisGroup.isIso_ihom_map_unitsRepMap`). -/
-- blueprint: def:pt-global-pairing
def resCartierDualRepIso (f : F →+* L) (A : TopRep ℤ (Field.absoluteGaloisGroup F)) [Finite A] :
    Rep.res (Field.absoluteGaloisGroup.map f :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup F)
        (TateCohomology.homRep (TopRep.toRep A) (Field.absoluteGaloisGroup.unitsRep F)) ≅
      TateCohomology.homRep (Rep.res (Field.absoluteGaloisGroup.map f :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup F) (TopRep.toRep A))
        (Field.absoluteGaloisGroup.unitsRep L) :=
  haveI := Field.absoluteGaloisGroup.isIso_ihom_map_unitsRepMap f
    (Rep.res (Field.absoluteGaloisGroup.map f :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup F) (TopRep.toRep A))
  TateCohomology.resHomRepIso (Field.absoluteGaloisGroup.map f :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup F) (TopRep.toRep A)
      (Field.absoluteGaloisGroup.unitsRep F) ≪≫
    asIso ((Rep.ihom (Rep.res (Field.absoluteGaloisGroup.map f :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup F) (TopRep.toRep A))).map
      (Field.absoluteGaloisGroup.unitsRepMap f))

/-- **The Cartier dual of a restriction is the restriction of the Cartier dual**: for a field
homomorphism `f : F → L` and a finite topological `Aut(F̄/F)`-module `A`, the restriction of the
Cartier dual `A' = Hom(A, F̄ˣ)` (`LocalField.cartierDualSha`) along
`Field.absoluteGaloisGroup.map f : Aut(L̄/L) → Aut(F̄/F)` is the Cartier dual `Hom(A|, L̄ˣ)` of the
restriction of `A`, as topological `Aut(L̄/L)`-modules: `φ ↦ ι ∘ φ` for the embedding
`ι : F̄ˣ → L̄ˣ` (`LocalField.resCartierDualShaIso_hom_apply`), on the discrete models of the two
sides (`LocalField.resCartierDualRepIso`, CFT_clean's `ContinuousCohomology.discreteModelResMap`).
For a completion `L = K_v` of a global field `K`, it identifies the factor at `v` of the restricted
product `P^i(K, A')`, built on the global Cartier dual, with the cohomology of the local Cartier
dual on which local Tate duality is stated (Neukirch–Schmidt–Wingberg VII (7.2.6), VIII §6). Some
hypothesis on `A` is needed: for `A = ℤ` the map is `F̄ˣ → L̄ˣ` itself, not onto in general. -/
-- blueprint: def:pt-global-pairing
def resCartierDualShaIso (f : F →+* L) (A : TopRep ℤ (Field.absoluteGaloisGroup F)) [Finite A] :
    TopRep.res (Field.absoluteGaloisGroup.map f :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup F) (cartierDualSha F A) ≅
      cartierDualSha L (TopRep.res (Field.absoluteGaloisGroup.map f :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup F) A) where
  hom := ContinuousCohomology.discreteModelResMap _ (resCartierDualRepIso f A).hom
  inv := ConcreteCategory.ofHom
    ⟨{ toLinearMap := (resCartierDualRepIso f A).inv.hom.toLinearMap
       cont := continuous_def.2 fun _ _ => isOpen_discrete _ },
      fun g => by
        ext a
        exact Rep.hom_comm_apply (resCartierDualRepIso f A).inv g a⟩
  hom_inv_id := by
    ext a
    exact Rep.inv_hom_apply _ _ (resCartierDualRepIso f A) a
  inv_hom_id := by
    ext a
    exact Rep.hom_inv_apply _ _ (resCartierDualRepIso f A) a

/-- `LocalField.resCartierDualShaIso` is postcomposition with `F̄ˣ → L̄ˣ`
(`Field.absoluteGaloisGroup.unitsRepMap`): the image of `φ : A → F̄ˣ` sends `a` to the image of
`φ(a)`. -/
-- blueprint: def:pt-global-pairing
theorem resCartierDualShaIso_hom_apply (f : F →+* L)
    (A : TopRep ℤ (Field.absoluteGaloisGroup F)) [Finite A]
    (φ : TopRep.res (Field.absoluteGaloisGroup.map f :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup F) (cartierDualSha F A)) (a : A) :
    TateCohomology.homRepApply (Rep.res (Field.absoluteGaloisGroup.map f :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup F) (TopRep.toRep A))
        (Field.absoluteGaloisGroup.unitsRep L) ((resCartierDualShaIso f A).hom.hom φ) a =
      (Field.absoluteGaloisGroup.unitsRepMap f).hom
        (TateCohomology.homRepApply (TopRep.toRep A) (Field.absoluteGaloisGroup.unitsRep F) φ a) :=
  rfl

end LocalField

namespace ContinuousCohomology

section DiscreteModel

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k] [Group G]

/-- A topological representation `X` with the discrete topology is isomorphic, through the
identity of its carrier, to CFT_clean's discrete model `ContinuousCohomology.discreteModel` of its
underlying representation: both carry the discrete topology, so the identity is continuous both
ways. It identifies the continuous cohomology of `X` with that of the discrete model, on which
CFT_clean's comparison with group cohomology is stated (the cohomology of a discrete module,
Neukirch–Schmidt–Wingberg I §2). -/
-- blueprint: def:pt-global-pairing
def isoDiscreteModel (X : TopRep k G) [DiscreteTopology X] :
    X ≅ discreteModel (TopRep.toRep X) where
  hom := ConcreteCategory.ofHom ⟨⟨LinearMap.id, continuous_of_discreteTopology⟩, fun _ => rfl⟩
  inv := ConcreteCategory.ofHom ⟨⟨LinearMap.id, continuous_of_discreteTopology⟩, fun _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

end DiscreteModel

/-- **The cup-product pairing of a field with discrete absolute Galois group, followed by an
invariant map**: for a field `F` whose absolute Galois group `G_F = Aut(F̄/F)` is discrete
(`F̄ / F` finite, as for `F = ℝ, ℂ`), a homomorphism `inv : H²(G_F, F̄ˣ) → ℚ/ℤ`, a topological
`G_F`-module `A` with the discrete topology and `0 ≤ i ≤ 2`, the pairing
`H^i(F, A') × H^{2-i}(F, A) → ℚ/ℤ`, `⟨x, y⟩ = inv(x ∪ y)`. Here `A' = Hom(A, F̄ˣ)` is the
Cartier dual `LocalField.cartierDualSha F A`, and `x ∪ y ∈ H²(G_F, F̄ˣ)` is the cup product for the
evaluation pairing `A' ⊗ A → F̄ˣ` (CFT_clean's `groupCohomology.cupHPairing` at
`groupCohomology.evalPairing`), the continuous cohomology of the discrete group `G_F` being read as
its group cohomology (CFT_clean's `ContinuousCohomology.continuousCohomologyDiscreteModelIso`,
through `ContinuousCohomology.isoDiscreteModel` on the second argument).

With `inv` the local invariant of an archimedean completion
(`NumberField.InfinitePlace.Completion.brauerInv`) it is the archimedean local Tate pairing of
Neukirch–Schmidt–Wingberg (7.2.17). Deviation from NSW, who pair the Tate groups `Ĥ^i`: the pairing
is on the unmodified groups `H^i`, which are the Tate groups in degrees `1` and `2`, while `H^0`
maps onto `Ĥ^0` and the cup product `H^0 × H^2 → H^2` factors through `Ĥ^0 × H^2`; these are the
groups of which `ContinuousCohomology.restrictedLocalCohomology` is built. The cup product is the
one of local-cft's pairing at the finite places: on a finite layer, CFT_clean's profinite cup
product is the cup product of group cohomology
(`ContinuousCohomology.profiniteLayerCupPos_apply`). -/
-- blueprint: def:pt-global-pairing
def tatePairingOfInv (F : Type) [Field F] [DiscreteTopology (Field.absoluteGaloisGroup F)]
    (inv : groupCohomology (Field.absoluteGaloisGroup.unitsRep F) 2 →+ ClassFieldTheory.QModZ)
    (A : TopRep ℤ (Field.absoluteGaloisGroup F)) [DiscreteTopology A] (i : ℕ) (hi : i ≤ 2) :
    continuousCohomology i (cartierDualSha F A) →+ continuousCohomology (2 - i) A →+
      ClassFieldTheory.QModZ :=
  let U := Field.absoluteGaloisGroup.unitsRep F
  -- the cup product `H^i(G_F, A') × H^{2-i}(G_F, A) → H^{i + (2 - i)}(G_F, F̄ˣ)`
  let cup := groupCohomology.cupHPairing (TateCohomology.homRep (TopRep.toRep A) U)
    (TopRep.toRep A) U (groupCohomology.evalPairing (TopRep.toRep A) U) i (2 - i)
  -- continuous cohomology of the discrete group `G_F` is its group cohomology
  let φ := (continuousCohomologyDiscreteModelIso ℤ _
    (TateCohomology.homRep (TopRep.toRep A) U) i).hom.hom
  let ψ := ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
      ((functor ℤ _ (2 - i)).map (isoDiscreteModel A).hom) ≫
    (continuousCohomologyDiscreteModelIso ℤ _ (TopRep.toRep A) (2 - i)).hom).hom
  let cast := (eqToHom (congrArg (groupCohomology U) (by omega : i + (2 - i) = 2))).hom
  { toFun := fun x =>
      { toFun := fun y => inv (cast (cup (φ x) (ψ y)))
        map_zero' := by simp
        map_add' := fun y y' => by simp }
    map_zero' := by ext; simp
    map_add' := fun x x' => by ext; simp }

section Inflation

universe u

variable {k G : Type u} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- **Inflation is natural in the coefficients**: for a morphism `f : X ⟶ Y` of topological
`G`-representations and a normal subgroup `S`, CFT_clean's continuous inflation from `G ⧸ S`
followed by the map induced by `f` is the map induced by `f` on the `S`-invariants followed by the
inflation, both being the map on continuous cohomology of `G → G ⧸ S` with `X^S ↪ X → Y`
(`map_comp`, CFT_clean's `map_congr`). (Neukirch–Schmidt–Wingberg I §5: functoriality of compatible
pairs.) -/
-- blueprint: def:pt-global-pairing
theorem continuousInf_naturality {X Y : TopRep.{u} k G} (f : X ⟶ Y) (S : Subgroup G) [S.Normal]
    (n : ℕ) :
    continuousInf X n S ≫ map (ContinuousMonoidHom.id G) f n =
      map (ContinuousMonoidHom.id (G ⧸ S)) ((TopRep.relInvariantsFunctor k S).map f) n ≫
        continuousInf Y n S :=
  (map_comp _ _ _ _ n).symm.trans
    ((map_congr (by ext; rfl) (by ext; rfl) n).trans (map_comp _ _ _ _ n))

end Inflation

end ContinuousCohomology

namespace NumberField.InfinitePlace.Completion

variable {K : Type} [Field K] (w : NumberField.InfinitePlace K)

/-- Every real number is the image of an element of the completion `K_w` at an infinite place `w`
under the embedding `K_w → ℂ` (`NumberField.InfinitePlace.Completion.extensionEmbedding`): its image
is `ℝ` at a real place and `ℂ` at a complex place. -/
-- blueprint: def:pt-global-pairing
theorem exists_extensionEmbedding_eq_ofReal (r : ℝ) :
    ∃ x : w.Completion, extensionEmbedding w x = r := by
  rcases w.isReal_or_isComplex with h | h
  · obtain ⟨x, hx⟩ := surjective_extensionEmbeddingOfIsReal h r
    exact ⟨x, by rw [← extensionEmbeddingOfIsReal_apply h, hx]⟩
  · exact surjective_extensionEmbedding_of_isComplex h r

/-- `ℂ` as an algebra over the completion `K_w` at an infinite place `w`, through the embedding
`K_w → ℂ` (`NumberField.InfinitePlace.Completion.extensionEmbedding`). -/
-- blueprint: def:pt-global-pairing
abbrev algebraComplex : Algebra w.Completion ℂ :=
  (extensionEmbedding w).toAlgebra

/-- `ℂ` is finite over the completion `K_w` at an infinite place (through
`NumberField.InfinitePlace.Completion.algebraComplex`): it is spanned by `1` and `i`, the image of
`K_w` containing `ℝ`
(`NumberField.InfinitePlace.Completion.exists_extensionEmbedding_eq_ofReal`). -/
-- blueprint: def:pt-global-pairing
theorem finiteDimensional_complex :
    letI := algebraComplex w
    FiniteDimensional w.Completion ℂ := by
  let := algebraComplex w
  refine ⟨⟨{1, Complex.I}, eq_top_iff.2 fun z _ => ?_⟩⟩
  obtain ⟨a, ha⟩ := exists_extensionEmbedding_eq_ofReal w z.re
  obtain ⟨b, hb⟩ := exists_extensionEmbedding_eq_ofReal w z.im
  have hz : z = a • (1 : ℂ) + b • Complex.I := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra, ha, hb,
      Complex.re_add_im]
  rw [hz, Finset.coe_insert, Finset.coe_singleton]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- `ℂ` is an algebraic closure of the completion `K_w` at an infinite place (through
`NumberField.InfinitePlace.Completion.algebraComplex`): it is algebraically closed and finite over
`K_w` (`NumberField.InfinitePlace.Completion.finiteDimensional_complex`). -/
-- blueprint: def:pt-global-pairing
theorem isAlgClosure_complex :
    letI := algebraComplex w
    IsAlgClosure w.Completion ℂ :=
  letI := algebraComplex w
  have := finiteDimensional_complex w
  ⟨Complex.isAlgClosed, Algebra.IsAlgebraic.of_finite _ _⟩

/-- The algebraic closure of the completion `K_w` at an infinite place is `ℂ`: Mathlib's
`IsAlgClosure.equiv`, for `ℂ` a `K_w`-algebra through `K_w → ℂ`
(`NumberField.InfinitePlace.Completion.isAlgClosure_complex`). -/
-- blueprint: def:pt-global-pairing
def algebraicClosureRingEquivComplex : AlgebraicClosure w.Completion ≃+* ℂ :=
  letI := algebraComplex w
  haveI := isAlgClosure_complex w
  (IsAlgClosure.equiv w.Completion (AlgebraicClosure w.Completion) ℂ).toRingEquiv

/-- `NumberField.InfinitePlace.Completion.algebraicClosureRingEquivComplex` extends the embedding
`K_w → ℂ` (`NumberField.InfinitePlace.Completion.extensionEmbedding`). -/
-- blueprint: def:pt-global-pairing
theorem algebraicClosureRingEquivComplex_algebraMap (x : w.Completion) :
    algebraicClosureRingEquivComplex w (algebraMap w.Completion _ x) = extensionEmbedding w x := by
  let := algebraComplex w
  have := isAlgClosure_complex w
  exact (IsAlgClosure.equiv w.Completion (AlgebraicClosure w.Completion) ℂ).commutes x

/-- The algebraic closure of the completion `K_w` at an infinite place is finite over `K_w` (of
degree `1` or `2`): it is `ℂ` (`NumberField.InfinitePlace.Completion.isAlgClosure_complex`), finite
over `K_w` (`NumberField.InfinitePlace.Completion.finiteDimensional_complex`). -/
-- blueprint: def:pt-global-pairing
instance finiteDimensional_algebraicClosure :
    FiniteDimensional w.Completion (AlgebraicClosure w.Completion) := by
  let := algebraComplex w
  have := finiteDimensional_complex w
  have := isAlgClosure_complex w
  exact (IsAlgClosure.equiv w.Completion (AlgebraicClosure w.Completion)
    ℂ).toLinearEquiv.symm.finiteDimensional

/-- The absolute Galois group `G_{K_w} = Aut(K̄_w/K_w)` of the completion at an infinite place is
discrete (of order `1` or `2`): the Krull topology of a finite Galois group is discrete
(`krullTopology_discreteTopology_of_finiteDimensional`,
`NumberField.InfinitePlace.Completion.finiteDimensional_algebraicClosure`). -/
-- blueprint: def:pt-global-pairing
instance discreteTopology_absoluteGaloisGroup :
    DiscreteTopology (Field.absoluteGaloisGroup w.Completion) :=
  krullTopology_discreteTopology_of_finiteDimensional w.Completion
    (AlgebraicClosure w.Completion)

open scoped Classical in
/-- **The local invariant at an archimedean place**, `inv_w : H²(G_{K_w}, K̄_wˣ) → ℚ/ℤ` for an
infinite place `w`: at a real place, the invariant map `Complex.invReal : H²(Gal(ℂ/ℝ), ℂˣ) ≃+ ½ℤ/ℤ`
of `ℂ/ℝ` (the normalisation `inv(fundamental class) = 1/2` of `rem:lean-conventions`) transported
along `K_w ≅ ℝ` (`NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal`) and `K̄_w ≅ ℂ`
(`NumberField.InfinitePlace.Completion.algebraicClosureRingEquivComplex`) by
`groupCohomology.galoisUnitsIso`; at a complex place `0`, as `Br(ℂ) = 0`. The group
`H²(G_{K_w}, K̄_wˣ)` is the Brauer group of `K_w`, `K̄_w` being algebraic over `K_w` of
characteristic `0` (Neukirch–Schmidt–Wingberg (7.2.17)). -/
-- blueprint: def:pt-global-pairing
def brauerInv :
    groupCohomology (Field.absoluteGaloisGroup.unitsRep w.Completion) 2 →+
      ClassFieldTheory.QModZ :=
  if h : w.IsReal then
    (ClassFieldTheory.cyclicTarget 2).subtype.comp (Complex.invReal.toAddMonoidHom.comp
      (groupCohomology.galoisUnitsIso (ringEquivRealOfIsReal h)
        (algebraicClosureRingEquivComplex w) (fun r => by
          rw [algebraicClosureRingEquivComplex_algebraMap, ← extensionEmbeddingOfIsReal_apply h]
          rfl) 2).hom.hom.toAddMonoidHom)
  else 0

/-- At a complex place the local invariant `NumberField.InfinitePlace.Completion.brauerInv` is `0`
(`Br(ℂ) = 0`). -/
-- blueprint: def:pt-global-pairing
theorem brauerInv_of_isComplex (h : w.IsComplex) : brauerInv w = 0 :=
  dite_eq_right (not_isReal_iff_isComplex.2 h)

end NumberField.InfinitePlace.Completion

namespace LocalField

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

open ContinuousCohomology in
/-- **Unramified classes annihilate each other under local Tate duality**: for a nonarchimedean
local field `F` with inertia subgroup `I ≤ G_F` (`Field.absoluteGaloisGroup.inertiaSubgroup`), a
finite discrete `G_F`-module `A` with Cartier dual `A'` and `0 ≤ i ≤ 2`, the local Tate pairing
`LocalField.localTatePairingSha` vanishes on the inflations of classes of `H^i(G_F ⧸ I, A'^I)` and
of `H^{2-i}(G_F ⧸ I, A^I)`: the unramified subgroups `H^i_nr(F, A')` and `H^{2-i}_nr(F, A)`
annihilate each other. This is the annihilation half of Neukirch–Schmidt–Wingberg (7.2.15).
Deviation from NSW, who state (7.2.15) for `A` unramified and finitely generated with `#tor(A)`
prime to the residue characteristic (and add that the two groups are mutually orthogonal
complements, for `i = 1`, and for `0 ≤ i ≤ 2` if `A` is finite): it is stated for every finite
discrete `A`, with no such hypothesis, which only the orthogonal-complement half needs. The proof
is NSW's, on finite layers: the classes come from a finite unramified layer, on which the pairing
is the invariant of the finite-layer cup product, which factors through the units of the layer,
cohomologically trivial for an unramified extension (NSW (7.1.2)(i)); the coefficient pairing
`A' ⊗ A → F̄ˣ` takes values in roots of unity, all of which are units. It is proved in local-cft
by the dependency-change proposal `upstream/local-cft/0004-unramified-annihilation` (a statement
about local-cft's pairing, so it lives there, by rule 8); this anchored copy is deleted at the pin
bump that adopts it. -/
-- blueprint: def:pt-global-pairing
theorem localTatePairingSha_unramified_eq_zero (A : TopRep ℤ (Field.absoluteGaloisGroup F))
    [Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) (hi : i ≤ 2)
    (x : continuousCohomology i ((TopRep.relInvariantsFunctor ℤ
      (Field.absoluteGaloisGroup.inertiaSubgroup F)).obj (cartierDualSha F A)))
    (y : continuousCohomology (2 - i) ((TopRep.relInvariantsFunctor ℤ
      (Field.absoluteGaloisGroup.inertiaSubgroup F)).obj A)) :
    localTatePairingSha F A hA i hi
        ((continuousInf (cartierDualSha F A) i
          (Field.absoluteGaloisGroup.inertiaSubgroup F)).hom x)
        ((continuousInf A (2 - i) (Field.absoluteGaloisGroup.inertiaSubgroup F)).hom y) = 0 :=
  -- Proved in local-cft by the proposal `upstream/local-cft/0004-unramified-annihilation`
  -- (task gcft-407, session 4); here a `sorry` until the pin bump that adopts it (rule 8 (d)).
  sorry

end LocalField

namespace ContinuousCohomology

variable {K : Type} [Field K] [IsGlobalField K]

/-- **The cohomology of the global Cartier dual at a place is that of the local Cartier dual**:
for a finite `A`, a place `v` and a degree `i`, `H^i(K_v, A') ≅ H^i(K_v, (A|_{K_v})')`, where the
left side is the factor at `v` of the restricted product `P^i(K, A')`, the cohomology of the global
Cartier dual `A' = Hom(A, K̄ˣ)` restricted to `G_{K_v}`, and the right side is the cohomology of the
Cartier dual `Hom(A, K̄_vˣ)` of the restriction of `A` to `G_{K_v}`, the first argument of local
Tate duality (NSW (7.2.6)): the image under `H^i(K_v, -)` of `LocalField.resCartierDualShaIso`
(Neukirch–Schmidt–Wingberg VIII §6). -/
-- blueprint: def:pt-global-pairing
def localRestrictionCartierDualShaIso (A : TopRep ℤ (Field.absoluteGaloisGroup K)) [Finite A]
    (v : Place K) (i : ℕ) :
    continuousCohomology i (localRestriction (cartierDualSha K A) v) ≅
      continuousCohomology i (cartierDualSha v.completion (localRestriction A v)) :=
  (functor ℤ _ i).mapIso (resCartierDualShaIso (algebraMap K v.completion) A)

/-- **The local Tate pairing at a finite place**, between the factors at `v` of the restricted
products `P^i(K, A')` and `P^{2-i}(K, A)`: for a finite discrete `A`, a finite place `v` and
`0 ≤ i ≤ 2`, the pairing `H^i(K_v, A') × H^{2-i}(K_v, A) → ℚ/ℤ`, `⟨x, y⟩_v = inv_v(x ∪ y)`, on the
cohomology of the restrictions to `G_{K_v}` of the global modules `A' = Hom(A, K̄ˣ)` and `A`. It is
local-cft's local Tate pairing `LocalField.localTatePairingSha` of the restriction of `A` to the
local field `K_v` (NSW (7.2.6); `K_v` is a nonarchimedean local field,
`IsGlobalField.FinitePlace.instIsNonarchimedeanLocalFieldCompletion`), with its first argument read
through the comparison of the global and the local Cartier duals
(`ContinuousCohomology.localRestrictionCartierDualShaIso`). These are the summands of the global
pairing at the finite places (Neukirch–Schmidt–Wingberg VIII §6). -/
-- blueprint: def:pt-global-pairing
def localTatePairingFinitePlace (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    [Finite A] [DiscreteTopology A] (hA : IsDiscrete A.toRep) (v : FinitePlace K) (i : ℕ)
    (hi : i ≤ 2) :
    continuousCohomology i (localRestriction (cartierDualSha K A) (.inl v)) →+
      continuousCohomology (2 - i) (localRestriction A (.inl v)) →+ ClassFieldTheory.QModZ :=
  -- the local-field instances are those of `v.completion`, not read off the type of the module
  (@localTatePairingSha v.completion _ inferInstance inferInstance inferInstance
      (localRestriction A (.inl v)) inferInstance inferInstance
      (isDiscrete_toRep_res _ hA) i hi).comp
    (localRestrictionCartierDualShaIso A (.inl v) i).hom.hom.toAddMonoidHom

/-- `ContinuousCohomology.localTatePairingFinitePlace` is local-cft's
`LocalField.localTatePairingSha` of the completion, its first argument read through the comparison
of Cartier duals
`ContinuousCohomology.localRestrictionCartierDualShaIso` (the definition, by `rfl`). -/
-- blueprint: def:pt-global-pairing
theorem localTatePairingFinitePlace_apply (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    [Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) (v : FinitePlace K) (i : ℕ)
    (hi : i ≤ 2) (x : continuousCohomology i (localRestriction (cartierDualSha K A) (.inl v)))
    (y : continuousCohomology (2 - i) (localRestriction A (.inl v))) :
    localTatePairingFinitePlace A hA v i hi x y =
      @localTatePairingSha v.completion _ inferInstance inferInstance inferInstance
        (localRestriction A (.inl v)) inferInstance inferInstance (isDiscrete_toRep_res _ hA) i hi
        ((localRestrictionCartierDualShaIso A (.inl v) i).hom.hom x) y :=
  rfl

/-- **At a finite place the unramified classes annihilate each other**: for a finite discrete `A`,
a finite place `v` and `0 ≤ i ≤ 2`, the local Tate pairing at `v` vanishes on
`H^i_nr(K_v, A') × H^{2-i}_nr(K_v, A)` (`ContinuousCohomology.unramifiedSubgroup`). The comparison
of Cartier duals `ContinuousCohomology.localRestrictionCartierDualShaIso` commutes with inflation
from `G_{K_v} ⧸ I_v` (`ContinuousCohomology.continuousInf_naturality`), so it carries unramified
classes to unramified classes, which annihilate each other under local-cft's pairing
(`LocalField.localTatePairingSha_unramified_eq_zero`, Neukirch–Schmidt–Wingberg (7.2.15)). -/
-- blueprint: def:pt-global-pairing
theorem localTatePairingFinitePlace_eq_zero_of_mem_unramifiedSubgroup
    (A : TopRep ℤ (Field.absoluteGaloisGroup K)) [Finite A] [DiscreteTopology A]
    (hA : IsDiscrete (TopRep.toRep A)) (v : FinitePlace K) (i : ℕ) (hi : i ≤ 2)
    {x : continuousCohomology i (localRestriction (cartierDualSha K A) (.inl v))}
    (hx : x ∈ unramifiedSubgroup (cartierDualSha K A) i (.inl v))
    {y : continuousCohomology (2 - i) (localRestriction A (.inl v))}
    (hy : y ∈ unramifiedSubgroup A (2 - i) (.inl v)) :
    localTatePairingFinitePlace A hA v i hi x y = 0 := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  -- the comparison of Cartier duals carries the inflation of `x` to an inflation
  have h := congr($(continuousInf_naturality
    (resCartierDualShaIso (algebraMap K v.completion) A).hom
    (Field.absoluteGaloisGroup.inertiaSubgroup v.completion) i).hom x)
  refine (localTatePairingFinitePlace_apply A hA v i hi _ _).trans ?_
  refine Eq.trans ?_ (@LocalField.localTatePairingSha_unramified_eq_zero v.completion _
    inferInstance inferInstance inferInstance (localRestriction A (.inl v)) inferInstance
    inferInstance (isDiscrete_toRep_res _ hA) i hi
    ((map (ContinuousMonoidHom.id _) ((TopRep.relInvariantsFunctor ℤ
      (Field.absoluteGaloisGroup.inertiaSubgroup v.completion)).map
      (resCartierDualShaIso (algebraMap K v.completion) A).hom) i).hom x) y)
  exact DFunLike.congr_fun (congrArg _ h) _

/-- **The local Tate pairing at an archimedean place**, between the factors at `w` of the
restricted products `P^i(K, A')` and `P^{2-i}(K, A)`: for a finite discrete `A`, an infinite place
`w` and `0 ≤ i ≤ 2`, the pairing `H^i(K_w, A') × H^{2-i}(K_w, A) → ℚ/ℤ`,
`⟨x, y⟩_w = inv_w(x ∪ y)`, on the cohomology of the restrictions to `G_{K_w}` of the global modules
`A' = Hom(A, K̄ˣ)` and `A`: the cup-product pairing `ContinuousCohomology.tatePairingOfInv` of the
completion, whose absolute Galois group is discrete
(`NumberField.InfinitePlace.Completion.discreteTopology_absoluteGaloisGroup`), for the local
invariant `NumberField.InfinitePlace.Completion.brauerInv`, with its first argument read through the
comparison of the global and the local Cartier duals
(`ContinuousCohomology.localRestrictionCartierDualShaIso`). It is the archimedean pairing of
Neukirch–Schmidt–Wingberg (7.2.17), on the unmodified groups (see
`ContinuousCohomology.tatePairingOfInv`); it is `0` at a complex place. These are the summands of
the global pairing at the archimedean places (NSW VIII §6). -/
-- blueprint: def:pt-global-pairing
def localTatePairingInfinitePlace (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    [Finite A] [DiscreteTopology A] (w : NumberField.InfinitePlace K) (i : ℕ) (hi : i ≤ 2) :
    continuousCohomology i (localRestriction (cartierDualSha K A) (.inr w)) →+
      continuousCohomology (2 - i) (localRestriction A (.inr w)) →+ ClassFieldTheory.QModZ :=
  (@tatePairingOfInv w.Completion _ inferInstance
      (NumberField.InfinitePlace.Completion.brauerInv w) (localRestriction A (.inr w))
      inferInstance i hi).comp
    (localRestrictionCartierDualShaIso A (.inr w) i).hom.hom.toAddMonoidHom

/-- **The local Tate pairing at a place** `v`, between the factors at `v` of the restricted
products `P^i(K, A')` and `P^{2-i}(K, A)`: local-cft's pairing at a finite place
(`ContinuousCohomology.localTatePairingFinitePlace`, NSW (7.2.6)) and the archimedean pairing at an
infinite place (`ContinuousCohomology.localTatePairingInfinitePlace`, NSW (7.2.17)). These are the
summands of the global pairing `⟨(x_v), (y_v)⟩ = ∑_v ⟨x_v, y_v⟩_v` (Neukirch–Schmidt–Wingberg
VIII §6). -/
-- blueprint: def:pt-global-pairing
def localTatePairingPlace (A : TopRep ℤ (Field.absoluteGaloisGroup K)) [Finite A]
    [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) (hi : i ≤ 2) :
    ∀ v : Place K, continuousCohomology i (localRestriction (cartierDualSha K A) v) →+
      continuousCohomology (2 - i) (localRestriction A v) →+ ClassFieldTheory.QModZ
  | .inl v => localTatePairingFinitePlace A hA v i hi
  | .inr w => localTatePairingInfinitePlace A w i hi

/-- **The finiteness of the global pairing**: for a finite discrete `A` and `0 ≤ i ≤ 2`, for
almost every place `v` the local Tate pairing at `v` annihilates the unramified subgroups
`H^i_nr(K_v, A') × H^{2-i}_nr(K_v, A)`: at every finite place
(`ContinuousCohomology.localTatePairingFinitePlace_eq_zero_of_mem_unramifiedSubgroup`, NSW
(7.2.15)), and a global field has finitely many archimedean places
(`IsGlobalField.finite_infinitePlace`). This is the hypothesis of `RestrictedProduct.sumPairing`:
the sum `∑_v ⟨x_v, y_v⟩_v` of the global pairing is finite (Neukirch–Schmidt–Wingberg VIII §6). -/
-- blueprint: def:pt-global-pairing
theorem eventually_localTatePairingPlace_eq_zero (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    [Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) (hi : i ≤ 2) :
    ∀ᶠ v in Filter.cofinite, ∀ x ∈ unramifiedSubgroup (cartierDualSha K A) i v,
      ∀ y ∈ unramifiedSubgroup A (2 - i) v, localTatePairingPlace A hA i hi v x y = 0 := by
  have := finite_infinitePlace K
  refine Filter.eventually_cofinite.2
    ((Set.finite_range (Sum.inr : NumberField.InfinitePlace K → Place K)).subset ?_)
  rintro (v | w) hv
  · exact (hv fun x hx y hy =>
      localTatePairingFinitePlace_eq_zero_of_mem_unramifiedSubgroup A hA v i hi hx hy).elim
  · exact ⟨w, rfl⟩

/-- The **global Tate pairing** `P^i(K, A') × P^{2-i}(K, A) → ℚ/ℤ` for a finite discrete
`G_K`-module `A` and `0 ≤ i ≤ 2`: the finite sum `⟨(x_v), (y_v)⟩ = ∑_v ⟨x_v, y_v⟩_v` over all places
`v` of `K` of the local Tate pairings (Neukirch–Schmidt–Wingberg (8.5.1), (8.5.2), VIII §6). Here
`A' = cartierDualSha K A` is the Cartier dual of `A`. At a finite place the local pairing is
local-cft's `LocalField.localTatePairingSha` of the completion, read through the comparison of the
global and the local Cartier duals `ContinuousCohomology.localRestrictionCartierDualShaIso`
(`ContinuousCohomology.localTatePairingFinitePlace`); at an archimedean place it is the pairing of
NSW (7.2.17) (`ContinuousCohomology.localTatePairingInfinitePlace`). It is
`RestrictedProduct.sumPairing` of these local pairings
(`ContinuousCohomology.localTatePairingPlace`, `ContinuousCohomology.globalTatePairing_apply`), the
sum being finite as unramified classes annihilate each other
(`ContinuousCohomology.eventually_localTatePairingPlace_eq_zero`). -/
-- blueprint: def:pt-global-pairing
def globalTatePairing (A : TopRep ℤ (Field.absoluteGaloisGroup K)) [Finite A] [DiscreteTopology A]
    (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) (hi : i ≤ 2) :
    restrictedLocalCohomology (cartierDualSha K A) i →+
      restrictedLocalCohomology A (2 - i) →+ ClassFieldTheory.QModZ :=
  RestrictedProduct.sumPairing (localTatePairingPlace A hA i hi)
    (eventually_localTatePairingPlace_eq_zero A hA i hi)

/-- The global Tate pairing is the (finite) sum over all places of the local Tate pairings of the
coordinates: `⟨x, y⟩ = ∑_v ⟨x_v, y_v⟩_v` (Neukirch–Schmidt–Wingberg VIII §6). -/
-- blueprint: def:pt-global-pairing
theorem globalTatePairing_apply (A : TopRep ℤ (Field.absoluteGaloisGroup K)) [Finite A]
    [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) (hi : i ≤ 2)
    (x : restrictedLocalCohomology (cartierDualSha K A) i)
    (y : restrictedLocalCohomology A (2 - i)) :
    globalTatePairing A hA i hi x y = ∑ᶠ v, localTatePairingPlace A hA i hi v (x v) (y v) :=
  rfl

/-- **Nondegeneracy of the global Tate pairing**: for a finite discrete `G_K`-module `A`, both
adjoints of the global Tate pairing `P^i(K, A') × P^{2-i}(K, A) → ℚ/ℤ` are bijective, assembled
place by place from local Tate duality (`LocalField.localTatePairingSha_res_perfect`), for
`0 ≤ i ≤ 2`. -/
-- blueprint: thm:pt-global-pairing-perfect
theorem globalTatePairing_perfect (A : TopRep ℤ (Field.absoluteGaloisGroup K)) [Finite A]
    [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) (hi : i ≤ 2) :
    Function.Bijective (globalTatePairing A hA i hi) ∧
      Function.Bijective (globalTatePairing A hA i hi).flip := by
  sorry

end ContinuousCohomology
