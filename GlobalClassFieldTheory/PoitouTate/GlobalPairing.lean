/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.PoitouTate.Localization

/-!
# The global Tate pairing

For a global field `K`, a finite discrete `G_K`-module `A` with Cartier dual `A' = cartierDualSha`,
and `0 ≤ i ≤ 2`, the **global Tate pairing**
`P^i(K, A') × P^{2-i}(K, A) → ℚ/ℤ`, `⟨(x_v), (y_v)⟩ = ∑_v ⟨x_v, y_v⟩_v`, is the (finite) sum over
all places of the local Tate pairings `LocalField.localTatePairingSha`
(Neukirch–Schmidt–Wingberg VIII §6). It is nondegenerate, place by place, from local Tate duality
(`LocalField.localTatePairingSha_res_perfect`).

This file builds the ingredients of the pairing:

* the sum of a family of pairings of the factors of two restricted products, which is finite when
  almost every pairing annihilates the two restriction subgroups (`RestrictedProduct.sumPairing`);
* the comparison of Cartier duals at a completion: for a finite `A`, the global Cartier dual
  `Hom(A, K̄ˣ)` restricted to the decomposition group `G_{K_v} = Aut(K̄_v/K_v)` is the local Cartier
  dual `Hom(A, K̄_vˣ)` of the restriction of `A` (`LocalField.resCartierDualShaIso`), through the
  embedding `K̄ → K̄_v` underlying `Field.absoluteGaloisGroup.map`
  (`Field.absoluteGaloisGroup.mapEmbedding`);
* the local Tate pairing at a finite place `v` between the factors of `P^i(K, A')` and
  `P^{2-i}(K, A)` at `v`, that is, on the cohomology of the restrictions of the global modules `A'`
  and `A` (`ContinuousCohomology.localTatePairingFinitePlace`).

## Main definitions

* `RestrictedProduct.sumPairing`: the pairing `(x, y) ↦ ∑ᶠ i, B i (x i) (y i)` of two restricted
  products.
* `Field.absoluteGaloisGroup.mapEmbedding f`: the embedding `F̄ → L̄` of algebraic closures over
  `f : F → L` underlying `Field.absoluteGaloisGroup.map f`.
* `Field.absoluteGaloisGroup.unitsRepMap f`: the induced map `F̄ˣ → L̄ˣ`, a morphism of
  `Aut(L̄/L)`-modules.
* `LocalField.resCartierDualShaIso f A`: for `A` finite, the restriction of the Cartier dual of `A`
  along `Field.absoluteGaloisGroup.map f` is the Cartier dual of the restriction of `A`.
* `ContinuousCohomology.localRestrictionCartierDualShaIso`: `H^i(K_v, A') ≅ H^i(K_v, (A|_{K_v})')`.
* `ContinuousCohomology.localTatePairingFinitePlace`: the local Tate pairing at a finite place,
  between the factors at `v` of `P^i(K, A')` and `P^{2-i}(K, A)`.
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

`ContinuousCohomology.globalTatePairing` itself is not yet realised (it is still a `sorry`): its
construction is `RestrictedProduct.sumPairing` of the local pairings. (1) It takes `A` finite and
discrete, `[Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A))`, the hypotheses of
`LocalField.localTatePairingSha` and the setting of NSW (8.5.1), (8.5.2) and VIII §6. The scaffold
had pinned it, and `ContinuousCohomology.globalTatePairing_perfect`, for every topological
`G_K`-module `A`: a type inhabited by `0`, which only a junk value could have filled; both took
these hypotheses at the review of task gcft-407. Two inputs the repository does not have are still
missing. (2) A local Tate pairing at the archimedean places (NSW (7.2.17)), which local-cft's
nonarchimedean `LocalField.localTatePairingSha` does not cover: at a real place it is the cup
product into `Br ℝ = ½ℤ/ℤ` and is nonzero in general (`K = ℚ`, `A = ℤ/2`, `i = 1`:
`⟨-1, χ⟩_∞ = 1/2` for the nontrivial character `χ` of `G_ℝ`). (3) The finiteness of the sum: almost
every local pairing annihilates the unramified subgroups (NSW (7.2.15), local, not in local-cft),
the hypothesis of `RestrictedProduct.sumPairing`: without it the sum `∑ᶠ` need not be additive (a
`finsum` of infinite support is `0`). The finite-place half of the construction is
`ContinuousCohomology.localTatePairingFinitePlace`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VII §2
  (local duality (7.2.6), unramified classes (7.2.14), (7.2.15), the archimedean case (7.2.17)) and
  Chapter VIII §5–§6

## Tags

Poitou–Tate duality, global Tate pairing, local Tate duality, Cartier dual, restricted product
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

/-- The **global Tate pairing** `P^i(K, A') × P^{2-i}(K, A) → ℚ/ℤ` for a finite discrete
`G_K`-module `A` and `0 ≤ i ≤ 2`: the finite sum `⟨(x_v), (y_v)⟩ = ∑_v ⟨x_v, y_v⟩_v` over all places
`v` of `K` of the local Tate pairings (Neukirch–Schmidt–Wingberg (8.5.1), (8.5.2), VIII §6). Here
`A' = cartierDualSha K A` is the Cartier dual of `A`. At a finite place the local pairing is
local-cft's `LocalField.localTatePairingSha` of the completion, read through the comparison of the
global and the local Cartier duals `ContinuousCohomology.localRestrictionCartierDualShaIso`
(`ContinuousCohomology.localTatePairingFinitePlace`); at an archimedean place it is the pairing of
NSW (7.2.17) (not yet realised). -/
-- blueprint: def:pt-global-pairing
def globalTatePairing (A : TopRep ℤ (Field.absoluteGaloisGroup K)) [Finite A] [DiscreteTopology A]
    (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) (hi : i ≤ 2) :
    restrictedLocalCohomology (cartierDualSha K A) i →+
      restrictedLocalCohomology A (2 - i) →+ ClassFieldTheory.QModZ :=
  -- Not yet realised (task gcft-407, notes): the construction is `RestrictedProduct.sumPairing` of
  -- `localTatePairingFinitePlace` and an archimedean local pairing; it still needs a local Tate
  -- pairing at the archimedean places (NSW (7.2.17); not in the repository or local-cft) and, for
  -- the finiteness of the sum, the annihilation half of NSW (7.2.15) at almost every place (not in
  -- local-cft).
  sorry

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
