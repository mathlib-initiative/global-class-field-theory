/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.IdeleCohomology.LocalFactors
public import GlobalClassFieldTheory.PoitouTate.Localization
public import GlobalClassFieldTheory.Reciprocity.ArtinMap
public import LocalClassFieldTheory.TateDuality.GaloisGroupBridge

/-!
# Finiteness of the first Tate–Shafarevich group

For a global field `K` and a finite discrete `G_K`-module `A`, the first Tate–Shafarevich group
`Ш¹(K, A) = ContinuousCohomology.tateShafarevich Place.completion A 1` is finite
(Neukirch–Schmidt–Wingberg (8.6.3), (8.6.4), for `S` the set of all places). This is the degree-`1`
case of `ContinuousCohomology.finite_tateShafarevich`.

## Main definitions

* `ContinuousCohomology.cocycleOneEval z`: the inhomogeneous cocycle `g ↦ z(1)(g)`, a continuous
  crossed homomorphism `G → X`, of a continuous `1`-cocycle `z` in Mathlib's homogeneous model.

## Main statements

* `TopModuleCat.homologyπ_surjective`, `TopModuleCat.exists_toCycles_eq_of_homologyπ_eq_zero`,
  `TopModuleCat.iCycles_injective`: the homology of a complex of topological modules is the
  quotient of the cycles by the boundaries, elementwise.
* `ContinuousCohomology.cocycleOneEval_mul`, `ContinuousCohomology.cocycleOneEval_injective`,
  `ContinuousCohomology.cocycleOneEval_cocyclesMap`, `ContinuousCohomology.π_one_surjective`,
  `ContinuousCohomology.exists_cocycleOneEval_eq_sub`: continuous `H¹` is continuous crossed
  homomorphisms modulo principal ones, naturally along a change of group (NSW I §2).
* `IsGlobalField.Place.exists_conj_map_apply_eq_restrictGal`: every element of a local Galois group
  `Gal(E_w/F_w)` of a finite Galois extension `E/F` of finite extensions of `K` acts on `E` as a
  conjugate of an element of the image of `G_{K_v} → G_K` (Mathlib's
  `Field.absoluteGaloisGroup.map`), `v` below `w`.
* `IsGlobalField.Place.subsingleton_of_forall_restrictGal_eq_one`: a finite abelian extension
  `E/F` of global fields in which every place splits completely is trivial (class field theory).
* `IsGlobalField.le_of_forall_conj_map_mem`: for open subgroups `N ≤ U` of `G_K` with `U/N`
  abelian, if `N` contains `U ∩ h⁻¹ D_v h` for every decomposition group `D_v` and every `h`, then
  `U ≤ N`.
* `ContinuousCohomology.finite_tateShafarevich_one`: `Ш¹(K, A)` is finite.

## Implementation notes

Mathlib's continuous cohomology is the homology of the homogeneous cochains
`C(G, C(G, …, X))^G`. A homogeneous `1`-cocycle `c` satisfies `c(x)(y) = c(1)(y) - c(1)(x)` and
`c(gx)(gy) = g c(x)(y)`, so `c` is determined by `f = c(1)`, a continuous crossed homomorphism;
`c` is a coboundary iff `f(g) = g a - a` for some `a`, and the restriction along `φ : H → G` is
`f ∘ φ` (`ContinuousCohomology.cocycleOneEval`). This is the classical description of `H¹`
(NSW I §2), the Mathlib TODO "Give the usual description of cochains in terms of `n`-ary
functions" in degree `1`.

The proof of finiteness is NSW's (8.6.4) through (8.6.3): let `U ⊆ G_K` be the kernel of the
action, open normal, with fixed field `F`. A cocycle `f` of a class of `Ш¹(K, A)` restricts to a
homomorphism `U → A` which kills `U ∩ h⁻¹ D_v h` for every decomposition group
`D_v = im(G_{K_v} → G_K)` and every `h ∈ G_K`: `f` is a coboundary on `D_v`, hence on its
conjugates, and `U` acts trivially (`ContinuousCohomology.cocycleOneEval_conj`). The fixed field
`E` of its kernel `N` is an abelian extension of `F` in which every place splits completely: a
local Galois group `Gal(E_w/F_w)` acts on `E` through conjugates of elements of `D_v`
(`IsGlobalField.Place.exists_conj_map_apply_eq_restrictGal`, by extending a `K_v`-embedding
`E_w → K̄_v` to `K̄` and comparing it with the embedding `K̄ → K̄_v` defining `G_{K_v} → G_K`,
two `K`-embeddings of `K̄` differing by an element of `G_K`). So every idèle of `F` is a norm from
`E` (`IsGlobalField.IdeleGroup.mem_range_norm_iff_forall`) and `Gal(E/F)ᵃᵇ ≅ C_F / N C_E` is
trivial (`IsGlobalField.IdeleClassGroup.normResidueMulEquiv`): `U ≤ N`, i.e. `f` vanishes on `U`
and factors through the finite set `G_K ⧸ U`. The fixed fields are taken in `Kˢᵉᵖ` through
local-cft's `Field.absoluteGaloisGroupEquivGalSepGeneral` (for a function field, the fixed field
of `U` in `K̄` is not finite over `K`), where local-cft's layer API
(`SeparableClosure.layerMulEquiv`) gives `Gal(E/F) ≃ U/N`.

Deviation from NSW: NSW state (8.6.3) and (8.6.4) for `#A ∈ ℕ(S)`, which for `S` the set of all
places of a function field means `char K ∤ #A`. The statement here has no such hypothesis: the
argument is class field theory, valid in every characteristic.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I §2
  (`H¹` by crossed homomorphisms), Chapter VIII §1 ((8.1.2): idèlic norms are local norms;
  (8.1.23): the reciprocity law) and §6 ((8.6.2)–(8.6.4))

## Tags

Tate–Shafarevich group, Galois cohomology, crossed homomorphism, decomposition group,
class field theory
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TopModuleCat

universe w u

variable {R : Type u} [Ring R] [TopologicalSpace R] {ι : Type*} {c : ComplexShape ι}

/-- The projection from the cycles onto the homology of a complex of topological modules is
surjective: it is a cokernel of `toCycles`, and the cokernel in `TopModuleCat` is the quotient
module (`TopModuleCat.isColimitCoker`). (Not in NSW; homological bookkeeping.) -/
-- blueprint: thm:pt-sha-finite
theorem homologyπ_surjective (K : HomologicalComplex (TopModuleCat.{w} R) c) (i j : ι)
    (hi : c.prev j = i) : Function.Surjective (K.homologyπ j).hom := by
  let e := (K.homologyIsCokernel i j hi).coconePointUniqueUpToIso
    (isColimitCoker (K.toCycles i j))
  have he : K.homologyπ j ≫ e.hom = cokerπ (K.toCycles i j) :=
    (K.homologyIsCokernel i j hi).comp_coconePointUniqueUpToIso_hom
      (isColimitCoker (K.toCycles i j)) WalkingParallelPair.one
  intro x
  obtain ⟨z, hz⟩ := cokerπ_surjective (K.toCycles i j) (e.hom.hom x)
  refine ⟨z, ?_⟩
  have h1 := congr($he |>.hom z)
  simp only [hom_comp, ContinuousLinearMap.comp_apply] at h1
  rw [hz] at h1
  have h2 := congr($(e.hom_inv_id) |>.hom (K.homologyπ j |>.hom z))
  have h3 := congr($(e.hom_inv_id) |>.hom x)
  simp only [hom_comp, ContinuousLinearMap.comp_apply, hom_id, ContinuousLinearMap.id_apply]
    at h2 h3
  rw [← h2, h1, h3]

/-- A cycle of a complex of topological modules with zero homology class is a boundary: the
homology is a cokernel of `toCycles`, the quotient module of the cycles by the image of `toCycles`
(`TopModuleCat.isColimitCoker`). (Not in NSW; homological bookkeeping.) -/
-- blueprint: thm:pt-sha-finite
theorem exists_toCycles_eq_of_homologyπ_eq_zero (K : HomologicalComplex (TopModuleCat.{w} R) c)
    (i j : ι) (hi : c.prev j = i) {z : K.cycles j} (hz : (K.homologyπ j).hom z = 0) :
    ∃ b : K.X i, (K.toCycles i j).hom b = z := by
  let e := (K.homologyIsCokernel i j hi).coconePointUniqueUpToIso
    (isColimitCoker (K.toCycles i j))
  have he : K.homologyπ j ≫ e.hom = cokerπ (K.toCycles i j) :=
    (K.homologyIsCokernel i j hi).comp_coconePointUniqueUpToIso_hom
      (isColimitCoker (K.toCycles i j)) WalkingParallelPair.one
  have h1 := congr($he |>.hom z)
  simp only [hom_comp, ContinuousLinearMap.comp_apply, hz, map_zero] at h1
  exact (Submodule.Quotient.mk_eq_zero _).1 h1.symm

/-- The inclusion of the cycles of a complex of topological modules is injective: it is a kernel
of the differential, and the kernel in `TopModuleCat` is the submodule
(`TopModuleCat.isLimitKer`). (Not in NSW; homological bookkeeping.) -/
-- blueprint: thm:pt-sha-finite
theorem iCycles_injective (K : HomologicalComplex (TopModuleCat.{w} R) c) (i j : ι)
    (hj : c.next i = j) : Function.Injective (K.iCycles i).hom := by
  let e := (K.cyclesIsKernel i j hj).conePointUniqueUpToIso (isLimitKer (K.d i j))
  have he : e.hom ≫ kerι (K.d i j) = K.iCycles i :=
    (K.cyclesIsKernel i j hj).conePointUniqueUpToIso_hom_comp
      (isLimitKer (K.d i j)) WalkingParallelPair.zero
  intro x y hxy
  have hx := congr($he |>.hom x)
  have hy := congr($he |>.hom y)
  simp only [hom_comp, ContinuousLinearMap.comp_apply] at hx hy
  have h : e.hom.hom x = e.hom.hom y := Subtype.ext (hx.trans (hxy.trans hy.symm))
  have h2 := congr($(e.hom_inv_id) |>.hom x)
  have h3 := congr($(e.hom_inv_id) |>.hom y)
  simp only [hom_comp, ContinuousLinearMap.comp_apply, hom_id, ContinuousLinearMap.id_apply]
    at h2 h3
  rw [← h2, ← h3, h]

end TopModuleCat

namespace ContinuousCohomology

open TopRep

section DegreeOne

universe u v

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The inhomogeneous `1`-cochain `g ↦ c(1)(g)` of a homogeneous `1`-cochain
`c ∈ C(G, C(G, X))^G` (NSW I §2: homogeneous and inhomogeneous cochains). -/
-- blueprint: thm:pt-sha-finite
def oneCochainEval {X : TopRep k G} (c : (homogeneousCochains X).X 1) : C(G, X) :=
  (c.val : C(G, C(G, X))) 1

/-- A homogeneous `1`-cochain is `G`-invariant: `c(gx)(gy) = g c(x)(y)`. -/
-- blueprint: thm:pt-sha-finite
theorem homogeneousCochains_one_apply_mul {X : TopRep k G} (c : (homogeneousCochains X).X 1)
    (g x y : G) :
    (c.val : C(G, C(G, X))) (g * x) (g * y) = X.ρ g ((c.val : C(G, C(G, X))) x y) := by
  simpa using congr($(c.property g) (g * x) (g * y)).symm

/-- A homogeneous `0`-cochain is `G`-invariant: `b(gx) = g b(x)`. -/
-- blueprint: thm:pt-sha-finite
theorem homogeneousCochains_zero_apply_mul {X : TopRep k G} (b : (homogeneousCochains X).X 0)
    (g x : G) : (b.val : C(G, X)) (g * x) = X.ρ g ((b.val : C(G, X)) x) := by
  simpa using congr($(b.property g) (g * x)).symm

/-- The differential of homogeneous `1`-cochains:
`(dc)(x)(y)(z) = c(y)(z) - c(x)(z) + c(x)(y)`. -/
-- blueprint: thm:pt-sha-finite
theorem homogeneousCochains_d_one_apply {X : TopRep k G} (c : (homogeneousCochains X).X 1)
    (x y z : G) :
    ((((homogeneousCochains X).d 1 2).hom c).val : C(G, C(G, C(G, X)))) x y z =
      (c.val : C(G, C(G, X))) y z - (c.val : C(G, C(G, X))) x z +
        (c.val : C(G, C(G, X))) x y := by
  rw [homogeneousCochains.d_apply]
  simp only [hom_d_succ, d_zero]
  simp
  abel

/-- The differential of homogeneous `0`-cochains: `(db)(x)(y) = b(y) - b(x)`. -/
-- blueprint: thm:pt-sha-finite
theorem homogeneousCochains_d_zero_apply {X : TopRep k G} (b : (homogeneousCochains X).X 0)
    (x y : G) :
    ((((homogeneousCochains X).d 0 1).hom b).val : C(G, C(G, X))) x y =
      (b.val : C(G, X)) y - (b.val : C(G, X)) x := by
  rw [homogeneousCochains.d_apply]
  simp [hom_d_succ, d_zero]

/-- The **inhomogeneous cocycle** `g ↦ z(1)(g)` of a continuous `1`-cocycle `z`: a continuous
crossed homomorphism `G → X` (`ContinuousCohomology.cocycleOneEval_mul`) determining `z`
(`ContinuousCohomology.cocycleOneEval_injective`). (NSW I §2: `H¹` by crossed homomorphisms.) -/
-- blueprint: thm:pt-sha-finite
noncomputable def cocycleOneEval {X : TopRep k G} (z : cocycles X 1) : C(G, X) :=
  oneCochainEval (((homogeneousCochains X).iCycles 1).hom z)

/-- `ContinuousCohomology.cocycleOneEval z` is `g ↦ z(1)(g)` (by definition). -/
-- blueprint: thm:pt-sha-finite
theorem cocycleOneEval_apply {X : TopRep k G} (z : cocycles X 1) (g : G) :
    cocycleOneEval z g =
      ((((homogeneousCochains X).iCycles 1).hom z).val : C(G, C(G, X))) 1 g :=
  rfl

/-- A homogeneous `1`-cocycle is determined by its inhomogeneous cocycle:
`z(x)(y) = f(y) - f(x)` for `f = z(1)`, the cocycle identity at `(1, x, y)`. -/
-- blueprint: thm:pt-sha-finite
theorem iCycles_one_apply_apply {X : TopRep k G} (z : cocycles X 1) (x y : G) :
    ((((homogeneousCochains X).iCycles 1).hom z).val : C(G, C(G, X))) x y =
      cocycleOneEval z y - cocycleOneEval z x := by
  have h := congr($((homogeneousCochains X).iCycles_d 1 2) |>.hom z)
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply,
    TopModuleCat.hom_zero_apply] at h
  have h1 := congr(($h).val 1 x y)
  rw [homogeneousCochains_d_one_apply] at h1
  simp only [ZeroMemClass.coe_zero, ContinuousMap.zero_apply] at h1
  rw [cocycleOneEval_apply, cocycleOneEval_apply, ← sub_eq_zero, ← h1]
  abel

/-- **The inhomogeneous cocycle is a crossed homomorphism**: `f(gh) = f(g) + g f(h)`
(NSW I §2). -/
-- blueprint: thm:pt-sha-finite
theorem cocycleOneEval_mul {X : TopRep k G} (z : cocycles X 1) (g h : G) :
    cocycleOneEval z (g * h) = cocycleOneEval z g + X.ρ g (cocycleOneEval z h) := by
  have h1 := iCycles_one_apply_apply z g (g * h)
  have h2 := homogeneousCochains_one_apply_mul (((homogeneousCochains X).iCycles 1).hom z) g 1 h
  rw [mul_one, h1, ← cocycleOneEval_apply] at h2
  rw [← h2, add_sub_cancel]

/-- A continuous `1`-cocycle is determined by its inhomogeneous cocycle
(`ContinuousCohomology.iCycles_one_apply_apply`, the cycles being a submodule of the cochains). -/
-- blueprint: thm:pt-sha-finite
theorem cocycleOneEval_injective {X : TopRep k G} :
    Function.Injective (cocycleOneEval (X := X)) := by
  intro z z' h
  refine TopModuleCat.iCycles_injective (homogeneousCochains X) 1 2 (by simp) (Subtype.ext ?_)
  ext x y
  rw [iCycles_one_apply_apply, iCycles_one_apply_apply, h]

/-- **Restriction of crossed homomorphisms**: along `φ : H →ₜ* G` and `f : X|_H ⟶ Y`, the
inhomogeneous cocycle of the image of `z` is `f ∘ z(1) ∘ φ` (Mathlib's `cochainsMap` is
`σ ↦ f ∘ σ ∘ φ`). (NSW I §5.) -/
-- blueprint: thm:pt-sha-finite
theorem cocycleOneEval_cocyclesMap {Y : TopRep k H} {X : TopRep k G} (φ : H →ₜ* G)
    (f : res φ X ⟶ Y) (z : cocycles X 1) (h : H) :
    cocycleOneEval (cocyclesMap φ f 1 |>.hom z) h = f.hom (cocycleOneEval z (φ h)) := by
  have h1 := congr($(HomologicalComplex.cyclesMap_i (cochainsMap φ f) 1) |>.hom z)
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at h1
  rw [cocycleOneEval_apply, cocycleOneEval_apply, h1, ← map_one φ]
  rfl

/-- Every class of `H¹(G, X)` is the class of a continuous `1`-cocycle
(`TopModuleCat.homologyπ_surjective`). -/
-- blueprint: thm:pt-sha-finite
theorem π_one_surjective (X : TopRep k G) : Function.Surjective (π X 1).hom :=
  TopModuleCat.homologyπ_surjective (homogeneousCochains X) 0 1 (by simp)

/-- **A cocycle with zero class is principal**: if the class of `z` vanishes, its inhomogeneous
cocycle is `g ↦ g a - a` for some `a ∈ X` (`a = b(1)` for a homogeneous `0`-cochain `b` with
`db = z`). (NSW I §2.) -/
-- blueprint: thm:pt-sha-finite
theorem exists_cocycleOneEval_eq_sub {X : TopRep k G} {z : cocycles X 1}
    (hz : (π X 1).hom z = 0) : ∃ a : X, ∀ g : G, cocycleOneEval z g = X.ρ g a - a := by
  obtain ⟨b, rfl⟩ := TopModuleCat.exists_toCycles_eq_of_homologyπ_eq_zero (homogeneousCochains X)
    0 1 (by simp) hz
  refine ⟨(b.val : C(G, X)) 1, fun g => ?_⟩
  have h1 := congr($((homogeneousCochains X).toCycles_i 0 1) |>.hom b)
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at h1
  rw [cocycleOneEval_apply, h1, homogeneousCochains_d_zero_apply, ← mul_one g,
    homogeneousCochains_zero_apply_mul, mul_one]

/-- A crossed homomorphism vanishes at `1`. -/
-- blueprint: thm:pt-sha-finite
theorem cocycleOneEval_one {X : TopRep k G} (z : cocycles X 1) : cocycleOneEval z 1 = 0 := by
  have h := cocycleOneEval_mul z 1 1
  rw [mul_one, map_one X.ρ, one_apply_eq_self, left_eq_add] at h
  exact h

/-- A crossed homomorphism at an inverse: `f(g⁻¹) = -g⁻¹ f(g)`. -/
-- blueprint: thm:pt-sha-finite
theorem cocycleOneEval_inv {X : TopRep k G} (z : cocycles X 1) (g : G) :
    cocycleOneEval z g⁻¹ = -X.ρ g⁻¹ (cocycleOneEval z g) := by
  have h := cocycleOneEval_mul z g⁻¹ g
  rw [inv_mul_cancel, cocycleOneEval_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- **A crossed homomorphism principal at `ρ` is principal at its conjugates**: if
`f(ρ) = ρ a - a`, then `f(h⁻¹ρh) = (h⁻¹ρh) b - b` for `b = h⁻¹ (a + f(h))`. This is the
conjugation invariance of `H¹` at the level of a single element (NSW I §5). -/
-- blueprint: thm:pt-sha-finite
theorem cocycleOneEval_conj {X : TopRep k G} (z : cocycles X 1) {a : X} {ρ : G}
    (hρ : cocycleOneEval z ρ = X.ρ ρ a - a) (h : G) :
    cocycleOneEval z (h⁻¹ * ρ * h) = X.ρ (h⁻¹ * ρ * h) (X.ρ h⁻¹ (a + cocycleOneEval z h)) -
      X.ρ h⁻¹ (a + cocycleOneEval z h) := by
  have hinv (y : X) : X.ρ h (X.ρ h⁻¹ y) = y := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [mul_assoc, cocycleOneEval_mul, cocycleOneEval_mul, cocycleOneEval_inv, hρ]
  simp only [map_mul, mul_apply_eq_comp, map_add, map_sub, hinv]
  abel

end DegreeOne

end ContinuousCohomology

namespace IsGlobalField.Place

variable {K : Type} [Field K]

/-- **Local Galois groups act through conjugates of decomposition groups.** Let `F ⊆ E` be finite
extensions of `K` with `E / F` Galois, `j : E → K̄` a `K`-embedding, `w` a place of `F` over the
place `v` of `K`, and `τ ∈ Gal(E_{w'}/F_w)` for the chosen place `w'` of `E` over `w`. Then for
some `h ∈ G_K` and `σ ∈ G_{K_v}`, the element `h⁻¹ ρ h` of `G_K`, `ρ` the image of `σ` under
Mathlib's `Field.absoluteGaloisGroup.map` (restriction along an embedding `ι : K̄ → K̄_v`), acts on
`j(E)` as the restriction `τ|_E` does. Choose a `K_v`-embedding `κ : E_{w'} → K̄_v`, extend
`κ ∘ (E → E_{w'})` along `j` to `λ : K̄ → K̄_v`, let `h ∈ G_K` be the element with `ι ∘ h = λ`
(the image of `λ` is the image of `ι`, the algebraic closure of `K` in `K̄_v`), and let `σ` extend
`κ τ κ⁻¹`. (NSW VIII §1: the decomposition groups `G_𝔓(K|k) = G(K_𝔓|k_𝔭)` of the finite layers
are the images of `G(k̄_𝔭|k_𝔭)`, up to conjugacy; the step of the proof of (8.6.3) where an
extension in which every place splits completely is read off the decomposition groups.) -/
-- blueprint: thm:pt-sha-finite
theorem exists_conj_map_apply_eq_restrictGal {F E : Type} [Field F] [Field E] [Algebra K F]
    [Algebra F E] [Algebra K E] [IsScalarTower K F E] [FiniteDimensional K F]
    [FiniteDimensional F E] [IsGalois F E] [IsGlobalField F]
    (j : E →ₐ[K] AlgebraicClosure K) (w : Place F)
    (τ : Gal((over E w).completion/w.completion)) :
    ∃ (h : Field.absoluteGaloisGroup K) (σ : Field.absoluteGaloisGroup (w.comap K).completion),
      ∀ y : E, DFunLike.coe (F := Gal(AlgebraicClosure K/K))
        (h⁻¹ * Field.absoluteGaloisGroup.map (algebraMap K (w.comap K).completion) σ * h) (j y) =
          j (restrictGal w (over E w) τ y) := by
  set v := w.comap K
  set w' := over E w
  have : FiniteDimensional K E := Module.Finite.trans F E
  have h1 : w'.comap F = w := LiesOver.comap_eq
  have hw'v : w'.LiesOver v := ⟨by rw [← comap_comap (L := F) w', h1]⟩
  have : IsScalarTower v.completion w.completion w'.completion :=
    isScalarTower_completion v w w'
  -- the embedding `κ : E_{w'} → K̄_v` over `K_v`
  have : FiniteDimensional v.completion w'.completion :=
    Module.Finite.trans w.completion w'.completion
  let κ : w'.completion →ₐ[v.completion] AlgebraicClosure v.completion := IsAlgClosed.lift
  let κE : E →+* AlgebraicClosure v.completion := κ.toRingHom.comp (algebraMap E w'.completion)
  have hκE (c : K) : κE (algebraMap K E c) =
      algebraMap v.completion (AlgebraicClosure v.completion) (algebraMap K v.completion c) := by
    simp only [κE, RingHom.comp_apply]
    rw [← algebraMap_completion_algebraMap v w' c]
    exact κ.commutes _
  -- the extension `λ : K̄ → K̄_v` of `κE` along `j`
  let : Algebra E (AlgebraicClosure K) := j.toRingHom.toAlgebra
  let : Algebra E (AlgebraicClosure v.completion) := κE.toAlgebra
  have : IsScalarTower K E (AlgebraicClosure K) := .of_algebraMap_eq fun c => (j.commutes c).symm
  have : Algebra.IsAlgebraic E (AlgebraicClosure K) := Algebra.IsAlgebraic.tower_top (K := K) E
  let lam₀ : AlgebraicClosure K →ₐ[E] AlgebraicClosure v.completion := IsAlgClosed.lift
  let lam : AlgebraicClosure K →+* AlgebraicClosure v.completion := lam₀.toRingHom
  have hlam_j (y : E) : lam (j y) = κE y := lam₀.commutes y
  have hlam_K (c : K) : lam (algebraMap K (AlgebraicClosure K) c) =
      algebraMap v.completion (AlgebraicClosure v.completion) (algebraMap K v.completion c) := by
    rw [← j.commutes c, hlam_j, hκE]
  -- the embedding `ι : K̄ → K̄_v` underlying `Field.absoluteGaloisGroup.map`
  obtain ⟨ι, hι_K, hι_map⟩ :=
    Field.absoluteGaloisGroup.exists_ringHom_map_apply (algebraMap K v.completion)
  have hcomp : ι.comp (algebraMap K (AlgebraicClosure K)) =
      lam.comp (algebraMap K (AlgebraicClosure K)) :=
    RingHom.ext fun c => (hι_K c).trans (hlam_K c).symm
  -- `λ` lands in the image of `ι`: `λ x` is a root of the minimal polynomial of `x`
  have hrange (x : AlgebraicClosure K) : lam x ∈ ι.range := by
    have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    refine Polynomial.Splits.mem_range_of_isRoot (IsAlgClosed.splits _)
      ((Polynomial.map_ne_zero_iff (algebraMap K _).injective).2 (minpoly.ne_zero hint)) ?_
    rw [Polynomial.map_map, hcomp, ← Polynomial.map_map, Polynomial.IsRoot,
      Polynomial.eval_map_apply, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval,
      map_zero]
  -- `h ∈ Gal(K̄/K)` with `ι ∘ h = λ`
  let ιe : AlgebraicClosure K ≃+* ι.range :=
    RingEquiv.ofBijective ι.rangeRestrict ⟨fun x y hxy => ι.injective
      (congrArg Subtype.val hxy), ι.rangeRestrict_surjective⟩
  let h₀ : AlgebraicClosure K →+* AlgebraicClosure K :=
    ιe.symm.toRingHom.comp (lam.codRestrict ι.range hrange)
  have hh₀ (x : AlgebraicClosure K) : ι (h₀ x) = lam x :=
    congrArg Subtype.val (ιe.apply_symm_apply (lam.codRestrict ι.range hrange x))
  let h₁ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K :=
    { h₀ with
      commutes' := fun c => ι.injective ((hh₀ _).trans ((hlam_K c).trans (hι_K c).symm)) }
  let hG : Gal(AlgebraicClosure K/K) :=
    AlgEquiv.ofBijective h₁ (Algebra.IsAlgebraic.algHom_bijective h₁)
  let h : Field.absoluteGaloisGroup K := hG
  have hh (x : AlgebraicClosure K) : ι (hG x) = lam x := hh₀ x
  -- `σ ∈ G_{K_v}` extending `κ τ κ⁻¹`
  let : Algebra w'.completion (AlgebraicClosure v.completion) := κ.toRingHom.toAlgebra
  have : IsScalarTower v.completion w'.completion (AlgebraicClosure v.completion) :=
    .of_algebraMap_eq fun c => (κ.commutes c).symm
  let σ : Gal(AlgebraicClosure v.completion/v.completion) :=
    (τ.restrictScalars v.completion).liftNormal (AlgebraicClosure v.completion)
  have hσ (x : w'.completion) : σ (κ x) = κ (τ x) :=
    (τ.restrictScalars v.completion).liftNormal_commutes (AlgebraicClosure v.completion) x
  refine ⟨h, σ, fun y => lam.injective ?_⟩
  -- `λ ∘ (h⁻¹ ρ h) = σ ∘ λ` for `ρ = map σ`
  have key (x : AlgebraicClosure K) : lam (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
      (h⁻¹ * Field.absoluteGaloisGroup.map (algebraMap K v.completion) σ * h) x) = σ (lam x) := by
    rw [← hh, ← hh]
    -- `h⁻¹ ρ h` acts as `x ↦ h⁻¹ (ρ (h x))`: the group law of `Field.absoluteGaloisGroup K`, a
    -- definition, is composition of automorphisms
    change ι (hG (hG.symm (DFunLike.coe (F := Gal(AlgebraicClosure K/K))
      (Field.absoluteGaloisGroup.map (algebraMap K v.completion) σ) (hG x)))) = _
    rw [AlgEquiv.apply_symm_apply]
    exact hι_map σ (hG x)
  rw [key, hlam_j, hlam_j]
  simp only [κE, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [hσ, restrictGal_commutes]

/-- **An abelian extension in which every place splits completely is trivial** (class field
theory). Let `E / F` be a finite Galois extension of global fields with commutative Galois group
such that, for every place `w` of `F`, every element of the local Galois group `Gal(E_{w'}/F_w)`
restricts to the identity of `E`. Then every `E_{w'}/F_w` is trivial, so every idèle of `F` is a
norm from `E` (`IsGlobalField.IdeleGroup.mem_range_norm_iff_forall`, NSW (8.1.2)), and
`Gal(E/F) ≅ Gal(E/F)ᵃᵇ ≅ C_F / N_{E/F} C_E = 1` by the reciprocity law
(`IsGlobalField.IdeleClassGroup.normResidueMulEquiv`, NSW (8.1.23)). (The class-field-theoretic
step of NSW (8.6.3), for `S` the set of all places: `Cl_S = 1`.) -/
-- blueprint: thm:pt-sha-finite
theorem subsingleton_of_forall_restrictGal_eq_one {F E : Type} [Field F] [Field E] [Algebra F E]
    [IsGlobalField F] [FiniteDimensional F E] [IsGalois F E]
    (hcomm : ∀ a b : Gal(E/F), a * b = b * a)
    (h : ∀ (w : Place F) (τ : Gal((over E w).completion/w.completion)),
      restrictGal w (over E w) τ = 1) :
    Subsingleton Gal(E/F) := by
  have : IsGlobalField E := IsGlobalField.of_finiteDimensional F E
  -- every local extension `E_w / F_w` is trivial
  have hdeg (w : Place F) : Module.finrank w.completion (over E w).completion = 1 := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun τ τ' => restrictGal_injective w (over E w) ((h w τ).trans (h w τ').symm)⟩,
      ⟨1⟩⟩
  -- so every idèle is a norm, and `N_{E/F} C_E = C_F`
  have htop : (IdeleClassGroup.norm F E).range = ⊤ := by
    refine eq_top_iff.2 fun c _ => ?_
    obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨β, hβ⟩ := (IdeleGroup.mem_range_norm_iff_forall F E α).2 fun w =>
      ⟨Units.map (algebraMap w.completion (over E w).completion : w.completion →*
        (over E w).completion) (IdeleGroup.component F w α), Units.ext (by
          rw [Units.coe_map, Units.coe_map, MonoidHom.coe_ofClass, Algebra.norm_algebraMap,
            hdeg, pow_one])⟩
    exact ⟨QuotientGroup.mk β, by rw [IdeleClassGroup.norm, QuotientGroup.map_mk, hβ]⟩
  -- the reciprocity isomorphism `C_F / N C_E ≃ Gal(E/F)ᵃᵇ`
  have hab : Subsingleton (Group.Abelianization Gal(E/F)) := by
    have : (IdeleClassGroup.norm F E).range.Normal :=
      ⟨fun n hn g => by rwa [mul_comm g n, mul_inv_cancel_right]⟩
    have : Subsingleton (IdeleClassGroup F ⧸ (IdeleClassGroup.norm F E).range) :=
      subsingleton_of_forall_eq 1 fun q => QuotientGroup.induction_on q fun x =>
        (QuotientGroup.eq_one_iff x).2 (htop ▸ Subgroup.mem_top x)
    exact (IdeleClassGroup.normResidueMulEquiv (K := F) E).symm.injective.subsingleton
  -- `Gal(E/F)` is commutative, so it is its abelianisation
  have hbot : commutator Gal(E/F) = ⊥ := by
    rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    exact fun g _ => Subgroup.mem_centralizer_iff.2 fun h _ => hcomm h g
  refine ⟨fun a b => ?_⟩
  have h1 := Subsingleton.elim (Group.Abelianization.of (a * b⁻¹)) 1
  rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of, hbot, Subgroup.mem_bot] at h1
  exact mul_inv_eq_one.1 h1

end IsGlobalField.Place

namespace Field

variable (K : Type) [Field K]

/-- local-cft's isomorphism `Aut(K̄/K) ≃ Gal(Kˢᵉᵖ/K)` is restriction: `(e ρ)(y) = ρ(y)` for
`y ∈ Kˢᵉᵖ ⊆ K̄` (`AlgEquiv.restrictNormal_commutes`). (Not in NSW; bookkeeping.) -/
-- blueprint: thm:pt-sha-finite
theorem coe_absoluteGaloisGroupEquivGalSepGeneral_apply (ρ : absoluteGaloisGroup K)
    (y : SeparableClosure K) :
    ((absoluteGaloisGroupEquivGalSepGeneral K ρ y : SeparableClosure K) : AlgebraicClosure K) =
      DFunLike.coe (F := Gal(AlgebraicClosure K/K)) ρ (y : AlgebraicClosure K) :=
  AlgEquiv.restrictNormal_commutes (show Gal(AlgebraicClosure K/K) from ρ)
    (separableClosure K (AlgebraicClosure K)) y

end Field

namespace IsGlobalField

variable {K : Type} [Field K] [IsGlobalField K]

open IntermediateField SeparableClosure in
/-- **Decomposition groups generate abelian quotients of open subgroups.** Let `N ≤ U` be open
subgroups of `G_K = Aut(K̄/K)` with `U / N` abelian (every commutator of `U` lies in `N`), such
that `N` contains every element of `U` of the form `h⁻¹ ρ h` with `ρ` in the image of
`G_{K_v} → G_K` (a decomposition group, Mathlib's `Field.absoluteGaloisGroup.map`) and `h ∈ G_K`.
Then `U ≤ N`. In `Gal(Kˢᵉᵖ/K)` (local-cft's `Field.absoluteGaloisGroupEquivGalSepGeneral`) the
fixed fields `F` of `U` and `E` of `N` are finite, `E / F` is Galois with `Gal(E/F) ≅ U / N`
abelian (local-cft's `SeparableClosure.layerMulEquiv`); every local Galois group of `E / F` acts on
`E` through an element `h⁻¹ ρ h` fixing `F`
(`IsGlobalField.Place.exists_conj_map_apply_eq_restrictGal`), which lies in `U`, hence in `N`,
hence acts trivially on `E`; so `E / F` is trivial
(`IsGlobalField.Place.subsingleton_of_forall_restrictGal_eq_one`). (NSW (8.6.3) for `S` the set of
all places, in the form used in the proof of (8.6.4).) -/
-- blueprint: thm:pt-sha-finite
theorem le_of_forall_conj_map_mem {U N : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K)))
    (hN : IsOpen (N : Set (Field.absoluteGaloisGroup K))) (hNU : N ≤ U)
    (habel : ∀ a ∈ U, ∀ b ∈ U, a * b * a⁻¹ * b⁻¹ ∈ N)
    (hdec : ∀ (v : Place K) (h : Field.absoluteGaloisGroup K)
      (σ : Field.absoluteGaloisGroup v.completion),
      h⁻¹ * Field.absoluteGaloisGroup.map (algebraMap K v.completion) σ * h ∈ U →
        h⁻¹ * Field.absoluteGaloisGroup.map (algebraMap K v.completion) σ * h ∈ N) :
    U ≤ N := by
  -- transport to `Gal(Kˢᵉᵖ/K)`
  let e := Field.absoluteGaloisGroupEquivGalSepGeneral K
  let U' : OpenSubgroup Gal(SeparableClosure K/K) :=
    ⟨U.comap e.symm.toMonoidHom, hU.preimage e.symm.continuous⟩
  let N' : OpenSubgroup Gal(SeparableClosure K/K) :=
    ⟨N.comap e.symm.toMonoidHom, hN.preimage e.symm.continuous⟩
  have hmemU (ρ : Field.absoluteGaloisGroup K) : e ρ ∈ U'.toSubgroup ↔ ρ ∈ U := by
    rw [show U'.toSubgroup = U.comap e.symm.toMonoidHom from rfl, Subgroup.mem_comap]
    exact iff_of_eq (congrArg (· ∈ U) (e.symm_apply_apply ρ))
  have hmemN (ρ : Field.absoluteGaloisGroup K) : e ρ ∈ N'.toSubgroup ↔ ρ ∈ N := by
    rw [show N'.toSubgroup = N.comap e.symm.toMonoidHom from rfl, Subgroup.mem_comap]
    exact iff_of_eq (congrArg (· ∈ N) (e.symm_apply_apply ρ))
  have hN'U' : N' ≤ U' := fun σ hσ => hNU hσ
  have habel' : ∀ a ∈ U'.toSubgroup, ∀ b ∈ U'.toSubgroup,
      a * b * a⁻¹ * b⁻¹ ∈ N'.toSubgroup := fun a ha b hb => by
    rw [show N'.toSubgroup = N.comap e.symm.toMonoidHom from rfl, Subgroup.mem_comap]
    simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_mul, map_inv]
      using habel _ ha _ hb
  have : (N'.toSubgroup.subgroupOf U'.toSubgroup).Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have h1 := habel' g.val g.property n.val (hN'U' hn)
    have h2 := N'.toSubgroup.mul_mem h1 hn
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right] using h2
  -- the fixed fields `F = F_{U'}` and `E = F_{N'}`
  let F := fixedField U'.toSubgroup
  let E := fixedField N'.toSubgroup
  let := fixedFieldAlgebra K (show N'.toSubgroup ≤ U'.toSubgroup from hN'U')
  obtain ⟨_, _⟩ := isGalois_fixedField_of_normal K U' N' hN'U'
  have : FiniteDimensional K F := finiteDimensional_fixedField K U'
  have : IsGlobalField F := isGlobalField_fixedField K U'
  have : IsScalarTower K F E := .of_algebraMap_eq fun _ => rfl
  -- `Gal(E/F) ≃* U'/N'` is commutative
  let ψ := layerMulEquiv K U' N' hN'U'
  have hcomm (a b : Gal(E/F)) : a * b = b * a := by
    obtain ⟨q, rfl⟩ := ψ.surjective a
    obtain ⟨q', rfl⟩ := ψ.surjective b
    rw [← map_mul, ← map_mul]
    congr 1
    induction q using QuotientGroup.induction_on with | H u => ?_
    induction q' using QuotientGroup.induction_on with | H u' => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have h1 := habel' (u'.val⁻¹) (inv_mem u'.property) (u.val⁻¹) (inv_mem u.property)
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_assoc] using h1
  -- every local Galois group `Gal(E_w / F_w)` restricts trivially to `E`
  let j : E →ₐ[K] AlgebraicClosure K :=
    (IsScalarTower.toAlgHom K (SeparableClosure K) (AlgebraicClosure K)).comp E.val
  have hj (y : E) : j y = ((y : SeparableClosure K) : AlgebraicClosure K) := rfl
  have hloc (w : Place F) (τ : Gal((Place.over E w).completion/w.completion)) :
      Place.restrictGal w (Place.over E w) τ = 1 := by
    obtain ⟨h, σ, hρ⟩ := Place.exists_conj_map_apply_eq_restrictGal j w τ
    set ρ := h⁻¹ * Field.absoluteGaloisGroup.map (algebraMap K (w.comap K).completion) σ * h
    -- `ρ` fixes `F`, so it lies in `U`, hence in `N`, and it fixes `E`
    have hF : e ρ ∈ U'.toSubgroup := by
      refine (InfiniteGalois.fixingSubgroup_fixedField ⟨U'.toSubgroup, U'.isClosed⟩).le
        ((mem_fixingSubgroup_iff _ _).2 fun y hy => Subtype.ext ?_)
      rw [Field.coe_absoluteGaloisGroupEquivGalSepGeneral_apply]
      have h1 := hρ (algebraMap F E ⟨y, hy⟩)
      rw [AlgEquiv.commutes] at h1
      exact h1
    have hE := (hmemN ρ).2 (hdec _ h σ ((hmemU ρ).1 hF))
    refine AlgEquiv.ext fun y => ?_
    have h1 : j (Place.restrictGal w (Place.over E w) τ y) = j y := by
      rw [← hρ, hj, ← Field.coe_absoluteGaloisGroupEquivGalSepGeneral_apply,
        (mem_fixedField_iff _ _).1 y.property _ hE]
    rw [AlgEquiv.one_apply]
    exact j.injective h1
  -- so `Gal(E/F)` is trivial (class field theory), and `U ≤ N`
  have := Place.subsingleton_of_forall_restrictGal_eq_one hcomm hloc
  intro u hu
  have h1 := ψ.injective (Subsingleton.elim (ψ (QuotientGroup.mk ⟨e u, (hmemU u).2 hu⟩)) (ψ 1))
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
  exact (hmemN u).1 h1

end IsGlobalField

namespace ContinuousCohomology

open IsGlobalField

variable {K : Type} [Field K] [IsGlobalField K]

/-- **`Ш¹(K, A)` is finite** for a finite discrete `G_K`-module `A` (discrete topology, open
stabilisers): Neukirch–Schmidt–Wingberg (8.6.3), (8.6.4) for `S` the set of all places. The
kernel `U` of the action is open; a cocycle `f` of a class of `Ш¹` is principal on every
decomposition group (`ContinuousCohomology.exists_cocycleOneEval_eq_sub`), hence vanishes on
`U ∩ h⁻¹ D_v h` (`ContinuousCohomology.cocycleOneEval_conj`), hence on `U` by class field theory
(`IsGlobalField.le_of_forall_conj_map_mem`, for `N = U ∩ ker f`); so `f` factors through the
finite set `G_K ⧸ U`, and a class is determined by its cocycle
(`ContinuousCohomology.cocycleOneEval_injective`). Deviation from NSW, who assume `#A ∈ ℕ(S)`
(for a function field, `char K ∤ #A`): no hypothesis on `#A` is needed. This is the degree-`1`
case of `ContinuousCohomology.finite_tateShafarevich`. -/
-- blueprint: thm:pt-sha-finite
theorem finite_tateShafarevich_one (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup K)) [Finite A]
    [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) :
    Finite (tateShafarevich (Place.completion (K := K)) A 1) := by
  -- the kernel `U` of the action, an open normal subgroup
  let U : Subgroup (Field.absoluteGaloisGroup K) :=
    { carrier := {g | ∀ a : A, A.ρ g a = a}
      mul_mem' := fun {g g'} hg hg' a => by
        rw [map_mul, mul_apply_eq_comp, hg', hg]
      one_mem' := fun a => by rw [map_one, one_apply_eq_self]
      inv_mem' := fun {g} hg a => by
        conv_lhs => rw [← hg a]
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] }
  have hU : IsOpen (U : Set (Field.absoluteGaloisGroup K)) := by
    have h : (U : Set (Field.absoluteGaloisGroup K)) = ⋂ a : A, {g | A.ρ g a = a} := by
      ext g
      simp [U]
    rw [h]
    exact isOpen_iInter_of_finite fun a => hA a
  -- a cocycle of a class of `Ш¹` vanishes on `U` (class field theory)
  have key (z : cocycles A 1) (hz : (π A 1).hom z ∈ tateShafarevich (Place.completion (K := K)) A 1)
      (u : Field.absoluteGaloisGroup K) (hu : u ∈ U) : cocycleOneEval z u = 0 := by
    set f := cocycleOneEval z
    -- `f` is additive on `U`, which acts trivially
    have hadd (a b : Field.absoluteGaloisGroup K) (ha : a ∈ U) : f (a * b) = f a + f b := by
      rw [cocycleOneEval_mul, ha]
    let N : Subgroup (Field.absoluteGaloisGroup K) :=
      { carrier := {g | g ∈ U ∧ f g = 0}
        mul_mem' := fun {a b} ha hb => ⟨U.mul_mem ha.1 hb.1, by rw [hadd a b ha.1, ha.2, hb.2,
          add_zero]⟩
        one_mem' := ⟨U.one_mem, cocycleOneEval_one z⟩
        inv_mem' := fun {a} ha => ⟨U.inv_mem ha.1, by
          rw [cocycleOneEval_inv, ha.2, map_zero, neg_zero]⟩ }
    have hN : IsOpen (N : Set (Field.absoluteGaloisGroup K)) :=
      hU.inter ((isOpen_discrete {0}).preimage f.continuous)
    have hNU : N ≤ U := fun _ h => h.1
    have habel : ∀ a ∈ U, ∀ b ∈ U, a * b * a⁻¹ * b⁻¹ ∈ N := fun a ha b hb => by
      refine ⟨U.mul_mem (U.mul_mem (U.mul_mem ha hb) (U.inv_mem ha)) (U.inv_mem hb), ?_⟩
      rw [hadd _ _ (U.mul_mem (U.mul_mem ha hb) (U.inv_mem ha)),
        hadd _ _ (U.mul_mem ha hb), hadd _ _ ha, cocycleOneEval_inv, cocycleOneEval_inv,
        U.inv_mem ha, U.inv_mem hb]
      abel
    suffices hle : U ≤ N from (hle hu).2
    refine le_of_forall_conj_map_mem hU hN hNU habel fun v h σ hρ => ⟨hρ, ?_⟩
    -- the restriction of `z` to `G_{K_v}` is a coboundary
    have hv := (mem_tateShafarevich _ A 1 _).1 hz v
    obtain ⟨a, ha⟩ := exists_cocycleOneEval_eq_sub (z := (cocyclesMap
      (Field.absoluteGaloisGroup.map (algebraMap K v.completion)) (𝟙 _) 1).hom z) (by
        have h1 := congr($(π_map (Field.absoluteGaloisGroup.map (algebraMap K v.completion))
          (𝟙 _) 1) |>.hom z)
        simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at h1
        rw [← h1]
        exact hv)
    have hfa : f (Field.absoluteGaloisGroup.map (algebraMap K v.completion) σ) =
        A.ρ (Field.absoluteGaloisGroup.map (algebraMap K v.completion) σ) a - a := by
      have h1 := ha σ
      rw [cocycleOneEval_cocyclesMap] at h1
      exact h1
    rw [cocycleOneEval_conj z hfa h, hρ, sub_self]
  -- so a class of `Ш¹` is determined by a function `G_K ⧸ U → A`, of which there are finitely
  -- many
  choose z hz using fun x : tateShafarevich (Place.completion (K := K)) A 1 =>
    π_one_surjective A x.val
  have : Finite (Field.absoluteGaloisGroup K ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  refine Finite.of_injective (fun x (q : Field.absoluteGaloisGroup K ⧸ U) =>
    cocycleOneEval (z x) q.out) fun x y hxy => ?_
  have hxy' : cocycleOneEval (z x) = cocycleOneEval (z y) := by
    ext g
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U g
    have h1 := congr_fun hxy (QuotientGroup.mk g)
    simp only at h1
    rw [hu, cocycleOneEval_mul, cocycleOneEval_mul,
      key (z x) ((hz x).symm ▸ x.property) u u.property,
      key (z y) ((hz y).symm ▸ y.property) u u.property, map_zero, add_zero, add_zero] at h1
    exact h1
  exact Subtype.ext ((hz x).symm.trans ((congrArg _ (cocycleOneEval_injective hxy')).trans
    (hz y)))

end ContinuousCohomology
