/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.PoitouTate.RestrictedProduct

import CFT.RepresentationTheory.Homological.ContCohomology.JointSurjectivity
import Mathlib.RingTheory.Henselian

/-!
# The global localisation map

For a global field `K` and a discrete `G_K`-module `A`, the **localisation map**
`loc^i : H^i(G_K, A) → P^i(K, A)` assembles the per-place localisation maps
`H^i(G_K, A) → H^i(K_v, A)` (Neukirch–Schmidt–Wingberg VIII §6). Its kernel is the global
Tate–Shafarevich group `Ш^i(K, A) = ContinuousCohomology.tateShafarevich Place.completion A i`.

It lands in the restricted product `P^i(K, A)` because a global class with discrete coefficients
is unramified at almost all places (NSW (8.6.1)): it is inflated from a finite layer `G_K ⧸ U`
(NSW (1.2.5)), and at a finite place `v` where the inertia subgroup `I_v ≤ G_{K_v}` maps into `U`
— all but finitely many — its restriction is inflated from the unramified quotient `G_{K_v} ⧸ I_v`.

## Main definitions

* `ContinuousCohomology.localizationCochain`: for a discrete `G_K`-module `A`, the localisation
  map `H^i(G_K, A) → P^i(K, A)`, `x ↦ (res_v x)_v` (NSW (8.6.2)).
* `ContinuousCohomology.coeffInfRes`: for `φ : H →ₜ* G` and normal subgroups `N ≤ H`, `M ≤ G` with
  `φ(N) ⊆ M`, the coefficient inclusion `X^M ↪ (X|_H)^N`.

## Main statements

* `ContinuousCohomology.eventually_map_mem_unramifiedSubgroup`: for a discrete `A`, every class
  of `H^i(G_K, A)` is unramified at almost all places (NSW (8.6.1)).
* `ContinuousCohomology.continuous_localizationCochain`: the localisation map is continuous.
* `ContinuousCohomology.tateShafarevich_eq_ker_localizationCochain`: `Ш^i(K, A)` is the kernel of
  the localisation map.

On the way:

* `LocalField.mem_maximalUnramified_of_aeval_eq_zero`: over a nonarchimedean local field, the
  roots of a monic integral polynomial with separable reduction lie in the maximal unramified
  extension.
* `Field.absoluteGaloisGroup.exists_ringHom_map_apply`: the homomorphism `G_L → G_K` induced by
  `K → L` is restriction along an embedding `K̄ → L̄`.
* `Field.absoluteGaloisGroup.exists_finset_isSeparable_of_isOpen`: an open subgroup of `G_K`
  contains the stabiliser of a finite set of separable elements of `K̄`.
* `IsGlobalField.FinitePlace.eventually_map_apply_eq_of_mem_inertiaSubgroup`,
  `IsGlobalField.FinitePlace.eventually_map_mem_of_mem_inertiaSubgroup`: at almost all finite
  places `v`, the image of `I_v` in `G_K` fixes a given separable element, resp. lies in a given
  open subgroup.
* `ContinuousCohomology.exists_layer_continuousInf_eq_of_discreteTopology`: with discrete
  coefficients, every continuous cohomology class of a profinite group is inflated from a finite
  layer (NSW (1.2.5)).
* `ContinuousCohomology.continuousInf_comp_map`: inflation commutes with restriction along a
  compatible change of group.
* `ContinuousCohomology.map_continuousInf_mem_unramifiedSubgroup`: a class inflated from
  `G_K ⧸ U` restricts to an unramified class at every finite place `v` whose inertia maps into
  `U`.

## Implementation notes

The localisation is defined for discrete coefficients only, as in NSW (8.6.1) and (8.6.2):
`ContinuousCohomology.localizationCochain` takes the two discreteness hypotheses of local-cft's
`LocalField.localTatePairingSha`, the discrete topology `[DiscreteTopology A]` and open
stabilisers `hA : ContinuousCohomology.IsDiscrete (TopRep.toRep A)`, and is
`x ↦ ((map (Field.absoluteGaloisGroup.map (algebraMap K K_v)) (𝟙 _) i).hom x)_v`, which lands in
the restricted product by `ContinuousCohomology.eventually_map_mem_unramifiedSubgroup`.

The scaffold first stated `ContinuousCohomology.localizationCochain` (and
`ContinuousCohomology.tateShafarevich_eq_ker_localizationCochain`) for every topological
`G_K`-module `A`; the statement was corrected to NSW's discrete modules at review (task gcft-404).
The reason for the correction: for a non-discrete `A` the tuple of restrictions need not lie in
`P^i(K, A)`, so that no map of the original type is the localisation. For `A = ∏_n ℤ/2ℤ` with the
product topology and the trivial action (a `TopRep`, which only asks each `σ ∈ G_K` to act
continuously), `H^1(G_K, A) = ∏_n Hom_cont(G_K, ℤ/2ℤ)` contains the class `(χ_n)_n` of quadratic
characters `χ_n` ramified at pairwise distinct finite places `v_n`, and its restriction at `v_n`
is nontrivial on the inertia group, hence not unramified, for every `n`. Both hypotheses are
needed: this `A` has open stabilisers, the action being trivial, and the discrete topology alone
does not give the description of the classes as inflated from finite layers (NSW (1.2.5)), which
needs open stabilisers. Deviation from NSW, who state (8.6.1) for `A ∈ Mod_S(G_S)` (discrete
modules, finitely generated over `ℤ`) and its dual `A'`: `A` is only assumed discrete. Finite
generation is not needed for the localisation, and NSW's own `A' = Hom(A, 𝒪_S^×)` is not finitely
generated in general.

A discrete `TopRep` is compared with CFT_clean's discrete model of its underlying representation
through the identity, so that CFT_clean's joint surjectivity of the inflations
(`ContinuousCohomology.exists_layer_continuousInf_eq`) applies to it; the change of group is
`ContinuousCohomology.map_comp` followed by CFT_clean's `ContinuousCohomology.map_congr`.

At a finite place `v`, the restriction `G_{K_v} → G_K` is Mathlib's
`Field.absoluteGaloisGroup.map`, restriction along an embedding `ι : K̄ → K̄_v`. For `y ∈ K̄`
separable over `K` with minimal polynomial `g` and `a g + b g' = 1`, at a place where the
coefficients of `g`, `a`, `b` are integral the reduction of `g` is separable, so `ι y` lies in
local-cft's maximal unramified extension `K_vⁿʳ`, which the inertia subgroup
`Field.absoluteGaloisGroup.inertiaSubgroup` fixes. The local statement is proved through the
splitting field `E` of `g`: an automorphism acting trivially on the residue field fixes every root
(they are simple modulo `𝓂_E`), so `Gal(E/K_v)` acts faithfully on the residue field and
`E / K_v` is unramified.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I §2
  ((1.2.5)), Chapter VII §2 ((7.2.14): unramified cohomology), Chapter VIII §5 (the groups `P^i`)
  and §6 ((8.6.1), (8.6.2): the localisation maps)

## Tags

Poitou–Tate duality, localisation, restricted product, unramified cohomology, inertia group,
inflation, Tate–Shafarevich group
-/

@[expose] public noncomputable section

open CategoryTheory IsGlobalField

namespace LocalField

open ValuativeRel Polynomial

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **Roots of a polynomial with separable reduction are unramified.** Let `F` be a
nonarchimedean local field with separable closure `Ω`, and `g ∈ 𝒪_F[X]` monic with
`a g + b g' = 1` for some `a, b ∈ 𝒪_F[X]` (the reduction of `g` is separable). Every root `β ∈ Ω`
of `g` lies in the maximal unramified extension `Fⁿʳ ⊆ Ω` (local-cft's
`LocalField.maximalUnramified`). The splitting field `E ⊆ Ω` of `g` is Galois over `F`; an
automorphism `σ` acting trivially on the residue field fixes every root `r` of `g`, as
`σ r ≡ r (mod 𝓂_E)` and `g'(r)` is a unit of `𝒪_E`
(`IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub`). So the reduction
`Gal(E/F) → Gal(ℓ/k)` (local-cft's `LocalField.galResidueHom`), onto, is bijective,
`f(E/F) = [E : F]`, `E / F` is unramified and `E = F_{[E:F]} ⊆ Fⁿʳ`
(`LocalField.eq_unramifiedOfDegree`). (The local step of the proof of NSW (8.6.1): `K_𝔭 ⊆ k̃_𝔭`
for `𝔭` unramified in `K`; not in NSW, standard.) -/
-- blueprint: def:pt-localization-map
theorem mem_maximalUnramified_of_aeval_eq_zero (Ω : Type) [Field Ω] [Algebra F Ω]
    [IsSepClosure F Ω] {g a b : 𝒪[F][X]} (hg : g.Monic) (hab : a * g + b * derivative g = 1)
    {β : Ω} (hβ : aeval β (g.map (algebraMap 𝒪[F] F)) = 0) : β ∈ maximalUnramified F Ω := by
  classical
  set gF : F[X] := g.map (algebraMap 𝒪[F] F) with hgF
  have hsep : gF.Separable := by
    refine ⟨a.map (algebraMap 𝒪[F] F), b.map (algebraMap 𝒪[F] F), ?_⟩
    rw [hgF, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hab,
      Polynomial.map_one]
  have : IsSepClosed Ω := IsSepClosure.sep_closed F
  -- `E = F(roots of g in Ω)`, a finite Galois extension of `F`
  set E : IntermediateField F Ω := IntermediateField.adjoin F (gF.rootSet Ω) with hE
  have : IsSplittingField F E gF :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsSepClosed.splits_codomain _ hsep)
  have : FiniteDimensional F E := IsSplittingField.finiteDimensional E gF
  have : IsGalois F E := IsGalois.of_separable_splitting_field hsep
  have hβE : β ∈ E := IntermediateField.subset_adjoin F _ (mem_rootSet.2 ⟨(hg.map _).ne_zero, hβ⟩)
  -- `E` with its local field structure
  let := valuativeRelOfFinite F E
  let := ValuativeRel.topologicalSpace E
  have := isNonarchimedeanLocalField_of_finite F E
  have := valuativeExtension_valuativeRelOfFinite F E
  -- evaluation in `𝒪[E]` of a polynomial over `𝒪[F]`
  have hcomp : (𝒪[E]).subtype.comp (algebraMap 𝒪[F] 𝒪[E]) =
      (algebraMap F E).comp (algebraMap 𝒪[F] F) := by
    ext c
    rw [RingHom.comp_apply, RingHom.comp_apply, Subring.subtype_apply,
      Valuation.HasExtension.val_algebraMap, Algebra.algebraMap_ofSubsemiring_apply]
  have hev (p : 𝒪[F][X]) (y : 𝒪[E]) : (𝒪[E]).subtype ((p.map (algebraMap 𝒪[F] 𝒪[E])).eval y) =
      aeval (y : E) (p.map (algebraMap 𝒪[F] F)) := by
    rw [aeval_def, eval₂_map, ← hcomp, eval_map, hom_eval₂]
    rfl
  -- an automorphism acting trivially on the residue field fixes every root of `g`
  have hinj : Function.Injective (galResidueHom F E) := by
    refine (injective_iff_map_eq_one _).2 fun σ hσ => ?_
    have key (x : Ω) (hx : x ∈ gF.rootSet Ω) :
        (σ : E →ₐ[F] E) ⟨x, IntermediateField.subset_adjoin F _ hx⟩ =
          AlgHom.id F E ⟨x, IntermediateField.subset_adjoin F _ hx⟩ := by
      set r : E := ⟨x, IntermediateField.subset_adjoin F _ hx⟩
      have hr : aeval r gF = 0 := by
        apply (algebraMap E Ω).injective
        rw [map_zero, ← aeval_algebraMap_apply]
        exact (mem_rootSet.1 hx).2
      -- the root `r` is integral
      have hrint : r ∈ 𝒪[E] := by
        rw [Valuation.mem_integer_iff, ← (valuation E).vle_one_iff]
        refine vle_one_of_eval_eq_zero (p := gF.map (algebraMap F E)) ((hg.map _).map _)
          (fun n => ?_) (by rwa [eval_map_algebraMap])
        rw [coeff_map, coeff_map, ← map_one (algebraMap F E), ValuativeExtension.vle_iff_vle,
          (valuation F).vle_one_iff]
        exact (g.coeff n).property
      set rO : 𝒪[E] := ⟨r, hrint⟩
      set gE := g.map (algebraMap 𝒪[F] 𝒪[E])
      have h1 : gE.eval rO = 0 := Subtype.ext ((hev g rO).trans hr)
      have h2 : gE.eval (σ • rO) = 0 := by
        refine Subtype.ext ((hev g _).trans ?_)
        rw [coe_smul_integer, aeval_algHom_apply, hr, map_zero]
        rfl
      -- `g'(r)` is a unit of `𝒪[E]`, as `b(r) g'(r) = 1`
      have h3 : IsUnit ((derivative gE).eval rO) := by
        have h := congrArg (fun p => p.eval rO)
          (congrArg (Polynomial.map (algebraMap 𝒪[F] 𝒪[E])) hab)
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, eval_add, eval_mul,
          eval_one, ← derivative_map] at h
        rw [h1, mul_zero, zero_add] at h
        exact IsUnit.of_mul_eq_one_right _ h
      -- `σ r ≡ r (mod 𝓂[E])`
      have h4 : ¬ IsUnit (rO - σ • rO) := by
        have h := galResidueHom_apply_mk F E σ rO
        rw [hσ] at h
        rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, ← neg_sub]
        exact neg_mem (Ideal.Quotient.eq.1 h.symm)
      have h5 := congrArg Subtype.val (IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub h1 h2 h4 h3)
      rw [coe_smul_integer] at h5
      exact h5.symm
    have := IntermediateField.algHom_ext_of_eq_adjoin F (S := E) (s := gF.rootSet Ω) rfl key
    exact AlgEquiv.ext fun x => DFunLike.congr_fun this x
  -- hence `E / F` is unramified, and `E ⊆ Fⁿʳ`
  have hunr : IsUnramified F E := by
    rw [isUnramified_iff_inertiaDeg_eq_finrank, ← natCard_residueGal_eq_inertiaDeg,
      ← IsGalois.card_aut_eq_finrank]
    exact (Nat.card_congr (Equiv.ofBijective _ ⟨hinj, galResidueHom_surjective F E⟩)).symm
  exact (eq_unramifiedOfDegree F Ω E hunr).le.trans (le_iSup (unramifiedOfDegree F Ω) _) hβE

end LocalField

namespace Field.absoluteGaloisGroup

/-- The homomorphism `G_L → G_K` induced by a field embedding `f : K → L`
(`Field.absoluteGaloisGroup.map`) is restriction along an embedding `ι : K̄ → L̄` of the
algebraic closures extending `f`: `ι (map f σ x) = σ (ι x)`. (Not in NSW; bookkeeping: `ι` is the
embedding `IsAlgClosed.lift` that `map` chooses, and the identity is
`AlgEquiv.restrictNormal_commutes`.) -/
-- blueprint: def:pt-localization-map
theorem exists_ringHom_map_apply {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    ∃ ι : AlgebraicClosure K →+* AlgebraicClosure L,
      (∀ c : K, ι (algebraMap K (AlgebraicClosure K) c) =
        algebraMap L (AlgebraicClosure L) (f c)) ∧
      ∀ (σ : Gal(AlgebraicClosure L/L)) (x : AlgebraicClosure K),
        ι (AlgEquiv.toAlgHom (map f σ) x) = σ (ι x) := by
  let : Algebra K L := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  exact ⟨g.toRingHom, fun c => g.commutes c,
    fun σ x => (σ.restrictScalars K).restrictNormal_commutes (AlgebraicClosure K) x⟩

/-- **Open subgroups of the absolute Galois group contain the stabiliser of finitely many
separable elements.** By the definition of the Krull topology, an open subgroup `U` of
`G_K = Aut(K̄/K)` contains the subgroup fixing a finite extension `E ⊆ K̄` of `K`
(`krullTopology_mem_nhds_one_iff`). An automorphism fixes `E` once it fixes a `K`-basis `(b_i)` of
`E`, hence once it fixes the powers `b_i ^ (q ^ n_i)` lying in `Kˢᵉᵖ` (`q` the exponential
characteristic, `K̄` being purely inseparable over `Kˢᵉᵖ`), the Frobenius of `K̄` being injective.
(Not in NSW; standard.) -/
-- blueprint: def:pt-localization-map
theorem exists_finset_isSeparable_of_isOpen {K : Type*} [Field K]
    {U : Subgroup (absoluteGaloisGroup K)} (hU : IsOpen (U : Set (absoluteGaloisGroup K))) :
    ∃ s : Finset (AlgebraicClosure K), (∀ y ∈ s, IsSeparable K y) ∧
      ∀ σ : Gal(AlgebraicClosure K/K), (∀ y ∈ s, σ y = y) → σ ∈ U := by
  classical
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K)
    (U : Set (absoluteGaloisGroup K))).1 (hU.mem_nhds U.one_mem)
  set q := ringExpChar (AlgebraicClosure K)
  let b := Module.finBasis K E
  choose n hn using fun i => IsPurelyInseparable.pow_mem
    (separableClosure K (AlgebraicClosure K)) q (b i : AlgebraicClosure K)
  refine ⟨Finset.univ.image fun i => (b i : AlgebraicClosure K) ^ q ^ n i, ?_, fun σ hσ => ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro i
    obtain ⟨y, hy⟩ := hn i
    rw [← hy]
    exact mem_separableClosure_iff.1 y.property
  · refine hEU ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)
    have hbσ (i : Fin (Module.finrank K E)) : σ (b i) = b i := by
      have h := hσ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      rw [map_pow, ← iterateFrobenius_def, ← iterateFrobenius_def] at h
      exact iterateFrobenius_inj (AlgebraicClosure K) q (n i) h
    have hx' := congrArg (fun y : E => (y : AlgebraicClosure K)) (b.sum_repr ⟨x, hx⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at hx'
    rw [← hx', map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hbσ]

end Field.absoluteGaloisGroup

namespace IsGlobalField.FinitePlace

open ValuativeRel Polynomial

variable {K : Type} [Field K] [IsGlobalField K]

/-- **The inertia groups act trivially on a separable element at almost all places.** For
`y ∈ K̄` separable over a global field `K`, at all but finitely many finite places `v`, every
element of the inertia subgroup `I_v ≤ G_{K_v}` (`Field.absoluteGaloisGroup.inertiaSubgroup`)
fixes `y` through `G_{K_v} → G_K` (`Field.absoluteGaloisGroup.map`). Let `g` be the minimal
polynomial of `y`, and `a g + b g' = 1`. At a place `v` where the coefficients of `g`, `a`, `b`
lie in `𝒪_v` (all but finitely many, `FinitePlace.finite_setOf_notMem`), the image `ι y ∈ K̄_v` of
`y` (`Field.absoluteGaloisGroup.exists_ringHom_map_apply`) is a root of a monic polynomial over
`𝒪_v` with separable reduction, so it lies in `K_vⁿʳ`
(`LocalField.mem_maximalUnramified_of_aeval_eq_zero`), which `I_v` fixes
(`Field.absoluteGaloisGroup.mem_inertiaSubgroup_iff`). This is the step "`K_𝔭 ⊆ k̃_𝔭` for the
primes `𝔭` unramified in the finite extension `K | k`" of the proof of NSW (8.6.1). -/
-- blueprint: def:pt-localization-map
theorem eventually_map_apply_eq_of_mem_inertiaSubgroup {y : AlgebraicClosure K}
    (hy : IsSeparable K y) :
    ∀ᶠ v : FinitePlace K in Filter.cofinite,
      ∀ σ ∈ Field.absoluteGaloisGroup.inertiaSubgroup v.completion,
        AlgEquiv.toAlgHom (Field.absoluteGaloisGroup.map (algebraMap K v.completion) σ) y = y := by
  classical
  set g := minpoly K y with hg
  obtain ⟨a, b, hab⟩ := hy
  set T : Finset K := g.coeffs ∪ a.coeffs ∪ b.coeffs with hT
  -- at a place `v` where the coefficients of `g`, `a`, `b` are integral, the image of `y` in
  -- `K̄_v` lies in `K_vⁿʳ`, which the inertia subgroup fixes
  have good (v : FinitePlace K) (hv : ∀ c ∈ T, c ∈ v.val) :
      ∀ σ ∈ Field.absoluteGaloisGroup.inertiaSubgroup v.completion,
        AlgEquiv.toAlgHom (Field.absoluteGaloisGroup.map (algebraMap K v.completion) σ) y = y := by
    intro σ hσ
    have hO (c : K) (hc : c ∈ v.val) : algebraMap K v.completion c ∈ 𝒪[v.completion] :=
      (Valuation.mem_integer_iff _ _).2 ((ValuativeRel.isEquiv (ValuativeRel.valuation _)
        Valued.v).le_one_iff_le_one.2 ((v.algebraMap_mem_integers_iff c).2 hc))
    have hcoeff (p : K[X]) (hp : p.coeffs ⊆ T) (n : ℕ) : p.coeff n ∈ v.val := by
      by_cases h : p.coeff n = 0
      · rw [h]
        exact zero_mem _
      · exact hv _ (hp (coeff_mem_coeffs h))
    have hlift (p : K[X]) (hp : p.coeffs ⊆ T) : ∃ q : 𝒪[v.completion][X],
        q.map (algebraMap 𝒪[v.completion] v.completion) = p.map (algebraMap K v.completion) := by
      refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n => ?_)
      rw [coeff_map]
      exact ⟨⟨_, hO _ (hcoeff p hp n)⟩, rfl⟩
    have hinjO : Function.Injective (algebraMap 𝒪[v.completion] v.completion) :=
      Subtype.val_injective
    -- `g`, `a`, `b` over `𝒪_v`
    obtain ⟨gO, hgO⟩ := hlift g (fun c hc => by rw [hT]; simp [hc])
    obtain ⟨aO, haO⟩ := hlift a (fun c hc => by rw [hT]; simp [hc])
    obtain ⟨bO, hbO⟩ := hlift b (fun c hc => by rw [hT]; simp [hc])
    have hgOm : gO.Monic :=
      monic_of_injective hinjO (hgO ▸ (minpoly.monic (Algebra.IsIntegral.isIntegral y)).map _)
    have habO : aO * gO + bO * derivative gO = 1 := by
      apply map_injective _ hinjO
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
        ← derivative_map, hgO, haO, hbO, derivative_map, ← Polynomial.map_mul,
        ← Polynomial.map_mul, ← Polynomial.map_add, hab, Polynomial.map_one]
    -- the embedding `ι : K̄ → K̄_v` defining `G_{K_v} → G_K`
    obtain ⟨ι, hι1, hι2⟩ :=
      Field.absoluteGaloisGroup.exists_ringHom_map_apply (algebraMap K v.completion)
    have hιc : (algebraMap v.completion (AlgebraicClosure v.completion)).comp
        (algebraMap K v.completion) = ι.comp (algebraMap K (AlgebraicClosure K)) :=
      RingHom.ext fun c => (hι1 c).symm
    have hβ : aeval (ι y) (g.map (algebraMap K v.completion)) = 0 := by
      rw [aeval_def, eval₂_map, hιc, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
    -- `ι y` is separable over `K_v`, a root of the separable `g`
    have hsepF : (g.map (algebraMap K v.completion)).Separable :=
      ⟨a.map (algebraMap K v.completion), b.map (algebraMap K v.completion), by
        rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hab,
          Polynomial.map_one]⟩
    have hβsep : ι y ∈ separableClosure v.completion (AlgebraicClosure v.completion) :=
      mem_separableClosure_iff.2 (hsepF.of_dvd (minpoly.dvd v.completion _ hβ))
    have hβ' : aeval (⟨ι y, hβsep⟩ : SeparableClosure v.completion)
        (gO.map (algebraMap 𝒪[v.completion] v.completion)) = 0 := by
      apply (algebraMap (SeparableClosure v.completion) (AlgebraicClosure v.completion)).injective
      rw [map_zero, ← aeval_algebraMap_apply, hgO]
      exact hβ
    have hnr := LocalField.mem_maximalUnramified_of_aeval_eq_zero v.completion
      (SeparableClosure v.completion) hgOm habO hβ'
    have hfix := (Field.absoluteGaloisGroup.mem_inertiaSubgroup_iff v.completion σ).1 hσ _ hnr
    exact ι.injective ((hι2 σ y).trans hfix)
  refine Filter.eventually_cofinite.2 ((T.finite_toSet.biUnion fun c _ =>
    finite_setOf_notMem (K := K) c).subset fun v hv => ?_)
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  by_contra h
  push Not at h
  exact hv (good v h)

/-- **The inertia groups map into a given open subgroup at almost all places.** For an open
subgroup `U ≤ G_K` of a global field `K`, the image of the inertia subgroup `I_v ≤ G_{K_v}` under
`G_{K_v} → G_K` lies in `U` for all but finitely many finite places `v`: `U` contains the
stabiliser of finitely many separable elements of `K̄`
(`Field.absoluteGaloisGroup.exists_finset_isSeparable_of_isOpen`), each fixed by the image of
`I_v` at almost all `v` (`FinitePlace.eventually_map_apply_eq_of_mem_inertiaSubgroup`). (The
arithmetic input of NSW (8.6.1): a finite extension of `K` is unramified at almost all places.) -/
-- blueprint: def:pt-localization-map
theorem eventually_map_mem_of_mem_inertiaSubgroup {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) :
    ∀ᶠ v : FinitePlace K in Filter.cofinite,
      ∀ σ ∈ Field.absoluteGaloisGroup.inertiaSubgroup v.completion,
        Field.absoluteGaloisGroup.map (algebraMap K v.completion) σ ∈ U := by
  obtain ⟨s, hs, hsU⟩ := Field.absoluteGaloisGroup.exists_finset_isSeparable_of_isOpen hU
  filter_upwards [(Filter.eventually_all_finset s).2 fun y hy =>
    eventually_map_apply_eq_of_mem_inertiaSubgroup (hs y hy)] with v hv σ hσ
  exact hsU _ fun y hy => hv y hy σ hσ

end IsGlobalField.FinitePlace

namespace ContinuousCohomology

section Inflation

universe u

variable {k G H : Type u} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]

/-- The coefficient inclusion `X^M ↪ (X|_H)^N` for a continuous homomorphism `φ : H →ₜ* G` and
normal subgroups `N ≤ H`, `M ≤ G` with `φ(N) ⊆ M`: a morphism of topological
`H ⧸ N`-representations from the restriction of `X^M` along `H ⧸ N → G ⧸ M`
(`QuotientTopGroup.map`) to the `N`-invariants of the restriction of `X` along `φ`, an
`M`-invariant vector being `N`-invariant. The compatible pair of NSW I §5 comparing the inflations
from `G ⧸ M` and `H ⧸ N` (`ContinuousCohomology.continuousInf_comp_map`); CFT_clean's
`ContinuousCohomology.coeffInfl` is the case `φ = id`. -/
-- blueprint: def:pt-localization-map
def coeffInfRes (X : TopRep.{u} k G) (φ : H →ₜ* G) (N : Subgroup H) [N.Normal]
    (M : Subgroup G) [M.Normal] (h : N ≤ M.comap φ) :
    TopRep.res (QuotientTopGroup.map N M φ h) ((TopRep.relInvariantsFunctor k M).obj X) ⟶
      (TopRep.relInvariantsFunctor k N).obj (TopRep.res (φ : H →* G) X) :=
  TopRep.ofHom ⟨(Submodule.subtypeL _).codRestrict _ fun x n hn => x.property (φ n) (h hn),
    fun g => QuotientGroup.induction_on g fun _ => rfl⟩

variable [IsTopologicalGroup G] [IsTopologicalGroup H]

/-- **Inflation commutes with restriction along a compatible change of group**: for
`φ : H →ₜ* G` and normal subgroups `N ≤ H`, `M ≤ G` with `φ(N) ⊆ M`, inflating from `G ⧸ M` and
restricting along `φ` is restricting along `H ⧸ N → G ⧸ M` (with `X^M ↪ (X|_H)^N`,
`ContinuousCohomology.coeffInfRes`) and inflating from `H ⧸ N`, both being the map on continuous
cohomology of the composite `H → G ⧸ M` with the inclusion `X^M ↪ X` (`map_comp`, CFT_clean's
`map_congr`). (NSW I §5: functoriality of compatible pairs.) -/
-- blueprint: def:pt-localization-map
theorem continuousInf_comp_map (X : TopRep.{u} k G) (φ : H →ₜ* G) (N : Subgroup H) [N.Normal]
    (M : Subgroup G) [M.Normal] (h : N ≤ M.comap φ) (n : ℕ) :
    continuousInf X n M ≫ map φ (𝟙 (TopRep.res (φ : H →* G) X)) n =
      map (QuotientTopGroup.map N M φ h) (coeffInfRes X φ N M h) n ≫
        continuousInf (TopRep.res (φ : H →* G) X) n N :=
  (map_comp _ _ _ _ n).symm.trans
    ((map_congr (by ext; rfl) (by ext; rfl) n).trans (map_comp _ _ _ _ n))

end Inflation

section Discrete

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **With discrete coefficients every class is inflated from a finite layer** (NSW (1.2.5),
elementwise): for a profinite group `G` and a topological `G`-representation `X` with the discrete
topology and open stabilisers (`ContinuousCohomology.IsDiscrete`), every `ξ ∈ Hⁿ_cont(G, X)` is the
inflation `continuousInf X n U ξ_U` of a class `ξ_U ∈ Hⁿ_cont(G ⧸ U, X^U)` for an open normal
subgroup `U`. This is CFT_clean's `ContinuousCohomology.exists_layer_continuousInf_eq`, stated for
the discrete model of the underlying representation, transported along the identity of the carrier
(continuous both ways, both topologies being discrete) by the naturality of inflation. -/
-- blueprint: def:pt-localization-map
theorem exists_layer_continuousInf_eq_of_discreteTopology (X : TopRep.{u} k G)
    [DiscreteTopology X] (hX : IsDiscrete (TopRep.toRep X)) (n : ℕ)
    (ξ : continuousCohomology n X) :
    ∃ (U : OpenNormalSubgroup G) (ξU : continuousCohomology n
      ((TopRep.relInvariantsFunctor k (U : Subgroup G)).obj X)),
        (continuousInf X n (U : Subgroup G)).hom ξU = ξ := by
  -- `X` and the discrete model `B` of its underlying representation, through the identity
  let B := discreteModel (TopRep.toRep X)
  let e : X ⟶ B := ConcreteCategory.ofHom ⟨⟨LinearMap.id, continuous_of_discreteTopology⟩,
    fun _ => rfl⟩
  let e' : B ⟶ X := ConcreteCategory.ofHom ⟨⟨LinearMap.id, continuous_of_discreteTopology⟩,
    fun _ => rfl⟩
  have hee : map (X := X) (ContinuousMonoidHom.id G) e n ≫
      map (X := B) (ContinuousMonoidHom.id G) e' n = 𝟙 _ := by
    rw [← map_id X n]
    exact (map_comp _ _ _ _ n).symm.trans (map_congr (by ext; rfl) (by ext; rfl) n)
  -- CFT_clean's joint surjectivity of the inflations for the discrete model
  obtain ⟨U, ξU, hξU⟩ := exists_layer_continuousInf_eq (TopRep.toRep X) hX n
    ((map (X := X) (ContinuousMonoidHom.id G) e n).hom ξ)
  let f : (TopRep.relInvariantsFunctor k (U : Subgroup G)).obj B ⟶
      (TopRep.relInvariantsFunctor k (U : Subgroup G)).obj X :=
    (TopRep.relInvariantsFunctor k (U : Subgroup G)).map e'
  have hnat : map (X := (TopRep.relInvariantsFunctor k (U : Subgroup G)).obj B)
      (ContinuousMonoidHom.id (G ⧸ (U : Subgroup G))) f n ≫ continuousInf X n (U : Subgroup G) =
      continuousInf B n (U : Subgroup G) ≫ map (X := B) (ContinuousMonoidHom.id G) e' n :=
    (map_comp _ _ _ _ n).symm.trans
      ((map_congr (by ext; rfl) (by ext; rfl) n).trans (map_comp _ _ _ _ n))
  refine ⟨U, (map (X := (TopRep.relInvariantsFunctor k (U : Subgroup G)).obj B)
    (ContinuousMonoidHom.id (G ⧸ (U : Subgroup G))) f n).hom ξU, ?_⟩
  have h1 := congr($hnat |>.hom ξU)
  have h2 := congr($hee |>.hom ξ)
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply, TopModuleCat.hom_id,
    ContinuousLinearMap.id_apply] at h1 h2
  rw [h1, hξU, h2]

end Discrete

variable {K : Type} [Field K] [IsGlobalField K]

/-- **A class inflated from `G_K ⧸ U` is unramified wherever the inertia maps into `U`**: at a
finite place `v` such that the inertia subgroup `I_v ≤ G_{K_v}` maps into the normal subgroup
`U ≤ G_K`, the restriction to `G_{K_v}` of a class inflated from `H^i(G_K ⧸ U, A^U)` lies in
`H^i_nr(K_v, A)` (`ContinuousCohomology.unramifiedSubgroup`): it is inflated from
`G_{K_v} ⧸ I_v`, inflation commuting with restriction (`continuousInf_comp_map`). (Proof of
NSW (8.6.1).) -/
-- blueprint: def:pt-localization-map
theorem map_continuousInf_mem_unramifiedSubgroup (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup K))
    (i : ℕ) {v : Place K} {w : FinitePlace K} (hvw : v = .inl w)
    (U : Subgroup (Field.absoluteGaloisGroup K)) [U.Normal]
    (hU : ∀ σ ∈ Field.absoluteGaloisGroup.inertiaSubgroup w.completion,
      Field.absoluteGaloisGroup.map (algebraMap K w.completion) σ ∈ U)
    (ξ : continuousCohomology i ((TopRep.relInvariantsFunctor ℤ U).obj A)) :
    (map (Field.absoluteGaloisGroup.map (algebraMap K v.completion)) (𝟙 _) i).hom
      ((continuousInf A i U).hom ξ) ∈ unramifiedSubgroup A i v := by
  subst hvw
  have h := continuousInf_comp_map A (Field.absoluteGaloisGroup.map (algebraMap K w.completion))
    (Field.absoluteGaloisGroup.inertiaSubgroup w.completion) U hU i
  exact ⟨_, (congr($h |>.hom ξ)).symm⟩

/-- **Every class with discrete coefficients is unramified at almost all places** (NSW (8.6.1)):
for a topological `G_K`-module `A` with the discrete topology and open stabilisers (a discrete
`G_K`-module), the restriction of a class `x ∈ H^i(G_K, A)` to `H^i(K_v, A)` lies in the
unramified subgroup `H^i_nr(K_v, A)` (`ContinuousCohomology.unramifiedSubgroup`) for all but
finitely many places `v`. The class is inflated from a finite layer `G_K ⧸ U`
(`exists_layer_continuousInf_eq_of_discreteTopology`, NSW (1.2.5)); the inertia subgroup at `v`
maps into `U` at almost all finite places (`FinitePlace.eventually_map_mem_of_mem_inertiaSubgroup`),
where the restriction is unramified (`map_continuousInf_mem_unramifiedSubgroup`); at the
archimedean places every class counts as unramified. So the localisation
`x ↦ (res_v x)_v` lands in the restricted product `P^i(K, A)`: this is the content of
`def:pt-localization-map`, used to define `ContinuousCohomology.localizationCochain`, whose
hypotheses these are (the localisation does not land in `P^i(K, A)` for every topological module
`A`). -/
-- blueprint: def:pt-localization-map
theorem eventually_map_mem_unramifiedSubgroup (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup K))
    [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ)
    (x : continuousCohomology i A) :
    ∀ᶠ v : Place K in Filter.cofinite,
      (map (Field.absoluteGaloisGroup.map (algebraMap K v.completion)) (𝟙 _) i).hom x ∈
        unramifiedSubgroup A i v := by
  obtain ⟨U, ξ, rfl⟩ := exists_layer_continuousInf_eq_of_discreteTopology A hA i x
  have hU := FinitePlace.eventually_map_mem_of_mem_inertiaSubgroup (K := K)
    U.toOpenSubgroup.isOpen
  refine Filter.eventually_cofinite.2 (((Filter.eventually_cofinite.1 hU).image Sum.inl).subset ?_)
  rintro (w | w) hw
  · exact ⟨w, fun hw' => hw (map_continuousInf_mem_unramifiedSubgroup A i rfl _ hw' ξ), rfl⟩
  · exact (hw (AddSubgroup.mem_top _)).elim

/-- The **global localisation map** `loc^i : H^i(G_K, A) → P^i(K, A)` of a discrete `G_K`-module
`A` (NSW (8.6.2)): a class `x` goes to the tuple `(res_v x)_v` of its images under the per-place
localisation maps `H^i(G_K, A) → H^i(K_v, A)`, the restrictions
`ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K v.completion)) (𝟙 _) i`. The
tuple lies in the restricted product because `res_v x` is unramified at almost all places `v`
(`ContinuousCohomology.eventually_map_mem_unramifiedSubgroup`, NSW (8.6.1)). Its kernel is the
global Tate–Shafarevich group (`ContinuousCohomology.tateShafarevich_eq_ker_localizationCochain`),
and it is continuous (`ContinuousCohomology.continuous_localizationCochain`).

`A` is discrete in the sense of local-cft's `LocalField.localTatePairingSha`: it carries the
discrete topology (`[DiscreteTopology A]`) and has open stabilisers
(`hA : ContinuousCohomology.IsDiscrete (TopRep.toRep A)`). Both are needed, a `TopRep` only asking
each `σ ∈ G_K` to act continuously: open stabilisers give the description of the classes as
inflated from finite layers (NSW (1.2.5)), and for the trivial action, all of whose stabilisers
are open, on `∏_n ℤ/2ℤ` with the product topology the localisation of `H^1` does not land in
`P^1(K, A)` (see the module docstring). Deviation from NSW, who define the localisation on
`Mod_S(G_S)` (discrete modules finitely generated over `ℤ`) and on the duals `A'`: `A` is only
assumed discrete. Finite generation is not needed for the localisation, and NSW's own
`A' = Hom(A, 𝒪_S^×)` is not finitely generated in general. -/
-- blueprint: def:pt-localization-map
def localizationCochain (A : TopRep ℤ (Field.absoluteGaloisGroup K)) [DiscreteTopology A]
    (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) :
    continuousCohomology i A →+ restrictedLocalCohomology A i where
  toFun x := ⟨fun v => (map (Field.absoluteGaloisGroup.map (algebraMap K v.completion))
    (𝟙 _) i).hom x, eventually_map_mem_unramifiedSubgroup A hA i x⟩
  map_zero' := by
    ext v
    exact map_zero (map (Field.absoluteGaloisGroup.map (algebraMap K v.completion)) (𝟙 _) i).hom
  map_add' x y := by
    ext v
    exact map_add (map (Field.absoluteGaloisGroup.map (algebraMap K v.completion)) (𝟙 _) i).hom
      x y

/-- **The localisation map is continuous**, the "continuous homomorphism" of the blueprint node
`def:pt-localization-map`: for a discrete `A` the group `H^i(G_K, A)` is discrete (CFT_clean's
`ContinuousCohomology.discreteTopology_continuousCohomology_of_discrete`, `G_K` being compact), so
every map out of it is continuous. (Not stated in NSW (8.6.2); immediate for discrete `A`.) -/
-- blueprint: def:pt-localization-map
theorem continuous_localizationCochain (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) :
    Continuous (localizationCochain A hA i) :=
  have := discreteTopology_continuousCohomology_of_discrete A i
  continuous_of_discreteTopology

/-- The **global Tate–Shafarevich group is the kernel of the localisation map**: for a discrete
`G_K`-module `A`, the intersection of the kernels of the per-place localisation maps
`H^i(G_K, A) → H^i(K_v, A)` (Mathlib's `ContinuousCohomology.tateShafarevich`) is exactly the
kernel of the assembled localisation map `loc^i` into the restricted product `P^i(K, A)`
(`ContinuousCohomology.localizationCochain`, defined for discrete `A`), which is how
Neukirch–Schmidt–Wingberg define `Ш^i` (Definition (8.6.2): `Ш^i = ker λ^i`).

Mathlib's `tateShafarevich_eq_ker_pi` presents `Ш^i(K, A)` as the kernel of the map
`x ↦ (res_v x)_v` into the full product `∏_v H^i(K_v, A)`, which is `loc^i` followed by the
inclusion of the restricted product into the product (`RestrictedProduct.coeAddMonoidHom`); that
inclusion is injective, so the two kernels agree (`AddMonoidHom.ker_comp_of_injective`). NSW work
over `G_S` for a set `S` of places; here `S` is the set of all places and `G_S = G_K`. Deviation
from NSW, as for `ContinuousCohomology.restrictedLocalCohomology`: in degree `0` the archimedean
components of `P^0(K, A)` are `H^0`, not NSW's `Ĥ^0`. -/
-- blueprint: thm:pt-sha-eq-ker
theorem tateShafarevich_eq_ker_localizationCochain (A : TopRep ℤ (Field.absoluteGaloisGroup K))
    [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) :
    tateShafarevich (Place.completion (K := K)) A i = (localizationCochain A hA i).ker :=
  (tateShafarevich_eq_ker_pi _ A i).trans
    (AddMonoidHom.ker_comp_of_injective (localizationCochain A hA i)
      RestrictedProduct.coeAddMonoidHom DFunLike.coe_injective)

end ContinuousCohomology
