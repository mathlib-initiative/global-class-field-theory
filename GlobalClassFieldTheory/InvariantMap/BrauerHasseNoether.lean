/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.InvariantMap.Basic
public import GlobalClassFieldTheory.Galois.AbsoluteGalois

/-!
# The Albert–Brauer–Hasse–Noether theorem and Hasse's norm theorem

For a finite Galois extension `L / K` of global fields of degree `n`,
`0 → H²(G, Lˣ) → ⊕_v H²(Gal(L_w/K_v), L_wˣ) → (1/n)ℤ/ℤ` is exact (onto for cyclic `L / K`), and in
the limit `0 → Br(K) → ⊕_v Br(K_v) → ℚ/ℤ → 0` is exact (NSW (8.1.16), (8.1.17)). For a cyclic
extension, an element of `Kˣ` which is a local norm everywhere is a global norm (Hasse).

## Main definitions

* `IsGlobalField.brauerShortComplex`: `H²(G, Lˣ) → ⊕_v H²(Gal(L_w/K_v), L_wˣ) → (1/n)ℤ/ℤ`.

## Main statements

* `IsGlobalField.brauerShortComplex_exact`, `IsGlobalField.brauerGroup_exact`:
  Albert–Brauer–Hasse–Noether.
* `IsGlobalField.exists_norm_eq_of_forall_isLocalNorm`: Hasse's norm theorem; on the way
  `TateCohomology.mem_range_norm_of_isZero_tateCohomology_neg_one` (for `0 → A → B → C → 0` short
  exact with `Ĥ⁻¹(G, C) = 0`, an element of `A` whose image in `B` is a norm is a norm: the
  exactness of `Ĥ⁻¹(G, C) → Ĥ⁰(G, A) → Ĥ⁰(G, B)` at `Ĥ⁰(G, A)`, on elements) and
  `IsGlobalField.IdeleGroup.map_norm_eq_prod_automorphisms` (`N_{L/K} : J_L → J_K` followed by
  `J_K → J_L` is `α ↦ ∏_σ σ α`).

## Implementation notes

This file formalises the nodes `thm:abhn` and `thm:hasse-norm` of blueprint chapter
`chap:invariant-map`. `Br(K)` is
`ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2` (`rem:lean-conventions`, item
12); the local Brauer groups are identified with their images under
the local invariant maps (`ℚ/ℤ` at finite places, `(1/2)ℤ/ℤ` at real places, `0` at complex
places), and the localisation map `Br(K) → ⊕_v Br(K_v)` is pinned by its values on the finite
layers `H²(Gal(F_U/K), F_Uˣ)` (the local invariants of the local components).

Hasse's norm theorem follows the blueprint sketch: the principal idèle of `a` is an idèlic norm
`N_{L/K} β` (`IdeleGroup.mem_range_norm_iff_forall`), so its class in `Ĥ⁰(G, Lˣ)` dies in
`Ĥ⁰(G, J_L)`, and `Ĥ⁻¹(G, C_L) = 0` (`IdeleClassGroup.isZero_tateCohomology_neg_one_of_isCyclic`)
makes `Ĥ⁰(G, Lˣ) → Ĥ⁰(G, J_L)` injective. The long exact sequence of Tate cohomology groups is not
formed: its exactness at `Ĥ⁰(G, A)` is proved on elements for every short exact sequence of
representations of a finite group, by the chase that defines the connecting map, through
CFT_clean's `Ĥ⁻¹(G, A) ≅ ker (N_G : A_G → A^G)` (`TateCohomology.tateCohomologyNegOneIsoKerNorm`).
This lemma is pure Tate-cohomology algebra, a candidate for CFT_clean's Tate API. The norm `N_G` of
`J_L` is identified with the idèlic norm by the corestriction formula
`IdeleGroup.norm_map_eq_prod_smul` for `K' = L`, as on idèle classes
(`IdeleClassGroup.map_norm_eq_prod_automorphisms`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.1), (8.1.2),
  (8.1.16), (8.1.17); Chapter I §2 (`Ĥ⁻¹`, `Ĥ⁰` of a finite group) and §3 (the long exact
  cohomology sequence)

## Tags

Brauer group, Albert–Brauer–Hasse–Noether, Hasse principle, Hasse norm theorem
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ClassFieldTheory

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The Albert–Brauer–Hasse–Noether sequence of a finite layer,
`H²(G, Lˣ) → ⊕_v H²(Gal(L_w/K_v), L_wˣ) → (1/n)ℤ/ℤ`, `x ↦ (x_v)_v ↦ ∑_v inv_v`. -/
-- blueprint: thm:abhn
def brauerShortComplex [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] : ShortComplex (ModuleCat ℤ) where
  X₁ := groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2
  X₂ := ∐ fun v : Place K =>
    groupCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) 2
  X₃ := ModuleCat.of ℤ (cyclicTarget (Module.finrank K L))
  f := (groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f ≫
    (IdeleGroup.groupCohomologyTwoIso K L).hom
  g := Sigma.desc fun v => ModuleCat.ofHom
    { toFun := fun x => cyclicIncl
          (sorry : Module.finrank v.completion (Place.over L v).completion ∣ Module.finrank K L)
          Module.finrank_pos.ne' (Place.inv v (Place.over L v) x)
      map_add' := sorry
      map_smul' := sorry }
  zero := sorry

/-- **Albert–Brauer–Hasse–Noether, finite layer**: for `L / K` finite Galois,
`0 → H²(G, Lˣ) → ⊕_v H²(Gal(L_w/K_v), L_wˣ) → (1/n)ℤ/ℤ` is exact, and onto `(1/n)ℤ/ℤ` when `L / K`
is cyclic. (NSW (8.1.16), (8.1.17).) -/
-- blueprint: thm:abhn
theorem brauerShortComplex_exact [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] :
    Mono (brauerShortComplex K L).f ∧ (brauerShortComplex K L).Exact ∧
      (IsCyclic Gal(L/K) → Epi (brauerShortComplex K L).g) :=
  sorry

/-- **Albert–Brauer–Hasse–Noether**: `0 → Br(K) → ⊕_v Br(K_v) → ℚ/ℤ → 0` is exact. Here
`Br(K) = Ĥ²(G_K, (Kˢᵉᵖ)ˣ)`, `Br(K_v)` is identified with `ℚ/ℤ`, `(1/2)ℤ/ℤ`, `0` (finite, real,
complex `v`) by the local invariant maps, and the localisation map `loc` is pinned by its values
`inv_v(c_v)` on the classes coming from the finite layers `H²(Gal(F_U/K), F_Uˣ)`. (NSW (8.1.17).) -/
-- blueprint: thm:abhn
theorem brauerGroup_exact [IsGlobalField K] :
    ∃ loc : ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2 →+
        (Place K →₀ QModZ),
      Function.Injective loc ∧ (∀ x, (loc x).sum (fun _ q => q) = 0) ∧
      (∀ y : Place K →₀ QModZ,
        (∀ v : NumberField.InfinitePlace K,
          (v.IsReal → 2 • y (Sum.inr v) = 0) ∧ (v.IsComplex → y (Sum.inr v) = 0)) →
        y.sum (fun _ q => q) = 0 → y ∈ loc.range) ∧
      ∀ (U : OpenNormalSubgroup Gal(SeparableClosure K/K))
        (c : groupCohomology (Rep.quotientToInvariants (SeparableClosure.unitsRep K)
          (U : Subgroup Gal(SeparableClosure K/K))) 2) (v : Place K),
        haveI : FiniteDimensional K
            (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
          SeparableClosure.finiteDimensional_fixedField K U.toOpenSubgroup
        haveI := SeparableClosure.isGalois_fixedField K U
        haveI : IsGlobalField
            (IntermediateField.fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
          IsGlobalField.of_finiteDimensional K _
        loc ((colimit.ι (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep K) 2)
              (Opposite.op U) ≫
            eqToHom (ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide)).symm).hom c) v =
          (Place.inv v (Place.over _ v)
            ((IdeleGroup.localComponent K _ v (Place.over _ v)).hom
              (((groupCohomology.functor ℤ _ 2).map (IdeleClassGroup.shortComplex K _).f).hom
                ((SeparableClosure.quotientCohH2UnitsIso K U).hom.hom c))) : QModZ) :=
  sorry

/-- **Exactness of `Ĥ⁻¹(G, C) → Ĥ⁰(G, A) → Ĥ⁰(G, B)` at `Ĥ⁰(G, A)` when `Ĥ⁻¹(G, C) = 0`**, on
elements: for a short exact sequence `0 → A → B → C → 0` of representations of a finite group `G`
with `Ĥ⁻¹(G, C) = 0`, an element `a ∈ A` whose image `f a ∈ B` is a norm `N_G b` is itself a norm
`N_G a'`, `a' ∈ A`. (NSW I §3, the long exact cohomology sequence, here for Tate cohomology at
`Ĥ⁰(G, A)`; NSW I §2: `Ĥ⁻¹(G, A) = ker N_G / I_G A`, `Ĥ⁰(G, A) = A^G / N_G A`.)

This is the diagram chase that defines the connecting map `δ : Ĥ⁻¹(G, C) → Ĥ⁰(G, A)`. The element
`g b` has norm `N_G (g b) = g (N_G b) = g (f a) = 0` (CFT_clean's `TateCohomology.repHom_norm_apply`
and `TateCohomology.shortExact_function_exact`), so its class in the coinvariants `C_G` lies in the
kernel of the norm `N_G : C_G → C^G`, which is `Ĥ⁻¹(G, C) = 0` (CFT_clean's
`TateCohomology.tateCohomologyNegOneIsoKerNorm`): `g b ∈ I_G C`. CFT_clean's chase
`TateCohomology.negSeam_pullback_diff_mem_norm_range` (the well-definedness step of its explicit
connecting map in degree `-1`: `I_G C = g (I_G B)`, so `b = b' + f a'` with `b' ∈ I_G B`, killed by
`N_G`, and `f (N_G a') = N_G b = f a`) then makes `a` a norm. CFT_clean's low-degree Tate API binds
`Fintype G` through `Fintype.ofFinite`, to which the given instance is transported (`Fintype` is a
subsingleton). -/
-- blueprint: thm:hasse-norm
theorem _root_.TateCohomology.mem_range_norm_of_isZero_tateCohomology_neg_one.{u} {k G : Type u}
    [CommRing k] [Group G] [Fintype G] {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact)
    (hC : IsZero (tateCohomology S.X₃ (-1))) {a : S.X₁}
    (ha : S.f.hom a ∈ LinearMap.range S.X₂.ρ.norm) :
    a ∈ LinearMap.range S.X₁.ρ.norm := by
  -- CFT_clean's low-degree Tate API binds `Fintype G` through `Fintype.ofFinite`
  have : Finite G := inferInstance
  obtain rfl : ‹Fintype G› = Fintype.ofFinite G := Subsingleton.elim _ _
  obtain ⟨b, hb⟩ := ha
  -- `N_G (g b) = g (N_G b) = g (f a) = 0`: the class of `g b` in `C_G` lies in the kernel of the
  -- norm `C_G → Cᴳ`
  have hmem : Representation.Coinvariants.mk S.X₃.ρ (S.g.hom b) ∈
      LinearMap.ker (TateCohomology.normCoinvariantsToInvariants S.X₃).hom := by
    rw [LinearMap.mem_ker]
    refine Subtype.ext ?_
    rw [← Rep.coinvariantsMk_app_hom, TateCohomology.normCoinvariantsToInvariants_coinvariantsMk,
      ← TateCohomology.repHom_norm_apply, hb]
    exact (TateCohomology.shortExact_function_exact hS).apply_apply_eq_zero a
  -- that kernel is `Ĥ⁻¹(G, C) = 0`, so `g b ∈ I_G C`, and the chase makes `a` a norm
  have h0 := ModuleCat.subsingleton_of_isZero
    (hC.of_iso (TateCohomology.tateCohomologyNegOneIsoKerNorm S.X₃).symm)
  exact TateCohomology.negSeam_pullback_diff_mem_norm_range hS hb.symm
    (congrArg Subtype.val (@Subsingleton.elim _ h0 ⟨_, hmem⟩ 0))

/-- **The idèlic norm is the product of the automorphisms**: for `L / K` finite Galois, the idèlic
norm `N_{L/K} : J_L → J_K` followed by the embedding `J_K → J_L` is `α ↦ ∏_{σ ∈ Gal(L/K)} σ α`, the
norm `N_G` of the `Gal(L/K)`-module `J_L`. (NSW VIII §1; the idèlic analogue of Mathlib's
`Algebra.norm_eq_prod_automorphisms`, and the form on representatives of
`IdeleClassGroup.map_norm_eq_prod_automorphisms`.)

This is the corestriction formula `IdeleGroup.norm_map_eq_prod_smul` for `K' = L`: the group
`Gal(L/L)` is trivial, so the whole of `Gal(L/K)` is a left transversal of its image
(`Subgroup.isComplement_univ_left`), and the embedding `J_L → J_L` is the identity, as it is
idempotent (`IdeleGroup.map_map`) and injective (`IdeleGroup.map_injective`). -/
-- blueprint: thm:hasse-norm
theorem IdeleGroup.map_norm_eq_prod_automorphisms [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [Fintype Gal(L/K)] (α : IdeleGroup L) :
    IdeleGroup.map K L (IdeleGroup.norm K L α) = ∏ σ : Gal(L/K), σ • α := by
  -- `Gal(L/K)` is a left transversal of the trivial subgroup `Gal(L/L)`
  have hT : Subgroup.IsComplement ((Finset.univ : Finset Gal(L/K)) : Set Gal(L/K))
      (AlgEquiv.restrictScalarsHom K : Gal(L/L) →* Gal(L/K)).range := by
    rw [Finset.coe_univ, Subgroup.isComplement_univ_left]
    exact ⟨1, Set.ext fun σ ↦ ⟨fun ⟨τ, hτ⟩ ↦ by
      rw [Set.mem_singleton_iff, ← hτ, Subsingleton.elim τ 1, map_one], fun h ↦ ⟨1, by
        rw [Set.mem_singleton_iff] at h; rw [h, map_one]⟩⟩⟩
  rw [IdeleGroup.norm_map_eq_prod_smul K L L Finset.univ hT α]
  -- the embedding `J_L → J_L` is the identity
  refine Finset.prod_congr rfl fun σ _ ↦ congrArg (σ • ·) ?_
  exact IdeleGroup.map_injective L L (IdeleGroup.map_map L L α)

/-- **Hasse's norm theorem**: for `L / K` cyclic and `a ∈ Kˣ`, if `a` is a norm from `L_wˣ` at every
place `v` (with `w ∣ v`), then `a` is a norm from `Lˣ`. (Consequence of NSW (8.1.1) and (8.1.2);
not stated in NSW.)

The principal idèle of `a` has local norms as components, so it is an idèlic norm `N_{L/K} β`,
`β ∈ J_L` (`IdeleGroup.mem_range_norm_iff_forall`, NSW (8.1.2) in degree `0`). In `J_L`, the norm
`N_G β = ∏_σ σ β` of the `Gal(L/K)`-module `J_L` is the image of `N_{L/K} β`
(`IdeleGroup.map_norm_eq_prod_automorphisms`), i.e. the principal idèle of `a ∈ Lˣ`: the class of
`a` in `Ĥ⁰(G, Lˣ) = Kˣ / N Lˣ` dies in `Ĥ⁰(G, J_L)`. The idèle class sequence
`0 → Lˣ → J_L → C_L → 0` (`IdeleClassGroup.shortComplex_shortExact`) and
`Ĥ⁻¹(G, C_L) = 0` (`IdeleClassGroup.isZero_tateCohomology_neg_one_of_isCyclic`, NSW (8.1.1)) make
`Ĥ⁰(G, Lˣ) → Ĥ⁰(G, J_L)` injective, on elements
(`TateCohomology.mem_range_norm_of_isZero_tateCohomology_neg_one`): `a = ∏_σ σ c` for some
`c ∈ Lˣ`, which is `N_{L/K}(c)` (Mathlib's `Algebra.norm_eq_prod_automorphisms`). -/
-- blueprint: thm:hasse-norm
theorem exists_norm_eq_of_forall_isLocalNorm [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] (a : Kˣ)
    (ha : ∀ v : Place K, Units.map (algebraMap K v.completion : K →* v.completion) a ∈
      (Units.map (Algebra.norm v.completion :
        (Place.over L v).completion →* v.completion)).range) :
    ∃ b : Lˣ, Units.map (Algebra.norm K : L →* K) b = a := by
  -- the principal idèle of `a` is an idèlic norm `N_{L/K} β` (NSW (8.1.2) in degree `0`)
  obtain ⟨β, hβ⟩ := (IdeleGroup.mem_range_norm_iff_forall K L (IdeleGroup.unitEmbedding K a)).2 ha
  -- so in `J_L`, `N_G β = ∏_σ σ β` is the principal idèle of `a ∈ Lˣ`
  have hN : (IdeleGroup.galRep K L).ρ.norm (Additive.ofMul β) =
      (IdeleClassGroup.shortComplex K L).f.hom
        (Additive.ofMul (Units.map (algebraMap K L : K →* L) a)) := by
    apply Additive.toMul.injective
    refine (Representation.norm_ofMulDistribMulAction_eq (Additive.ofMul β)).trans ?_
    rw [toMul_ofMul, ← IdeleGroup.map_norm_eq_prod_automorphisms, hβ, IdeleGroup.map_unitEmbedding]
    rfl
  -- `Ĥ⁻¹(G, C_L) = 0`, so `a` is a norm `N_G c = ∏_σ σ c` of some `c ∈ Lˣ`
  obtain ⟨c, hc⟩ : ∃ c : Lˣ, ∏ σ : Gal(L/K), σ • c = Units.map (algebraMap K L : K →* L) a := by
    obtain ⟨c, hc⟩ := TateCohomology.mem_range_norm_of_isZero_tateCohomology_neg_one
      (IdeleClassGroup.shortComplex_shortExact K L)
      (IdeleClassGroup.isZero_tateCohomology_neg_one_of_isCyclic K L) ⟨_, hN⟩
    exact ⟨Additive.toMul c, (Representation.norm_ofMulDistribMulAction_eq (G := Gal(L/K))
      (M := Lˣ) c).symm.trans (congrArg Additive.toMul hc)⟩
  -- `N_{L/K}(c) = ∏_σ σ c = a` (Mathlib's `Algebra.norm_eq_prod_automorphisms`)
  refine ⟨c, Units.ext ((algebraMap K L).injective ?_)⟩
  rw [Units.coe_map, Algebra.norm_eq_prod_automorphisms]
  have := congrArg Units.val hc
  rw [Units.coe_prod] at this
  exact this

end IsGlobalField
