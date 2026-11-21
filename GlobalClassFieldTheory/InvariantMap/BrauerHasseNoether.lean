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
* `IsGlobalField.exists_norm_eq_of_forall_isLocalNorm`: Hasse's norm theorem.

## Implementation notes

This file formalises the nodes `thm:abhn` and `thm:hasse-norm` of blueprint chapter
`chap:invariant-map`. `Br(K)` is
`ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2` (`rem:lean-conventions`, item
12); the local Brauer groups are identified with their images under
the local invariant maps (`ℚ/ℤ` at finite places, `(1/2)ℤ/ℤ` at real places, `0` at complex
places), and the localisation map `Br(K) → ⊕_v Br(K_v)` is pinned by its values on the finite
layers `H²(Gal(F_U/K), F_Uˣ)` (the local invariants of the local components).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.1), (8.1.2),
  (8.1.16), (8.1.17)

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

/-- **Hasse's norm theorem**: for `L / K` cyclic and `a ∈ Kˣ`, if `a` is a norm from `L_wˣ` at every
place `v` (with `w ∣ v`), then `a` is a norm from `Lˣ`. (Consequence of NSW (8.1.1) and (8.1.2);
not stated in NSW.) -/
-- blueprint: thm:hasse-norm
theorem exists_norm_eq_of_forall_isLocalNorm [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] (a : Kˣ)
    (ha : ∀ v : Place K, Units.map (algebraMap K v.completion : K →* v.completion) a ∈
      (Units.map (Algebra.norm v.completion :
        (Place.over L v).completion →* v.completion)).range) :
    ∃ b : Lˣ, Units.map (Algebra.norm K : L →* K) b = a :=
  sorry

end IsGlobalField
