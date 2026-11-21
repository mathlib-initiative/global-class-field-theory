/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Archimedean.Basic
public import GlobalClassFieldTheory.Galois.DecompositionGroup
public import CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandG
public import LocalClassFieldTheory.Compatibility
public import LocalClassFieldTheory.InvariantMap.Order

/-!
# Archimedean invariant maps and local invariant maps at all places

The archimedean invariant map `inv_∞ : H²(Gal(L_w/K_v), L_wˣ) ≃+ (1/[L_w:K_v])ℤ/ℤ` sends the
fundamental class of `ℂ/ℝ` to `1/2` (`rem:lean-conventions`, item 10); it satisfies the inflation
and restriction identities of local-cft's `LocalField.inv_inf`/`LocalField.inv_res`, `Br(ℝ) ≅ ℤ/2`,
`h(Gal(ℂ/ℝ), ℂˣ) = 2` and `[ℝˣ : N ℂˣ] = 2` (NSW (7.2.17)). Together with local-cft's
`LocalField.inv` at the finite places it gives the uniform `IsGlobalField.Place.inv`.

## Main definitions

* `Complex.invReal`, `NumberField.InfinitePlace.inv`: archimedean invariant maps.
* `Real.brauerAddEquiv`: `Br(ℝ) ≃+ (1/2)ℤ/ℤ`.
* `NumberField.InfinitePlace.normResidueMulEquiv`: the archimedean norm residue isomorphism.
* `IsGlobalField.Place.inv`: the local invariant map at every place.

## Main statements

* `NumberField.InfinitePlace.inv_inf`, `NumberField.InfinitePlace.inv_res`.
* `NumberField.InfinitePlace.herbrandG_units`, `IsGlobalField.Place.herbrandG_units`.
* `Real.index_range_norm_complex`.
* `IsGlobalField.Place.inv_inf`, `IsGlobalField.Place.inv_res`.

## Implementation notes

This file formalises the second half of blueprint chapter `chap:archimedean` (nodes `def:arch-inv`,
`thm:arch-brauer`, `thm:arch-herbrand`, `thm:arch-norm-index`, `def:place-inv`,
`thm:place-inv-inf-res`). All archimedean isomorphisms are between groups of order at most two,
hence unique, so their `sorry` values are pinned by their types. Statements over a place `w` of `L`
above a place `v` of `K` use the classes `NumberField.InfinitePlace.LiesOver` and
`IsGlobalField.Place.LiesOver`, so that towers of completions carry scalar-tower structures.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (7.1.4), (7.2.17),
  (8.1.10)

## Tags

invariant map, Brauer group, archimedean, Herbrand quotient, norm residue symbol
-/

@[expose] public noncomputable section

open CategoryTheory ClassFieldTheory NumberField

namespace Complex

/-- The invariant map of `ℂ/ℝ`, `H²(Gal(ℂ/ℝ), ℂˣ) ≃+ (1/2)ℤ/ℤ`, sending the fundamental class (the
nonzero class) to `1/2` (unique, both groups having order two). (NSW (7.2.17).) -/
-- blueprint: def:arch-inv
def invReal : groupCohomology (Rep.ofAlgebraAutOnUnits ℝ ℂ) 2 ≃+ cyclicTarget 2 :=
  sorry

end Complex

namespace NumberField.InfinitePlace

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- The archimedean invariant map `H²(Gal(L_w/K_v), L_wˣ) ≃+ (1/[L_w:K_v])ℤ/ℤ` for infinite places
`w ∣ v`: the transport of `Complex.invReal` along `L_w ≅ ℂ`, `K_v ≅ ℝ` when `[L_w : K_v] = 2`, and
the unique map of the zero group otherwise (unique in both cases). (NSW (7.2.17); normalisation of
`rem:lean-conventions`, item 10.) -/
-- blueprint: def:arch-inv
def inv (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    groupCohomology (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) 2 ≃+
      cyclicTarget (Module.finrank v.Completion w.Completion) :=
  sorry

/-- **Inflation** for the archimedean invariant map, the identity of `LocalField.inv_inf`: for
infinite places `w' ∣ w ∣ v` of `K ⊆ L ⊆ L'`, `inv_{L'_{w'}/K_v} ∘ inf = inv_{L_w/K_v}` in `ℚ/ℤ`.
(NSW (7.2.17).) -/
-- blueprint: thm:arch-brauer
theorem inv_inf {L' : Type} [Field L'] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    (v : InfinitePlace K) (w : InfinitePlace L) (w' : InfinitePlace L') [w.LiesOver v]
    [w'.LiesOver w] [w'.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    letI := AbsoluteValue.Completion.algebraOfLiesOver w.val w'.val
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w'.val
    ∀ [IsScalarTower v.Completion w.Completion w'.Completion] [Normal v.Completion w.Completion]
      (x : groupCohomology (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) 2),
      (inv v w' ((groupCohomology.galoisUnitsMap v.Completion v.Completion w.Completion
          w'.Completion 2).hom x) : QModZ) = inv v w x :=
  sorry

/-- **Restriction** for the archimedean invariant map, the identity of `LocalField.inv_res`: for
infinite places `w ∣ v' ∣ v` of `K ⊆ K' ⊆ L`,
`inv_{L_w/K'_{v'}} ∘ res = [K'_{v'} : K_v] · inv_{L_w/K_v}` (restriction from `ℝ` to `ℂ` is
multiplication by `2`, i.e. zero). (NSW (7.2.17).) -/
-- blueprint: thm:arch-brauer
theorem inv_res {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L]
    (v : InfinitePlace K) (v' : InfinitePlace K') (w : InfinitePlace L) [v'.LiesOver v]
    [w.LiesOver v'] [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val v'.val
    letI := AbsoluteValue.Completion.algebraOfLiesOver v'.val w.val
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    ∀ [IsScalarTower v.Completion v'.Completion w.Completion] [Normal v.Completion w.Completion]
      (x : groupCohomology (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) 2),
      (inv v' w ((groupCohomology.galoisUnitsMap v.Completion v'.Completion w.Completion
          w.Completion 2).hom x) : QModZ) =
        Module.finrank v.Completion v'.Completion • (inv v w x : QModZ) :=
  sorry

/-- **Archimedean Herbrand quotients**: for infinite places `w ∣ v` with `L_w / K_v` cyclic,
`h(Gal(L_w/K_v), L_wˣ) = [L_w : K_v]` (`2` for `ℂ/ℝ`, `1` for the trivial extension). (NSW (7.1.1)
proof, (7.2.17).) -/
-- blueprint: thm:arch-herbrand
theorem herbrandG_units (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    ∀ [FiniteDimensional v.Completion w.Completion] [IsCyclic Gal(w.Completion/v.Completion)],
      letI := IsCyclic.commGroup (α := Gal(w.Completion/v.Completion))
      groupCohomology.herbrandG (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) =
        Module.finrank v.Completion w.Completion :=
  sorry

/-- The archimedean norm residue isomorphism `K_vˣ / N(L_wˣ) ≃* Gal(L_w/K_v)` for infinite places
`w ∣ v` (the sign map at a real place becoming complex); unique, both groups having order at most
two, and characterised as in NSW (7.2.12) by `χ((a, L_w/K_v)) = inv(a ∪ δχ)`. (NSW (7.2.17).) -/
-- blueprint: thm:arch-norm-index
def normResidueMulEquiv (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    (v.Completion)ˣ ⧸
        (Units.map (Algebra.norm v.Completion : w.Completion →* v.Completion)).range ≃*
      Gal(w.Completion/v.Completion) :=
  sorry

end NumberField.InfinitePlace

namespace Real

/-- `Br(ℝ) ≅ (1/2)ℤ/ℤ`: `Ĥ²(Gal(ℝˢᵉᵖ/ℝ), (ℝˢᵉᵖ)ˣ) ≃+ cyclicTarget 2` (unique, both groups having
order two). (NSW (7.2.17).) -/
-- blueprint: thm:arch-brauer
def brauerAddEquiv :
    ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep ℝ) 2 ≃+ cyclicTarget 2 :=
  sorry

/-- `[ℝˣ : N_{ℂ/ℝ}(ℂˣ)] = 2`: the norms from `ℂ` are the positive reals. (NSW (7.2.17).) -/
-- blueprint: thm:arch-norm-index
theorem index_range_norm_complex :
    (Units.map (Algebra.norm ℝ : ℂ →* ℝ)).range.index = 2 :=
  sorry

end Real

namespace IsGlobalField.Place

variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]

/-- The local invariant map at a place `w` over `w|_K`: `LocalField.inv` at finite places and
`NumberField.InfinitePlace.inv` at infinite places. -/
def invComap [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] :
    (w : Place L) →
      groupCohomology (Rep.ofAlgebraAutOnUnits (w.comap K).completion w.completion) 2 ≃+
        cyclicTarget (Module.finrank (w.comap K).completion w.completion)
  | .inl w =>
    haveI := FinitePlace.isGalois_completion K w
    LocalField.inv (w.comap K).completion w.completion
  | .inr w => NumberField.InfinitePlace.inv (w.comap (algebraMap K L)) w

variable {K}

/-- The **local invariant map at a place** `w ∣ v` of a finite Galois extension of global fields,
`inv_v : H²(Gal(L_w/K_v), L_wˣ) ≃+ (1/[L_w:K_v])ℤ/ℤ`: local-cft's `LocalField.inv` at finite places
and `NumberField.InfinitePlace.inv` at infinite places (a case split, transported along
`w|_K = v`). (NSW (8.1.10): `inv_{K_𝔭|k_𝔭}`.) -/
-- blueprint: def:place-inv
def inv [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (v : Place K) (w : Place L)
    [h : w.LiesOver v] :
    groupCohomology (Rep.ofAlgebraAutOnUnits v.completion w.completion) 2 ≃+
      cyclicTarget (Module.finrank v.completion w.completion) := by
  obtain rfl := h.comap_eq
  exact invComap K w

/-- **Inflation** for the local invariant maps at all places, the identity of `LocalField.inv_inf`:
for places `w' ∣ w ∣ v` of `K ⊆ L ⊆ L'`, `inv_{L'_{w'}/K_v} ∘ inf = inv_{L_w/K_v}` in `ℚ/ℤ`.
(NSW (7.1.4), (7.2.17).) -/
-- blueprint: thm:place-inv-inf-res
theorem inv_inf {L' : Type} [Field L'] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K L']
    [IsGalois K L'] [FiniteDimensional L L'] (v : Place K) (w : Place L) (w' : Place L')
    [w.LiesOver v] [w'.LiesOver w] [w'.LiesOver v]
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits v.completion w.completion) 2) :
    (inv v w' ((groupCohomology.galoisUnitsMap v.completion v.completion w.completion
        w'.completion 2).hom x) : QModZ) = inv v w x :=
  sorry

/-- **Restriction** for the local invariant maps at all places, the identity of
`LocalField.inv_res`: for places `w ∣ v' ∣ v` of `K ⊆ K' ⊆ L`,
`inv_{L_w/K'_{v'}} ∘ res = [K'_{v'} : K_v] · inv_{L_w/K_v}`. (NSW (7.1.4), (7.2.17).) -/
-- blueprint: thm:place-inv-inf-res
theorem inv_res {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L]
    [IsGlobalField K] [IsGlobalField K'] [FiniteDimensional K K'] [FiniteDimensional K L]
    [IsGalois K L] [FiniteDimensional K' L] [IsGalois K' L] (v : Place K) (v' : Place K')
    (w : Place L) [v'.LiesOver v] [w.LiesOver v'] [w.LiesOver v]
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits v.completion w.completion) 2) :
    (inv v' w ((groupCohomology.galoisUnitsMap v.completion v'.completion w.completion
        w.completion 2).hom x) : QModZ) =
      Module.finrank v.completion v'.completion • (inv v w x : QModZ) :=
  sorry

/-- **Local Herbrand quotients at all places**: for a place `w ∣ v` of a finite Galois extension of
global fields with `L_w / K_v` cyclic (e.g. `L / K` cyclic), `h(Gal(L_w/K_v), L_wˣ) = [L_w : K_v]`
(`LocalField.herbrandG_units` at finite places, `NumberField.InfinitePlace.herbrandG_units` at
infinite places). (NSW (7.1.1) proof, (7.2.17).) -/
-- blueprint: thm:arch-herbrand
theorem herbrandG_units [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (v : Place K)
    (w : Place L) [w.LiesOver v] [IsCyclic Gal(w.completion/v.completion)] :
    letI := IsCyclic.commGroup (α := Gal(w.completion/v.completion))
    groupCohomology.herbrandG (Rep.ofAlgebraAutOnUnits v.completion w.completion) =
      Module.finrank v.completion w.completion :=
  sorry

end IsGlobalField.Place
