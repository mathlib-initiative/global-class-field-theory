/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.IdeleNorm
public import GlobalClassFieldTheory.Foundations.SUnits
public import GlobalClassFieldTheory.FirstInequality.HerbrandLattice
public import GlobalClassFieldTheory.IdeleCohomology.GaloisAction

/-!
# The Herbrand quotient of the `S`-units

For a cyclic extension `L / K` of global fields and a finite nonempty set `S ⊇ S_∞` of places of
`K`, the `S_L`-units `L_Sˣ` (`S_L` the places over `S`) form a `Gal(L/K)`-module whose logarithmic
embedding `L_Sˣ → ℝ^{S_L}`, `x ↦ (log |x|_w)_w`, is equivariant with kernel the roots of unity and
image a full lattice in the trace-zero hyperplane. Comparing with the permutation lattice gives
`h(G, L_Sˣ) = (∏_{v ∈ S} n_v) / [L : K]`.

## Main definitions

* `IsGlobalField.sUnitsRep`: `L_Sˣ` as `Rep ℤ Gal(L/K)`.
* `IsGlobalField.sUnitsLogEmbedding`: `x ↦ (log |x|_w)_{w ∈ T}`.

## Main statements

* `IsGlobalField.isZLattice_sUnitsLogLattice`, `IsGlobalField.sUnitsLogEmbedding_smul`.
* `IsGlobalField.herbrandG_sUnitsRep`: `h(G, L_Sˣ) = (∏_{v ∈ S} n_v) / n`.

## Implementation notes

This file formalises the nodes `def:s-units-rep`, `thm:s-units-log-lattice` and
`thm:herbrand-s-units` of blueprint chapter `chap:first-inequality` (hard node 3). The log
embedding is defined on all of `Lˣ` for a finite set `T` of places of `L` (`T = S_L`), generalising
Mathlib's `NumberField.Units.logEmbedding`; the decompositions `ℝ^{S_L} = H ⊕ ℝ(1, …, 1)` and
`ℝ^{S_L} = ⊕_{v ∈ S} Ind_{G_w}^G ℝ` of the node are linear algebra on the permutation
representation, used in the proof of `herbrandG_sUnitsRep`. Here `n_v = [L_w : K_v]` for the chosen
place `w = IsGlobalField.Place.over L v`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §3;
  the proof of (8.1.1) is not in NSW

## Tags

`S`-units, logarithmic embedding, lattice, Herbrand quotient
-/

@[expose] public noncomputable section

open CategoryTheory

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The `S_L`-units `L_Sˣ` (with `S_L` the places of `L` over a finite set `S` of places of `K`) as
a `Gal(L/K)`-representation. (NSW VIII §3: `𝒪_{K,S}ˣ`.) -/
-- blueprint: def:s-units-rep
def sUnitsRep [FiniteDimensional K L] (S : Finset (Place K)) : Rep ℤ Gal(L/K) :=
  letI : MulDistribMulAction Gal(L/K) (sUnits L {w : Place L | w.comap K ∈ S}) :=
    { smul := fun σ x => ⟨σ • (x : Lˣ), sorry⟩
      one_smul := sorry
      mul_smul := sorry
      smul_mul := sorry
      smul_one := sorry }
  Rep.ofMulDistribMulAction Gal(L/K) (sUnits L {w : Place L | w.comap K ∈ S})

/-- The logarithmic embedding `Lˣ → ℝ^T`, `x ↦ (log |x|_w)_{w ∈ T}` with the normalised absolute
values, for a finite set `T` of places of a global field `L`. -/
-- blueprint: thm:s-units-log-lattice
def sUnitsLogEmbedding [IsGlobalField L] (T : Finset (Place L)) : Additive Lˣ →+ (T → ℝ) where
  toFun x w :=
    Real.log ((w : Place L).normalizedAbs (algebraMap L (w : Place L).completion (x.toMul : L)))
  map_zero' := sorry
  map_add' := sorry

/-- **The `S`-unit lattice**: for a finite nonempty set `T ⊇ S_∞` of places of a global field `L`,
the log embedding has kernel the roots of unity on `L_Tˣ`, and maps `L_Tˣ` onto a discrete subgroup
spanning the trace-zero hyperplane `H = {f : ∑_w f(w) = 0}` (a full lattice in `H`). (Proof of NSW
(8.1.1), not in NSW; generalises Mathlib's `NumberField.Units.logEmbedding`.) -/
-- blueprint: thm:s-units-log-lattice
theorem isZLattice_sUnitsLogLattice [IsGlobalField L] (T : Finset (Place L))
    (hT₁ : infinitePlaces L ⊆ T) (hT₂ : T.Nonempty) :
    (∀ x ∈ sUnits L T, sUnitsLogEmbedding L T (Additive.ofMul x) = 0 ↔ IsOfFinOrder x) ∧
      (((sUnits L T).toAddSubgroup.map (sUnitsLogEmbedding L T) : Set (T → ℝ)) ⊆
        LinearMap.ker (∑ w : T, LinearMap.proj w : (T → ℝ) →ₗ[ℝ] ℝ)) ∧
      DiscreteTopology ((sUnits L T).toAddSubgroup.map (sUnitsLogEmbedding L T)) ∧
      Submodule.span ℝ (((sUnits L T).toAddSubgroup.map (sUnitsLogEmbedding L T) :
          Set (T → ℝ))) =
        LinearMap.ker (∑ w : T, LinearMap.proj w : (T → ℝ) →ₗ[ℝ] ℝ) :=
  sorry

/-- The log embedding is `Gal(L/K)`-equivariant for the permutation action on `ℝ^T`:
`log |σ x|_w = log |x|_{σ⁻¹ w}`. -/
-- blueprint: thm:s-units-log-lattice
theorem sUnitsLogEmbedding_smul [IsGlobalField L] [FiniteDimensional K L] (T : Finset (Place L))
    (σ : Gal(L/K)) (x : Lˣ) (w : T) (hw : σ⁻¹ • (w : Place L) ∈ T) :
    sUnitsLogEmbedding L T (Additive.ofMul (σ • x)) w =
      sUnitsLogEmbedding L T (Additive.ofMul x) ⟨σ⁻¹ • (w : Place L), hw⟩ :=
  sorry

/-- **Herbrand quotient of the `S`-units**: for `L / K` cyclic of degree `n` and `S ⊇ S_∞` finite
and nonempty, `h(G, L_Sˣ) = (∏_{v ∈ S} n_v) / n`. (Proof of NSW (8.1.1), not in NSW; hard node 3.)
-/
-- blueprint: thm:herbrand-s-units
theorem herbrandG_sUnitsRep [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : S.Nonempty) :
    letI := IsCyclic.commGroup (α := Gal(L/K))
    groupCohomology.HerbrandGDefined (sUnitsRep K L S) ∧
      groupCohomology.herbrandG (sUnitsRep K L S) =
        (∏ v ∈ S, (Module.finrank v.completion (Place.over L v).completion : ℚ)) /
          Module.finrank K L :=
  sorry

end IsGlobalField
