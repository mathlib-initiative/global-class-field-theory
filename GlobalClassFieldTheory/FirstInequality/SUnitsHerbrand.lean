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

* `IsGlobalField.smul_mem_sUnits`: `σ ∈ Gal(L/K)` maps the `T`-units into themselves if
  `σ T ⊆ T`; `IsGlobalField.coe_toMul_sUnitsRep_ρ_apply`: `σ` acts on `sUnitsRep` as on `Lˣ`.
* `IsGlobalField.isZLattice_sUnitsLogLattice`, `IsGlobalField.sUnitsLogEmbedding_smul`.
* `IsGlobalField.herbrandG_sUnitsRep`: `h(G, L_Sˣ) = (∏_{v ∈ S} n_v) / n`.

## Implementation notes

This file formalises the nodes `def:s-units-rep`, `thm:s-units-log-lattice` and
`thm:herbrand-s-units` of blueprint chapter `chap:first-inequality` (hard node 3). The
`Gal(L/K)`-module `L_Sˣ` is the subgroup `sUnits L S_L` of `Lˣ` with the restricted action, which
is well defined because `Gal(L/K)` permutes the places over `S` (`Place.comap_smul`). The log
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

variable {K L} in
open scoped Pointwise in
/-- An automorphism `σ ∈ Gal(L/K)` maps the `T`-units of `L` into themselves for every set `T` of
places of `L` with `σ T ⊆ T`: if `x ∈ Lˣ` is a unit at every finite place outside `T`, then so is
`σ x`. For a finite place `w ∉ T` the place `σ⁻¹ w` is not in `T` either, so `x` and `x⁻¹` lie in
its valuation ring `σ⁻¹(w)`, i.e. `σ x` and `σ x⁻¹` lie in `w`. (NSW VIII §3, implicit:
`𝒪_{K,S}ˣ` is a `G`-module.) -/
-- blueprint: def:s-units-rep
theorem smul_mem_sUnits {T : Set (Place L)} {σ : Gal(L/K)} (hT : ∀ w ∈ T, σ • w ∈ T) {x : Lˣ}
    (hx : x ∈ sUnits L T) : σ • x ∈ sUnits L T := by
  refine mem_sUnits.2 fun w hw ↦ ?_
  let u : Place L := .inl w
  -- `σ⁻¹ w ∉ T`, since `σ (σ⁻¹ w) = w ∉ T`; so `x` is a unit at `σ⁻¹ w`
  have h := mem_sUnits.1 hx ⟨σ⁻¹ • w.val, w.val.isDiscreteValuationRing_pointwise_smul σ⁻¹⟩
    fun hu ↦ hw (smul_inv_smul σ u ▸ hT (σ⁻¹ • u) hu : u ∈ T)
  simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, AlgEquiv.smul_def] at h
  exact h

/-- The `S_L`-units `L_Sˣ` (with `S_L` the places of `L` over a finite set `S` of places of `K`) as
a `Gal(L/K)`-representation: `σ` acts as on `Lˣ`, which preserves `L_Sˣ` because `Gal(L/K)`
permutes the places over `S`, `(σ w)|_K = w|_K` (`smul_mem_sUnits`, `Place.comap_smul`). Pinned by
`coe_toMul_sUnitsRep_ρ_apply` (`rfl`). (NSW VIII §3: `𝒪_{K,S}ˣ`.) -/
-- blueprint: def:s-units-rep
def sUnitsRep [FiniteDimensional K L] (S : Finset (Place K)) : Rep ℤ Gal(L/K) :=
  letI : MulDistribMulAction Gal(L/K) (sUnits L {w : Place L | w.comap K ∈ S}) :=
    { smul := fun σ x ↦ ⟨σ • (x : Lˣ), smul_mem_sUnits (fun w (hw : w.comap K ∈ S) ↦
        ((Place.comap_smul σ w).symm ▸ hw : (σ • w).comap K ∈ S)) x.property⟩
      one_smul := fun x ↦ Subtype.ext (one_smul _ (x : Lˣ))
      mul_smul := fun σ τ x ↦ Subtype.ext (mul_smul σ τ (x : Lˣ))
      smul_mul := fun σ x y ↦ Subtype.ext (smul_mul' σ (x : Lˣ) y)
      smul_one := fun σ ↦ Subtype.ext (smul_one σ) }
  Rep.ofMulDistribMulAction Gal(L/K) (sUnits L {w : Place L | w.comap K ∈ S})

variable {K L} in
/-- `σ ∈ Gal(L/K)` acts on an `S_L`-unit `x` of `sUnitsRep K L S` as on `Lˣ`: `x ↦ σ • x`. -/
-- blueprint: def:s-units-rep
theorem coe_toMul_sUnitsRep_ρ_apply [FiniteDimensional K L] {S : Finset (Place K)}
    (σ : Gal(L/K)) (x : sUnitsRep K L S) :
    ((Additive.toMul ((sUnitsRep K L S).ρ σ x) : sUnits L {w : Place L | w.comap K ∈ S}) : Lˣ) =
      σ • ((Additive.toMul x : sUnits L {w : Place L | w.comap K ∈ S}) : Lˣ) :=
  rfl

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
