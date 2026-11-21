/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.FirstInequality.SUnitsHerbrand
public import GlobalClassFieldTheory.IdeleCohomology.SIdelesCohomology

/-!
# The first inequality

For a cyclic extension `L / K` of global fields of degree `n` with group `G`, the Herbrand quotient
of the idèle class group is `h(G, C_L) = n`: it is computed on the short exact sequence
`0 → L_Sˣ → J_{L,S} → C_L → 0` for `S` large, with `h(J_{L,S}) = ∏_{v ∈ S} n_v` (local Herbrand
quotients) and `h(L_Sˣ) = (∏_{v ∈ S} n_v) / n` (the `S`-unit lattice). Hence
`n ∣ #Ĥ⁰(G, C_L) = [C_K : N_{L/K} C_L]`: the first inequality, one half of NSW's class field axiom
(8.1.1).

## Main definitions

* `IsGlobalField.IdeleClassGroup.sUnitsShortComplex`: `0 → L_Sˣ → J_{L,S} → C_L → 0`.

## Main statements

* `IsGlobalField.IdeleGroup.herbrandG_sIdelesRep`: `h(G, J_{L,S}) = ∏_{v ∈ S} n_v`.
* `IsGlobalField.IdeleClassGroup.herbrandG_eq_finrank`: `h(G, C_L) = n`.
* `IsGlobalField.IdeleClassGroup.finrank_dvd_natCard_tateCohomology_zero`,
  `IsGlobalField.IdeleClassGroup.finrank_le_index_norm`: the first inequality.
* `IsGlobalField.IdeleClassGroup.range_norm_ne_top_of_isCyclic`.

## Implementation notes

This file formalises the remaining nodes of blueprint chapter `chap:first-inequality`
(`thm:herbrand-s-ideles`, `thm:idele-class-S-ses`, `thm:herbrand-idele-class`,
`thm:first-inequality`, `thm:first-inequality-corollaries`). Herbrand quotients use CFT_clean's
`groupCohomology.herbrandG` with `letI := IsCyclic.commGroup` (`rem:lean-conventions`, item 12).
Here `n_v = [L_w : K_v]` for the chosen place `w = IsGlobalField.Place.over L v`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.1); the proof
  is not in NSW

## Tags

first inequality, Herbrand quotient, idèle class group, class field axiom
-/

@[expose] public noncomputable section

open CategoryTheory

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- **Herbrand quotient of the `S`-idèles**: for `L / K` cyclic and `S ⊇ S_∞` finite containing the
places ramified in `L`, `h(G, J_{L,S}) = ∏_{v ∈ S} n_v`. (Proof of NSW (8.1.1), not in NSW.) -/
-- blueprint: thm:herbrand-s-ideles
theorem IdeleGroup.herbrandG_sIdelesRep [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic Gal(L/K)] (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S) :
    letI := IsCyclic.commGroup (α := Gal(L/K))
    groupCohomology.HerbrandGDefined (IdeleGroup.sIdelesRep K L S) ∧
      groupCohomology.herbrandG (IdeleGroup.sIdelesRep K L S) =
        ∏ v ∈ S, (Module.finrank v.completion (Place.over L v).completion : ℚ) :=
  sorry

/-- The `S`-unit sequence `0 → L_Sˣ → J_{L,S} → C_L → 0` in `Rep ℤ Gal(L/K)`. (Proof of NSW (8.1.1),
not in NSW.) -/
-- blueprint: thm:idele-class-S-ses
def IdeleClassGroup.sUnitsShortComplex [IsGlobalField L] [FiniteDimensional K L]
    (S : Finset (Place K)) : ShortComplex (Rep ℤ Gal(L/K)) where
  X₁ := sUnitsRep K L S
  X₂ := IdeleGroup.sIdelesRep K L S
  X₃ := IdeleClassGroup.galRep K L
  f := Rep.ofHom
    { toLinearMap := (MonoidHom.codRestrict ((IdeleGroup.unitEmbedding L).comp
          (sUnits L {w : Place L | w.comap K ∈ S}).subtype)
        (IdeleGroup.sIdelesOver K L S) sorry).toAdditive.toIntLinearMap
      isIntertwining' := sorry }
  g := Rep.ofHom
    { toLinearMap := ((QuotientGroup.mk' (IdeleGroup.principalSubgroup L)).comp
        (IdeleGroup.sIdelesOver K L S).subtype).toAdditive.toIntLinearMap
      isIntertwining' := sorry }
  zero := sorry

/-- If `S` is large enough that `J_L = Lˣ J_{L,S}`, the `S`-unit sequence is short exact
(`J_{L,S} ∩ Lˣ = L_Sˣ`). -/
-- blueprint: thm:idele-class-S-ses
theorem IdeleClassGroup.sUnitsShortComplex_shortExact [IsGlobalField L] [FiniteDimensional K L]
    (S : Finset (Place K))
    (hS : IdeleGroup.principalSubgroup L ⊔ IdeleGroup.sIdelesOver K L S = ⊤) :
    (IdeleClassGroup.sUnitsShortComplex K L S).ShortExact :=
  sorry

/-- **Herbrand quotient of the idèle class group**: for `L / K` cyclic of degree `n`,
`h(G, C_L) = n`. (Proof of NSW (8.1.1), not in NSW.) -/
-- blueprint: thm:herbrand-idele-class
theorem IdeleClassGroup.herbrandG_eq_finrank [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    letI := IsCyclic.commGroup (α := Gal(L/K))
    groupCohomology.HerbrandGDefined (IdeleClassGroup.galRep K L) ∧
      groupCohomology.herbrandG (IdeleClassGroup.galRep K L) = Module.finrank K L :=
  sorry

/-- **The first inequality**: for `L / K` cyclic of degree `n`, `n ∣ #Ĥ⁰(G, C_L)`. (NSW (8.1.1),
`i = 0`, one inequality; proof not in NSW.) -/
-- blueprint: thm:first-inequality
theorem IdeleClassGroup.finrank_dvd_natCard_tateCohomology_zero [IsGlobalField K]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    Module.finrank K L ∣ Nat.card (tateCohomology (IdeleClassGroup.galRep K L) 0) :=
  sorry

/-- **The first inequality**, norm-index form: for `L / K` cyclic of degree `n`,
`[C_K : N_{L/K} C_L] ≥ n` (as `Ĥ⁰(G, C_L) = C_K / N_{L/K} C_L`). -/
-- blueprint: thm:first-inequality
theorem IdeleClassGroup.finrank_le_index_norm [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    Module.finrank K L ≤ (IdeleClassGroup.norm K L).range.index :=
  sorry

/-- For `L ≠ K` cyclic over `K`, `N_{L/K} C_L ≠ C_K`. (Used in NSW (8.1.15).) -/
-- blueprint: thm:first-inequality-corollaries
theorem IdeleClassGroup.range_norm_ne_top_of_isCyclic [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] (h : Module.finrank K L ≠ 1) :
    (IdeleClassGroup.norm K L).range ≠ ⊤ :=
  sorry

end IsGlobalField
