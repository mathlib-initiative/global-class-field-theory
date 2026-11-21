/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.FirstInequality.Basic
public import LocalClassFieldTheory.Existence.ArtinSchreierCounting

/-!
# The second inequality, Artin–Schreier case

For a global field `K` of characteristic `p` and a cyclic extension `L / K` of degree `p`,
`[C_K : N_{L/K} C_L] ≤ p`. Here `L = K(℘⁻¹(a))` with `℘(x) = xᵖ - x`, and Chevalley's count goes
through with Artin–Schreier theory in place of Kummer theory, using the additive local indices
`[K_v : ℘(K_v) + 𝒪_v]` (local-cft's Artin–Schreier counting).

## Main definitions

None: this file only states theorems.

## Main statements

* `IsGlobalField.IdeleClassGroup.index_norm_le_of_isCyclic_charP`.

## Implementation notes

This file formalises the node `thm:second-inequality-artin-schreier` of blueprint chapter
`chap:second-inequality` (function fields only: the characteristic is positive).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.1); the proof
  is not in NSW

## Tags

second inequality, Artin–Schreier, function field
-/

@[expose] public section

namespace IsGlobalField

/-- **The second inequality, Artin–Schreier case**: if `K` has characteristic `p` and `L / K` is
cyclic of degree `p`, then `[C_K : N_{L/K} C_L] ≤ p`. (NSW (8.1.1); proof not in NSW.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem IdeleClassGroup.index_norm_le_of_isCyclic_charP {K L : Type} [Field K] [Field L]
    [Algebra K L] [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic Gal(L/K)] (p : ℕ) [Fact p.Prime] [CharP K p] (hL : Module.finrank K L = p) :
    (IdeleClassGroup.norm K L).range.index ≤ p :=
  sorry

end IsGlobalField
