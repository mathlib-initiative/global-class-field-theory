/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.LocalFieldAtPlace

/-!
# Weak approximation

A global field `K` is dense in `∏_{v ∈ S} K_v` for every finite set `S` of places: distinct places
give inequivalent nontrivial absolute values, so Mathlib's abstract weak approximation theorem
applies, together with the density of `K` in each completion.

## Main definitions

None: this file only states theorems.

## Main statements

* `IsGlobalField.denseRange_algebraMap_pi_completion`: weak approximation.

## Implementation notes

This file formalises the node `thm:weak-approximation` of blueprint chapter `chap:foundations`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII
  (used throughout; not proved in NSW)

## Tags

weak approximation, completion, density
-/

@[expose] public section

namespace IsGlobalField

/-- **Weak approximation.** For a global field `K` and a finite set `S` of places, `K` is dense in
`∏_{v ∈ S} K_v`. (Not in NSW; standard.) -/
-- blueprint: thm:weak-approximation
theorem denseRange_algebraMap_pi_completion (K : Type*) [Field K] [IsGlobalField K]
    (S : Finset (Place K)) :
    DenseRange (fun (x : K) (v : S) => algebraMap K (v : Place K).completion x) :=
  sorry

end IsGlobalField
