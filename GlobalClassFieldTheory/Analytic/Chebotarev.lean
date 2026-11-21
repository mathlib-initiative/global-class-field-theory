/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.Density
public import GlobalClassFieldTheory.Galois.DecompositionGroup

/-!
# Čebotarev's density theorem

For a finite Galois extension `L / K` of number fields and a conjugacy class `C ⊆ Gal(L/K)`, the
primes of `K` unramified in `L` whose Frobenius class is `C` have Dirichlet density
`#C / [L : K]` (Čebotarev). Consequently a finite Galois extension of `K` is determined by its set
of completely split primes up to a set of density zero (Bauer). The function-field analogue holds
for the Dirichlet density of sets of places.

## Main definitions

None: this file only states theorems.

## Main statements

* `NumberField.hasDirichletDensity_arithFrobAt_mem_conjClass`: **Čebotarev's density theorem**.
* `NumberField.eq_of_splitsCompletely_eq`: Bauer's theorem.
* `FunctionField.hasDirichletDensity_frobenius_mem_conjClass`: Čebotarev for function fields.

## Implementation notes

This file formalises the nodes `thm:chebotarev` (RESEARCH-LEVEL), `thm:bauer` and
`thm:ff-chebotarev` (optional, RESEARCH-LEVEL) of blueprint chapter `chap:analytic`, sequenced
last: no node of chapters 8–10 depends on it. The Frobenius of a prime `𝔓` of `𝓞 L` is Mathlib's
`arithFrobAt (𝓞 K) Gal(L/K) 𝔓`; at an unramified prime its conjugacy class depends only on the
prime `𝔭` of `K` below `𝔓` (`isConj_arithFrobAt`), so "some prime above `𝔭`" may equivalently be
read as "every prime above `𝔭`". For function fields the Frobenius is the intrinsic
`IsGlobalField.FinitePlace.frobenius` of a place of `L`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.3)
  (statement only; NSW refers to other texts for the proof)

## Tags

Čebotarev density theorem, Frobenius, Dirichlet density, Bauer's theorem
-/

@[expose] public noncomputable section

open NumberField IsDedekindDomain

namespace NumberField

variable {K : Type} [Field K] [NumberField K]

/-- **Čebotarev's density theorem.** For `L / K` a finite Galois extension of number fields and
`C` a conjugacy class of `Gal(L/K)`, the primes `𝔭` of `K` unramified in `L` whose Frobenius
`Frob_𝔓` (for a prime `𝔓 ∣ 𝔭` of `𝓞 L`) lies in `C` have Dirichlet density `#C / [L : K]`.
(NSW (9.1.3); proof not in NSW: Deuring's reduction to the cyclic case and
`NumberField.hasDirichletDensity_rayClass`.) -/
-- blueprint: thm:chebotarev
theorem hasDirichletDensity_arithFrobAt_mem_conjClass (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (C : ConjClasses Gal(L/K)) :
    NumberField.Set.HasDirichletDensity
      {𝔭 : HeightOneSpectrum (𝓞 K) | ∃ P : HeightOneSpectrum (𝓞 L),
        P.asIdeal.LiesOver 𝔭.asIdeal ∧ Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal ∧
          arithFrobAt (𝓞 K) Gal(L/K) P.asIdeal ∈ C.carrier}
      (Nat.card C.carrier / Module.finrank K L) :=
  sorry

/-- **Bauer's theorem.** Two finite Galois extensions `L, L'` of `K` inside `Kˢᵉᵖ` whose sets of
completely split primes differ by a set of Dirichlet density zero are equal. (NSW XII §2 uses it
in the proof of (12.2.1); a consequence of `NumberField.hasDirichletDensity_splitsCompletely`.) -/
-- blueprint: thm:bauer
theorem eq_of_splitsCompletely_eq (L L' : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L] [FiniteDimensional K L'] [IsGalois K L] [IsGalois K L']
    (h : NumberField.Set.HasDirichletDensity
      (symmDiff (splitsCompletelySet K L) (splitsCompletelySet K L')) 0) :
    L = L' :=
  sorry

end NumberField

namespace FunctionField

/-- **Čebotarev's density theorem for function fields.** For a global function field `K` (of
characteristic `p`), a finite Galois extension `L / K` and a conjugacy class `C` of `Gal(L/K)`,
the finite places `v` of `K` unramified in `L` with `Frob_w ∈ C` (for a place `w ∣ v` of `L`) have
Dirichlet density `#C / [L : K]`. (NSW (9.1.3), which covers function fields and refers to other
texts for the proof. Optional; not needed by any deliverable.) -/
-- blueprint: thm:ff-chebotarev
theorem hasDirichletDensity_frobenius_mem_conjClass (K : Type) [Field K] [IsGlobalField K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (L : Type) [Field L] [IsGlobalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (C : ConjClasses Gal(L/K)) :
    IsGlobalField.FinitePlace.HasDirichletDensity
      {v : IsGlobalField.FinitePlace K | v.IsUnramifiedIn L ∧
        ∃ w : IsGlobalField.FinitePlace L, w.comap K = v ∧ w.frobenius K ∈ C.carrier}
      (Nat.card C.carrier / Module.finrank K L) :=
  sorry

end FunctionField
