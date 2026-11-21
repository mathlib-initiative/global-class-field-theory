/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.Nonvanishing
public import Mathlib.NumberTheory.NumberField.DirichletDensity

/-!
# Dirichlet densities of primes in ray classes and of completely split primes

For a modulus `𝔪` of a number field `K`, the primes in a fixed ray class have Dirichlet density
`1 / #Cl_𝔪` (from `L(1, χ) ≠ 0` for the nontrivial ray class characters `χ`), and for a finite
Galois extension `L / K` the primes of `K` splitting completely in `L` have Dirichlet density
`1 / [L : K]`. For global fields in general, the Dirichlet density of a set of finite places is
defined with the residue field cardinalities `q_v`.

## Main definitions

* `NumberField.splitsCompletelySet`: the primes of `K` splitting completely in `L`.
* `IsGlobalField.FinitePlace.HasDirichletDensity`: Dirichlet density of a set of finite places
  of a global field.

## Main statements

* `NumberField.hasDirichletDensity_rayClass`: primes in a ray class have density `1 / #Cl_𝔪`.
* `NumberField.hasDirichletDensity_splitsCompletely`: completely split primes have density
  `1 / [L : K]`.

## Implementation notes

This file formalises the nodes `thm:density-ray-classes`, `thm:density-split-primes` and
`def:global-dirichlet-density` (optional) of blueprint chapter `chap:analytic`, sequenced last:
no node of chapters 8–10 depends on it. Densities of sets of primes of a number field are
Mathlib's `NumberField.Set.HasDirichletDensity` (over `HeightOneSpectrum (𝓞 K)`). A prime splits
completely if every prime above it has ramification index and inertia degree `1` (Mathlib's
ideal-theoretic `Ideal.ramificationIdx`, `Ideal.inertiaDeg`, `rem:lean-conventions` item 9).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.2)

## Tags

Dirichlet density, ray class, completely split primes, Dirichlet's theorem
-/

@[expose] public noncomputable section

open Filter NumberField IsDedekindDomain
open scoped Topology

namespace NumberField

variable (K : Type) [Field K] [NumberField K]

/-- The primes of `K` that *split completely* in an extension `L`: every prime of `𝓞 L` above
them has ramification index `1` and inertia degree `1`. -/
-- blueprint: thm:density-split-primes
def splitsCompletelySet (L : Type) [Field L] [Algebra K L] : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | ∀ P : HeightOneSpectrum (𝓞 L), P.asIdeal.LiesOver 𝔭.asIdeal →
    P.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ P.asIdeal.inertiaDeg (𝓞 K) = 1}

variable {K}

/-- **Primes in ray classes.** The primes `𝔭 ∤ 𝔪_f` of `K` whose ray class is a given `c ∈ Cl_𝔪`
have Dirichlet density `1 / #Cl_𝔪` (generalised Dirichlet theorem). (Not in NSW; used for NSW
(9.1.2), (9.1.3).) -/
-- blueprint: thm:density-ray-classes
theorem hasDirichletDensity_rayClass (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    NumberField.Set.HasDirichletDensity
      {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 P.asIdeal = c}
      (1 / Nat.card (RayClassGroup 𝔪)) :=
  sorry

/-- **Completely split primes.** For `L / K` finite Galois, the primes of `K` splitting completely
in `L` have Dirichlet density `1 / [L : K]`. (NSW (9.1.2), remark:
`δ_Ω(S) = δ_k(S ∩ cs(Ω|k)) [Ω : k]`.) -/
-- blueprint: thm:density-split-primes
theorem hasDirichletDensity_splitsCompletely (L : Type) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    NumberField.Set.HasDirichletDensity (splitsCompletelySet K L) (1 / Module.finrank K L) :=
  sorry

end NumberField

namespace IsGlobalField.FinitePlace

variable {K : Type*} [Field K]

/-- A set `S` of finite places of a global field has **Dirichlet density** `δ` if
`∑_{v ∈ S} q_v^{-s} / ∑_v q_v^{-s} → δ` as `s → 1⁺`, where `q_v` is the cardinality of the residue
field of `v` and the denominator runs over all finite places. (NSW (9.1.2).) -/
-- blueprint: def:global-dirichlet-density
def HasDirichletDensity (S : Set (FinitePlace K)) (δ : ℝ) : Prop :=
  Tendsto (fun s : ℝ ↦
      (∑' v : S, (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s)) /
        ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s))
    (𝓝[>] 1) (𝓝 δ)

end IsGlobalField.FinitePlace
