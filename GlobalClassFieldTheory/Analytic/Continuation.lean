/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.RayClassCharacter

/-!
# Partial zeta functions and the continuation of ray class `L`-series

For a modulus `𝔪` of a number field `K` and a ray class `c ∈ Cl_𝔪`, the partial zeta function
`ζ(s, c) = ∑_{𝔞 ∈ c} N𝔞^{-s}` (over the nonzero integral ideals prime to `𝔪_f` in the class `c`)
has a simple pole at `s = 1` whose residue does not depend on `c`. Consequently, for a nontrivial
ray class character `χ`, `L(s, χ) = ∑_c χ(c) ζ(s, c)` extends holomorphically to a neighbourhood
of the closed half-plane `Re s ≥ 1`.

## Main definitions

* `NumberField.partialZeta`: the partial zeta function `ζ(s, c)` of a ray class.

## Main statements

* `NumberField.partialZeta_residue`: `(s - 1) ζ(s, c) → κ_K φ(𝔪_f) / (N𝔪_f · #Cl_𝔪)` as
  `s → 1⁺`, where `κ_K` is the residue of the Dedekind zeta function.
* `NumberField.RayClassCharacter.LSeries_differentiableAt_of_ne_one`: for `χ ≠ 1`, `L(s, χ)`
  extends holomorphically to a neighbourhood of `Re s ≥ 1`.

## Implementation notes

This file formalises the node `thm:hecke-l-continuation` of blueprint chapter `chap:analytic`
(RESEARCH-LEVEL, sequenced last: no node of chapters 8–10 depends on it). The residue is that of
`ζ_K(s) ∏_{𝔭 ∣ 𝔪_f} (1 - N𝔭^{-s}) = ∑_c ζ(s, c)`, namely `κ_K φ(𝔪_f) / N𝔪_f`, shared equally by
the `#Cl_𝔪` classes (lattice-point counting in each ray class, as for Mathlib's
`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`). Deviation from the blueprint's first
formulation: the factor `φ(𝔪_f) / N𝔪_f` (the Euler factors at the primes dividing `𝔪_f`, which
`ζ(s, c)` omits) is part of the residue; for `K = ℚ`, `𝔪 = m∞` the residue is `1/m`, not
`1/φ(m)`. Holomorphy near the boundary line is stated as differentiability on a neighbourhood
of every point `s` with `Re s ≥ 1`, for a function agreeing with `L(s, χ)` on `Re s > 1`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.2), (9.1.3)
  (statements only; the analytic theory is not in NSW)

## Tags

partial zeta function, ray class, `L`-series, analytic continuation, residue
-/

@[expose] public noncomputable section

open Filter NumberField IsDedekindDomain
open scoped Topology

namespace NumberField

variable {K : Type} [Field K] [NumberField K]

/-- The **partial zeta function** `ζ(s, c) = ∑_{𝔞 ∈ c} N𝔞^{-s}` of a ray class `c ∈ Cl_𝔪`: the sum
over the nonzero integral ideals `𝔞` prime to `𝔪_f` whose ray class is `c` (a junk value `0`
where the series does not converge). -/
-- blueprint: thm:hecke-l-continuation
def partialZeta (𝔪 : Modulus K) (c : RayClassGroup 𝔪) (s : ℂ) : ℂ :=
  ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 I = c},
    (Ideal.absNorm I.val : ℂ) ^ (-s)

/-- **Residues of partial zeta functions.** `ζ(s, c)` has a simple pole at `s = 1` with residue
`κ_K · φ(𝔪_f) / (N𝔪_f · #Cl_𝔪)`, independent of the class `c`: here `κ_K` is the residue of the
Dedekind zeta function (`NumberField.dedekindZeta_residue`, the class number formula) and
`φ(𝔪_f) = #(𝓞 K / 𝔪_f)ˣ`. (Not in NSW; used for NSW (9.1.2), (9.1.3).) -/
-- blueprint: thm:hecke-l-continuation
theorem partialZeta_residue (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    Tendsto (fun s : ℝ ↦ (s - 1) * partialZeta 𝔪 c s) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K * Nat.card (𝓞 K ⧸ 𝔪.finite)ˣ /
        (Ideal.absNorm 𝔪.finite * Nat.card (RayClassGroup 𝔪)))) :=
  sorry

/-- **Continuation of `L(s, χ)`.** For a nontrivial ray class character `χ`, the `L`-series
`L(s, χ)` extends holomorphically to a neighbourhood of the closed half-plane `Re s ≥ 1`: some
`F : ℂ → ℂ` agreeing with `L(s, χ)` on `Re s > 1` is complex-differentiable on a neighbourhood of
every point `s` with `Re s ≥ 1` (`L(s, χ) = ∑_c χ(c) ζ(s, c)`, and the poles of the `ζ(s, c)` cancel
since `∑_c χ(c) = 0`). (Not in NSW; used for NSW (9.1.2), (9.1.3).) -/
-- blueprint: thm:hecke-l-continuation
theorem RayClassCharacter.LSeries_differentiableAt_of_ne_one {𝔪 : Modulus K}
    (χ : RayClassCharacter 𝔪) (hχ : χ ≠ 1) :
    ∃ F : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → ∀ᶠ z in 𝓝 s, DifferentiableAt ℂ F z) ∧
      ∀ s : ℂ, 1 < s.re → F s = χ.LSeries s :=
  sorry

end NumberField
