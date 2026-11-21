/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.Continuation
public import GlobalClassFieldTheory.IdealTheoretic.ArtinMapIdeals

/-!
# Factorisation of Dedekind zeta functions and nonvanishing of `L(1, χ)`

For a finite abelian extension `L / K` of number fields and a modulus `𝔪` divisible by the
conductor `𝔣(L/K)`, Artin reciprocity for ideals factors the Dedekind zeta function of `L` as the
product of the `L`-series of the ray class characters of modulus `𝔪` that factor through
`Gal(L/K)`, up to the Euler factors at the primes dividing `𝔪_f`. Comparing the simple pole of
`ζ_L` at `s = 1` with this factorisation gives `L(1, χ) ≠ 0` for every nontrivial ray class
character `χ`.

## Main definitions

None: this file only states theorems.

## Main statements

* `NumberField.dedekindZeta_eq_prod_LSeries`: `ζ_L(s) = ∏_{𝔓 ∣ 𝔪_f} (1 - N𝔓^{-s})⁻¹ ∏_χ L(s, χ)`
  for `Re s > 1`.
* `NumberField.RayClassCharacter.LSeries_one_ne_zero`: `L(s, χ)` tends to a nonzero limit as
  `s → 1⁺` for `χ ≠ 1`.

## Implementation notes

This file formalises the nodes `thm:zeta-factorisation` and `thm:hecke-l-nonvanishing`
(RESEARCH-LEVEL) of blueprint chapter `chap:analytic`, sequenced last: no node of chapters 8–10
depends on it. The characters `χ` in the factorisation are those of `Cl_𝔪` whose kernel contains
the kernel of `NumberField.artinMapIdeal`, i.e. the characters of `Gal(L/K)`; the blueprint's
"up to finitely many Euler factors" is made exact: the Euler factors of `ζ_L` at the primes of
`𝓞 L` over the primes dividing `𝔪_f` are written out, since `L(s, χ)` sums over the ideals prime
to `𝔪_f` only. `L(1, χ)` is stated as the nonzero limit of `L(s, χ)` as `s → 1⁺` (the series does
not converge at `s = 1`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.2), (9.1.3)
  (statements only; the analytic theory is not in NSW)

## Tags

Dedekind zeta function, `L`-series, Artin reciprocity, nonvanishing, ray class character
-/

@[expose] public noncomputable section

open Filter NumberField IsDedekindDomain
open scoped Topology

namespace NumberField

variable {K : Type} [Field K] [NumberField K]

/-- **Factorisation of `ζ_L`.** For `L / K` finite abelian and a modulus `𝔪` divisible by the
conductor `𝔣(L/K)`, for `Re s > 1`:
`ζ_L(s) = ∏_{𝔓 ∣ 𝔪_f} (1 - N𝔓^{-s})⁻¹ · ∏_χ L(s, χ)`, the first product over the primes `𝔓` of
`𝓞 L` above the primes dividing `𝔪_f`, the second over the ray class characters `χ` of modulus `𝔪`
trivial on the kernel of the Artin map on ideals. (Not in NSW; from NSW (8.1.23) via
`thm:artin-reciprocity-ideals`.) -/
-- blueprint: thm:zeta-factorisation
theorem dedekindZeta_eq_prod_LSeries (𝔪 : Modulus K) (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (h : (conductor K L).finite ∣ 𝔪.finite ∧ (conductor K L).infinite ⊆ 𝔪.infinite) (s : ℂ)
    (hs : 1 < s.re) :
    dedekindZeta L s =
      (∏ᶠ (P : HeightOneSpectrum (𝓞 L)) (_ : P.asIdeal.under (𝓞 K) ∣ 𝔪.finite),
          (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹) *
        ∏ᶠ (χ : RayClassCharacter 𝔪) (_ : (artinMapIdeal 𝔪 L h).ker ≤ χ.ker), χ.LSeries s :=
  sorry

/-- **Nonvanishing at `s = 1`.** For a nontrivial ray class character `χ`, `L(s, χ)` tends to a
nonzero limit `L(1, χ)` as `s → 1⁺` (from the simple pole of `ζ_L` for the class field `L` of
`ker χ` and the factorisation `dedekindZeta_eq_prod_LSeries`). (Not in NSW; used for NSW (9.1.2),
(9.1.3).) -/
-- blueprint: thm:hecke-l-nonvanishing
theorem RayClassCharacter.LSeries_one_ne_zero {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    (hχ : χ ≠ 1) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s : ℝ ↦ χ.LSeries s) (𝓝[>] 1) (𝓝 c) :=
  sorry

end NumberField
