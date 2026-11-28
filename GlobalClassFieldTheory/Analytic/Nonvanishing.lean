/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.Continuation
public import GlobalClassFieldTheory.IdealTheoretic.ArtinMapIdeals
public import GlobalClassFieldTheory.IdealTheoretic.HilbertClassField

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
  for `Re s > 1`. On the way:
  * `NumberField.dedekindZeta_eq_tsum_absNorm_cpow_neg`,
    `NumberField.dedekindZeta_eulerProduct_hasProd`: `ζ_K(s) = ∑_𝔞 N𝔞^{-s} = ∏_𝔭 (1 - N𝔭^{-s})⁻¹`
    for `Re s > 1`;
  * `NumberField.orderOf_artinMapIdeal_ofIdeal`, `NumberField.absNorm_eq_pow_orderOf_artinMapIdeal`,
    `NumberField.natCard_under_mul_orderOf_artinMapIdeal`: the decomposition of a prime `𝔭 ∤ 𝔪_f`
    in `L` (`g` primes of norm `N𝔭 ^ f`, `f g = [L : K]`, `f` the order of the Artin symbol of
    `𝔭`);
  * `NumberField.finprod_under_eq_finprod_monoidHom`: the Euler factors of `ζ_L` above `𝔭 ∤ 𝔪_f`
    are those of the `L(s, χ)` at `𝔭`;
  * `CommGroup.finprod_one_sub_apply_mul`: `∏_{ψ ∈ Â} (1 - ψ(τ) X) = (1 - X ^ d) ^ (#A / d)` for a
    finite abelian group `A` and `τ ∈ A` of order `d`;
  * `IsPrimitiveRoot.prod_nthRootsFinset_one_sub_mul`: `∏_{η ^ n = 1} (1 - η X) = 1 - X ^ n`;
  * `HasProd.finprod_fiberwise`: regrouping an unconditional product along a map with finite
    fibres; `MonoidHom.finprod_ker_le_ker_eq_finprod_comp`: the characters trivial on the kernel
    of a surjection are those of its target;
  * `IsDedekindDomain.HeightOneSpectrum.finite_setOf_under_eq`: finitely many primes lie over a
    given one.
* `NumberField.RayClassCharacter.LSeries_one_ne_zero`: `L(s, χ)` tends to a nonzero limit as
  `s → 1⁺` for `χ ≠ 1`. On the way:
  * `NumberField.RayClassCharacter.exists_tendsto_LSeries_nhdsGT_one`: for `χ ≠ 1`, `L(s, χ)` has a
    limit as `s → 1⁺`;
  * `NumberField.RayClassCharacter.tendsto_sub_one_mul_LSeries_one_nhdsGT`: `L(s, 1)` has a simple
    pole at `s = 1`, with residue `κ_K φ(𝔪_f) / N𝔪_f`;
  * `NumberField.continuousAt_finprod_one_sub_absNorm_cpow_neg_inv`: finitely many Euler factors
    `∏_{𝔭 ∈ S} (1 - N𝔭^{-s})⁻¹` are continuous on `Re s > 0`;
  * `NumberField.artinMapIdeal_injective_of_range_norm_le`: the Artin map on ideals of a class
    field of `C_K^𝔪` is injective.

## Implementation notes

This file formalises the nodes `thm:zeta-factorisation` and `thm:hecke-l-nonvanishing`
(RESEARCH-LEVEL) of blueprint chapter `chap:analytic`, sequenced last: no node of chapters 8–10
depends on it. The characters `χ` in the factorisation are those of `Cl_𝔪` whose kernel contains
the kernel of `NumberField.artinMapIdeal`, i.e. the characters of `Gal(L/K)`; the blueprint's
"up to finitely many Euler factors" is made exact: the Euler factors of `ζ_L` at the primes of
`𝓞 L` over the primes dividing `𝔪_f` are written out, since `L(s, χ)` sums over the ideals prime
to `𝔪_f` only. `L(1, χ)` is stated as the nonzero limit of `L(s, χ)` as `s → 1⁺` (the series does
not converge at `s = 1`).

The factorisation compares Euler products prime by prime. `ζ_L(s) = ∑_𝔄 N𝔄^{-s}` (grouping the
ideals by their norm, `HasSum.tsum_fiberwise`) is the Euler product
`∏_𝔓 (1 - N𝔓^{-s})⁻¹` (`IsDedekindDomain.eulerProduct_completely_multiplicative_hasProd`), which
we regroup over the primes `𝔭` of `𝓞 K` below (`HasProd.finprod_fiberwise`). At `𝔭 ∣ 𝔪_f` the
factors are the missing ones. At `𝔭 ∤ 𝔪_f`, `𝔭` is unramified in `L`
(`Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm`) and its Artin symbol `τ` is the
Frobenius `Frob_w` of any place `w ∣ 𝔭` (`artinMapIdeal_prime_eq_frobenius`), which generates the
decomposition group (`FinitePlace.zpowers_frobenius`): its order `f` is the local degree
`[L_w : K_𝔭] = f(w|𝔭)` (`FinitePlace.card_decompositionGroup`), so each of the `g = [L : K] / f`
primes `𝔓 ∣ 𝔭` (`FinitePlace.sum_finrank_completion_of_isSeparable`) has norm
`N𝔓 = N(N_{L/K} 𝔓) = N𝔭 ^ f` (`relNorm_eq_pow_inertiaDeg_completion`). On the other side, the
characters `χ` of `Cl_𝔪` trivial on `ker (artinMapIdeal)` are the `ψ ∘ artinMapIdeal`, `ψ` a
character of `Gal(L/K)ᵃᵇ ≅ Gal(L/K)` (`MonoidHom.liftOfSurjective`, `artinMapIdeal_surjective`), and
`χ(𝔭) = ψ(τ)`; the values `ψ(τ)` run over the `f`-th roots of unity, each `[L : K] / f` times
(`CommGroup.finprod_one_sub_apply_mul`, from Mathlib's duality of finite abelian groups), so that
`∏_χ (1 - χ(𝔭) N𝔭^{-s}) = (1 - N𝔭^{-fs}) ^ g = ∏_{𝔓 ∣ 𝔭} (1 - N𝔓^{-s})`. The product of the Euler
products of the `L(s, χ)` (`RayClassCharacter.LSeries_eulerProduct`, finitely many `χ`) and of the
missing factors then has the same limit as the regrouped Euler product of `ζ_L`.

The nonvanishing applies the factorisation to the ray class field `L` of `𝔪`, the class field of
`C_K^𝔪` given by the existence theorem (`IsGlobalField.IdeleClassGroup.exists_range_norm_eq`, as
for the Hilbert class field): `𝔣(L/K) ∣ 𝔪` (`congruenceSubgroup_conductor_le_range_norm`) and the
Artin map on ideals `Cl_𝔪 → Gal(L/K)ᵃᵇ` is injective, `N_{L/K} C_L` being `C_K^𝔪`
(`artinMapIdeal_injective_of_range_norm_le`), so every character of `Cl_𝔪` is trivial on its
kernel and `ζ_L(s) = E(s) ∏_ψ L(s, ψ)` over all the characters `ψ` of `Cl_𝔪`, with `E(s)` the
finitely many missing Euler factors, continuous at `s = 1`
(`continuousAt_finprod_one_sub_absNorm_cpow_neg_inv`). As `s → 1⁺`, `(s - 1) ζ_L(s)` tends to the
residue `κ_L ≠ 0` (Mathlib's class number formula `tendsto_sub_one_mul_dedekindZeta_nhdsGT`),
`(s - 1) L(s, 1)` to `κ_K φ(𝔪_f) / N𝔪_f` (`partialZeta_residue`, summed over the `#Cl_𝔪` ray
classes), and `L(s, ψ)` for `ψ ≠ 1` to the value at `1` of its continuation
(`RayClassCharacter.LSeries_differentiableAt_of_ne_one`). If that limit were `0` for `ψ = χ`, the
product `(s - 1) ζ_L(s) = E(s) · (s - 1) L(s, 1) · ∏_{ψ ≠ 1} L(s, ψ)` would tend to `0`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.2), (9.1.3)
  (statements only; the analytic theory is not in NSW)

## Tags

Dedekind zeta function, `L`-series, Artin reciprocity, nonvanishing, ray class character
-/

@[expose] public noncomputable section

open Filter NumberField IsDedekindDomain
open scoped Topology

/-! ### Products over characters and regrouped products -/

/-- **Regrouping a product along finite fibres.** If `∏_b f b` converges unconditionally to `a`
and the fibres of `g : β → γ` are finite, then `∏_c ∏_{g b = c} f b` converges unconditionally to
`a` (the analogue of `HasProd.tprod_fiberwise`, which needs a complete group; here each inner
product is finite, so `HasProd.sigma` applies in any regular commutative topological monoid).
(Not in NSW.) -/
-- blueprint: thm:zeta-factorisation
theorem HasProd.finprod_fiberwise {α β γ : Type*} [CommMonoid α] [TopologicalSpace α]
    [ContinuousMul α] [RegularSpace α] {f : β → α} {a : α} (hf : HasProd f a) (g : β → γ)
    (hg : ∀ c, (g ⁻¹' {c}).Finite) :
    HasProd (fun c ↦ ∏ᶠ (b) (_ : g b = c), f b) a := by
  refine ((Equiv.sigmaFiberEquiv g).hasProd_iff.mpr hf).sigma fun c ↦ ?_
  have : Finite {b // g b = c} := (hg c).to_subtype
  let := Fintype.ofFinite {b // g b = c}
  rw [← finprod_subtype_eq_finprod_cond, finprod_eq_prod_of_fintype]
  exact hasProd_fintype _

/-- For a surjective homomorphism `f : G →* H`, the homomorphisms `χ : G →* M` trivial on `ker f`
are the `ψ ∘ f`, `ψ : H →* M`, each once (`MonoidHom.liftOfSurjective`); so a product over the
former is a product over the latter. (Not in NSW.) -/
-- blueprint: thm:zeta-factorisation
theorem MonoidHom.finprod_ker_le_ker_eq_finprod_comp {G H M N : Type*} [Group G] [Group H]
    [Group M] [CommMonoid N] (f : G →* H) (hf : Function.Surjective f) (F : (G →* M) → N) :
    ∏ᶠ (χ : G →* M) (_ : f.ker ≤ χ.ker), F χ = ∏ᶠ ψ : H →* M, F (ψ.comp f) := by
  rw [← finprod_subtype_eq_finprod_cond]
  exact (finprod_comp_equiv (f.liftOfSurjective hf).symm (f := fun χ ↦ F χ.val)).symm

open Polynomial in
/-- `∏_{η ^ n = 1} (1 - η X) = 1 - X ^ n` in a field with a primitive `n`-th root of unity: for
`X ≠ 0`, the evaluation at `X⁻¹` of `Y ^ n - 1 = ∏_{η ^ n = 1} (Y - η)`
(`Polynomial.X_pow_sub_one_eq_prod`), multiplied by `X ^ n`. (Not in NSW.) -/
-- blueprint: thm:zeta-factorisation
theorem IsPrimitiveRoot.prod_nthRootsFinset_one_sub_mul {F : Type*} [Field F] {ζ : F} {n : ℕ}
    (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (X : F) :
    ∏ η ∈ nthRootsFinset n (1 : F), (1 - η * X) = 1 - X ^ n := by
  rcases eq_or_ne X 0 with rfl | hX
  · simp [zero_pow hn.ne']
  have h := congrArg (eval X⁻¹) (X_pow_sub_one_eq_prod hn hζ)
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at h
  calc ∏ η ∈ nthRootsFinset n (1 : F), (1 - η * X)
      = ∏ η ∈ nthRootsFinset n (1 : F), (X * (X⁻¹ - η)) :=
        Finset.prod_congr rfl fun η _ ↦ by field_simp
    _ = X ^ n * (X⁻¹ ^ n - 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hζ.card_nthRootsFinset, h]
    _ = 1 - X ^ n := by
        rw [mul_sub, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hX), mul_one]

open Polynomial in
/-- **The characters of a finite abelian group at an element.** For a finite commutative group
`A` and `τ ∈ A` of order `d`, `∏_{ψ : A →* ℂˣ} (1 - ψ(τ) X) = (1 - X ^ d) ^ (#A / d)`. The values
`ψ(τ)` are `d`-th roots of unity; `ψ ↦ ψ(τ)` is a homomorphism whose kernel, the characters trivial
on `⟨τ⟩`, has `#(A / ⟨τ⟩) = #A / d` elements (Mathlib's `CommGroup.card_domRestrictHom_ker`), so
each of its nonempty fibres has `#A / d` elements, and there are
`#Â / (#A / d) = d` of them (`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`): every `d`-th
root of unity is a value (`IsPrimitiveRoot.card_nthRootsFinset`), and
`∏_{η ^ d = 1} (1 - η X) = 1 - X ^ d` (`IsPrimitiveRoot.prod_nthRootsFinset_one_sub_mul`). (Not in
NSW; the character-theoretic half of the factorisation of `ζ_L`.) -/
-- blueprint: thm:zeta-factorisation
theorem CommGroup.finprod_one_sub_apply_mul {A : Type*} [CommGroup A] [Finite A] (τ : A)
    (X : ℂ) :
    ∏ᶠ ψ : A →* ℂˣ, (1 - (ψ τ : ℂ) * X) = (1 - X ^ orderOf τ) ^ (Nat.card A / orderOf τ) := by
  classical
  have : NeZero (Monoid.exponent A) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let := Fintype.ofFinite (A →* ℂˣ)
  have hd : 0 < orderOf τ := orderOf_pos τ
  -- `ψ τ = 1` iff `ψ` is trivial on `⟨τ⟩`
  have hker (ψ : A →* ℂˣ) :
      ψ τ = 1 ↔ ψ ∈ (MonoidHom.domRestrictHom (Subgroup.zpowers τ) ℂˣ).ker := by
    rw [MonoidHom.mem_ker, MonoidHom.domRestrictHom_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext ⟨x, hx⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
      simp [h]
    · simpa using DFunLike.congr_fun h ⟨τ, Subgroup.mem_zpowers τ⟩
  -- so `#{ψ | ψ τ = 1} = #(A ⧸ ⟨τ⟩) = #A / d`
  have hcard1 : (Finset.univ.filter fun ψ : A →* ℂˣ ↦ (ψ τ : ℂ) = 1).card =
      Nat.card A / orderOf τ := by
    have h1 := CommGroup.card_domRestrictHom_ker ℂ (Subgroup.zpowers τ)
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers τ)
    rw [Nat.card_zpowers] at h2
    rw [h2, Nat.mul_div_cancel _ hd, ← h1, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun ψ ↦ ?_)
    rw [Finset.mem_filter, ← hker, Units.val_eq_one]
    simp
  -- every nonempty fibre of `ψ ↦ ψ τ` has `#A / d` elements
  set ev : (A →* ℂˣ) →* ℂˣ := MonoidHom.eval τ
  have hfib (ζ : ℂ) (hζ : ζ ∈ Finset.univ.image fun ψ : A →* ℂˣ ↦ (ψ τ : ℂ)) :
      (Finset.univ.filter fun ψ : A →* ℂˣ ↦ (ψ τ : ℂ) = ζ).card = Nat.card A / orderOf τ := by
    obtain ⟨ψ₀, -, rfl⟩ := Finset.mem_image.1 hζ
    rw [← hcard1]
    have hev (ψ : A →* ℂˣ) : ev ψ = ψ τ := rfl
    have e1 : (Finset.univ.filter fun ψ : A →* ℂˣ ↦ (ψ τ : ℂ) = ψ₀ τ) =
        Finset.univ.filter fun ψ ↦ ev ψ = ev ψ₀ :=
      Finset.filter_congr fun ψ _ ↦ by rw [hev, hev, Units.val_inj]
    have e2 : (Finset.univ.filter fun ψ : A →* ℂˣ ↦ (ψ τ : ℂ) = 1) =
        Finset.univ.filter fun ψ ↦ ev ψ = ev 1 :=
      Finset.filter_congr fun ψ _ ↦ by rw [hev, hev, Units.val_eq_one, MonoidHom.one_apply]
    rw [e1, e2]
    exact MonoidHom.card_fiber_eq_of_mem_range ev ⟨ψ₀, rfl⟩ ⟨1, rfl⟩
  -- the values `ψ τ` are the `d`-th roots of unity: they are `d`-th roots of unity, and there
  -- are `#A / (#A / d) = d` of them
  have hprim := Complex.isPrimitiveRoot_exp _ hd.ne'
  have himage : (Finset.univ.image fun ψ : A →* ℂˣ ↦ (ψ τ : ℂ)) =
      nthRootsFinset (orderOf τ) (1 : ℂ) := by
    have hsub : (Finset.univ.image fun ψ : A →* ℂˣ ↦ (ψ τ : ℂ)) ⊆
        nthRootsFinset (orderOf τ) (1 : ℂ) := by
      intro ζ hζ
      obtain ⟨ψ, -, rfl⟩ := Finset.mem_image.1 hζ
      rw [mem_nthRootsFinset hd, ← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one,
        map_one, Units.val_one]
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hprim.card_nthRootsFinset]
    have hsum := Finset.card_eq_sum_card_image (fun ψ : A →* ℂˣ ↦ (ψ τ : ℂ)) Finset.univ
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity] at hsum
    have hdvd := orderOf_dvd_natCard τ
    have hpos : 0 < Nat.card A / orderOf τ :=
      Nat.div_pos (Nat.le_of_dvd Nat.card_pos hdvd) hd
    refine le_of_eq (Nat.eq_of_mul_eq_mul_right hpos ?_)
    rw [← hsum, Nat.mul_div_cancel' hdvd]
  have hprod := Finset.prod_comp (s := Finset.univ) (fun ζ ↦ 1 - ζ * X)
    (fun ψ : A →* ℂˣ ↦ (ψ τ : ℂ))
  rw [finprod_eq_prod_of_fintype, hprod, Finset.prod_congr rfl fun ζ hζ ↦ by rw [hfib ζ hζ],
    Finset.prod_pow, himage, hprim.prod_nthRootsFinset_one_sub_mul hd]

/-- For a finite extension `B / A` of Dedekind domains (`B` torsion-free and integral over `A`),
finitely many height-one primes of `B` lie over a given height-one prime `P` of `A`
(`IsDedekindDomain.primesOver_finite`). (Not in NSW; standard.) -/
-- blueprint: thm:zeta-factorisation
theorem IsDedekindDomain.HeightOneSpectrum.finite_setOf_under_eq {A B : Type*} [CommRing A]
    [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Algebra.IsIntegral A B] (P : HeightOneSpectrum A) :
    {Q : HeightOneSpectrum B | Q.under A = P}.Finite := by
  have := P.isMaximal
  refine ((IsDedekindDomain.primesOver_finite P.asIdeal B).preimage
    fun Q _ Q' _ h ↦ HeightOneSpectrum.ext h).subset fun Q hQ ↦ ?_
  exact ⟨Q.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hQ).symm⟩⟩

namespace NumberField

variable {K : Type} [Field K] [NumberField K]

/-- For `Re s > 1`, `∑_𝔞 ‖N𝔞^{-s}‖ < ∞`, the sum over all ideals of `𝓞 K` (the zero ideal
contributing `0 ^ (-s) = 0`): `‖N𝔞^{-s}‖ = N𝔞^{-Re s}` and `summable_absNorm_rpow_neg`. (Not in NSW,
which has no chapter on `L`-series.) -/
-- blueprint: thm:zeta-factorisation
theorem summable_norm_absNorm_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 K) ↦ ‖(Ideal.absNorm I : ℂ) ^ (-s)‖) := by
  have hs0 : -s ≠ 0 := neg_ne_zero.2 fun h ↦ by norm_num [h] at hs
  refine (summable_absNorm_rpow_neg hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun I ↦ ?_
  rcases Nat.eq_zero_or_pos (Ideal.absNorm I) with h0 | hpos
  · rw [h0, Nat.cast_zero, Complex.zero_cpow hs0, norm_zero]
    positivity
  · rw [Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]

/-- `ζ_K(s) = ∑_𝔞 N𝔞^{-s}` for `Re s > 1`, the sum over all ideals of `𝓞 K` (the zero ideal
contributes `0 ^ (-s) = 0`): Mathlib's `dedekindZeta` is the `L`-series of `n ↦ #{𝔞 : N𝔞 = n}`, and
the absolutely convergent sum over the ideals (`summable_norm_absNorm_cpow_neg`) may be grouped by
the norm (`HasSum.tsum_fiberwise`). (Not in NSW, which has no chapter on `L`-series.) -/
-- blueprint: thm:zeta-factorisation
theorem dedekindZeta_eq_tsum_absNorm_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = ∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℂ) ^ (-s) := by
  have hs0 : -s ≠ 0 := neg_ne_zero.2 fun h ↦ by norm_num [h] at hs
  -- group the ideals by their norm: `#{N𝔞 = n}` terms `n ^ (-s)`
  have h := (summable_norm_absNorm_cpow_neg (K := K) hs).of_norm.hasSum.tsum_fiberwise
    (fun I ↦ Ideal.absNorm I)
  have hfib : (fun n : ℕ ↦ ∑' I : (fun I : Ideal (𝓞 K) ↦ Ideal.absNorm I) ⁻¹' {n},
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
      LSeries.term (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
    funext n
    have hc (I : (fun I : Ideal (𝓞 K) ↦ Ideal.absNorm I) ⁻¹' {n}) :
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := by
      have hI : Ideal.absNorm (I : Ideal (𝓞 K)) = n := I.property
      rw [hI]
    rw [tsum_congr hc, tsum_const, LSeries.term_def]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [ite_eq_left rfl, Nat.cast_zero, Complex.zero_cpow hs0, smul_zero]
    · rw [ite_eq_right hn, nsmul_eq_mul, Complex.cpow_neg, div_eq_mul_inv]
      rfl
  rw [hfib] at h
  exact h.tsum_eq

/-- **The Euler product of `ζ_K`**: `ζ_K(s) = ∏_𝔭 (1 - N𝔭^{-s})⁻¹` for `Re s > 1`, the product
over the height-one primes of `𝓞 K` converging unconditionally: `𝔞 ↦ N𝔞^{-s}` is completely
multiplicative and absolutely summable (`summable_norm_absNorm_cpow_neg`), so the Euler product over
the ideals of a Dedekind domain applies
(`IsDedekindDomain.eulerProduct_completely_multiplicative_hasProd`), and
`dedekindZeta_eq_tsum_absNorm_cpow_neg`. (Not in NSW, which has no chapter on `L`-series; the
analogue of Mathlib's `riemannZeta_eulerProduct_hasProd`.) -/
-- blueprint: thm:zeta-factorisation
theorem dedekindZeta_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P : HeightOneSpectrum (𝓞 K) ↦ (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹)
      (dedekindZeta K s) := by
  have hs0 : -s ≠ 0 := neg_ne_zero.2 fun h ↦ by norm_num [h] at hs
  -- `𝔞 ↦ N𝔞^{-s}` is completely multiplicative, and absolutely summable for `Re s > 1`
  let f : Ideal (𝓞 K) →*₀ ℂ :=
    { toFun I := (Ideal.absNorm I : ℂ) ^ (-s)
      map_zero' := by rw [map_zero, Nat.cast_zero, Complex.zero_cpow hs0]
      map_one' := by rw [map_one, Nat.cast_one, Complex.one_cpow]
      map_mul' I J := by rw [map_mul, Nat.cast_mul, Complex.natCast_mul_cpow] }
  have h := eulerProduct_completely_multiplicative_hasProd f (summable_norm_absNorm_cpow_neg hs)
  rw [dedekindZeta_eq_tsum_absNorm_cpow_neg hs]
  exact h

/-- **The Artin symbol of an unramified prime has order `f`.** For `L / K` abelian with
`𝔣(L/K) ∣ 𝔪`, a prime `𝔭 ∤ 𝔪_f` and a place `w` of `L` over `𝔭`, the order of the Artin symbol
`artinMapIdeal 𝔪 L h [𝔭]` is the local degree `[L_w : K_𝔭]`. The symbol is `Frob_w`
(`artinMapIdeal_prime_eq_frobenius`; `Gal(L/K) ≅ Gal(L/K)ᵃᵇ`, `Gal(L/K)` being abelian,
`Group.Abelianization.equivOfIsMulCommutative`), `𝔭` is unramified in `L`
(`Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm`),
so `Frob_w` generates the decomposition group `G_w` (`FinitePlace.zpowers_frobenius`), of order
`[L_w : K_𝔭]` (`FinitePlace.card_decompositionGroup`). (NSW VIII §1, recalled from algebraic number
theory: `G_𝔓` is cyclic of order `[K_𝔓 : k_𝔭]`, generated by `Frob_𝔓`, at an unramified `𝔓`.) -/
-- blueprint: thm:zeta-factorisation
theorem orderOf_artinMapIdeal_ofIdeal (𝔪 : Modulus K) (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (h : (conductor K L).finite ∣ 𝔪.finite ∧ (conductor K L).infinite ⊆ 𝔪.infinite)
    {P : HeightOneSpectrum (𝓞 K)} (hP : ¬ P.asIdeal ∣ 𝔪.finite) (w : IsGlobalField.FinitePlace L)
    (hw : w.comap K = P.toFinitePlace K) :
    orderOf (artinMapIdeal 𝔪 L h (RayClassGroup.ofIdeal 𝔪 P.asIdeal)) =
      Module.finrank (w.comap K).completion w.completion := by
  -- `P` is unramified in `L`
  have he : w.ramificationIdx K = 1 :=
    Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm L
      ((Modulus.congruenceSubgroup_le_of_dvd h.1 h.2).trans
        (congruenceSubgroup_conductor_le_range_norm K L).1) hP w hw
  -- `P` is prime to `𝔪_f`, and its Artin symbol is `Frob_w`
  have hcop : P.asIdeal ≠ ⊥ ∧ IsCoprime P.asIdeal 𝔪.finite := by
    rw [and_iff_right P.ne_bot, isCoprime_iff_forall_not_dvd 𝔪.finite_ne_bot]
    exact fun v hv hvP ↦
      hP ((P.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.dvd_iff_le.mp hvP)) ▸ hv)
  have key : artinMapIdeal 𝔪 L h (RayClassGroup.ofIdeal 𝔪 P.asIdeal) =
      Group.Abelianization.of (w.frobenius K) := by
    rw [RayClassGroup.ofIdeal_eq_mk 𝔪 hcop]
    exact artinMapIdeal_prime_eq_frobenius 𝔪 L h P hP _
      (Units.val_mk0 (by simpa using hcop.1)) w hw
  -- `Gal(L/K) ≅ Gal(L/K)ᵃᵇ`, `Gal(L/K)` being abelian
  have hord : orderOf (Group.Abelianization.of (w.frobenius K)) = orderOf (w.frobenius K) :=
    MulEquiv.orderOf_eq Group.Abelianization.equivOfIsMulCommutative (w.frobenius K)
  rw [key, hord, ← Nat.card_zpowers, IsGlobalField.FinitePlace.zpowers_frobenius K w he,
    IsGlobalField.FinitePlace.card_decompositionGroup K w]

/-- **The norm of a prime over an unramified prime.** For `L / K` abelian with `𝔣(L/K) ∣ 𝔪`, a
prime `𝔭 ∤ 𝔪_f` and a prime `𝔓` of `𝓞 L` over `𝔭`, `N𝔓 = N𝔭 ^ f`, `f` the order of the Artin
symbol of `𝔭`: `N𝔓 = N(N_{L/K} 𝔓)` (`Ideal.absNorm_relNorm`) and `N_{L/K} 𝔓 = 𝔭 ^ f(L_𝔓/K_𝔭)`
(`relNorm_eq_pow_inertiaDeg_completion`), with `f(L_𝔓/K_𝔭) = e f(L_𝔓/K_𝔭) = [L_𝔓 : K_𝔭]`
(`FinitePlace.ramificationIdx_mul_inertiaDeg`, `𝔭` being unramified), the order of the Artin symbol
(`orderOf_artinMapIdeal_ofIdeal`). (Not in NSW; standard.) -/
-- blueprint: thm:zeta-factorisation
theorem absNorm_eq_pow_orderOf_artinMapIdeal (𝔪 : Modulus K) (L : Type) [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (h : (conductor K L).finite ∣ 𝔪.finite ∧ (conductor K L).infinite ⊆ 𝔪.infinite)
    {P : HeightOneSpectrum (𝓞 K)} (hP : ¬ P.asIdeal ∣ 𝔪.finite) {Q : HeightOneSpectrum (𝓞 L)}
    (hQ : Q.under (𝓞 K) = P) :
    Ideal.absNorm Q.asIdeal = Ideal.absNorm P.asIdeal ^
      orderOf (artinMapIdeal 𝔪 L h (RayClassGroup.ofIdeal 𝔪 P.asIdeal)) := by
  set w := Q.toFinitePlace L
  have hw : w.comap K = P.toFinitePlace K :=
    (HeightOneSpectrum.comap_toFinitePlace K L Q).trans (congrArg _ hQ)
  -- `f(L_𝔓/K_𝔭) = [L_𝔓 : K_𝔭]`, `𝔭` being unramified in `L`
  have he : w.ramificationIdx K = 1 :=
    Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm L
      ((Modulus.congruenceSubgroup_le_of_dvd h.1 h.2).trans
        (congruenceSubgroup_conductor_le_range_norm K L).1) hP w hw
  have hf := IsGlobalField.FinitePlace.ramificationIdx_mul_inertiaDeg K w
  rw [he, one_mul, IsGlobalField.FinitePlace.inertiaDeg_eq_localField] at hf
  rw [orderOf_artinMapIdeal_ofIdeal 𝔪 L h hP w hw, ← hf,
    ← Ideal.absNorm_relNorm (𝓞 K) (𝓞 L) Q.asIdeal, relNorm_eq_pow_inertiaDeg_completion,
    map_pow, hQ]

/-- **The number of primes over an unramified prime.** For `L / K` abelian with `𝔣(L/K) ∣ 𝔪` and a
prime `𝔭 ∤ 𝔪_f`, `g f = [L : K]`, `g` the number of primes of `𝓞 L` over `𝔭` and `f` the order of
the Artin symbol of `𝔭`: the primes over `𝔭` are the finite places of `L` over `𝔭`
(`NumberField.finitePlaceEquiv`, `HeightOneSpectrum.comap_toFinitePlace`), and
`∑_{w ∣ 𝔭} [L_w : K_𝔭] = [L : K]` (`FinitePlace.sum_finrank_completion_of_isSeparable`), every term
being `f` (`orderOf_artinMapIdeal_ofIdeal`). (NSW VIII §1, recalled from algebraic number theory:
`∑_{𝔓 ∣ 𝔭} [K_𝔓 : k_𝔭] = [K : k]`.) -/
-- blueprint: thm:zeta-factorisation
theorem natCard_under_mul_orderOf_artinMapIdeal (𝔪 : Modulus K) (L : Type) [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (h : (conductor K L).finite ∣ 𝔪.finite ∧ (conductor K L).infinite ⊆ 𝔪.infinite)
    {P : HeightOneSpectrum (𝓞 K)} (hP : ¬ P.asIdeal ∣ 𝔪.finite) :
    Nat.card {Q : HeightOneSpectrum (𝓞 L) // Q.under (𝓞 K) = P} *
      orderOf (artinMapIdeal 𝔪 L h (RayClassGroup.ofIdeal 𝔪 P.asIdeal)) =
        Module.finrank K L := by
  set v := P.toFinitePlace K
  -- the primes of `𝓞 L` over `P` are the finite places of `L` over `v`
  have e : {Q : HeightOneSpectrum (𝓞 L) // Q.under (𝓞 K) = P} ≃
      {w : IsGlobalField.FinitePlace L // w.comap K = v} :=
    Equiv.subtypeEquiv (finitePlaceEquiv L) fun Q ↦ by
      rw [finitePlaceEquiv_apply, HeightOneSpectrum.comap_toFinitePlace (A := 𝓞 K) K L Q,
        (HeightOneSpectrum.toFinitePlace_injective K).eq_iff]
  -- `∑_{w ∣ v} [L_w : K_v] = [L : K]`, each term being the order of the Artin symbol
  have hsum := IsGlobalField.FinitePlace.sum_finrank_completion_of_isSeparable (L := L) v
  have : Finite {w : IsGlobalField.FinitePlace L // w.comap K = v} :=
    (IsGlobalField.FinitePlace.finite_comap_eq v).to_subtype
  let := Fintype.ofFinite {w : IsGlobalField.FinitePlace L // w.comap K = v}
  rw [← finsum_subtype_eq_finsum_cond (fun w : IsGlobalField.FinitePlace L ↦ w.comap K = v),
    finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun w _ ↦
      (orderOf_artinMapIdeal_ofIdeal 𝔪 L h hP w.val w.property).symm, Finset.sum_const,
    smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at hsum
  rw [Nat.card_congr e, hsum]

/-- **The Euler factors above an unramified prime.** For `L / K` abelian with `𝔣(L/K) ∣ 𝔪` and a
prime `𝔭 ∤ 𝔪_f`, `∏_{𝔓 ∣ 𝔭} (1 - N𝔓^{-s})⁻¹ = ∏_ψ (1 - ψ(τ) N𝔭^{-s})⁻¹`, the second product over
the characters `ψ` of `Gal(L/K)ᵃᵇ` and `τ` the Artin symbol of `𝔭`, of order `f`: the `g` primes
`𝔓 ∣ 𝔭` all have `N𝔓^{-s} = (N𝔭^{-s}) ^ f` (`absNorm_eq_pow_orderOf_artinMapIdeal`), with
`g = [L : K] / f = #Gal(L/K)ᵃᵇ / f` (`natCard_under_mul_orderOf_artinMapIdeal`), while
`∏_ψ (1 - ψ(τ) X) = (1 - X ^ f) ^ (#Gal(L/K)ᵃᵇ / f)` (`CommGroup.finprod_one_sub_apply_mul`).
(Not in NSW; the prime-by-prime comparison behind `dedekindZeta_eq_prod_LSeries`.) -/
-- blueprint: thm:zeta-factorisation
theorem finprod_under_eq_finprod_monoidHom (𝔪 : Modulus K) (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (h : (conductor K L).finite ∣ 𝔪.finite ∧ (conductor K L).infinite ⊆ 𝔪.infinite)
    {P : HeightOneSpectrum (𝓞 K)} (hP : ¬ P.asIdeal ∣ 𝔪.finite) (s : ℂ) :
    ∏ᶠ (Q : HeightOneSpectrum (𝓞 L)) (_ : Q.under (𝓞 K) = P),
        (1 - (Ideal.absNorm Q.asIdeal : ℂ) ^ (-s))⁻¹ =
      ∏ᶠ ψ : Group.Abelianization Gal(L/K) →* ℂˣ,
        (1 - (ψ (artinMapIdeal 𝔪 L h (RayClassGroup.ofIdeal 𝔪 P.asIdeal)) : ℂ) *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹ := by
  set τ := artinMapIdeal 𝔪 L h (RayClassGroup.ofIdeal 𝔪 P.asIdeal)
  set X := (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)
  -- `N(Q)^{-s} = X ^ f` for every prime `Q` of `𝓞 L` over `P`, `f` the order of `τ`
  have hQ (Q : HeightOneSpectrum (𝓞 L)) (hQ : Q.under (𝓞 K) = P) :
      (Ideal.absNorm Q.asIdeal : ℂ) ^ (-s) = X ^ orderOf τ := by
    rw [absNorm_eq_pow_orderOf_artinMapIdeal 𝔪 L h hP hQ, Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  -- there are `[L : K] / f = #Gal(L/K)ᵃᵇ / f` of them, `Gal(L/K)` being abelian
  have hA : Nat.card (Group.Abelianization Gal(L/K)) = Module.finrank K L := by
    rw [← Nat.card_congr Group.Abelianization.equivOfIsMulCommutative.toEquiv,
      IsGalois.card_aut_eq_finrank]
  have hcard := natCard_under_mul_orderOf_artinMapIdeal 𝔪 L h hP
  have hd : 0 < orderOf τ := orderOf_pos τ
  have : Finite {Q : HeightOneSpectrum (𝓞 L) // Q.under (𝓞 K) = P} :=
    (HeightOneSpectrum.finite_setOf_under_eq P).to_subtype
  let := Fintype.ofFinite {Q : HeightOneSpectrum (𝓞 L) // Q.under (𝓞 K) = P}
  rw [finprod_inv_distrib, CommGroup.finprod_one_sub_apply_mul, hA, ← hcard,
    Nat.mul_div_cancel _ hd, finprod_congr fun Q ↦ finprod_congr fun hQ' ↦ by rw [hQ Q hQ'],
    ← finprod_subtype_eq_finprod_cond, finprod_eq_prod_of_fintype, Finset.prod_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, inv_pow]

/-- **Factorisation of `ζ_L`.** For `L / K` finite abelian and a modulus `𝔪` divisible by the
conductor `𝔣(L/K)`, for `Re s > 1`:
`ζ_L(s) = ∏_{𝔓 ∣ 𝔪_f} (1 - N𝔓^{-s})⁻¹ · ∏_χ L(s, χ)`, the first product over the primes `𝔓` of
`𝓞 L` above the primes dividing `𝔪_f`, the second over the ray class characters `χ` of modulus `𝔪`
trivial on the kernel of the Artin map on ideals. (Not in NSW; from NSW (8.1.23) via
`thm:artin-reciprocity-ideals`.)

The Euler products are compared prime by prime: the Euler product of `ζ_L`
(`dedekindZeta_eulerProduct_hasProd`), regrouped over the primes `𝔭` of `𝓞 K`
(`HasProd.finprod_fiberwise`), has at `𝔭 ∣ 𝔪_f` the missing factors, and at `𝔭 ∤ 𝔪_f` the product
over the characters of the Euler factors of the `L(s, χ)` at `𝔭`
(`finprod_under_eq_finprod_monoidHom`). These are the factors of the product of the Euler products
of the finitely many `L(s, χ)` (`RayClassCharacter.LSeries_eulerProduct`), the `χ` being the
`ψ ∘ artinMapIdeal`, `ψ` a character of `Gal(L/K)ᵃᵇ` (`artinMapIdeal_surjective`,
`MonoidHom.finprod_ker_le_ker_eq_finprod_comp`). -/
-- blueprint: thm:zeta-factorisation
theorem dedekindZeta_eq_prod_LSeries (𝔪 : Modulus K) (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (h : (conductor K L).finite ∣ 𝔪.finite ∧ (conductor K L).infinite ⊆ 𝔪.infinite) (s : ℂ)
    (hs : 1 < s.re) :
    dedekindZeta L s =
      (∏ᶠ (P : HeightOneSpectrum (𝓞 L)) (_ : P.asIdeal.under (𝓞 K) ∣ 𝔪.finite),
          (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹) *
        ∏ᶠ (χ : RayClassCharacter 𝔪) (_ : (artinMapIdeal 𝔪 L h).ker ≤ χ.ker), χ.LSeries s := by
  classical
  set φ := artinMapIdeal 𝔪 L h
  let := Fintype.ofFinite (Group.Abelianization Gal(L/K) →* ℂˣ)
  -- the Euler factors of `ζ_L`, and the missing ones, at the primes of `𝓞 L` over `𝔪_f`
  set E : HeightOneSpectrum (𝓞 L) → ℂ := fun Q ↦ (1 - (Ideal.absNorm Q.asIdeal : ℂ) ^ (-s))⁻¹
  set G : HeightOneSpectrum (𝓞 L) → ℂ := fun Q ↦
    if (Q.under (𝓞 K)).asIdeal ∣ 𝔪.finite then E Q else 1
  -- the product over the characters of the Euler factors of the `L(s, χ)` at `P ∤ 𝔪_f`
  set F : HeightOneSpectrum (𝓞 K) → ℂ := fun P ↦
    ∏ ψ : Group.Abelianization Gal(L/K) →* ℂˣ,
      (1 - (ψ (φ (RayClassGroup.ofIdeal 𝔪 P.asIdeal)) : ℂ) * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹
  set H : HeightOneSpectrum (𝓞 K) → ℂ := fun P ↦ if P.asIdeal ∣ 𝔪.finite then 1 else F P
  have hfib := HeightOneSpectrum.finite_setOf_under_eq (A := 𝓞 K) (B := 𝓞 L)
  -- `ζ_L(s) = ∏_P ∏_{Q ∣ P} E Q`: the Euler product of `ζ_L`, regrouped over the primes of `𝓞 K`
  have hζ := (dedekindZeta_eulerProduct_hasProd (K := L) hs).finprod_fiberwise
    (fun Q ↦ Q.under (𝓞 K)) hfib
  -- `∏_Q G Q = ∏_P ∏_{Q ∣ P} G Q`, a finite product
  have hGfin : ((fun Q : HeightOneSpectrum (𝓞 L) ↦ Q.under (𝓞 K)) ⁻¹'
      {P | P.asIdeal ∣ 𝔪.finite}).Finite :=
    (Ideal.finite_factors (by rw [Ideal.zero_eq_bot]; exact 𝔪.finite_ne_bot)).preimage'
      fun P _ ↦ hfib P
  have hG : HasProd G (∏ᶠ Q, G Q) := by
    rw [finprod_eq_prod_of_mulSupport_subset G (s := hGfin.toFinset) fun Q hQ ↦ by
      by_contra hc
      exact hQ (ite_eq_right (by simpa using hc))]
    exact hasProd_prod_of_ne_finset_one fun Q hQ ↦ ite_eq_right (by simpa using hQ)
  have hG' := hG.finprod_fiberwise (fun Q ↦ Q.under (𝓞 K)) hfib
  -- `∏_ψ L(s, ψ ∘ φ) = ∏_{P ∤ 𝔪_f} F P`: the product of the Euler products of the `L(s, ψ ∘ φ)`
  have hH : HasProd H
      (∏ ψ : Group.Abelianization Gal(L/K) →* ℂˣ, RayClassCharacter.LSeries (ψ.comp φ) s) := by
    refine (hasProd_subtype_iff_of_mulSupport_subset (s := {P | ¬ P.asIdeal ∣ 𝔪.finite})
      fun P hP ↦ ?_).1 ?_
    · by_contra hc
      exact hP (ite_eq_left (not_not.1 hc))
    · have hHF : (H ∘ (↑) : {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite} → ℂ) =
          fun P ↦ F P.val := funext fun P ↦ ite_eq_right P.property
      rw [hHF]
      exact hasProd_prod fun ψ _ ↦ RayClassCharacter.LSeries_eulerProduct (ψ.comp φ) s hs
  -- prime by prime, `∏_{Q ∣ P} E Q = (∏_{Q ∣ P} G Q) H P`
  have hpt : (fun P : HeightOneSpectrum (𝓞 K) ↦
      (∏ᶠ (Q : HeightOneSpectrum (𝓞 L)) (_ : Q.under (𝓞 K) = P), G Q) * H P) =
      fun P ↦ ∏ᶠ (Q : HeightOneSpectrum (𝓞 L)) (_ : Q.under (𝓞 K) = P), E Q := by
    funext P
    by_cases hP : P.asIdeal ∣ 𝔪.finite
    · rw [show H P = 1 from ite_eq_left hP, mul_one]
      refine finprod_congr fun Q ↦ finprod_congr fun hQ ↦ ite_eq_left ?_
      rw [← hQ] at hP
      exact hP
    · have hG1 (Q : HeightOneSpectrum (𝓞 L)) (hQ : Q.under (𝓞 K) = P) : G Q = 1 :=
        ite_eq_right fun hQ' ↦ hP (hQ ▸ hQ')
      rw [show H P = F P from ite_eq_right hP,
        finprod_congr fun Q ↦ (finprod_congr (hG1 Q)).trans finprod_one, finprod_one, one_mul,
        finprod_under_eq_finprod_monoidHom 𝔪 L h hP s, finprod_eq_prod_of_fintype]
  have hGH := hG'.mul hH
  rw [hpt] at hGH
  rw [hζ.unique hGH, MonoidHom.finprod_ker_le_ker_eq_finprod_comp φ
    (artinMapIdeal_surjective 𝔪 L h) (fun χ : RayClassCharacter 𝔪 ↦ χ.LSeries s),
    finprod_eq_prod_of_fintype
      (fun ψ : Group.Abelianization Gal(L/K) →* ℂˣ ↦ RayClassCharacter.LSeries (ψ.comp φ) s)]
  congr 1
  exact finprod_congr fun Q ↦ (finprod_eq_if).symm

/-! ### Nonvanishing at `s = 1` -/

/-- **`L(s, χ)` has a limit at `s = 1` for `χ ≠ 1`.** The continuation `F` of `L(s, χ)`
(`RayClassCharacter.LSeries_differentiableAt_of_ne_one`) is complex-differentiable, hence
continuous, at `1`, and agrees with `L(s, χ)` for `s > 1`; so `L(s, χ) → F(1)` as `s → 1⁺`. (Not
in NSW.) -/
-- blueprint: thm:hecke-l-nonvanishing
theorem RayClassCharacter.exists_tendsto_LSeries_nhdsGT_one {𝔪 : Modulus K}
    (χ : RayClassCharacter 𝔪) (hχ : χ ≠ 1) :
    ∃ c : ℂ, Tendsto (fun s : ℝ ↦ χ.LSeries s) (𝓝[>] 1) (𝓝 c) := by
  obtain ⟨F, hdiff, hF⟩ := χ.LSeries_differentiableAt_of_ne_one hχ
  -- `F` is continuous at `1`
  have hcont : ContinuousAt F 1 :=
    (hdiff 1 (by rw [Complex.one_re])).self_of_nhds.continuousAt
  have h1 : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝 1) (𝓝 1) := by
    simpa using Complex.continuous_ofReal.tendsto 1
  refine ⟨F 1, ((hcont.tendsto.comp h1).mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  exact hF s (by rwa [Complex.ofReal_re])

/-- **The pole of `L(s, 1)`.** The `L`-series of the trivial ray class character of modulus `𝔪`
has a simple pole at `s = 1`: `(s - 1) L(s, 1) → κ_K φ(𝔪_f) / N𝔪_f` as `s → 1⁺`, where `κ_K` is
the residue of the Dedekind zeta function (`NumberField.dedekindZeta_residue`) and
`φ(𝔪_f) = #(𝓞 K / 𝔪_f)ˣ`. Indeed `L(s, 1) = ∑_c ζ(s, c)` for `s > 1`
(`RayClassCharacter.LSeries_eq_sum_partialZeta`), and each of the `#Cl_𝔪` partial zeta functions
has residue `κ_K φ(𝔪_f) / (N𝔪_f · #Cl_𝔪)` (`partialZeta_residue`). (Not in NSW.) -/
-- blueprint: thm:hecke-l-nonvanishing
theorem RayClassCharacter.tendsto_sub_one_mul_LSeries_one_nhdsGT (𝔪 : Modulus K) :
    Tendsto (fun s : ℝ ↦ (s - 1) * (1 : RayClassCharacter 𝔪).LSeries s) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K * Nat.card (𝓞 K ⧸ 𝔪.finite)ˣ / Ideal.absNorm 𝔪.finite)) := by
  have := RayClassGroup.finite 𝔪
  let := Fintype.ofFinite (RayClassGroup 𝔪)
  -- the sum of the `#Cl_𝔪` residues of the partial zeta functions
  have h := tendsto_finsetSum (Finset.univ : Finset (RayClassGroup 𝔪))
    fun c _ ↦ partialZeta_residue 𝔪 c
  have hcard : (Nat.card (RayClassGroup 𝔪) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
    mul_comm (Ideal.absNorm 𝔪.finite : ℂ), ← div_div, mul_div_assoc', mul_div_cancel₀ _ hcard] at h
  -- `(s - 1) L(s, 1) = ∑_c (s - 1) ζ(s, c)` for `s > 1`
  refine h.congr' (eventually_nhdsWithin_of_forall fun s (hs : 1 < s) ↦ ?_)
  beta_reduce
  rw [RayClassCharacter.LSeries_eq_sum_partialZeta 1 (by rwa [Complex.ofReal_re]), Finset.mul_sum]
  simp

/-- **Finitely many Euler factors are continuous.** For finitely many height-one primes `𝔭` of
`𝓞 K` (those satisfying a predicate `p`), `z ↦ ∏_{p 𝔭} (1 - N𝔭^{-z})⁻¹` is continuous at every
`s` with `Re s > 0`: each factor is, since `N𝔭 ≥ 2` gives `‖N𝔭^{-s}‖ = N𝔭^{-Re s} < 1`. (Not in
NSW.) -/
-- blueprint: thm:hecke-l-nonvanishing
theorem continuousAt_finprod_one_sub_absNorm_cpow_neg_inv {p : HeightOneSpectrum (𝓞 K) → Prop}
    (hp : {P | p P}.Finite) {s : ℂ} (hs : 0 < s.re) :
    ContinuousAt (fun z : ℂ ↦ ∏ᶠ (P : HeightOneSpectrum (𝓞 K)) (_ : p P),
      (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))⁻¹) s := by
  have h : (fun z : ℂ ↦ ∏ᶠ (P : HeightOneSpectrum (𝓞 K)) (_ : p P),
      (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))⁻¹) =
      fun z ↦ ∏ P ∈ hp.toFinset, (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))⁻¹ :=
    funext fun z ↦ finprod_mem_eq_finite_toFinset_prod _ hp
  rw [h]
  refine tendsto_finsetProd _ fun P _ ↦ ?_
  -- `N𝔭 ≥ 2`
  have hN : 1 < Ideal.absNorm P.asIdeal :=
    Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot,
      Ideal.absNorm_eq_one_iff.not.mpr P.isPrime.ne_top⟩
  have hN0 : (Ideal.absNorm P.asIdeal : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ContinuousAt.inv₀ ?_ ?_
  · exact (continuous_const.sub (continuous_neg.const_cpow (Or.inl hN0))).continuousAt
  · -- `‖N𝔭^{-s}‖ = N𝔭^{-Re s} < 1`
    rw [sub_ne_zero]
    intro h1
    have h2 := congrArg norm h1
    rw [norm_one, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re] at h2
    have h3 := Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hN) (neg_neg_of_pos hs)
    linarith

/-- **The Artin map on ideals of a class field of `C_K^𝔪` is injective.** For `L / K` abelian with
`𝔣(L/K) ∣ 𝔪` and `N_{L/K} C_L ≤ C_K^𝔪`, `artinMapIdeal : Cl_𝔪 → Gal(L/K)ᵃᵇ` is injective: it is
the composite of the isomorphisms `Cl_𝔪 ≅ C_K / C_K^𝔪` and `C_K / N_{L/K} C_L ≅ Gal(L/K)ᵃᵇ` (finite
reciprocity, NSW (8.1.23)) with the projection `C_K / C_K^𝔪 → C_K / N_{L/K} C_L`, one-to-one as
`C_K^𝔪 = N_{L/K} C_L`. (Not in NSW; the argument of `artinMapIdeal_hilbertClassField_bijective`
for any modulus.) -/
-- blueprint: thm:hecke-l-nonvanishing
theorem artinMapIdeal_injective_of_range_norm_le (𝔪 : Modulus K) (L : Type) [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (h : (conductor K L).finite ∣ 𝔪.finite ∧ (conductor K L).infinite ⊆ 𝔪.infinite)
    (hL : (IsGlobalField.IdeleClassGroup.norm K L).range ≤ 𝔪.congruenceSubgroup) :
    Function.Injective (artinMapIdeal 𝔪 L h) := by
  refine (injective_iff_map_eq_one _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := 𝔪.quotientCongruenceSubgroupEquivRayClassGroup.surjective x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  rw [artinMapIdeal, MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, MulEquiv.map_eq_one_iff,
    QuotientGroup.map_mk, MonoidHom.id_apply, QuotientGroup.eq_one_iff] at hx
  rw [MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff]
  exact hL hx

/-- **Nonvanishing at `s = 1`.** For a nontrivial ray class character `χ`, `L(s, χ)` tends to a
nonzero limit `L(1, χ)` as `s → 1⁺` (from the simple pole of `ζ_L` for the ray class field `L` of
`𝔪` and the factorisation `dedekindZeta_eq_prod_LSeries`). (Not in NSW; used for NSW (9.1.2),
(9.1.3).)

`L` is the class field of `C_K^𝔪` (the existence theorem,
`IsGlobalField.IdeleClassGroup.exists_range_norm_eq`); its conductor divides `𝔪`
(`congruenceSubgroup_conductor_le_range_norm`) and its Artin map on ideals is injective
(`artinMapIdeal_injective_of_range_norm_le`), so the factorisation runs over all the characters `ψ`
of `Cl_𝔪`: `(s - 1) ζ_L(s) = E(s) ∏_ψ g_ψ(s)` for `s > 1`, with `g_1(s) = (s - 1) L(s, 1)`,
`g_ψ(s) = L(s, ψ)` for `ψ ≠ 1` and `E(s)` the Euler factors at the primes over `𝔪_f`. Each factor
has a limit as `s → 1⁺` (`continuousAt_finprod_one_sub_absNorm_cpow_neg_inv`,
`RayClassCharacter.tendsto_sub_one_mul_LSeries_one_nhdsGT`,
`RayClassCharacter.exists_tendsto_LSeries_nhdsGT_one`), and the left side tends to the residue
`κ_L ≠ 0` of `ζ_L` (`tendsto_sub_one_mul_dedekindZeta_nhdsGT`), so no `L(s, ψ)` tends to `0`. -/
-- blueprint: thm:hecke-l-nonvanishing
theorem RayClassCharacter.LSeries_one_ne_zero {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪)
    (hχ : χ ≠ 1) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s : ℝ ↦ χ.LSeries s) (𝓝[>] 1) (𝓝 c) := by
  classical
  have := RayClassGroup.finite 𝔪
  let := Fintype.ofFinite (RayClassCharacter 𝔪)
  -- `g_ψ(s) = (s - 1)^{[ψ = 1]} L(s, ψ)` has a limit `ℓ ψ` as `s → 1⁺`
  have hlim (ψ : RayClassCharacter 𝔪) : ∃ ℓ : ℂ, Tendsto
      (fun s : ℝ ↦ (if ψ = 1 then (s - 1 : ℂ) else 1) * ψ.LSeries s) (𝓝[>] 1) (𝓝 ℓ) := by
    by_cases hψ : ψ = 1
    · subst hψ
      exact ⟨_, by simpa using RayClassCharacter.tendsto_sub_one_mul_LSeries_one_nhdsGT 𝔪⟩
    · obtain ⟨ℓ, hℓ⟩ := ψ.exists_tendsto_LSeries_nhdsGT_one hψ
      exact ⟨ℓ, by simpa [hψ] using hℓ⟩
  choose ℓ hℓ using hlim
  refine ⟨ℓ χ, fun h0 ↦ ?_, by simpa [hχ] using hℓ χ⟩
  -- the ray class field `L` of `𝔪`: `N_{L/K} C_L = C_K^𝔪`
  obtain ⟨L, _, _, hL⟩ := IsGlobalField.IdeleClassGroup.exists_range_norm_eq K
    𝔪.congruenceSubgroup 𝔪.isOpen_congruenceSubgroup 𝔪.finiteIndex_congruenceSubgroup
  have : NumberField L := NumberField.of_module_finite K L
  have h := (congruenceSubgroup_conductor_le_range_norm K L).2 𝔪 hL.ge
  have hker : (artinMapIdeal 𝔪 L h).ker = ⊥ :=
    (MonoidHom.ker_eq_bot_iff _).2 (artinMapIdeal_injective_of_range_norm_le 𝔪 L h hL.le)
  -- the Euler factors of `ζ_L` at the primes over `𝔪_f` have a limit
  have hfin : {P : HeightOneSpectrum (𝓞 L) | P.asIdeal.under (𝓞 K) ∣ 𝔪.finite}.Finite :=
    ((Ideal.finite_factors (I := 𝔪.finite) (by rw [Ideal.zero_eq_bot]; exact 𝔪.finite_ne_bot)
      ).biUnion fun v _ ↦ HeightOneSpectrum.finite_setOf_under_eq (B := 𝓞 L) v).subset
        fun Q hQ ↦ Set.mem_biUnion (x := Q.under (𝓞 K)) hQ rfl
  have h1 : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have hE := (continuousAt_finprod_one_sub_absNorm_cpow_neg_inv hfin
    (s := 1) (by rw [Complex.one_re]; exact one_pos)).tendsto.comp h1
  -- so `(s - 1) ζ_L(s) = E(s) ∏_ψ g_ψ(s) → 0` as `s → 1⁺`, against the simple pole of `ζ_L`
  have hprod := hE.mul (tendsto_finsetProd Finset.univ fun ψ _ ↦ hℓ ψ)
  rw [Finset.prod_eq_zero (Finset.mem_univ χ) h0, mul_zero] at hprod
  refine dedekindZeta_residue_ne_zero L (Complex.ofReal_eq_zero.mp (tendsto_nhds_unique
    ((tendsto_sub_one_mul_dedekindZeta_nhdsGT L).congr' ?_) hprod))
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  rw [dedekindZeta_eq_prod_LSeries 𝔪 L h s (by rwa [Complex.ofReal_re]), hker]
  simp only [bot_le, finprod_true, finprod_eq_prod_of_fintype, Function.comp_apply,
    Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  ring

end NumberField
