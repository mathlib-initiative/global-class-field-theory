/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.Density
public import GlobalClassFieldTheory.Analytic.FunctionFieldChebotarev
public import GlobalClassFieldTheory.Galois.DecompositionGroup

/-!
# Čebotarev's density theorem

For a finite Galois extension `L / K` of number fields and a conjugacy class `C ⊆ Gal(L/K)`, the
primes of `K` unramified in `L` whose Frobenius class is `C` have Dirichlet density
`#C / [L : K]` (Čebotarev). A finite Galois extension of `K` is determined by its set of
completely split primes up to a set of density zero (Bauer); this already follows from the
density `1 / [L : K]` of the completely split primes. The function-field analogue of Čebotarev's
theorem holds for the Dirichlet density of sets of places.

## Main definitions

None: this file only states theorems.

## Main statements

* `NumberField.hasDirichletDensity_arithFrobAt_mem_conjClass`: **Čebotarev's density theorem**.
  On the way:
  * `NumberField.isBigO_finrank_mul_primeIdealZetaSum_arithFrobAt_eq_sub`: the abelian case, with
    an error term: `[L : K] ∑_{Frob_𝔭 = τ} N𝔭^{-s} - ∑_𝔭 N𝔭^{-s} = O(1)` as `s → 1⁺`, from the
    density of the primes in a ray class and Artin reciprocity for ideals, with
    `NumberField.artinMapIdeal_ofIdeal_eq_arithFrobAt` (the Artin symbol of `𝔭` is Mathlib's
    `arithFrobAt`) and `NumberField.Modulus.isUnramifiedAt_of_not_dvd`;
  * `NumberField.isBigO_orderOf_mul_tsum_arithFrobAt_eq_sub`: Deuring's reduction to the cyclic
    case, with `NumberField.natCard_quotient_under_eq_of_isArithFrobAt` (a Frobenius fixing `M` has
    a prime of `M` of degree `1` below it), `NumberField.isArithFrobAt_restrictScalars_iff` and
    `NumberField.arithFrobAt_eq_of_isArithFrobAt` (Frobenius elements in a tower and their
    uniqueness);
  * `NumberField.orderOf_mul_tsum_arithFrobAt_mem_eq`: the primes of `L` with Frobenius in `C`,
    counted over the primes of `K` below, with `NumberField.orderOf_arithFrobAt` (the order of a
    Frobenius is the inertia degree) and `NumberField.isUnramifiedAt_of_under_eq`;
  * `NumberField.isBigO_primeIdealZetaSum_absNorm_ne_absNorm_under`: the primes of degree `≥ 2`
    over `K` are negligible, with `NumberField.natCard_under_le_finrank` and
    `NumberField.summable_absNorm_under_rpow_neg`;
  * `NumberField.Set.isBigO_primeIdealZetaSum_of_finite`,
    `NumberField.Set.isBigO_primeIdealZetaSum_union`,
    `NumberField.Set.isBigO_primeIdealZetaSum_sub_of_symmDiff_subset`: sets of primes with a
    negligible symmetric difference.
* `NumberField.eq_of_splitsCompletely_eq`: Bauer's theorem. On the way:
  * `NumberField.le_of_splitsCompletelySet_diff_subset`: Bauer's theorem, inclusion form: if the
    primes splitting completely in `L` but not in `L'` lie in a set of density zero, `L' ⊆ L`;
  * `NumberField.splitsCompletelySet_sup`,
    `NumberField.splitsCompletelySet_subset_of_isScalarTower`: `cs(LL'/K) = cs(L/K) ∩ cs(L'/K)`, and
    `cs(M/K) ⊆ cs(L/K)` for `K ⊆ L ⊆ M`;
  * `NumberField.stabilizer_le_ker_restrictNormalHom`: above a prime splitting completely in `L`,
    the decomposition group fixes `L`; with
    `NumberField.RingOfIntegers.algebraMap_restrictNormalHom_smul`,
    `NumberField.RingOfIntegers.restrictNormalHom_smul_under` (restriction to `L` on `𝓞 L` and on
    its ideals);
  * `NumberField.Set.HasDirichletDensity.le_add_of_subset_union`: Dirichlet densities are
    subadditive.
* `FunctionField.hasDirichletDensity_frobenius_mem_conjClass`: Čebotarev for function fields
  (proved: Čebotarev's twisting argument with constant-field extensions,
  `GlobalClassFieldTheory.Analytic.FunctionFieldChebotarev`).

## Implementation notes

This file formalises the nodes `thm:chebotarev` (RESEARCH-LEVEL), `thm:bauer` and
`thm:ff-chebotarev` (optional, RESEARCH-LEVEL) of blueprint chapter `chap:analytic`, sequenced
last: no node of chapters 8–10 depends on it. The Frobenius of a prime `𝔓` of `𝓞 L` is Mathlib's
`arithFrobAt (𝓞 K) Gal(L/K) 𝔓`; at an unramified prime its conjugacy class depends only on the
prime `𝔭` of `K` below `𝔓` (`isConj_arithFrobAt`), so "some prime above `𝔭`" may equivalently be
read as "every prime above `𝔭`". For function fields the Frobenius is the intrinsic
`IsGlobalField.FinitePlace.frobenius` of a place of `L`.

Čebotarev's theorem is proved by Deuring's reduction to the cyclic case, with the error-term form
`c ∑_{𝔭 ∈ S} N𝔭^{-s} - ∑_𝔭 N𝔭^{-s} = O(1)` of a density `1 / c` throughout (it is additive, and
`NumberField.Set.hasDirichletDensity_of_isBigO` turns it into a Dirichlet density at the end).

*The abelian case.* For `L / K` abelian with conductor `𝔪 = 𝔣(L/K)`, a prime `𝔭 ∤ 𝔪_f` is
unramified and its Frobenius is the image of its ray class under the Artin map on ideals
`Cl_𝔪 → Gal(L/K)`, which is surjective (Artin reciprocity). So the primes with Frobenius `τ` are,
up to the finitely many `𝔭 ∣ 𝔪_f`, those in the `#Cl_𝔪 / [L : K]` ray classes of the fibre over
`τ`, each with `#Cl_𝔪 ∑_{𝔭 ∈ c} N𝔭^{-s} - ∑_𝔭 N𝔭^{-s} = O(1)`
(`NumberField.isBigO_natCard_mul_primeIdealZetaSum_rayClass_sub`, from `L(1, χ) ≠ 0`).

*Deuring's reduction.* For `σ ∈ C` of order `f`, let `M` be the fixed field of `⟨σ⟩`, so that
`L / M` is cyclic of degree `f` with group `⟨σ⟩`. For a prime `𝔓` of `𝓞 L` unramified over `K` with
`Frob_𝔓 = σ`, `σ` fixes `𝓞 M`, so every element of the residue field of `𝔮 = 𝔓 ∩ 𝓞 M` is a root of
`X ^ N𝔭 - X` (`𝔭 = 𝔓 ∩ 𝓞 K`), whence `N𝔮 = N𝔭`, and `σ` is the Frobenius of `𝔓` over `M`; as
`Gal(L/M) = ⟨σ⟩` fixes `𝔓`, `𝔓` is the only prime over `𝔮`. Conversely a prime `𝔮` of `M` with
Frobenius `σ` in `L / M`, of degree `1` over an unramified `𝔭`, comes from such a `𝔓` (uniqueness
of the Frobenius at an unramified prime, Mathlib's `AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt`).
The primes of `M` of degree `≥ 2` over `K` and those over the finitely many ramified primes of `K`
are negligible, so the abelian case for `L / M` and `∑_𝔮 N𝔮^{-s} = ∑_𝔭 N𝔭^{-s} + O(1)` (both
`log (1 / (s - 1)) + O(1)`) give `f ∑_{Frob_𝔓 = σ} N(𝔓 ∩ 𝓞 K)^{-s} - ∑_𝔭 N𝔭^{-s} = O(1)`.

*Summing over `C`.* Over a prime `𝔭` of `K` with Frobenius class `C` there are
`g = [L : K] / f` primes `𝔓` of `𝓞 L`, all unramified, with Frobenius in `C` (they are conjugate),
`f` being the inertia degree of `𝔭`, the order of `Frob_𝔓` (through the place of `𝔓`,
`IsGlobalField.FinitePlace.orderOf_frobenius`). So
`f ∑_{σ ∈ C} ∑_{Frob_𝔓 = σ} N(𝔓 ∩ 𝓞 K)^{-s} = [L : K] ∑_{𝔭 ∈ S_C} N𝔭^{-s}`, and
`[L : K] ∑_{𝔭 ∈ S_C} N𝔭^{-s} - #C ∑_𝔭 N𝔭^{-s} = O(1)`: the density of `S_C` is `#C / [L : K]`.

Bauer's theorem does not use Čebotarev's theorem, only the density `1 / [M : K]` of the primes
splitting completely in a finite Galois `M / K` (`NumberField.hasDirichletDensity_splitsCompletely`)
for the compositum `M = LL'`. A prime `𝔭` splitting completely in `L` and in `L'` splits completely
in `M`: the decomposition group of a prime `𝔔` of `𝓞 M` over `𝔭` (its stabiliser in `Gal(M/K)`,
of order `e f`, Mathlib's `Ideal.card_stabilizer_eq`) restricts into the decomposition groups of
`𝔔 ∩ 𝓞 L` and `𝔔 ∩ 𝓞 L'`, which are trivial, and an automorphism of `M` is determined by its
restrictions to `L` and `L'` (`IntermediateField.restrictNormalHomSupProd_injective`). So
`cs(L/K) ⊆ cs(M/K) ∪ D` when `cs(L/K) \ cs(L'/K) ⊆ D`, and if `D` has density zero the
subadditivity of densities gives `1 / [L : K] ≤ 1 / [M : K]`, so `L = M ⊇ L'`. Densities are used
through `NumberField.Set.hasDirichletDensity_iff` (`Analytic/Density.lean`), as Mathlib does not
expose the definition of `NumberField.Set.HasDirichletDensity`.

Čebotarev's theorem for function fields is proved by Čebotarev's own twisting argument, with
constant-field extensions in place of cyclotomic ones and without `L`-functions of ray class
characters (`GlobalClassFieldTheory.Analytic.FunctionFieldChebotarev`): for every `J ≥ 1` the
constant-field extension `L 𝔽_{q_L ^ [L : K] ^ J}` gives the density up to an error
`ε_J = #{ℓ ∣ [L : K]} k / 2 ^ J` (`q_K = p ^ k`), and `ε_J → 0`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.3)
  (statement only; NSW refers to other texts for the proof), (9.1.2) (densities, `⊂∼`), XII §2
  ((12.2.5), recalled as an application of (9.1.3), in the proof of (12.2.1))

## Tags

Čebotarev density theorem, Frobenius, Dirichlet density, Bauer's theorem
-/

@[expose] public noncomputable section

open Filter NumberField IsDedekindDomain
open scoped Topology Pointwise

namespace NumberField

variable {K : Type} [Field K] [NumberField K]

/-! ### Prime zeta sums of sets differing by a negligible set -/

/-- **A finite set of primes has a bounded prime zeta sum.** For a finite set `S` of primes of
`𝓞 K`, `∑_{𝔭 ∈ S} N𝔭^{-s} ≤ #S` for `s ≥ 0` (Mathlib's `Set.primeIdealZetaSum_le_card_of_finite`),
so it is bounded as `s → 1⁺`. (Not in NSW.) -/
-- blueprint: thm:chebotarev
theorem Set.isBigO_primeIdealZetaSum_of_finite {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) :
    (fun s ↦ S.primeIdealZetaSum s) =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (S.ncard : ℝ) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  rw [norm_one, mul_one, Real.norm_of_nonneg (Set.primeIdealZetaSum_nonneg S s)]
  exact Set.primeIdealZetaSum_le_card_of_finite hS (by linarith)

/-- **Bounded prime zeta sums are stable under unions.** If `∑_{𝔭 ∈ S} N𝔭^{-s}` and
`∑_{𝔭 ∈ T} N𝔭^{-s}` are bounded as `s → 1⁺`, so is `∑_{𝔭 ∈ S ∪ T} N𝔭^{-s}`, which is at most their
sum for `s > 1` (termwise, the series being absolutely convergent). (Not in NSW.) -/
-- blueprint: thm:chebotarev
theorem Set.isBigO_primeIdealZetaSum_union {S T : Set (HeightOneSpectrum (𝓞 K))}
    (hS : (fun s ↦ S.primeIdealZetaSum s) =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ)))
    (hT : (fun s ↦ T.primeIdealZetaSum s) =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ))) :
    (fun s ↦ (S ∪ T).primeIdealZetaSum s) =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.trans ?_ (hS.add hT)
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  set f : HeightOneSpectrum (𝓞 K) → ℝ := fun P ↦ (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)
  have hf : Summable f := summable_absNorm_heightOneSpectrum_rpow_neg hs
  rw [one_mul, Real.norm_of_nonneg (Set.primeIdealZetaSum_nonneg _ s),
    Real.norm_of_nonneg (add_nonneg (Set.primeIdealZetaSum_nonneg _ s)
      (Set.primeIdealZetaSum_nonneg _ s)),
    Set.primeIdealZetaSum_def, Set.primeIdealZetaSum_def, Set.primeIdealZetaSum_def,
    tsum_subtype _ f, tsum_subtype _ f, tsum_subtype _ f,
    ← Summable.tsum_add (hf.indicator _) (hf.indicator _)]
  refine (hf.indicator _).tsum_le_tsum (fun P ↦ ?_) ((hf.indicator _).add (hf.indicator _))
  have h0 : 0 ≤ f P := by positivity
  by_cases hPS : P ∈ S <;> by_cases hPT : P ∈ T <;>
    simp [Set.indicator, hPS, hPT, h0]

/-- **Prime zeta sums of sets with a negligible symmetric difference.** If `S ∆ T ⊆ E` and
`∑_{𝔭 ∈ E} N𝔭^{-s}` is bounded as `s → 1⁺`, then so is
`∑_{𝔭 ∈ S} N𝔭^{-s} - ∑_{𝔭 ∈ T} N𝔭^{-s}`: for `s > 1` its absolute value is at most
`∑_{𝔭 ∈ S ∆ T} N𝔭^{-s} ≤ ∑_{𝔭 ∈ E} N𝔭^{-s}` (termwise). In particular `S` and `T` then have the same
Dirichlet density, if any. (Not in NSW.) -/
-- blueprint: thm:chebotarev
theorem Set.isBigO_primeIdealZetaSum_sub_of_symmDiff_subset
    {S T E : Set (HeightOneSpectrum (𝓞 K))} (h : symmDiff S T ⊆ E)
    (hE : (fun s ↦ E.primeIdealZetaSum s) =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ))) :
    (fun s ↦ S.primeIdealZetaSum s - T.primeIdealZetaSum s) =O[𝓝[>] 1]
      (fun _ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.trans ?_ hE
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  set f : HeightOneSpectrum (𝓞 K) → ℝ := fun P ↦ (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)
  have hf : Summable f := summable_absNorm_heightOneSpectrum_rpow_neg hs
  rw [one_mul, Real.norm_of_nonneg (Set.primeIdealZetaSum_nonneg _ s),
    Set.primeIdealZetaSum_def, Set.primeIdealZetaSum_def, Set.primeIdealZetaSum_def,
    tsum_subtype _ f, tsum_subtype _ f, tsum_subtype _ f,
    ← Summable.tsum_sub (hf.indicator _) (hf.indicator _)]
  refine (norm_tsum_le_tsum_norm ((hf.indicator _).sub (hf.indicator _)).norm).trans
    ((((hf.indicator _).sub (hf.indicator _)).norm).tsum_le_tsum (fun P ↦ ?_) (hf.indicator _))
  have h0 (Q : HeightOneSpectrum (𝓞 K)) : 0 ≤ f Q := by positivity
  by_cases hPS : P ∈ S <;> by_cases hPT : P ∈ T
  · rw [Set.indicator_of_mem hPS, Set.indicator_of_mem hPT, sub_self, norm_zero]
    exact Set.indicator_nonneg (fun Q _ ↦ h0 Q) P
  · have hPE : P ∈ E := h (Set.mem_symmDiff.mpr (.inl ⟨hPS, hPT⟩))
    simp [Set.indicator, hPS, hPT, hPE, abs_of_nonneg (h0 P)]
  · have hPE : P ∈ E := h (Set.mem_symmDiff.mpr (.inr ⟨hPT, hPS⟩))
    simp [Set.indicator, hPS, hPT, hPE, abs_of_nonneg (h0 P)]
  · rw [Set.indicator_of_notMem hPS, Set.indicator_of_notMem hPT, sub_self, norm_zero]
    exact Set.indicator_nonneg (fun Q _ ↦ h0 Q) P

/-! ### Primes of degree at least `2` -/

/-- **At most `[𝓞 M : 𝓞 K]` primes over a prime.** For a finite extension `M / K` of number fields
and a prime `𝔭` of `𝓞 K`, the number of height-one primes of `𝓞 M` over `𝔭` is at most the rank of
`𝓞 M` over `𝓞 K`: they are Mathlib's primes over `𝔭` (`Ideal.primesOver`), and
`∑_{𝔮 ∣ 𝔭} e(𝔮|𝔭) f(𝔮|𝔭)` is that rank (Mathlib's `Ideal.sum_ramification_inertia_eq_finrank`),
every term being at least `1`. (NSW VIII §1, recalled from algebraic number theory:
`∑_{𝔓 ∣ 𝔭} e_𝔓 f_𝔓 = [K : k]`.) -/
-- blueprint: thm:chebotarev
theorem natCard_under_le_finrank (M : Type) [Field M] [NumberField M] [Algebra K M]
    (P : HeightOneSpectrum (𝓞 K)) :
    Nat.card {Q : HeightOneSpectrum (𝓞 M) // Q.under (𝓞 K) = P} ≤
      Module.finrank (𝓞 K) (𝓞 M) := by
  classical
  have := P.isMaximal
  -- the height-one primes of `𝓞 M` over `P` are the primes of `𝓞 M` over `P`
  let e : {Q : HeightOneSpectrum (𝓞 M) // Q.under (𝓞 K) = P} ≃ P.asIdeal.primesOver (𝓞 M) :=
    { toFun Q := ⟨Q.val.asIdeal, Q.val.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal Q.prop).symm⟩⟩
      invFun q := ⟨⟨q.val, q.prop.1, Ideal.ne_bot_of_mem_primesOver P.ne_bot q.prop⟩,
        HeightOneSpectrum.ext q.prop.2.over.symm⟩
      left_inv Q := rfl
      right_inv q := rfl }
  rw [Nat.card_congr e, ← Ideal.sum_ramification_inertia_eq_finrank P.asIdeal (𝓞 M),
    Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have := q.prop.1
  exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (Ideal.ramificationIdx_pos (𝓞 K) q.val).ne'
    (Ideal.inertiaDeg_pos q.val (𝓞 K)).ne')

/-- **The prime zeta sum of `K` read on the primes of `M`.** For a finite extension `M / K` of
number fields and `σ > 1`, `∑_𝔮 N(𝔮 ∩ 𝓞 K)^{-σ}` over the height-one primes `𝔮` of `𝓞 M` converges:
grouped over the primes `𝔭` of `𝓞 K` below (finitely many `𝔮` over each,
`HeightOneSpectrum.finite_setOf_under_eq`; `summable_sigma_of_nonneg`), the `𝔭`-term is at most
`[𝓞 M : 𝓞 K] N𝔭^{-σ}` (`natCard_under_le_finrank`). (Not in NSW.) -/
-- blueprint: thm:chebotarev
theorem summable_absNorm_under_rpow_neg (M : Type) [Field M] [NumberField M] [Algebra K M]
    {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun Q : HeightOneSpectrum (𝓞 M) ↦
      (Ideal.absNorm (Q.under (𝓞 K)).asIdeal : ℝ) ^ (-σ)) := by
  rw [← (Equiv.sigmaFiberEquiv fun Q : HeightOneSpectrum (𝓞 M) ↦ Q.under (𝓞 K)).summable_iff]
  refine (summable_sigma_of_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _).mpr
    ⟨fun P ↦ ?_, ?_⟩
  · have : Finite {Q : HeightOneSpectrum (𝓞 M) // Q.under (𝓞 K) = P} :=
      (HeightOneSpectrum.finite_setOf_under_eq P).to_subtype
    exact Summable.of_finite
  · refine Summable.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun P ↦ ?_)
      ((summable_absNorm_heightOneSpectrum_rpow_neg hσ).mul_left
        (Module.finrank (𝓞 K) (𝓞 M) : ℝ))
    have : Finite {Q : HeightOneSpectrum (𝓞 M) // Q.under (𝓞 K) = P} :=
      (HeightOneSpectrum.finite_setOf_under_eq P).to_subtype
    simp only [Equiv.sigmaFiberEquiv_apply]
    rw [tsum_congr fun Q : {Q : HeightOneSpectrum (𝓞 M) // Q.under (𝓞 K) = P} ↦ by rw [Q.prop],
      tsum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast natCard_under_le_finrank M P)
      (by positivity)

/-- **The primes of degree `≥ 2` are negligible.** For a finite extension `M / K` of number fields,
`∑ N𝔮^{-s}` over the primes `𝔮` of `𝓞 M` with `N𝔮 ≠ N(𝔮 ∩ 𝓞 K)` is bounded as `s → 1⁺`: such a `𝔮`
has `N𝔮 = N𝔭 ^ f` with `f = f(𝔮|𝔭) ≥ 2` (Mathlib's `Ideal.absNorm_pow_inertiaDeg`), so
`N𝔮^{-s} ≤ N𝔭^{-2}` for `s ≥ 1`, and `∑_𝔮 N(𝔮 ∩ 𝓞 K)^{-2}` converges
(`summable_absNorm_under_rpow_neg`). So the primes of `M` of degree `1` over `K` carry the whole
Dirichlet density. (Not in NSW; standard.) -/
-- blueprint: thm:chebotarev
theorem isBigO_primeIdealZetaSum_absNorm_ne_absNorm_under (M : Type) [Field M] [NumberField M]
    [Algebra K M] :
    (fun s ↦ {Q : HeightOneSpectrum (𝓞 M) |
      Ideal.absNorm Q.asIdeal ≠ Ideal.absNorm (Q.under (𝓞 K)).asIdeal}.primeIdealZetaSum s)
        =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ)) := by
  have hB := summable_absNorm_under_rpow_neg (K := K) M one_lt_two
  refine Asymptotics.IsBigO.of_bound (∑' Q : HeightOneSpectrum (𝓞 M),
    (Ideal.absNorm (Q.under (𝓞 K)).asIdeal : ℝ) ^ (-2 : ℝ)) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  rw [norm_one, mul_one, Real.norm_of_nonneg (Set.primeIdealZetaSum_nonneg _ s),
    Set.primeIdealZetaSum_def]
  refine ((summable_absNorm_heightOneSpectrum_rpow_neg hs).subtype _).tsum_le_tsum
    (fun Q ↦ ?_) (hB.subtype _) |>.trans (hB.tsum_subtype_le _ _ fun _ ↦ by positivity)
  -- `N𝔮 = N𝔭 ^ f` with `f ≥ 2`
  have hQ := Q.prop
  set P := Q.val.under (𝓞 K)
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm P.asIdeal := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot)
  have : Q.val.asIdeal.LiesOver P.asIdeal := ⟨rfl⟩
  have hf := Ideal.absNorm_pow_inertiaDeg P.asIdeal Q.val.asIdeal
  have hf1 := Ideal.inertiaDeg_pos Q.val.asIdeal (𝓞 K)
  have hf2 : 2 ≤ Q.val.asIdeal.inertiaDeg (𝓞 K) := by
    by_contra h
    have h1 : Q.val.asIdeal.inertiaDeg (𝓞 K) = 1 := by omega
    rw [h1, pow_one] at hf
    exact hQ hf.symm
  have hf2' : (2 : ℝ) ≤ Q.val.asIdeal.inertiaDeg (𝓞 K) := by exact_mod_cast hf2
  simp only [Function.comp_apply]
  rw [← hf, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)

/-! ### Frobenius elements -/

/-- **The Frobenius at an unramified prime is unique.** For `L / K` Galois and a prime `𝔓` of `𝓞 L`
unramified over `𝓞 K`, an element `τ ∈ Gal(L/K)` with `τ x ≡ x ^ N𝔭 mod 𝔓` for all `x ∈ 𝓞 L` is
Mathlib's `arithFrobAt (𝓞 K) Gal(L/K) 𝔓` (`AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt`; `Gal(L/K)`
acts faithfully on `𝓞 L`). (NSW, the paragraph before (9.1.3); standard.) -/
-- blueprint: thm:chebotarev
theorem arithFrobAt_eq_of_isArithFrobAt (L : Type) [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] {Q : HeightOneSpectrum (𝓞 L)} (hQ : Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal)
    {τ : Gal(L/K)} (hτ : IsArithFrobAt (𝓞 K) τ Q.asIdeal) :
    arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal = τ := by
  have := IsGaloisGroup.faithful (G := Gal(L/K)) (A := 𝓞 K) (B := 𝓞 L)
  exact MulSemiringAction.toAlgHom_injective _ _
    ((IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal).eq_of_isUnramifiedAt hτ
      Q.asIdeal.primeCompl_le_nonZeroDivisors)

omit [NumberField K] in
/-- **Frobenius elements in a tower.** For number fields `K ⊆ M ⊆ L` with `L / K` Galois, a prime
`𝔓` of `𝓞 L` with `N(𝔓 ∩ 𝓞 M) = N(𝔓 ∩ 𝓞 K)` and `τ ∈ Gal(L/M)`: `τ` is a Frobenius at `𝔓` over `M`
iff it is one over `K` (the two congruences `τ x ≡ x ^ N(𝔓 ∩ 𝓞 M)` and `τ x ≡ x ^ N(𝔓 ∩ 𝓞 K)` mod
`𝔓` agree). (Not in NSW; standard.) -/
-- blueprint: thm:chebotarev
theorem isArithFrobAt_restrictScalars_iff {L : Type} [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] {M : Type} [Field M] [NumberField M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [IsGalois M L] (τ : Gal(L/M)) {Q : Ideal (𝓞 L)}
    (h : Nat.card (𝓞 M ⧸ Q.under (𝓞 M)) = Nat.card (𝓞 K ⧸ Q.under (𝓞 K))) :
    IsArithFrobAt (𝓞 K) (τ.restrictScalars K) Q ↔ IsArithFrobAt (𝓞 M) τ Q := by
  unfold IsArithFrobAt AlgHom.IsArithFrobAt
  rw [h]
  rfl

/-- **A Frobenius fixing `M` forces degree `1`.** For number fields `K ⊆ M ⊆ L` with `L / K` and
`L / M` Galois and a prime `𝔓` of `𝓞 L`, if some `τ ∈ Gal(L/M)` is a Frobenius at `𝔓` over `K`, then
`𝔮 = 𝔓 ∩ 𝓞 M` has the norm of `𝔭 = 𝔓 ∩ 𝓞 K`: `τ` fixes `𝓞 M`, so every `y ∈ 𝓞 M` satisfies
`y ≡ y ^ N𝔭 mod 𝔮`, and the finite field `𝓞 M ⧸ 𝔮`, all of whose elements are roots of
`X ^ N𝔭 - X`, has at most `N𝔭` elements; it contains `𝓞 K ⧸ 𝔭`. (Not in NSW; the step of
Deuring's reduction showing that the decomposition field has degree `1`.) -/
-- blueprint: thm:chebotarev
theorem natCard_quotient_under_eq_of_isArithFrobAt (L : Type) [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (M : Type) [Field M] [NumberField M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [IsGalois M L] (τ : Gal(L/M)) (Q : HeightOneSpectrum (𝓞 L))
    (hτ : IsArithFrobAt (𝓞 K) (τ.restrictScalars K) Q.asIdeal) :
    Nat.card (𝓞 M ⧸ Q.asIdeal.under (𝓞 M)) = Nat.card (𝓞 K ⧸ Q.asIdeal.under (𝓞 K)) := by
  classical
  set q := Nat.card (𝓞 K ⧸ Q.asIdeal.under (𝓞 K))
  set 𝔮 := Q.under (𝓞 M)
  have := 𝔮.isMaximal
  let := Ideal.Quotient.field 𝔮.asIdeal
  have : Finite (𝓞 M ⧸ 𝔮.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient 𝔮.ne_bot
  let := Fintype.ofFinite (𝓞 M ⧸ 𝔮.asIdeal)
  -- `1 < q`
  have hq : 1 < q := by
    have := (Q.under (𝓞 K)).isMaximal
    let := Ideal.Quotient.field (Q.under (𝓞 K)).asIdeal
    have : Finite (𝓞 K ⧸ (Q.under (𝓞 K)).asIdeal) :=
      Ring.HasFiniteQuotients.finiteQuotient (Q.under (𝓞 K)).ne_bot
    exact Finite.one_lt_card
  -- every element of `𝓞 M ⧸ 𝔮` is a root of `X ^ q - X`
  have hroot (y : 𝓞 M) : Ideal.Quotient.mk 𝔮.asIdeal y ^ q = Ideal.Quotient.mk 𝔮.asIdeal y := by
    rw [← map_pow, Ideal.Quotient.eq]
    have h := hτ (algebraMap (𝓞 M) (𝓞 L) y)
    have h' : MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) (τ.restrictScalars K)
        (algebraMap (𝓞 M) (𝓞 L) y) = algebraMap (𝓞 M) (𝓞 L) y :=
      smul_algebraMap τ y
    rw [h', ← map_pow, ← map_sub] at h
    have h2 : y - y ^ q ∈ 𝔮.asIdeal := h
    rw [← neg_mem_iff, neg_sub] at h2
    exact h2
  have hle : Nat.card (𝓞 M ⧸ 𝔮.asIdeal) ≤ q := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine (Polynomial.card_le_degree_of_subset_roots fun y _ ↦ ?_).trans
      (Polynomial.natDegree_X_pow_sub_X hq).le
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero hq), Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hroot, sub_self]
  -- and `𝓞 K ⧸ 𝔭 → 𝓞 M ⧸ 𝔮` is injective
  have hge : q ≤ Nat.card (𝓞 M ⧸ 𝔮.asIdeal) := by
    have h := Nat.card_le_card_of_injective _ (Ideal.algebraMap_quotient_injective (R := 𝓞 K)
      (I := 𝔮.asIdeal))
    have h𝔮 : 𝔮.asIdeal.comap (algebraMap (𝓞 K) (𝓞 M)) = Q.asIdeal.under (𝓞 K) :=
      Ideal.under_under (B := 𝓞 M) Q.asIdeal
    rwa [h𝔮] at h
  exact le_antisymm hle hge

/-- **The order of a Frobenius is the inertia degree.** For `L / K` Galois and a prime `𝔓` of `𝓞 L`
unramified over `𝓞 K`, `Frob_𝔓 = arithFrobAt (𝓞 K) Gal(L/K) 𝔓` has order `f(𝔓|𝔭)`: it is the
Frobenius of the place `w` of `𝔓` (`arithFrobAt_eq_frobenius`), of order the local inertia degree
`f(L_w/K_v)` (`IsGlobalField.FinitePlace.orderOf_frobenius`), and
`N𝔭 ^ f(L_w/K_v) = N(N_{L/K} 𝔓) = N𝔓 = N𝔭 ^ f(𝔓|𝔭)` (`relNorm_eq_pow_inertiaDeg_completion`,
Mathlib's `Ideal.absNorm_pow_inertiaDeg`) with `N𝔭 ≥ 2`. (NSW VIII §1, recalled from algebraic
number theory: at an unramified `𝔓`, `G_𝔓` is cyclic of order `f_𝔓`, generated by `Frob_𝔓`.) -/
-- blueprint: thm:chebotarev
theorem orderOf_arithFrobAt (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {Q : HeightOneSpectrum (𝓞 L)} (hQ : Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal) :
    orderOf (arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal) = Q.asIdeal.inertiaDeg (𝓞 K) := by
  set w := Q.toFinitePlace L
  have he : w.ramificationIdx K = 1 := by
    rw [← ramificationIdx_toFinitePlace]
    exact Ideal.ramificationIdx_eq_one Q.asIdeal (𝓞 K)
  rw [arithFrobAt_eq_frobenius Q hQ, IsGlobalField.FinitePlace.orderOf_frobenius K w he]
  -- compare `N𝔓 = N𝔭 ^ f(𝔓|𝔭)` with `N𝔓 = N(N_{L/K} 𝔓) = N𝔭 ^ f(L_w/K_v)`
  have : Q.asIdeal.LiesOver (Q.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have h1 := Ideal.absNorm_pow_inertiaDeg (Q.under (𝓞 K)).asIdeal Q.asIdeal
  have h2 : Ideal.absNorm (Q.under (𝓞 K)).asIdeal ^ w.inertiaDeg K = Ideal.absNorm Q.asIdeal := by
    rw [← Ideal.absNorm_relNorm (𝓞 K) (𝓞 L) Q.asIdeal, relNorm_eq_pow_inertiaDeg_completion,
      map_pow, IsGlobalField.FinitePlace.inertiaDeg_eq_localField]
  have hN : 2 ≤ Ideal.absNorm (Q.under (𝓞 K)).asIdeal := by
    have h0 := Ideal.absNorm_eq_zero_iff.not.mpr (Q.under (𝓞 K)).ne_bot
    have h1 := Ideal.absNorm_eq_one_iff.not.mpr (Q.under (𝓞 K)).isPrime.ne_top
    omega
  exact Nat.pow_right_injective hN (h2.trans h1.symm)

/-- **Unramifiedness is constant on the primes over a prime.** For `L / K` Galois and primes `𝔓, 𝔓'`
of `𝓞 L` over the same prime of `𝓞 K`, if `𝔓` is unramified so is `𝔓'`: they are conjugate, so have
the same ramification index (Mathlib's `Ideal.ramificationIdx_eq_of_isGaloisGroup`), and a prime is
unramified iff its ramification index is `1` (`Ideal.ramificationIdx_eq_one_iff`, the residue fields
being finite). (NSW VIII §1, recalled from algebraic number theory.) -/
-- blueprint: thm:chebotarev
theorem isUnramifiedAt_of_under_eq (L : Type) [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] {Q Q' : HeightOneSpectrum (𝓞 L)} (h : Q.under (𝓞 K) = Q'.under (𝓞 K))
    (hQ : Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal) : Algebra.IsUnramifiedAt (𝓞 K) Q'.asIdeal := by
  have h' : Q.asIdeal.under (𝓞 K) = Q'.asIdeal.under (𝓞 K) :=
    congrArg HeightOneSpectrum.asIdeal h
  have : Q.asIdeal.LiesOver (Q.asIdeal.under (𝓞 K)) := ⟨rfl⟩
  have : Q'.asIdeal.LiesOver (Q.asIdeal.under (𝓞 K)) := ⟨h'⟩
  rw [← Ideal.ramificationIdx_eq_one_iff, ← Ideal.ramificationIdx_eq_of_isGaloisGroup
    (Q.asIdeal.under (𝓞 K)) Q.asIdeal Q'.asIdeal Gal(L/K)]
  exact Ideal.ramificationIdx_eq_one Q.asIdeal (𝓞 K)

/-! ### The abelian case -/

/-- **The primes prime to the modulus are unramified.** For `L / K` abelian with `𝔣(L/K) ∣ 𝔪`, a
prime `𝔭 ∤ 𝔪_f` and a prime `𝔓` of `𝓞 L` over `𝔭`, `𝔓` is unramified over `𝓞 K`: the place `𝔭` is
unramified in `L` (`Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm`, as
`C_K^𝔪 ≤ N_{L/K} C_L`), and the ramification index of the place of `𝔓` is that of `𝔓`
(`ramificationIdx_toFinitePlace`, `Ideal.ramificationIdx_eq_one_iff`). (NSW VIII §3: the conductor
and ramification; standard.) -/
-- blueprint: thm:chebotarev
theorem Modulus.isUnramifiedAt_of_not_dvd (𝔪 : Modulus K) (L : Type) [Field L]
    [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (h : (conductor K L).finite ∣ 𝔪.finite ∧ (conductor K L).infinite ⊆ 𝔪.infinite)
    {P : HeightOneSpectrum (𝓞 K)} (hP : ¬ P.asIdeal ∣ 𝔪.finite) {Q : HeightOneSpectrum (𝓞 L)}
    (hQ : Q.under (𝓞 K) = P) : Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal := by
  have hw : (Q.toFinitePlace L).comap K = P.toFinitePlace K :=
    (HeightOneSpectrum.comap_toFinitePlace K L Q).trans (congrArg _ hQ)
  have he : (Q.toFinitePlace L).ramificationIdx K = 1 :=
    Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm L
      ((Modulus.congruenceSubgroup_le_of_dvd h.1 h.2).trans
        (congruenceSubgroup_conductor_le_range_norm K L).1) hP _ hw
  rw [← Ideal.ramificationIdx_eq_one_iff, ramificationIdx_toFinitePlace]
  exact he

/-- **The Artin symbol of a prime is its Frobenius**, in Mathlib's form: for `L / K` abelian with
`𝔣(L/K) ∣ 𝔪`, a prime `𝔭 ∤ 𝔪_f` and a prime `𝔓` of `𝓞 L` over `𝔭`, the Artin map on ideals sends the
ray class of `𝔭` to `arithFrobAt (𝓞 K) Gal(L/K) 𝔓`: it sends it to the Frobenius of the place of `𝔓`
(`artinMapIdeal_prime_eq_frobenius`), which is `arithFrobAt` at the unramified `𝔓`
(`arithFrobAt_eq_frobenius`, `Modulus.isUnramifiedAt_of_not_dvd`). (NSW VIII §3, (8.1.11); the
ideal-theoretic Artin symbol `(L/K, 𝔭) = Frob_𝔭`.) -/
-- blueprint: thm:chebotarev
theorem artinMapIdeal_ofIdeal_eq_arithFrobAt (𝔪 : Modulus K) (L : Type) [Field L]
    [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (h : (conductor K L).finite ∣ 𝔪.finite ∧ (conductor K L).infinite ⊆ 𝔪.infinite)
    {P : HeightOneSpectrum (𝓞 K)} (hP : ¬ P.asIdeal ∣ 𝔪.finite) {Q : HeightOneSpectrum (𝓞 L)}
    (hQ : Q.under (𝓞 K) = P) :
    artinMapIdeal 𝔪 L h (RayClassGroup.ofIdeal 𝔪 P.asIdeal) =
      Group.Abelianization.of (arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal) := by
  have hw : (Q.toFinitePlace L).comap K = P.toFinitePlace K :=
    (HeightOneSpectrum.comap_toFinitePlace K L Q).trans (congrArg _ hQ)
  -- `P` is prime to `𝔪_f`
  have hcop : P.asIdeal ≠ ⊥ ∧ IsCoprime P.asIdeal 𝔪.finite := by
    rw [and_iff_right P.ne_bot, isCoprime_iff_forall_not_dvd 𝔪.finite_ne_bot]
    exact fun v hv hvP ↦
      hP ((P.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.dvd_iff_le.mp hvP)) ▸ hv)
  rw [arithFrobAt_eq_frobenius Q (𝔪.isUnramifiedAt_of_not_dvd L h hP hQ),
    RayClassGroup.ofIdeal_eq_mk 𝔪 hcop]
  exact artinMapIdeal_prime_eq_frobenius 𝔪 L h P hP _
    (Units.val_mk0 (by simpa using hcop.1)) _ hw

/-- **Čebotarev's density theorem for abelian extensions**, with an error term: for `L / K` abelian
and `τ ∈ Gal(L/K)`, the set `T_τ` of primes `𝔭` of `K` unramified in `L` with `Frob_𝔓 = τ` (`𝔓 ∣ 𝔭`)
satisfies `[L : K] ∑_{𝔭 ∈ T_τ} N𝔭^{-s} - ∑_𝔭 N𝔭^{-s} = O(1)` as `s → 1⁺`, so it has Dirichlet
density `1 / [L : K]`. With `𝔪 = 𝔣(L/K)`, a prime `𝔭 ∤ 𝔪_f` is unramified and lies in `T_τ` iff its
Artin symbol is `τ` (`artinMapIdeal_ofIdeal_eq_arithFrobAt`); so `T_τ` is, up to the finitely many
`𝔭 ∣ 𝔪_f`, the union of the ray classes `c` in the fibre `X` of the surjective Artin map
`Cl_𝔪 → Gal(L/K)` over `τ` (Artin reciprocity, `artinMapIdeal_surjective`), each with
`#Cl_𝔪 ∑_{𝔭 ∈ c} N𝔭^{-s} - ∑_𝔭 N𝔭^{-s} = O(1)`
(`isBigO_natCard_mul_primeIdealZetaSum_rayClass_sub`), and `#X [L : K] = #Cl_𝔪`. (Not in NSW; the
abelian case of NSW (9.1.3), from the density of the primes in a ray class.) -/
-- blueprint: thm:chebotarev
theorem isBigO_finrank_mul_primeIdealZetaSum_arithFrobAt_eq_sub (L : Type) [Field L]
    [NumberField L] [Algebra K L] [IsAbelianGalois K L] (τ : Gal(L/K)) :
    (fun s : ℝ ↦ (Module.finrank K L : ℝ) *
      {P : HeightOneSpectrum (𝓞 K) | ∃ Q : HeightOneSpectrum (𝓞 L),
        Q.asIdeal.LiesOver P.asIdeal ∧ Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal ∧
          arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal = τ}.primeIdealZetaSum s -
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) =O[𝓝[>] 1]
        (fun _ ↦ (1 : ℝ)) := by
  classical
  set 𝔪 := conductor K L
  have h𝔪 : (conductor K L).finite ∣ 𝔪.finite ∧ (conductor K L).infinite ⊆ 𝔪.infinite :=
    ⟨dvd_rfl, subset_rfl⟩
  set A := artinMapIdeal 𝔪 L h𝔪 with hA
  have := RayClassGroup.finite 𝔪
  let := Fintype.ofFinite (RayClassGroup 𝔪)
  have : Finite (Group.Abelianization Gal(L/K)) :=
    Finite.of_equiv _ Group.Abelianization.equivOfIsMulCommutative.toEquiv
  let := Fintype.ofFinite (Group.Abelianization Gal(L/K))
  set T := {P : HeightOneSpectrum (𝓞 K) | ∃ Q : HeightOneSpectrum (𝓞 L),
    Q.asIdeal.LiesOver P.asIdeal ∧ Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal ∧
      arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal = τ} with hT
  set R := {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite ∧
    A (RayClassGroup.ofIdeal 𝔪 P.asIdeal) = Group.Abelianization.of τ} with hR
  -- `T` and `R` agree at the primes not dividing `𝔪_f`, which are all but finitely many
  have hfin : {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite}ᶜ.Finite :=
    (Ideal.finite_factors (I := 𝔪.finite) (by rw [Ideal.zero_eq_bot]; exact 𝔪.finite_ne_bot)
      ).subset fun P hP ↦ not_not.mp hP
  have hTR : symmDiff T R ⊆ {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite}ᶜ := by
    intro P hP hPm
    have hPm : ¬ P.asIdeal ∣ 𝔪.finite := hPm
    have key : P ∈ T ↔ P ∈ R := by
      refine ⟨fun ⟨Q, hQP, _, hQτ⟩ ↦ ⟨hPm, ?_⟩, fun ⟨_, hPτ⟩ ↦ ?_⟩
      · rw [artinMapIdeal_ofIdeal_eq_arithFrobAt 𝔪 L h𝔪 hPm
          (HeightOneSpectrum.ext hQP.over.symm), hQτ]
      · obtain ⟨Q, hQ⟩ := HeightOneSpectrum.exists_under_eq (B := 𝓞 L) P
        refine ⟨Q, ⟨(congrArg HeightOneSpectrum.asIdeal hQ).symm⟩,
          𝔪.isUnramifiedAt_of_not_dvd L h𝔪 hPm hQ, ?_⟩
        rw [artinMapIdeal_ofIdeal_eq_arithFrobAt 𝔪 L h𝔪 hPm hQ] at hPτ
        exact Group.Abelianization.equivOfIsMulCommutative.injective hPτ
    rcases Set.mem_symmDiff.mp hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (key.mp h1)
    · exact h2 (key.mpr h1)
  have h1 := Set.isBigO_primeIdealZetaSum_sub_of_symmDiff_subset hTR
    (Set.isBigO_primeIdealZetaSum_of_finite hfin)
  -- `R` is the disjoint union of the ray classes `c` with Artin symbol `τ`
  set X := Finset.univ.filter fun c : RayClassGroup 𝔪 ↦ A c = Group.Abelianization.of τ with hX
  have h2 (s : ℝ) (hs : 1 < s) : R.primeIdealZetaSum s = ∑ c ∈ X,
      {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite ∧
        RayClassGroup.ofIdeal 𝔪 P.asIdeal = c}.primeIdealZetaSum s := by
    set f : HeightOneSpectrum (𝓞 K) → ℝ := fun P ↦ (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)
    have hf : Summable f := summable_absNorm_heightOneSpectrum_rpow_neg hs
    simp only [Set.primeIdealZetaSum_def]
    rw [tsum_subtype _ f, Finset.sum_congr rfl fun c _ ↦ tsum_subtype _ f,
      ← Summable.tsum_finsetSum fun c _ ↦ hf.indicator _]
    refine tsum_congr fun P ↦ ?_
    simp only [Set.indicator, Set.mem_ofPred_eq, hR]
    by_cases hP : P.asIdeal ∣ 𝔪.finite
    · simp [hP]
    · simp only [hP, not_false_eq_true, true_and, Finset.sum_ite_eq, hX, Finset.mem_filter,
        Finset.mem_univ]
  -- `#X [L : K] = #Cl_𝔪`: the fibres of the surjection `A` all have `#X` elements
  have hAsurj := artinMapIdeal_surjective 𝔪 L h𝔪
  have h4 : (X.card : ℝ) * Module.finrank K L = Nat.card (RayClassGroup 𝔪) := by
    have hcard : Fintype.card (Group.Abelianization Gal(L/K)) = Module.finrank K L := by
      rw [← Nat.card_eq_fintype_card,
        ← Nat.card_congr Group.Abelianization.equivOfIsMulCommutative.toEquiv,
        IsGalois.card_aut_eq_finrank]
    have hfib := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := A) fun _ _ ↦ Finset.mem_univ _
    rw [Finset.sum_congr rfl fun y _ ↦ MonoidHom.card_fiber_eq_of_mem_range A
      (hAsurj y) (hAsurj (Group.Abelianization.of τ)), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Finset.card_univ, hcard] at hfib
    rw [Nat.card_eq_fintype_card, hfib, hX]
    push_cast
    ring
  -- `#Cl_𝔪 ∑_{𝔭 ∈ R} N𝔭^{-s} - #X ∑_𝔭 N𝔭^{-s}` is bounded: a sum over the classes `c ∈ X`
  have h3 := Asymptotics.IsBigO.sum (s := X) fun c _ ↦
    isBigO_natCard_mul_primeIdealZetaSum_rayClass_sub 𝔪 c
  have hN : (Nat.card (RayClassGroup 𝔪) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ((h1.const_mul_left (Module.finrank K L : ℝ)).add
    (h3.const_mul_left ((Module.finrank K L : ℝ) / Nat.card (RayClassGroup 𝔪)))).congr' ?_
      EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  rw [Finset.sum_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, ← h2 s hs, Finset.sum_const,
    nsmul_eq_mul]
  field_simp
  linear_combination (-(Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) * h4

/-! ### Deuring's reduction -/

/-- **Deuring's reduction.** Let `K ⊆ M ⊆ L` be number fields with `L / K` Galois and `Gal(L/M)`
cyclic, generated by `σ`, of order `f`. Then `f ∑ N(𝔓 ∩ 𝓞 K)^{-s} - ∑_𝔭 N𝔭^{-s} = O(1)` as `s → 1⁺`,
the first sum over the primes `𝔓` of `𝓞 L` unramified over `𝓞 K` with `Frob_𝔓 = σ` in `Gal(L/K)`.

For such a `𝔓`, `σ` fixes `M`, so `𝔮 = 𝔓 ∩ 𝓞 M` has degree `1` over `𝔭 = 𝔓 ∩ 𝓞 K`
(`natCard_quotient_under_eq_of_isArithFrobAt`) and `σ` is the Frobenius of `𝔓` over `M`
(`isArithFrobAt_restrictScalars_iff`); `Gal(L/M) = ⟨σ⟩` fixes `𝔓`, so `𝔓` is the only prime over
`𝔮`, and `𝔓 ↦ 𝔮` is injective (Mathlib's `Algebra.IsInvariant.exists_smul_of_under_eq`). Its image
is, up to the primes of `M` of degree `≥ 2` over `K`
(`isBigO_primeIdealZetaSum_absNorm_ne_absNorm_under`) and the finitely many over the primes of `K`
ramified in `L`, the set of primes `𝔮` of `M` with Frobenius `σ` in the abelian `L / M` (uniqueness
of the Frobenius, `arithFrobAt_eq_of_isArithFrobAt`), whose prime zeta sum is
`(1 / f) log (1 / (s - 1)) + O(1)` (`isBigO_finrank_mul_primeIdealZetaSum_arithFrobAt_eq_sub`,
`[L : M] = f`). The prime zeta sums of `M` and `K` are both `log (1 / (s - 1)) + O(1)`
(`Set.isBigO_primeIdealZetaSum_univ_add_log`). (Not in NSW: Deuring's reduction of NSW (9.1.3) to
the cyclic case.) -/
-- blueprint: thm:chebotarev
theorem isBigO_orderOf_mul_tsum_arithFrobAt_eq_sub (L : Type) [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (M : Type) [Field M] [NumberField M] [Algebra K M]
    [Algebra M L] [IsScalarTower K M L] (σ : Gal(L/M))
    (hσ : ∀ τ : Gal(L/M), τ ∈ Subgroup.zpowers σ) :
    (fun s : ℝ ↦ (orderOf σ : ℝ) * ∑' Q : {Q : HeightOneSpectrum (𝓞 L) |
        Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal ∧
          arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal = σ.restrictScalars K},
        (Ideal.absNorm (Q.val.under (𝓞 K)).asIdeal : ℝ) ^ (-s) -
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) =O[𝓝[>] 1]
        (fun _ ↦ (1 : ℝ)) := by
  classical
  have : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
  have htop : Subgroup.zpowers σ = ⊤ := eq_top_iff.mpr fun τ _ ↦ hσ τ
  have : IsCyclic Gal(L/M) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨σ, htop⟩
  have : IsMulCommutative Gal(L/M) := IsCyclic.isMulCommutative
  have : IsAbelianGalois M L := ⟨⟩
  -- `[L : M] = ord(σ)`
  have hLM : Module.finrank M L = orderOf σ := by
    rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_zpowers σ, htop, Subgroup.card_top]
  set 𝒬 := {Q : HeightOneSpectrum (𝓞 L) | Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal ∧
    arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal = σ.restrictScalars K} with h𝒬
  set T := {𝔮 : HeightOneSpectrum (𝓞 M) | ∃ Q : HeightOneSpectrum (𝓞 L),
    Q.asIdeal.LiesOver 𝔮.asIdeal ∧ Algebra.IsUnramifiedAt (𝓞 M) Q.asIdeal ∧
      arithFrobAt (𝓞 M) Gal(L/M) Q.asIdeal = σ} with hT
  set u : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 M) := fun Q ↦ Q.under (𝓞 M) with hu
  -- at `𝔓 ∈ 𝒬`, `σ` is a Frobenius over `K`, so `N(𝔓 ∩ 𝓞 M) = N(𝔓 ∩ 𝓞 K)` and `σ` is a Frobenius
  -- over `M`
  have hfrobK (Q : HeightOneSpectrum (𝓞 L)) (hQ : Q ∈ 𝒬) :
      IsArithFrobAt (𝓞 K) (σ.restrictScalars K) Q.asIdeal :=
    hQ.2 ▸ IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal
  have hnorm (Q : HeightOneSpectrum (𝓞 L)) (hQ : Q ∈ 𝒬) :
      Nat.card (𝓞 M ⧸ Q.asIdeal.under (𝓞 M)) = Nat.card (𝓞 K ⧸ Q.asIdeal.under (𝓞 K)) :=
    natCard_quotient_under_eq_of_isArithFrobAt L M σ Q (hfrobK Q hQ)
  have hfrobM (Q : HeightOneSpectrum (𝓞 L)) (hQ : Q ∈ 𝒬) :
      IsArithFrobAt (𝓞 M) σ Q.asIdeal :=
    (isArithFrobAt_restrictScalars_iff σ (hnorm Q hQ)).mp (hfrobK Q hQ)
  -- `𝔓 ↦ 𝔓 ∩ 𝓞 M` is injective on `𝒬`: `Gal(L/M) = ⟨σ⟩` fixes `𝔓`
  have hinj : Set.InjOn u 𝒬 := by
    intro Q hQ Q' _ h
    obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 M) (𝓞 L) Gal(L/M)
      Q.asIdeal Q'.asIdeal (congrArg HeightOneSpectrum.asIdeal h)
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσ τ)
    have hstab := Subgroup.zpow_mem _ (hfrobM Q hQ).mem_stabilizer k
    rw [MulAction.mem_stabilizer_iff] at hstab
    exact HeightOneSpectrum.ext (hτ.trans hstab).symm
  -- so `∑_{𝔓 ∈ 𝒬} N(𝔓 ∩ 𝓞 K)^{-s}` is the prime zeta sum of `M` over the image of `𝒬`
  have h3 (s : ℝ) : ∑' Q : 𝒬, (Ideal.absNorm (Q.val.under (𝓞 K)).asIdeal : ℝ) ^ (-s) =
      (u '' 𝒬).primeIdealZetaSum s := by
    rw [Set.primeIdealZetaSum_def, tsum_image (fun 𝔮 : HeightOneSpectrum (𝓞 M) ↦
      (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-s)) hinj]
    refine tsum_congr fun Q ↦ ?_
    rw [hu, Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard, HeightOneSpectrum.under_asIdeal,
      HeightOneSpectrum.under_asIdeal, hnorm Q.val Q.prop]
  -- the image of `𝒬` is `T` up to the primes of `M` of degree `≥ 2` over `K` and the finitely many
  -- primes of `M` over a prime of `K` ramified in `L`
  set E₁ := {𝔮 : HeightOneSpectrum (𝓞 M) |
    Ideal.absNorm 𝔮.asIdeal ≠ Ideal.absNorm (𝔮.under (𝓞 K)).asIdeal} with hE₁
  set E₂ := (fun 𝔮 : HeightOneSpectrum (𝓞 M) ↦ 𝔮.under (𝓞 K)) ⁻¹'
    ((fun Q : HeightOneSpectrum (𝓞 L) ↦ Q.under (𝓞 K)) ''
      {Q | ¬ Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal}) with hE₂
  have hE₂fin : E₂.Finite :=
    ((HeightOneSpectrum.finite_setOf_not_isUnramifiedAt (A := 𝓞 K) (B := 𝓞 L) K L).image
      _).preimage' fun P _ ↦ HeightOneSpectrum.finite_setOf_under_eq P
  have h4 : symmDiff T (u '' 𝒬) ⊆ E₁ ∪ E₂ := by
    intro 𝔮 h𝔮
    rcases Set.mem_symmDiff.mp h𝔮 with ⟨hT𝔮, hn⟩ | ⟨⟨Q, hQ, rfl⟩, hn⟩
    · -- a `𝔮 ∈ T` of degree `1` over an unramified prime is the image of a prime of `𝒬`
      by_contra hE
      rw [Set.mem_union, not_or] at hE
      obtain ⟨hE1, hE2⟩ := hE
      obtain ⟨Q, hQ𝔮, hQunr, hQσ⟩ := hT𝔮
      have hQu : Q.under (𝓞 M) = 𝔮 := HeightOneSpectrum.ext hQ𝔮.over.symm
      have hQK : Q.under (𝓞 K) = 𝔮.under (𝓞 K) := by
        rw [← hQu]
        exact HeightOneSpectrum.ext (Ideal.under_under (B := 𝓞 M) Q.asIdeal).symm
      have hunrK : Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal := by
        by_contra h
        exact hE2 ⟨Q, h, hQK⟩
      have hN : Nat.card (𝓞 M ⧸ Q.asIdeal.under (𝓞 M)) =
          Nat.card (𝓞 K ⧸ Q.asIdeal.under (𝓞 K)) := by
        have h := not_not.mp hE1
        rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard, ← hQK, ← hQu,
          HeightOneSpectrum.under_asIdeal, HeightOneSpectrum.under_asIdeal] at h
        exact h
      have hfrob : IsArithFrobAt (𝓞 M) σ Q.asIdeal :=
        hQσ ▸ IsArithFrobAt.arithFrobAt (𝓞 M) Gal(L/M) Q.asIdeal
      exact hn ⟨Q, ⟨hunrK, arithFrobAt_eq_of_isArithFrobAt L hunrK
        ((isArithFrobAt_restrictScalars_iff σ hN).mpr hfrob)⟩, hQu⟩
    · -- the image of `𝔓 ∈ 𝒬` lies in `T`
      have : Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal := hQ.1
      have hunrM : Algebra.IsUnramifiedAt (𝓞 M) Q.asIdeal :=
        Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 K) Q.asIdeal
      exact absurd ⟨Q, ⟨rfl⟩, hunrM, arithFrobAt_eq_of_isArithFrobAt (K := M) L hunrM
        (hfrobM Q hQ)⟩ hn
  have h5 := Set.isBigO_primeIdealZetaSum_sub_of_symmDiff_subset h4
    (Set.isBigO_primeIdealZetaSum_union (isBigO_primeIdealZetaSum_absNorm_ne_absNorm_under M)
      (Set.isBigO_primeIdealZetaSum_of_finite hE₂fin))
  -- the abelian case for `L / M`, and `∑_𝔮 N𝔮^{-s} - ∑_𝔭 N𝔭^{-s} = O(1)`
  have hab := isBigO_finrank_mul_primeIdealZetaSum_arithFrobAt_eq_sub (K := M) L σ
  have hlog := (Set.isBigO_primeIdealZetaSum_univ_add_log (K := M)).sub
    (Set.isBigO_primeIdealZetaSum_univ_add_log (K := K))
  refine (((h5.const_mul_left (-(orderOf σ : ℝ))).add hab).add hlog).congr' ?_ EventuallyEq.rfl
  filter_upwards with s
  rw [h3, hLM]
  ring

/-- **The primes over the primes with Frobenius class `C`.** For `L / K` Galois, `σ₀ ∈ Gal(L/K)` of
order `f`, `C` its conjugacy class and `s > 1`: `f ∑ N(𝔓 ∩ 𝓞 K)^{-s} = [L : K] ∑_{𝔭 ∈ S_C} N𝔭^{-s}`,
the first sum over the primes `𝔓` of `𝓞 L` unramified over `𝓞 K` with `Frob_𝔓 ∈ C`, `S_C` the primes
of `K` below them. Grouping the `𝔓` over the primes `𝔭` below (`HasSum.tsum_fiberwise`): over
`𝔭 ∈ S_C` every `𝔓` counts, being unramified (`isUnramifiedAt_of_under_eq`) with Frobenius conjugate
to one in `C` (Mathlib's `isConj_arithFrobAt`); there are `g = [L : K] / (e f(𝔓|𝔭))` of them
(`natCard_under_mul_ramificationIdxIn_mul_inertiaDegIn`), with `e = 1` and `f(𝔓|𝔭)` the order of
`Frob_𝔓` (`orderOf_arithFrobAt`), which is `f`; over `𝔭 ∉ S_C` none counts. (Not in NSW.) -/
-- blueprint: thm:chebotarev
theorem orderOf_mul_tsum_arithFrobAt_mem_eq (L : Type) [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (σ₀ : Gal(L/K)) {s : ℝ} (hs : 1 < s) :
    (orderOf σ₀ : ℝ) * ∑' Q : {Q : HeightOneSpectrum (𝓞 L) |
        Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal ∧
          arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal ∈ (ConjClasses.mk σ₀).carrier},
        (Ideal.absNorm (Q.val.under (𝓞 K)).asIdeal : ℝ) ^ (-s) =
      Module.finrank K L * {P : HeightOneSpectrum (𝓞 K) | ∃ Q : HeightOneSpectrum (𝓞 L),
        Q.asIdeal.LiesOver P.asIdeal ∧ Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal ∧
          arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal ∈ (ConjClasses.mk σ₀).carrier}.primeIdealZetaSum
        s := by
  classical
  set 𝒬 := {Q : HeightOneSpectrum (𝓞 L) | Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal ∧
    arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal ∈ (ConjClasses.mk σ₀).carrier} with h𝒬
  set S := {P : HeightOneSpectrum (𝓞 K) | ∃ Q : HeightOneSpectrum (𝓞 L),
    Q.asIdeal.LiesOver P.asIdeal ∧ Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal ∧
      arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal ∈ (ConjClasses.mk σ₀).carrier} with hS
  set g : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 K) := fun Q ↦ Q.under (𝓞 K) with hg
  set F : HeightOneSpectrum (𝓞 L) → ℝ := fun Q ↦ (Ideal.absNorm (g Q).asIdeal : ℝ) ^ (-s) with hF
  have hFs : Summable F := summable_absNorm_under_rpow_neg L hs
  -- group the primes of `𝒬` by the primes of `K` below
  have hfib := ((hFs.indicator 𝒬).hasSum.tsum_fiberwise g).mul_left (orderOf σ₀ : ℝ)
  rw [← tsum_subtype 𝒬 F] at hfib
  refine hfib.unique ?_
  rw [Set.primeIdealZetaSum_def, tsum_subtype S (fun P : HeightOneSpectrum (𝓞 K) ↦
    (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))]
  refine (((summable_absNorm_heightOneSpectrum_rpow_neg hs).indicator S).hasSum.mul_left
    (Module.finrank K L : ℝ)).congr_fun fun P ↦ ?_
  -- the fibre over `P`
  by_cases hP : P ∈ S
  · -- every prime `𝔓 ∣ P` lies in `𝒬`, and there are `[L : K] / f` of them
    obtain ⟨Q₀, hQ₀P, hQ₀unr, hQ₀C⟩ := id hP
    have hQ₀ : g Q₀ = P := HeightOneSpectrum.ext hQ₀P.over.symm
    have hmem (Q : (g ⁻¹' {P} : Set (HeightOneSpectrum (𝓞 L)))) : Q.val ∈ 𝒬 := by
      have hQ : Q₀.under (𝓞 K) = Q.val.under (𝓞 K) := hQ₀.trans Q.prop.symm
      refine ⟨isUnramifiedAt_of_under_eq L hQ hQ₀unr, ?_⟩
      rw [ConjClasses.mem_carrier_iff_mk_eq] at hQ₀C ⊢
      rw [← hQ₀C, ConjClasses.mk_eq_mk_iff_isConj]
      exact (isConj_arithFrobAt (𝓞 K) Gal(L/K) Q₀.asIdeal Q.val.asIdeal
        (congrArg HeightOneSpectrum.asIdeal hQ)).symm
    have hval (Q : (g ⁻¹' {P} : Set (HeightOneSpectrum (𝓞 L)))) :
        𝒬.indicator F Q.val = (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
      rw [Set.indicator_of_mem (hmem Q), hF]
      beta_reduce
      rw [show g Q.val = P from Q.prop]
    rw [tsum_congr hval, tsum_const, nsmul_eq_mul, Set.indicator_of_mem hP, ← mul_assoc]
    congr 1
    -- `#{𝔓 ∣ P} · f = [L : K]`
    have hcard := natCard_under_mul_ramificationIdxIn_mul_inertiaDegIn L P
    have : Q₀.asIdeal.LiesOver P.asIdeal := hQ₀P
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx P.asIdeal Q₀.asIdeal Gal(L/K),
      Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal Q₀.asIdeal Gal(L/K),
      Ideal.ramificationIdx_eq_one Q₀.asIdeal (𝓞 K), one_mul, ← orderOf_arithFrobAt L hQ₀unr]
      at hcard
    have hord : orderOf (arithFrobAt (𝓞 K) Gal(L/K) Q₀.asIdeal) = orderOf σ₀ := by
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hQ₀C
      obtain ⟨c, hc⟩ := hQ₀C
      exact SemiconjBy.orderOf_eq _ hc
    rw [hord] at hcard
    have hfibcard : Nat.card (g ⁻¹' {P}) = Nat.card {Q : HeightOneSpectrum (𝓞 L) //
        Q.under (𝓞 K) = P} := rfl
    rw [hfibcard, ← hcard]
    push_cast
    ring
  · -- no prime `𝔓 ∣ P` lies in `𝒬`
    have hzero (Q : (g ⁻¹' {P} : Set (HeightOneSpectrum (𝓞 L)))) : 𝒬.indicator F Q.val = 0 := by
      refine Set.indicator_of_notMem (fun hQ ↦ hP ⟨Q.val, ⟨?_⟩, hQ⟩) _
      exact (congrArg HeightOneSpectrum.asIdeal (show g Q.val = P from Q.prop)).symm
    rw [tsum_congr hzero, tsum_zero, mul_zero, Set.indicator_of_notMem hP, mul_zero]

/-! ### Čebotarev's density theorem -/

/-- **Čebotarev's density theorem.** For `L / K` a finite Galois extension of number fields and `C`
a conjugacy class of `Gal(L/K)`, the primes `𝔭` of `K` unramified in `L` whose Frobenius `Frob_𝔓`
(for a prime `𝔓 ∣ 𝔭` of `𝓞 L`) lies in `C` have Dirichlet density `#C / [L : K]`. (NSW (9.1.3);
proof not in NSW: Deuring's reduction to the cyclic case and
`NumberField.hasDirichletDensity_rayClass`.)

Let `f` be the order of the elements of `C`. For `σ ∈ C`, with `M` the fixed field of `⟨σ⟩`,
Deuring's reduction (`isBigO_orderOf_mul_tsum_arithFrobAt_eq_sub`, through the abelian case
`isBigO_finrank_mul_primeIdealZetaSum_arithFrobAt_eq_sub` for `L / M`) gives
`f a_σ(s) - ∑_𝔭 N𝔭^{-s} = O(1)`, `a_σ(s) = ∑ N(𝔓 ∩ 𝓞 K)^{-s}` over the unramified primes `𝔓` of
`𝓞 L` with `Frob_𝔓 = σ`. Summing over `σ ∈ C`, `f ∑_{σ ∈ C} a_σ(s) = [L : K] ∑_{𝔭 ∈ S_C} N𝔭^{-s}`
(`orderOf_mul_tsum_arithFrobAt_mem_eq`), so `[L : K] ∑_{𝔭 ∈ S_C} N𝔭^{-s} - #C ∑_𝔭 N𝔭^{-s} = O(1)`,
and `S_C` has density `#C / [L : K]` (`Set.hasDirichletDensity_of_isBigO`). -/
-- blueprint: thm:chebotarev
theorem hasDirichletDensity_arithFrobAt_mem_conjClass (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (C : ConjClasses Gal(L/K)) :
    NumberField.Set.HasDirichletDensity
      {𝔭 : HeightOneSpectrum (𝓞 K) | ∃ P : HeightOneSpectrum (𝓞 L),
        P.asIdeal.LiesOver 𝔭.asIdeal ∧ Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal ∧
          arithFrobAt (𝓞 K) Gal(L/K) P.asIdeal ∈ C.carrier}
      (Nat.card C.carrier / Module.finrank K L) := by
  classical
  obtain ⟨σ₀, rfl⟩ := ConjClasses.mk_surjective C
  -- the elements of the class, all of order `f = ord(σ₀)`
  set Cf := Finset.univ.filter fun σ : Gal(L/K) ↦ σ ∈ (ConjClasses.mk σ₀).carrier with hCf
  have hcard : Nat.card (ConjClasses.mk σ₀).carrier = Cf.card := by
    have hCs : (Cf : Set Gal(L/K)) = (ConjClasses.mk σ₀).carrier := by
      ext σ
      simp [hCf]
    rw [← hCs, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hσ₀ : σ₀ ∈ Cf := by
    rw [hCf, Finset.mem_filter, ConjClasses.mem_carrier_iff_mk_eq]
    exact ⟨Finset.mem_univ _, rfl⟩
  have hC0 : (Cf.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem hσ₀)
  have hord (σ : Gal(L/K)) (hσ : σ ∈ Cf) : orderOf σ = orderOf σ₀ := by
    rw [hCf, Finset.mem_filter, ConjClasses.mem_carrier_iff_mk_eq,
      ConjClasses.mk_eq_mk_iff_isConj] at hσ
    obtain ⟨c, hc⟩ := hσ.2
    exact SemiconjBy.orderOf_eq _ hc
  -- Deuring's reduction for each `σ`, with `M` the fixed field of `⟨σ⟩`
  have hD (σ : Gal(L/K)) : (fun s : ℝ ↦ (orderOf σ : ℝ) * ∑' Q : {Q : HeightOneSpectrum (𝓞 L) |
        Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal ∧ arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal = σ},
        (Ideal.absNorm (Q.val.under (𝓞 K)).asIdeal : ℝ) ^ (-s) -
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) =O[𝓝[>] 1]
        (fun _ ↦ (1 : ℝ)) := by
    generalize hM : IntermediateField.fixedField (Subgroup.zpowers σ) = M
    have hfix : M.fixingSubgroup = Subgroup.zpowers σ :=
      hM ▸ IntermediateField.fixingSubgroup_fixedField _
    have hσM : σ ∈ M.fixingSubgroup := hfix ▸ Subgroup.mem_zpowers σ
    -- `σ` as an element of `Gal(L/M)`, which it generates
    set σ' : Gal(L/M) := M.fixingSubgroupEquiv ⟨σ, hσM⟩ with hσ'def
    have hσ' : σ'.restrictScalars K = σ := AlgEquiv.ext fun _ ↦ rfl
    have hgen (τ : Gal(L/M)) : τ ∈ Subgroup.zpowers σ' := by
      have h : ((M.fixingSubgroupEquiv.symm τ : M.fixingSubgroup) : Gal(L/K)) ∈
          Subgroup.zpowers σ := by
        rw [← hfix]
        exact (M.fixingSubgroupEquiv.symm τ).prop
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
      refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
      rw [hσ'def, ← map_zpow, ← M.fixingSubgroupEquiv.apply_symm_apply τ]
      congr 1
      exact Subtype.ext (by rw [SubgroupClass.coe_zpow]; exact hk)
    have hordσ : orderOf σ' = orderOf σ := by
      rw [hσ'def, MulEquiv.orderOf_eq, Subgroup.orderOf_mk]
    have h := isBigO_orderOf_mul_tsum_arithFrobAt_eq_sub (K := K) L M σ' hgen
    rwa [hσ', hordσ] at h
  -- summing over `σ ∈ C`: `[L : K] ∑_{𝔭 ∈ S_C} N𝔭^{-s} - #C ∑_𝔭 N𝔭^{-s} = O(1)`
  have hsum := Asymptotics.IsBigO.sum (s := Cf) fun σ _ ↦ hD σ
  have key : (fun s : ℝ ↦ (Module.finrank K L : ℝ) *
      {P : HeightOneSpectrum (𝓞 K) | ∃ Q : HeightOneSpectrum (𝓞 L),
        Q.asIdeal.LiesOver P.asIdeal ∧ Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal ∧
          arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal ∈ (ConjClasses.mk σ₀).carrier}.primeIdealZetaSum
        s - Cf.card * (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) =O[𝓝[>] 1]
      (fun _ ↦ (1 : ℝ)) := by
    refine hsum.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    set F : HeightOneSpectrum (𝓞 L) → ℝ := fun Q ↦
      (Ideal.absNorm (Q.under (𝓞 K)).asIdeal : ℝ) ^ (-s) with hF
    have hFs : Summable F := summable_absNorm_under_rpow_neg L hs
    -- `∑_{σ ∈ C} a_σ(s)` is the sum over the unramified `𝔓` with `Frob_𝔓 ∈ C`
    have hA : ∑ σ ∈ Cf, ∑' Q : {Q : HeightOneSpectrum (𝓞 L) |
        Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal ∧ arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal = σ},
          F Q = ∑' Q : {Q : HeightOneSpectrum (𝓞 L) | Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal ∧
            arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal ∈ (ConjClasses.mk σ₀).carrier}, F Q := by
      rw [tsum_subtype _ F, Finset.sum_congr rfl fun σ _ ↦ tsum_subtype _ F,
        ← Summable.tsum_finsetSum fun σ _ ↦ hFs.indicator _]
      refine tsum_congr fun Q ↦ ?_
      simp only [Set.indicator, Set.mem_ofPred_eq]
      by_cases hQ : Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal
      · simp only [hQ, true_and]
        rw [Finset.sum_ite_eq]
        simp only [hCf, Finset.mem_filter, Finset.mem_univ, true_and]
      · simp [hQ]
    rw [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_congr rfl fun σ hσ ↦ by rw [hord σ hσ], ← Finset.mul_sum, hA,
      orderOf_mul_tsum_arithFrobAt_mem_eq L σ₀ hs]
  -- so `S_C` has density `1 / ([L : K] / #C) = #C / [L : K]`
  have h := Set.hasDirichletDensity_of_isBigO (c := (Module.finrank K L : ℝ) / Cf.card)
    (div_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') hC0)
    ((key.const_mul_left (Cf.card : ℝ)⁻¹).congr_left fun s ↦ by field_simp)
  rwa [one_div_div, ← hcard] at h

/-- **Dirichlet densities are subadditive.** If `S ⊆ T ∪ U` and `S`, `T`, `U` have Dirichlet
densities `a`, `b`, `c`, then `a ≤ b + c`: for `s > 1` the series of positive terms satisfy
`∑_{𝔭 ∈ S} N𝔭^{-s} ≤ ∑_{𝔭 ∈ T} N𝔭^{-s} + ∑_{𝔭 ∈ U} N𝔭^{-s}` (summable,
`summable_absNorm_heightOneSpectrum_rpow_neg`), so their ratios to `∑_𝔭 N𝔭^{-s}` do, and the
inequality passes to the limits (`Set.hasDirichletDensity_iff`). (Not in NSW; standard, for the
density of NSW (9.1.2).) -/
-- blueprint: thm:bauer
theorem Set.HasDirichletDensity.le_add_of_subset_union {S T U : Set (HeightOneSpectrum (𝓞 K))}
    {a b c : ℝ} (hS : S.HasDirichletDensity a) (hT : T.HasDirichletDensity b)
    (hU : U.HasDirichletDensity c) (h : S ⊆ T ∪ U) : a ≤ b + c := by
  rw [Set.hasDirichletDensity_iff] at hS hT hU
  refine le_of_tendsto_of_tendsto hS (hT.add hU) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Set.primeIdealZetaSum_nonneg _ s)
  -- termwise, `1_S N𝔭^{-s} ≤ 1_T N𝔭^{-s} + 1_U N𝔭^{-s}`
  set f : HeightOneSpectrum (𝓞 K) → ℝ := fun P ↦ (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)
  have hf := summable_absNorm_heightOneSpectrum_rpow_neg (K := K) hs
  simp only [Set.primeIdealZetaSum_def]
  rw [tsum_subtype S f, tsum_subtype T f, tsum_subtype U f,
    ← (hf.indicator T).tsum_add (hf.indicator U)]
  refine (hf.indicator S).tsum_le_tsum (fun P ↦ ?_) ((hf.indicator T).add (hf.indicator U))
  have h0 (A : Set (HeightOneSpectrum (𝓞 K))) : 0 ≤ A.indicator f P :=
    Set.indicator_nonneg (fun _ _ ↦ by positivity) P
  by_cases hPS : P ∈ S
  · rw [Set.indicator_of_mem hPS]
    rcases h hPS with hPT | hPU
    · rw [Set.indicator_of_mem hPT]
      linarith [h0 U]
    · rw [Set.indicator_of_mem hPU]
      linarith [h0 T]
  · rw [Set.indicator_of_notMem hPS]
    linarith [h0 T, h0 U]

/-- **Restriction and rings of integers.** For a tower `F ⊆ L ⊆ M` of fields with `L / F` normal
and `σ ∈ Gal(M/F)`, the restriction `σ|_L ∈ Gal(L/F)` (Mathlib's `AlgEquiv.restrictNormalHom`)
acts on `𝓞 L` compatibly with `σ` on `𝓞 M`: `σ|_L(x) = σ(x)` for `x ∈ 𝓞 L ⊆ 𝓞 M`. (Not in
NSW; standard.) -/
-- blueprint: thm:bauer
theorem RingOfIntegers.algebraMap_restrictNormalHom_smul {F L M : Type*} [Field F] [Field L]
    [Field M] [Algebra F L] [Algebra F M] [Algebra L M] [IsScalarTower F L M] [Normal F L]
    (σ : Gal(M/F)) (x : 𝓞 L) :
    algebraMap (𝓞 L) (𝓞 M) (AlgEquiv.restrictNormalHom L σ • x) =
      σ • algebraMap (𝓞 L) (𝓞 M) x := by
  ext
  exact AlgEquiv.restrictNormal_commutes σ L x

open scoped Pointwise in
/-- **Restriction and primes.** For a tower `F ⊆ L ⊆ M` of fields with `L / F` normal, an ideal
`𝔔` of `𝓞 M` and `σ ∈ Gal(M/F)`, `σ|_L (𝔔 ∩ 𝓞 L) = σ(𝔔) ∩ 𝓞 L`
(`RingOfIntegers.algebraMap_restrictNormalHom_smul`; the analogue of Mathlib's
`IsGaloisGroup.restrictHom_smul_under` for `AlgEquiv.restrictNormalHom`). (Not in NSW;
standard.) -/
-- blueprint: thm:bauer
theorem RingOfIntegers.restrictNormalHom_smul_under {F L M : Type*} [Field F] [Field L] [Field M]
    [Algebra F L] [Algebra F M] [Algebra L M] [IsScalarTower F L M] [Normal F L]
    (σ : Gal(M/F)) (𝔔 : Ideal (𝓞 M)) :
    AlgEquiv.restrictNormalHom L σ • 𝔔.under (𝓞 L) = (σ • 𝔔).under (𝓞 L) := by
  ext x
  simp [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    RingOfIntegers.algebraMap_restrictNormalHom_smul]

open scoped Pointwise in
/-- **Above a prime splitting completely in `L`, the decomposition group fixes `L`.** For a tower
`K ⊆ L ⊆ M` with `L / K` finite Galois, a prime `𝔭` of `𝓞 K` splitting completely in `L` and a
prime `𝔔` of `𝓞 M` over `𝔭`, the decomposition group `G_𝔔 = stab(𝔔)` of `𝔔` in `Gal(M/K)`
lies in the kernel `Gal(M/L)` of the restriction to `L`: the restriction of `σ ∈ G_𝔔` stabilises
`𝔔 ∩ 𝓞 L` (`RingOfIntegers.restrictNormalHom_smul_under`), whose decomposition group in `Gal(L/K)`
has order `e f = 1` (Mathlib's `Ideal.card_stabilizer_eq`, `mem_splitsCompletelySet_iff`). (NSW
VIII §1 recalls decomposition groups; standard.) -/
-- blueprint: thm:bauer
theorem stabilizer_le_ker_restrictNormalHom {L M : Type} [Field L] [NumberField L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [FiniteDimensional K L]
    [IsGalois K L] {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ splitsCompletelySet K L)
    (𝔔 : Ideal (𝓞 M)) [𝔔.IsPrime] [𝔔.LiesOver 𝔭.asIdeal] :
    MulAction.stabilizer Gal(M/K) 𝔔 ≤ (AlgEquiv.restrictNormalHom L).ker := by
  intro σ hσ
  obtain ⟨he, hf⟩ := (mem_splitsCompletelySet_iff L 𝔭).mp h𝔭
  have : (𝔔.under (𝓞 L)).LiesOver 𝔭.asIdeal := Ideal.LiesOver.tower_bot 𝔔 _ 𝔭.asIdeal
  -- the decomposition group of `𝔔 ∩ 𝓞 L` in `Gal(L/K)` has order `e f = 1`
  have hcard := Ideal.card_stabilizer_eq (G := Gal(L/K)) 𝔭.asIdeal (𝔔.under (𝓞 L))
  rw [he, hf, mul_one] at hcard
  have hmem : AlgEquiv.restrictNormalHom L σ ∈ MulAction.stabilizer Gal(L/K) (𝔔.under (𝓞 L)) := by
    rw [MulAction.mem_stabilizer_iff, RingOfIntegers.restrictNormalHom_smul_under,
      MulAction.mem_stabilizer_iff.mp hσ]
  rw [Subgroup.eq_bot_of_card_eq _ hcard] at hmem
  exact hmem

omit [NumberField K] in
/-- **Primes splitting completely split completely in subextensions.** For a tower `K ⊆ L ⊆ M`,
a prime `𝔭` of `𝓞 K` splitting completely in `M` splits completely in `L`: a prime `𝔓` of
`𝓞 L` over `𝔭` lies under a prime `𝔔` of `𝓞 M` (`HeightOneSpectrum.exists_under_eq`), and
`e(𝔔|𝔭) = e(𝔓|𝔭) e(𝔔|𝔓)`, `f(𝔔|𝔭) = f(𝔓|𝔭) f(𝔔|𝔓)` (Mathlib's
`Ideal.ramificationIdx_tower`, `Ideal.inertiaDeg_tower`). (Not in NSW; standard.) -/
-- blueprint: thm:bauer
theorem splitsCompletelySet_subset_of_isScalarTower {L M : Type} [Field L] [NumberField L]
    [Field M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    splitsCompletelySet K M ⊆ splitsCompletelySet K L := by
  intro 𝔭 h𝔭 𝔓 h𝔓
  obtain ⟨𝔔, h𝔔⟩ := HeightOneSpectrum.exists_under_eq (B := 𝓞 M) 𝔓
  have : 𝔔.asIdeal.LiesOver 𝔓.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal h𝔔).symm⟩
  have : 𝔔.asIdeal.LiesOver 𝔭.asIdeal := Ideal.LiesOver.trans 𝔔.asIdeal 𝔓.asIdeal 𝔭.asIdeal
  obtain ⟨he, hf⟩ := h𝔭 𝔔 this
  rw [Ideal.ramificationIdx_tower 𝔓.asIdeal 𝔔.asIdeal] at he
  rw [Ideal.inertiaDeg_tower 𝔓.asIdeal 𝔔.asIdeal] at hf
  exact ⟨Nat.eq_one_of_mul_eq_one_right he, Nat.eq_one_of_mul_eq_one_right hf⟩

open scoped Pointwise in
/-- **Completely split primes of a compositum.** For finite Galois extensions `L`, `L'` of `K`
inside a field `E`, `cs(LL'/K) = cs(L/K) ∩ cs(L'/K)`. `⊆`:
`splitsCompletelySet_subset_of_isScalarTower`. `⊇`: for `𝔭 ∈ cs(L/K) ∩ cs(L'/K)` and a prime `𝔔`
of `𝓞 (LL')` over `𝔭`, the decomposition group `G_𝔔 ≤ Gal(LL'/K)` fixes `L` and `L'`
(`stabilizer_le_ker_restrictNormalHom`), hence is trivial (Mathlib's
`IntermediateField.restrictNormalHomSupProd_injective`); it has order `e f`
(`Ideal.card_stabilizer_eq`), so `e = f = 1` (`mem_splitsCompletelySet_iff`). (Not in NSW;
standard.) -/
-- blueprint: thm:bauer
theorem splitsCompletelySet_sup {E : Type} [Field E] [Algebra K E] (L L' : IntermediateField K E)
    [FiniteDimensional K L] [FiniteDimensional K L'] [IsGalois K L] [IsGalois K L'] :
    splitsCompletelySet K ↥(L ⊔ L') = splitsCompletelySet K L ∩ splitsCompletelySet K L' := by
  have := NumberField.of_module_finite K L
  have := NumberField.of_module_finite K L'
  have := NumberField.of_module_finite K ↥(L ⊔ L')
  let : Algebra L ↥(L ⊔ L') := (IntermediateField.inclusion le_sup_left).toAlgebra
  let : Algebra L' ↥(L ⊔ L') := (IntermediateField.inclusion le_sup_right).toAlgebra
  have : IsScalarTower K L ↥(L ⊔ L') := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K L' ↥(L ⊔ L') := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine subset_antisymm (fun 𝔭 h𝔭 ↦ ⟨splitsCompletelySet_subset_of_isScalarTower h𝔭,
    splitsCompletelySet_subset_of_isScalarTower h𝔭⟩) ?_
  rintro 𝔭 ⟨hL, hL'⟩
  obtain ⟨𝔔, h𝔔⟩ := HeightOneSpectrum.exists_under_eq (B := 𝓞 ↥(L ⊔ L')) 𝔭
  have : 𝔔.asIdeal.LiesOver 𝔭.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal h𝔔).symm⟩
  -- the decomposition group of `𝔔` in `Gal(LL'/K)` is trivial
  have hstab : MulAction.stabilizer Gal(↥(L ⊔ L')/K) 𝔔.asIdeal = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun σ hσ ↦
      IntermediateField.restrictNormalHomSupProd_injective L L' ?_
    rw [IntermediateField.restrictNormalHomSupProd_apply, map_one,
      stabilizer_le_ker_restrictNormalHom hL 𝔔.asIdeal hσ,
      stabilizer_le_ker_restrictNormalHom hL' 𝔔.asIdeal hσ]
    rfl
  have hcard := Ideal.card_stabilizer_eq (G := Gal(↥(L ⊔ L')/K)) 𝔭.asIdeal 𝔔.asIdeal
  rw [hstab, Subgroup.card_bot] at hcard
  rw [mem_splitsCompletelySet_iff]
  exact ⟨Nat.eq_one_of_mul_eq_one_right hcard.symm, Nat.eq_one_of_mul_eq_one_left hcard.symm⟩

/-- **Bauer's theorem, inclusion form.** For finite Galois extensions `L`, `L'` of `K` inside a
field `E`, if the primes splitting completely in `L` but not in `L'` lie in a set `D` of Dirichlet
density zero (for `D = cs(L/K) \ cs(L'/K)`: `cs(L/K) ⊂∼ cs(L'/K)` in the notation of NSW
(9.1.2)), then `L' ⊆ L`. With `M = LL'`, `cs(L/K) ⊆ cs(M/K) ∪ D` (`splitsCompletelySet_sup`), so
`1 / [L : K] ≤ 1 / [M : K] + 0` (`hasDirichletDensity_splitsCompletely`,
`Set.HasDirichletDensity.le_add_of_subset_union`); hence `[M : K] ≤ [L : K]`, `L = M` and
`L' ⊆ L`. (Cf. NSW (12.2.5), recalled there as an application of Čebotarev's density theorem
(9.1.3); here only the density `1 / [M : K]` of `cs(M/K)`, the relation printed after (9.1.3), is
used.) -/
-- blueprint: thm:bauer
theorem le_of_splitsCompletelySet_diff_subset {E : Type} [Field E] [Algebra K E]
    (L L' : IntermediateField K E) [FiniteDimensional K L] [FiniteDimensional K L'] [IsGalois K L]
    [IsGalois K L'] {D : Set (HeightOneSpectrum (𝓞 K))} (hD : D.HasDirichletDensity 0)
    (h : splitsCompletelySet K L \ splitsCompletelySet K L' ⊆ D) : L' ≤ L := by
  have := NumberField.of_module_finite K L
  have := NumberField.of_module_finite K ↥(L ⊔ L')
  have hsub : splitsCompletelySet K L ⊆ splitsCompletelySet K ↥(L ⊔ L') ∪ D := by
    intro 𝔭 h𝔭
    by_cases h𝔭' : 𝔭 ∈ splitsCompletelySet K L'
    · exact Or.inl ((splitsCompletelySet_sup L L').ge ⟨h𝔭, h𝔭'⟩)
    · exact Or.inr (h ⟨h𝔭, h𝔭'⟩)
  -- `1 / [L : K] ≤ 1 / [LL' : K] + 0`
  have hle := (hasDirichletDensity_splitsCompletely (K := K) L).le_add_of_subset_union
    (hasDirichletDensity_splitsCompletely (K := K) ↥(L ⊔ L')) hD hsub
  rw [add_zero, one_div_le_one_div (by exact_mod_cast Module.finrank_pos)
    (by exact_mod_cast Module.finrank_pos), Nat.cast_le] at hle
  rw [IntermediateField.eq_of_le_of_finrank_le le_sup_left hle]
  exact le_sup_right

/-- **Bauer's theorem.** Two finite Galois extensions `L, L'` of `K` inside `Kˢᵉᵖ` whose sets of
completely split primes differ by a set of Dirichlet density zero are equal. (NSW XII §2 uses it
in the proof of (12.2.1); a consequence of `NumberField.hasDirichletDensity_splitsCompletely`.)

Each of `cs(L/K) \ cs(L'/K)` and `cs(L'/K) \ cs(L/K)` lies in the symmetric difference, of
density zero, so `L' ≤ L` and `L ≤ L'` (`le_of_splitsCompletelySet_diff_subset`). -/
-- blueprint: thm:bauer
theorem eq_of_splitsCompletely_eq (L L' : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L] [FiniteDimensional K L'] [IsGalois K L] [IsGalois K L']
    (h : NumberField.Set.HasDirichletDensity
      (symmDiff (splitsCompletelySet K L) (splitsCompletelySet K L')) 0) :
    L = L' :=
  le_antisymm (le_of_splitsCompletelySet_diff_subset L' L h fun _ h𝔭 ↦ Or.inr h𝔭)
    (le_of_splitsCompletelySet_diff_subset L L' h fun _ h𝔭 ↦ Or.inl h𝔭)

end NumberField

namespace FunctionField

/-- **Čebotarev's density theorem for function fields.** For a global function field `K` (of
characteristic `p`), a finite Galois extension `L / K` and a conjugacy class `C` of `Gal(L/K)`,
the finite places `v` of `K` unramified in `L` with `Frob_w ∈ C` (for a place `w ∣ v` of `L`) have
Dirichlet density `#C / [L : K]`. (NSW (9.1.3), which covers function fields and refers to other
texts for the proof. Optional; not needed by any deliverable.)

Čebotarev's twisting argument, with constant-field extensions in place of cyclotomic ones: for every
`J ≥ 1`, the constant-field extension `F = L 𝔽_{q_L ^ [L : K] ^ J}` gives
`|∑_{Frob_v ∈ C} q_v^{-s} - (#C / [L : K]) ∑_v q_v^{-s}| ≤ ε_J ∑_v q_v^{-s} + O(1)` with
`ε_J = #{ℓ ∣ [L : K]} k / 2 ^ J`, `q_K = p ^ k`
(`FunctionField.exists_forall_abs_tsum_frobenius_mem_conjClass_sub_le`); as `∑_v q_v^{-s} → ∞`
(`IsGlobalField.FinitePlace.tendsto_tsum_rpow_neg_atTop`) and `ε_J → 0`, the ratio tends to
`#C / [L : K]`. -/
-- blueprint: thm:ff-chebotarev
theorem hasDirichletDensity_frobenius_mem_conjClass (K : Type) [Field K] [IsGlobalField K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (L : Type) [Field L] [IsGlobalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (C : ConjClasses Gal(L/K)) :
    IsGlobalField.FinitePlace.HasDirichletDensity
      {v : IsGlobalField.FinitePlace K | v.IsUnramifiedIn L ∧
        ∃ w : IsGlobalField.FinitePlace L, w.comap K = v ∧ w.frobenius K ∈ C.carrier}
      (Nat.card C.carrier / Module.finrank K L) := by
  obtain ⟨k, hk0, hk⟩ := IsGlobalField.exists_constantFieldCard_eq_pow K p
  have hP := IsGlobalField.FinitePlace.tendsto_tsum_rpow_neg_atTop (K := K) p
  set n : ℝ := ((Module.finrank K L).primeFactors.card * k : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  rw [IsGlobalField.FinitePlace.HasDirichletDensity, Metric.tendsto_nhds]
  intro ε hε
  -- choose `J` with `n / 2 ^ J < ε / 2`
  obtain ⟨J₀, hJ₀⟩ := pow_unbounded_of_one_lt (2 * n / ε) (one_lt_two : (1 : ℝ) < 2)
  have hJ : 0 < J₀ + 1 := Nat.succ_pos _
  have hnJ : n / 2 ^ (J₀ + 1) < ε / 2 := by
    have h2 : (2 : ℝ) ^ J₀ ≤ 2 ^ (J₀ + 1) := pow_le_pow_right₀ one_le_two (Nat.le_succ _)
    rw [div_lt_iff₀ hε] at hJ₀
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨C₁, hC₁⟩ :=
    FunctionField.exists_forall_abs_tsum_frobenius_mem_conjClass_sub_le p L C hk hk0 hJ
  filter_upwards [hC₁, hP.eventually_gt_atTop (max (2 * |C₁| / ε) 0)] with s h1 h2
  set P := ∑' v : IsGlobalField.FinitePlace K,
    (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)
  set Y := ∑' v : {v : IsGlobalField.FinitePlace K | v.IsUnramifiedIn L ∧
      ∃ w : IsGlobalField.FinitePlace L, w.comap K = v ∧ w.frobenius K ∈ C.carrier},
    (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s)
  set γ : ℝ := (Nat.card C.carrier / Module.finrank K L : ℝ)
  have hP0 : 0 < P := lt_of_le_of_lt (le_max_right _ _) h2
  have hP1 : 2 * |C₁| / ε < P := lt_of_le_of_lt (le_max_left _ _) h2
  have hC₁P : C₁ < ε / 2 * P := by
    rw [div_lt_iff₀ hε] at hP1
    have := le_abs_self C₁
    nlinarith
  rw [Real.dist_eq, show Y / P - γ = (Y - γ * P) / P by field_simp, abs_div, abs_of_pos hP0,
    div_lt_iff₀ hP0]
  calc |Y - γ * P| ≤ n / 2 ^ (J₀ + 1) * P + C₁ := h1
    _ < ε / 2 * P + ε / 2 * P := add_lt_add (mul_lt_mul_of_pos_right hnJ hP0) hC₁P
    _ = ε * P := by ring

end FunctionField
