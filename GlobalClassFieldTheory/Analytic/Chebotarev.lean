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
`#C / [L : K]` (Čebotarev). A finite Galois extension of `K` is determined by its set of
completely split primes up to a set of density zero (Bauer); this already follows from the
density `1 / [L : K]` of the completely split primes. The function-field analogue of Čebotarev's
theorem holds for the Dirichlet density of sets of places.

## Main definitions

None: this file only states theorems.

## Main statements

* `NumberField.hasDirichletDensity_arithFrobAt_mem_conjClass`: **Čebotarev's density theorem**.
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
* `FunctionField.hasDirichletDensity_frobenius_mem_conjClass`: Čebotarev for function fields.

## Implementation notes

This file formalises the nodes `thm:chebotarev` (RESEARCH-LEVEL), `thm:bauer` and
`thm:ff-chebotarev` (optional, RESEARCH-LEVEL) of blueprint chapter `chap:analytic`, sequenced
last: no node of chapters 8–10 depends on it. The Frobenius of a prime `𝔓` of `𝓞 L` is Mathlib's
`arithFrobAt (𝓞 K) Gal(L/K) 𝔓`; at an unramified prime its conjugacy class depends only on the
prime `𝔭` of `K` below `𝔓` (`isConj_arithFrobAt`), so "some prime above `𝔭`" may equivalently be
read as "every prime above `𝔭`". For function fields the Frobenius is the intrinsic
`IsGlobalField.FinitePlace.frobenius` of a place of `L`.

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

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.3)
  (statement only; NSW refers to other texts for the proof), (9.1.2) (densities, `⊂∼`), XII §2
  ((12.2.5), recalled as an application of (9.1.3), in the proof of (12.2.1))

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
