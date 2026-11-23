/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Galois.DecompositionGroup
public import LocalClassFieldTheory.Foundations.Layers
public import Mathlib.Analysis.Normed.Field.Krasner

import Mathlib.Analysis.Normed.Field.Approximation

/-!
# Absolute Galois groups of global fields and their decomposition subgroups

For a global field `K` and an open subgroup `U` of `G_K = Gal(Kˢᵉᵖ/K)`, the fixed field `F_U` is a
global field. For a place `v` of `K`, a `K`-embedding `Kˢᵉᵖ → K_vˢᵉᵖ` over `K → K_v` defines, by
restriction, a continuous injective homomorphism `G_{K_v} → G_K` whose image is the decomposition
group of the induced place of `Kˢᵉᵖ` (NSW (8.1.5): `(k̄)_𝔭 = (k_𝔭)‾`, Krasner).

## Main definitions

* `IsGlobalField.Place.sepClosureEmbedding`: the chosen `K`-embedding `Kˢᵉᵖ → K_vˢᵉᵖ`.
* `IsGlobalField.Place.absoluteGaloisEmbedding`: `G_{K_v} →ₜ* G_K`.

## Main statements

* `SeparableClosure.isGlobalField_fixedField`: fixed fields of open subgroups are global fields.
* `IsGlobalField.Place.absoluteGaloisEmbedding_apply`: the embedding is restriction along
  `sepClosureEmbedding`.
* `IsGlobalField.Place.adjoin_range_sepClosureEmbedding_eq_top`: `Kˢᵉᵖ` generates `K_vˢᵉᵖ` over
  `K_v` (NSW (8.1.5)); `IsGlobalField.Place.absoluteGaloisEmbedding_injective`.
* `IsGlobalField.Place.range_absoluteGaloisEmbedding`: injectivity and the image at finite places.
* On the way, Mathlib-shaped: `IsSeparable.exists_isSeparable_mem_adjoin_of_denseRange` (Krasner:
  over a complete nonarchimedean field `F` with a dense subfield `K`, every separable `α` lies in
  `F⟮β⟯` for some `β` separable over `K`), `SeparableClosure.adjoin_range_eq_top_of_denseRange`,
  `NumberField.InfinitePlace.Completion.adjoin_range_separableClosure_eq_top` (the archimedean
  case), `spectralNorm_le_one_iff_isIntegral`, `minpoly.aeval_eq_zero_of_forall_norm_le_one_imp`
  (two embeddings inducing the same absolute value are conjugate),
  `Polynomial.norm_aeval_le_of_forall_norm_coeff_le`, `isClosed_setOf_apply_eq_of_isIntegral`,
  `IntermediateField.eqOn_adjoin`, `IntermediateField.exists_primitive_element`.

## Implementation notes

This file formalises the nodes `thm:fixed-field-global` (blueprint chapter `chap:formation-module`)
and `def:decomposition-embedding` (blueprint chapter `chap:reciprocity`). At a finite place `v`,
the induced place of `Kˢᵉᵖ` is described by its valuation ring `{x | ι x is integral over 𝒪_v}`.

The decomposition embedding is the explicit restriction `τ ↦ ι⁻¹ ∘ τ ∘ ι` (Mathlib's
`AlgEquiv.restrictNormalHom` for the algebra `Kˢᵉᵖ → K_vˢᵉᵖ` given by `ι`, `Kˢᵉᵖ / K` being normal);
it is continuous because the preimage of the fixing subgroup of `K⟮θ⟯` contains the open
stabiliser of `ι θ`. It is injective because `ι(Kˢᵉᵖ)` generates `K_vˢᵉᵖ` over `K_v`: at a finite
place by NSW's Krasner argument, with `K_v` normed by its valuation (a rank-one normalisation, as
in `Galois/PlacesOver.lean`) and its algebraic closure by the spectral norm (Mathlib's
`spectralNorm`, `IsKrasner`, continuity of roots); at an infinite place because `K_vˢᵉᵖ` embeds in
`ℂ` over `K_v ⊇ ℝ` and `ι(Kˢᵉᵖ)` contains a square root of `-1`. Deviation from NSW, whose
approximating polynomial `g ∈ k[X]` splits in `k̄`: in positive characteristic `g` is a priori not
separable, so its root `β` near `α` is taken in the algebraic closure, and
`[K_v(β) : K_v] ≤ deg g = [K_v(α) : K_v]` makes `g` the minimal polynomial of the separable `β`.

The image at a finite place is the decomposition group. One inclusion is formal: `K_v`-automorphisms
preserve integrality over `𝒪_v`. For the other, NSW passes to the limit over the finite levels
`G_𝔓(K|k) = G(K_𝔓|k_𝔭)` (recalled from algebraic number theory; here
`thm:decomposition-equiv-local-galois`); this file argues directly, without identifying the
completions of the finite subextensions inside `K_vˢᵉᵖ`. For `σ` in the decomposition group,
`‖ι x‖ ≤ 1 ↔ ‖ι (σ x)‖ ≤ 1` (the spectral norm is `≤ 1` exactly on the elements integral over
`𝒪_v`), so for every `θ` the approximation argument
`minpoly.aeval_eq_zero_of_forall_norm_le_one_imp` shows that `ι (σ θ)` is a conjugate of `ι θ` over
`K_v`, i.e. some `τ ∈ G_{K_v}` satisfies `τ ∘ ι = ι ∘ σ` on `K⟮θ⟯`; by the primitive element theorem
every finite subset of `Kˢᵉᵖ` lies in some `K⟮θ⟯`, and the compactness of the Krull topology of
`G_{K_v}` gives one `τ` for all of `Kˢᵉᵖ`. The proofs use neither the local field structure of `K_v`
nor the gateway instance of `Foundations/LocalFieldAtPlace.lean`: only the completeness of `K_v`,
the density of `K` and the discreteness of the valuation. The general lemmas are Mathlib-shaped
(`dashboard/upstream-suggestions.md`, S54).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1,
  (8.1.5), (8.1.6)

## Tags

absolute Galois group, decomposition group, separable closure, Krasner
-/

@[expose] public noncomputable section

open IntermediateField Polynomial

open scoped Pointwise WithZero

namespace SeparableClosure

/-- For a global field `K` and an open subgroup `U ≤ G_K`, the fixed field `F_U` is a global field:
it is finite over `K` (`SeparableClosure.finiteDimensional_fixedField`). (NSW VIII §1.) -/
-- blueprint: thm:fixed-field-global
instance isGlobalField_fixedField (K : Type) [Field K] [IsGlobalField K]
    (U : OpenSubgroup Gal(SeparableClosure K/K)) :
    IsGlobalField (fixedField (U : Subgroup Gal(SeparableClosure K/K))) :=
  haveI := SeparableClosure.finiteDimensional_fixedField K U
  IsGlobalField.of_finiteDimensional K _

end SeparableClosure

/-- Two algebra homomorphisms which agree on a set `s` agree on the intermediate field `F⟮s⟯` it
generates (the intermediate-field form of Mathlib's `AlgHom.eqOn_adjoin_iff`, from
`IntermediateField.adjoin_algHom_ext`). (Not in NSW; bookkeeping.) -/
-- blueprint: def:decomposition-embedding
theorem IntermediateField.eqOn_adjoin {F E M : Type*} [Field F] [Field E] [Algebra F E]
    [Semiring M] [Algebra F M] {f g : E →ₐ[F] M} {s : Set E} (h : Set.EqOn f g s) :
    Set.EqOn f g (adjoin F s) := fun x hx ↦
  DFunLike.congr_fun (adjoin_algHom_ext F (φ₁ := f.comp (adjoin F s).val)
    (φ₂ := g.comp (adjoin F s).val) fun _ hy ↦ h hy) ⟨x, hx⟩

/-- **Primitive element theorem** for intermediate fields: a finite-dimensional separable
intermediate field `L` of `E / F` is `F⟮α⟯` for some `α ∈ E` (Mathlib's
`Field.exists_primitive_element` for `L`, transported along `IntermediateField.lift`). (Not in NSW;
standard.) -/
-- blueprint: def:decomposition-embedding
theorem IntermediateField.exists_primitive_element {F E : Type*} [Field F] [Field E] [Algebra F E]
    (L : IntermediateField F E) [FiniteDimensional F L] [Algebra.IsSeparable F L] :
    ∃ α : E, F⟮α⟯ = L := by
  obtain ⟨α, h⟩ := Field.exists_primitive_element F L
  exact ⟨α, by simpa only [lift_adjoin_simple, lift_top] using congr(lift $h)⟩

/-- In the Krull topology of an algebraic extension `E / F`, the automorphisms `τ` with `τ a = b`
form a closed set: its complement is a union of left cosets of the open stabiliser of `a`
(Mathlib's `stabilizer_isOpen_of_isIntegral`). (Not in NSW; standard.) -/
-- blueprint: def:decomposition-embedding
theorem isClosed_setOf_apply_eq_of_isIntegral {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsIntegral F E] (a b : E) : IsClosed {τ : Gal(E/F) | τ a = b} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro τ hτ
  refine ⟨τ • (MulAction.stabilizer Gal(E/F) a : Set Gal(E/F)), ?_,
    (stabilizer_isOpen_of_isIntegral a).leftCoset τ, ⟨1, one_mem _, mul_one τ⟩⟩
  rintro _ ⟨s, hs, rfl⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, smul_eq_mul, AlgEquiv.mul_apply,
    (MulAction.mem_stabilizer_iff.1 hs : s • a = a) ▸ (AlgEquiv.smul_def s a).symm]
  exact hτ

/-- For a polynomial `p` of degree `< n` over a normed field `F` whose coefficients have norm
`≤ η`, and `y` in a normed field extension of `F`, `‖p(y)‖ ≤ η · ∑_{i < n} ‖y‖ ^ i`. (Not in NSW;
the estimate of NSW's proof of (8.1.5).) -/
-- blueprint: def:decomposition-embedding
theorem Polynomial.norm_aeval_le_of_forall_norm_coeff_le {F E : Type*} [NormedField F]
    [NormedField E] [NormedAlgebra F E] {p : F[X]} {n : ℕ} (hp : p.natDegree < n) {η : ℝ}
    (h : ∀ i, ‖p.coeff i‖ ≤ η) (y : E) :
    ‖aeval y p‖ ≤ η * ∑ i ∈ Finset.range n, ‖y‖ ^ i := by
  rw [aeval_eq_sum_range' hp, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_right (h i) (by positivity)

/-- Let `F` be a normed field whose closed unit ball is the valuation subring `𝒪`. An element `y`
algebraic over `F` has spectral norm `≤ 1` iff it is integral over `𝒪`: the spectral value of the
minimal polynomial of `y` over `F` is `≤ 1` iff its coefficients lie in `𝒪` (Mathlib's
`spectralValue_le_one_iff`), and `𝒪` is integrally closed with fraction field `F`
(`minpoly.isIntegrallyClosed_eq_field_fractions'`). (NSW (8.1.5): the valuation ring of the unique
extension of `|·|_𝔭` to `(k_𝔭)‾` is the integral closure of `𝒪_𝔭`; standard.) -/
-- blueprint: def:decomposition-embedding
theorem spectralNorm_le_one_iff_isIntegral {F L : Type*} [NormedField F] [Field L]
    [Algebra F L] (O : ValuationSubring F) (hO : ∀ x : F, x ∈ O ↔ ‖x‖ ≤ 1) [Algebra O L]
    [IsScalarTower O F L] {y : L} (hy : IsIntegral F y) :
    spectralNorm F L y ≤ 1 ↔ IsIntegral O y := by
  rw [spectralNorm, spectralValue_le_one_iff (minpoly.monic hy)]
  refine ⟨fun h ↦ ?_, fun h n ↦ ?_⟩
  · have hl : minpoly F y ∈ lifts (algebraMap O F) :=
      (lifts_iff_coeff_lifts _).2 fun n ↦ ⟨⟨_, (hO _).2 (h n)⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl (minpoly.monic hy)
    exact ⟨q, hqm, by rw [← aeval_def, ← aeval_map_algebraMap F, hq, minpoly.aeval]⟩
  · rw [minpoly.isIntegrallyClosed_eq_field_fractions' F h, coeff_map]
    exact (hO _).1 (Subtype.prop _)

/-- **Embeddings inducing the same absolute value are conjugate.** Let `K → F` have dense image in
a nontrivially normed field `F`, let `E` be a normed field extension of `F`, and let
`ι₁, ι₂ : E' → E` be `K`-embeddings of a field `E'` with `‖ι₁ x‖ ≤ 1 → ‖ι₂ x‖ ≤ 1` for all `x`.
Then `ι₂ θ` is a root of the minimal polynomial `p` of `ι₁ θ` over `F`: for `g ∈ K[X]` close to
`p`, `‖ι₁ (g θ)‖ = ‖g (ι₁ θ)‖ = ‖(g - p)(ι₁ θ)‖` is small, hence so is
`‖ι₂ (g θ)‖ = ‖g (ι₂ θ)‖` (scaling by `c ∈ K` of small norm), and
`‖p (ι₂ θ)‖ ≤ ‖g (ι₂ θ)‖ + ‖(p - g)(ι₂ θ)‖`. (NSW (8.1.5): the surjectivity of
`G(k̄_𝔭|k_𝔭) → G_𝔭(k̄|k)`. Deviation: NSW obtains it from the finite levels
`G_𝔓(K|k) = G(K_𝔓|k_𝔭)`, recalled from algebraic number theory; here it is proved directly by
this approximation, in the style of NSW's proof of (8.1.5).) -/
-- blueprint: def:decomposition-embedding
theorem minpoly.aeval_eq_zero_of_forall_norm_le_one_imp
    {K F E E' : Type*} [Field K] [NontriviallyNormedField F] [Algebra K F]
    [NormedField E] [NormedAlgebra F E] [Algebra K E] [IsScalarTower K F E]
    [Field E'] [Algebra K E'] (hd : DenseRange (algebraMap K F)) (ι₁ ι₂ : E' →ₐ[K] E)
    (h : ∀ x, ‖ι₁ x‖ ≤ 1 → ‖ι₂ x‖ ≤ 1) (θ : E') :
    Polynomial.aeval (ι₂ θ) (minpoly F (ι₁ θ)) = 0 := by
  set y := ι₁ θ
  set y' := ι₂ θ
  by_cases hy : IsIntegral F y
  swap
  · simp [minpoly.eq_zero hy]
  set p := minpoly F y
  by_contra hne
  set r := ‖Polynomial.aeval y' p‖
  have hr0 : 0 < r := norm_pos_iff.2 hne
  -- some `c ∈ K` with `0 < ‖c‖ < r / 2`
  obtain ⟨c, hc⟩ := hd.exists_mem_open (s := {x : F | 0 < ‖x‖} ∩ {x | ‖x‖ < r / 2})
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
    (let ⟨x, hx⟩ := NormedField.exists_norm_lt F (half_pos hr0); ⟨x, hx⟩)
  set C := ‖algebraMap K F c‖
  have hC0 : 0 < C := hc.1
  have hCr : C < r / 2 := hc.2
  have hnorm (ι : E' →ₐ[K] E) : ‖ι (algebraMap K E' c)‖ = C := by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K F E, norm_algebraMap']
  -- `‖ι₁ z‖ ≤ ‖c‖` implies `‖ι₂ z‖ ≤ ‖c‖`
  have key (z : E') (hz : ‖ι₁ z‖ ≤ C) : ‖ι₂ z‖ ≤ C := by
    have := h (z * (algebraMap K E' c)⁻¹) (by
      rw [map_mul, map_inv₀, norm_mul, norm_inv, hnorm, ← div_eq_mul_inv]
      exact div_le_one_of_le₀ hz hC0.le)
    rw [map_mul, map_inv₀, norm_mul, norm_inv, hnorm, ← div_eq_mul_inv] at this
    exact (div_le_one hC0).1 this
  -- approximate `p` by some `g ∈ K[X]`
  set d := p.natDegree
  set B := ∑ i ∈ Finset.range (d + 1), ‖y‖ ^ i
  set B' := ∑ i ∈ Finset.range (d + 1), ‖y'‖ ^ i
  have hB : 0 < B := Finset.sum_pos' (fun i _ ↦ by positivity)
    ⟨0, Finset.mem_range.2 d.succ_pos, by simp⟩
  have hB' : 0 < B' := Finset.sum_pos' (fun i _ ↦ by positivity)
    ⟨0, Finset.mem_range.2 d.succ_pos, by simp⟩
  set η := Min.min (C / B) (r / 4 / B')
  have hη : η > 0 := lt_min (div_pos hC0 hB) (div_pos (by positivity) hB')
  obtain ⟨g, -, hgdeg, hg⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd (minpoly.monic hy) hη
  set q := g.map (algebraMap K F) - p
  have hq : q.natDegree < d + 1 := Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans
    (max_le (by rw [natDegree_map, ← hgdeg]) le_rfl))
  have hqc (i : ℕ) : ‖q.coeff i‖ ≤ η := by
    rw [coeff_sub]
    exact (hg i).le
  -- `‖ι₁ (g θ)‖ ≤ ‖c‖`, hence `‖ι₂ (g θ)‖ ≤ ‖c‖`
  have h1 : Polynomial.aeval y q = ι₁ (Polynomial.aeval θ g) := by
    rw [map_sub, minpoly.aeval, sub_zero, aeval_map_algebraMap, aeval_algHom_apply]
  have h2 : ‖ι₁ (Polynomial.aeval θ g)‖ ≤ C := by
    rw [← h1]
    exact (norm_aeval_le_of_forall_norm_coeff_le hq hqc y).trans
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hB.le).trans (div_mul_cancel₀ C hB.ne').le)
  have h3 : ‖Polynomial.aeval y' q‖ ≤ r / 4 :=
    (norm_aeval_le_of_forall_norm_coeff_le hq hqc y').trans
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hB'.le).trans
        (div_mul_cancel₀ (r / 4) hB'.ne').le)
  have h4' : Polynomial.aeval y' (g.map (algebraMap K F)) = ι₂ (Polynomial.aeval θ g) := by
    rw [aeval_map_algebraMap, aeval_algHom_apply]
  have h4 :
      Polynomial.aeval y' p = ι₂ (Polynomial.aeval θ g) - Polynomial.aeval y' q := by
    rw [← h4', map_sub, sub_sub_cancel]
  have h5 := norm_sub_le (ι₂ (Polynomial.aeval θ g)) (Polynomial.aeval y' q)
  rw [← h4] at h5
  linarith [key _ h2]

/-- **Krasner's lemma, applied to a dense subfield** (NSW's proof of (8.1.5), by Krasner's lemma
(8.1.6)). Let `F` be a complete nonarchimedean nontrivially normed field, `K → F` with dense image,
and `Ω` an algebraically closed normed extension of `F`. Every `α ∈ Ω` separable over `F` lies in
`F⟮β⟯` for some `β ∈ Ω` separable over `K`: approximate the minimal polynomial `f` of `α` over `F`
by a monic `g ∈ K[X]` of the same degree; continuity of roots gives a root `β` of `g` closer to
`α` than every other conjugate of `α`, and Krasner's lemma (Mathlib's `IsKrasner.krasner`) gives
`α ∈ F⟮β⟯`. Deviation from NSW, whose `g` splits in `k̄`: in positive characteristic `g` could a
priori be inseparable; here `[F⟮β⟯ : F] ≤ deg g = deg f = [F⟮α⟯ : F]` forces `F⟮β⟯ = F⟮α⟯`, so
`β` is separable over `F` with minimal polynomial `g`, hence `g` and `β` are separable over `K`. -/
-- blueprint: def:decomposition-embedding
theorem IsSeparable.exists_isSeparable_mem_adjoin_of_denseRange
    {K F Ω : Type*} [Field K] [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
    [NormedField Ω] [NormedAlgebra F Ω] [Algebra.IsAlgebraic F Ω] [IsAlgClosed Ω]
    [Algebra K F] [Algebra K Ω] [IsScalarTower K F Ω]
    (hd : DenseRange (algebraMap K F)) {α : Ω} (hα : IsSeparable F α) :
    ∃ β : Ω, IsSeparable K β ∧ α ∈ F⟮β⟯ := by
  classical
  have hαi : IsIntegral F α := hα.isIntegral
  set f := minpoly F α
  have fmon : f.Monic := minpoly.monic hαi
  have fnatdeg0 : f.natDegree ≠ 0 := (minpoly.natDegree_pos hαi).ne'
  have fa0 : f.aeval α = 0 := minpoly.aeval F α
  -- `δ`: a lower bound for the distances from `α` to its other conjugates
  let S : Finset Ω := {x ∈ (f.rootSet Ω).toFinset | x ≠ α}
  let δ : ℝ := if hS : S.Nonempty then Finset.min' (S.image fun x ↦ ‖α - x‖)
      (Finset.image_nonempty.mpr hS) else 1
  have norm_sub_le : ∀ a' : Ω, IsConjRoot F α a' → α ≠ a' → δ ≤ ‖α - a'‖ := by
    intro a' conj ne
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · apply Finset.min'_le (S.image fun x ↦ ‖α - x‖) (‖α - a'‖)
      apply Finset.mem_image_of_mem
      simp only [Finset.mem_filter, Set.mem_toFinset, S]
      rw [← isConjRoot_iff_mem_minpoly_rootSet hαi]
      exact ⟨conj, ne.symm⟩
    · simp only [ne_eq, Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
        Set.mem_toFinset, not_not, S] at hS
      rw [isConjRoot_iff_mem_minpoly_rootSet hαi] at conj
      exact (ne (hS conj).symm).elim
  have δpos : δ > 0 := by
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · simp only [gt_iff_lt, Finset.lt_min'_iff, Finset.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      rintro a' ha'
      simp only [Finset.mem_filter, Set.mem_toFinset, S] at ha'
      rw [norm_pos_iff, sub_ne_zero]
      exact ha'.2.symm
    · linarith
  have hε : (δ / (max ‖α‖ 1)) ^ f.natDegree / (f.natDegree + 1) > 0 := by positivity
  -- a monic `g ∈ K[X]` of the same degree with coefficients close to those of `f`
  obtain ⟨g, gmon, gdeg, gcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd fmon hε
  -- a root `β` of `g` close to `α` (continuity of roots)
  obtain ⟨β, hβ, hαβ⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
      hε fa0 fmon (gmon.map _) (gdeg ▸ (g.natDegree_map _)) gcoeff (IsAlgClosed.splits _)
  have hαβ : ‖α - β‖ < δ := by
    rw [← Real.rpow_natCast, ← mul_comm_div, div_self, one_mul,
        ← Real.rpow_mul (div_pos δpos (by positivity)).le, mul_inv_cancel₀] at hαβ
    · simpa [mul_assoc, div_mul_cancel₀ _ (by positivity : (max ‖α‖ 1) > 0).ne'] using hαβ
    · simp [fnatdeg0]
    · positivity
  have hgβ : aeval β (g.map (algebraMap K F)) = 0 := by
    rw [mem_aroots] at hβ
    exact hβ.2
  have hβi : IsIntegral F β := ⟨_, gmon.map _, hgβ⟩
  -- Krasner's lemma: `α ∈ F⟮β⟯`
  have hαβ' : α ∈ F⟮β⟯ :=
    IsKrasner.krasner hα (IsAlgClosed.splits _) hβi
      fun a' h1 h2 ↦ lt_of_lt_of_le hαβ (norm_sub_le a' h1 h2)
  -- degrees: `[F⟮β⟯ : F] ≤ deg g = deg f = [F⟮α⟯ : F] ≤ [F⟮β⟯ : F]`
  have hle : F⟮α⟯ ≤ F⟮β⟯ := adjoin_simple_le_iff.2 hαβ'
  have := adjoin.finiteDimensional hβi
  have hdvd : minpoly F β ∣ g.map (algebraMap K F) := minpoly.dvd F β hgβ
  have hdeg : (minpoly F β).natDegree ≤ f.natDegree := by
    rw [gdeg, ← g.natDegree_map (algebraMap K F)]
    exact natDegree_le_of_dvd hdvd (gmon.map _).ne_zero
  have hdeg' : f.natDegree ≤ (minpoly F β).natDegree := by
    rw [← adjoin.finrank hαi, ← adjoin.finrank hβi]
    exact IntermediateField.finrank_le_of_le_right hle
  have heq : F⟮α⟯ = F⟮β⟯ := IntermediateField.eq_of_le_of_finrank_le hle (by
    rw [adjoin.finrank hαi, adjoin.finrank hβi]
    exact hdeg)
  -- so `β` is separable over `F`, hence `g` is separable, hence `β` is separable over `K`
  have hβs : IsSeparable F β := mem_separableClosure_iff.1
    ((adjoin_simple_le_iff.2 (mem_separableClosure_iff.2 hα)) (heq ▸ mem_adjoin_simple_self F β))
  have hmin : g.map (algebraMap K F) = minpoly F β :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hβi) (gmon.map _) hdvd (by
      rw [g.natDegree_map, ← gdeg]
      exact hdeg')
  have hgs : g.Separable := (separable_map (algebraMap K F)).1 (hmin ▸ hβs)
  refine ⟨β, hgs.of_dvd (minpoly.dvd K β ?_), hαβ'⟩
  rwa [← aeval_map_algebraMap F]

/-- **The separable closure of a dense subfield generates** (NSW (8.1.5): `(k̄)_𝔭 = (k_𝔭)‾`). For a
complete nonarchimedean nontrivially normed field `F` and `K → F` with dense image, every
`K`-embedding `ι : Kˢᵉᵖ → Fˢᵉᵖ` generates `Fˢᵉᵖ` over `F`: by
`IsSeparable.exists_isSeparable_mem_adjoin_of_denseRange` in `Ω = F̄` with the spectral norm, each
`α ∈ Fˢᵉᵖ` lies in `F⟮β⟯` for some `β` separable over `K`, and `β` is in the image of `ι`, being a
root of its minimal polynomial over `K`, which is separable and so splits in `Kˢᵉᵖ`. -/
-- blueprint: def:decomposition-embedding
theorem SeparableClosure.adjoin_range_eq_top_of_denseRange {K F : Type*} [Field K]
    [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F] [Algebra K F]
    (hd : DenseRange (algebraMap K F)) (ι : SeparableClosure K →ₐ[K] SeparableClosure F) :
    adjoin F (Set.range ι) = ⊤ := by
  let : NormedField (AlgebraicClosure F) := spectralNorm.normedField F (AlgebraicClosure F)
  let : NormedAlgebra F (AlgebraicClosure F) := spectralNorm.normedAlgebra F (AlgebraicClosure F)
  refine eq_top_iff.2 fun α _ ↦ ?_
  have hα : IsSeparable F (α : AlgebraicClosure F) := mem_separableClosure_iff.1 α.property
  obtain ⟨β, hβ, hαβ⟩ := hα.exists_isSeparable_mem_adjoin_of_denseRange hd
  have hβF : β ∈ separableClosure F (AlgebraicClosure F) :=
    mem_separableClosure_iff.2 (hβ.tower_top F)
  set β' : SeparableClosure F := ⟨β, hβF⟩
  -- `β'` is separable over `K`, so a root of a separable polynomial splitting in `Kˢᵉᵖ`
  have hβ' : IsSeparable K β' := by
    rw [IsSeparable, ← minpoly.algHom_eq
      ((separableClosure F (AlgebraicClosure F)).val.restrictScalars K) Subtype.val_injective β']
    exact hβ
  have hsplit : ((minpoly K β').map (algebraMap K (SeparableClosure K))).Splits :=
    IsSepClosed.splits_of_separable _ (Polynomial.Separable.map hβ')
  have hβι : β' ∈ Set.range ι := by
    have hroot : β' ∈ (minpoly K β').rootSet (SeparableClosure F) :=
      (mem_rootSet_of_ne (minpoly.ne_zero hβ'.isIntegral)).2 (minpoly.aeval K β')
    rw [← hsplit.image_rootSet ι] at hroot
    obtain ⟨c, -, hc⟩ := hroot
    exact ⟨c, hc⟩
  have hαβ' : α ∈ F⟮β'⟯ := (mem_lift α).1 (by rwa [lift_adjoin_simple])
  exact adjoin_simple_le_iff.2 (subset_adjoin _ _ hβι) hαβ'

/-- **The archimedean case of NSW (8.1.5)** (there called trivial). At an infinite place `w` of a
field `K`, every `K`-embedding `ι : Kˢᵉᵖ → K_wˢᵉᵖ` generates `K_wˢᵉᵖ` over `K_w`: a
`K_w`-embedding `φ : K_wˢᵉᵖ → ℂ` over `K_w → ℂ` (`IsAlgClosed.lift`), whose image contains `ℝ`,
sends `ι(i)` to `±i` for a square root `i` of `-1` in `Kˢᵉᵖ` (`K ⊆ ℂ` has characteristic zero), so
every `α ∈ K_wˢᵉᵖ` is `a + b ι(i)` with `a, b ∈ K_w` (`φ` being injective). -/
-- blueprint: def:decomposition-embedding
theorem NumberField.InfinitePlace.Completion.adjoin_range_separableClosure_eq_top {K : Type*}
    [Field K] (w : InfinitePlace K) (ι : SeparableClosure K →ₐ[K] SeparableClosure w.Completion) :
    adjoin w.Completion (Set.range ι) = ⊤ := by
  -- `ℂ` as a `K_w`-algebra through `K_w → ℂ`, and a `K_w`-embedding `φ : K_wˢᵉᵖ → ℂ`
  let : Algebra w.Completion ℂ := (extensionEmbedding w).toAlgebra
  let φ : SeparableClosure w.Completion →ₐ[w.Completion] ℂ := IsAlgClosed.lift
  -- the real numbers lie in the image of `K_w`
  have hR (a : ℝ) : ∃ a' : w.Completion, algebraMap w.Completion ℂ a' = a := by
    rcases w.isReal_or_isComplex with hw | hw
    · obtain ⟨a', ha'⟩ := surjective_extensionEmbeddingOfIsReal hw a
      exact ⟨a', by rw [RingHom.algebraMap_toAlgebra, ← extensionEmbeddingOfIsReal_apply hw, ha']⟩
    · exact surjective_extensionEmbedding_of_isComplex hw a
  -- a square root `i` of `-1` in `Kˢᵉᵖ` (`K` has characteristic zero)
  have : CharZero K := RingHom.charZero w.embedding
  have : CharZero (SeparableClosure K) :=
    (RingHom.charZero_iff (algebraMap K (SeparableClosure K)).injective).1 inferInstance
  obtain ⟨i, hi⟩ := IsSepClosed.exists_pow_nat_eq (-1 : SeparableClosure K) 2
  have hφi : φ (ι i) ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, ← map_pow, hi, map_neg, map_neg, map_one, map_one, Complex.I_sq]
  refine eq_top_iff.2 fun α _ ↦ ?_
  obtain ⟨a, ha⟩ := hR (φ α).re
  obtain ⟨b, hb⟩ := hR (φ α).im
  have hmem (s : w.Completion) :
      algebraMap w.Completion _ a + algebraMap w.Completion _ s * ι i ∈
        adjoin w.Completion (Set.range ι) :=
    add_mem (IntermediateField.algebraMap_mem _ _)
      (mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨i, rfl⟩))
  have hφ (s : w.Completion) :
      φ (algebraMap w.Completion _ a + algebraMap w.Completion _ s * ι i) =
        (φ α).re + algebraMap w.Completion ℂ s * φ (ι i) := by
    rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, ha]
  have hinj : Function.Injective φ := φ.toRingHom.injective
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hφi with h | h
  · have hα : α = algebraMap w.Completion _ a + algebraMap w.Completion _ b * ι i :=
      hinj (by rw [hφ, hb, h, Complex.re_add_im])
    rw [hα]
    exact hmem b
  · have hα : α = algebraMap w.Completion _ a + algebraMap w.Completion _ (-b) * ι i :=
      hinj (by rw [hφ, h, map_neg, hb, neg_mul_neg, Complex.re_add_im])
    rw [hα]
    exact hmem (-b)

namespace IsGlobalField.Place

variable {K : Type} [Field K]

/-- The chosen `K`-embedding `ι : Kˢᵉᵖ → K_vˢᵉᵖ` over `K → K_v` (Mathlib's `IsSepClosed.lift`). -/
-- blueprint: def:decomposition-embedding
def sepClosureEmbedding (v : Place K) :
    SeparableClosure K →ₐ[K] SeparableClosure v.completion :=
  IsSepClosed.lift

/-- The **decomposition embedding** `G_{K_v} →ₜ* G_K` at a place `v`: `τ ↦ ι⁻¹ ∘ τ ∘ ι` for the
embedding `ι = sepClosureEmbedding v`. Explicitly, `τ`, viewed as a `K`-automorphism of `K_vˢᵉᵖ`
(`AlgEquiv.restrictScalarsHom`), preserves the image of the normal extension `Kˢᵉᵖ / K` and
restricts to it (`AlgEquiv.restrictNormalHom` for the algebra `Kˢᵉᵖ → K_vˢᵉᵖ` given by `ι`). It is
continuous: the preimage of the fixing subgroup of `K⟮θ⟯` contains the open stabiliser of `ι θ`
(every open subgroup of `G_K` contains the fixing subgroup of a finite separable `K⟮θ⟯`, by the
primitive element theorem). Pinned by `absoluteGaloisEmbedding_apply`. (NSW (8.1.5): the map
`G(k̄_𝔭|k_𝔭) → G_𝔭(k̄|k)`.) -/
-- blueprint: def:decomposition-embedding
def absoluteGaloisEmbedding (v : Place K) :
    Gal(SeparableClosure v.completion/v.completion) →ₜ* Gal(SeparableClosure K/K) :=
  letI := v.sepClosureEmbedding.toRingHom.toAlgebra
  haveI : IsScalarTower K (SeparableClosure K) (SeparableClosure v.completion) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (v.sepClosureEmbedding.commutes x).symm
  let φ : Gal(SeparableClosure v.completion/v.completion) →* Gal(SeparableClosure K/K) :=
    (AlgEquiv.restrictNormalHom (SeparableClosure K)).comp (AlgEquiv.restrictScalarsHom K)
  { toMonoidHom := φ
    continuous_toFun := by
      refine continuous_of_continuousAt_one φ (continuousAt_def.2 fun N hN ↦ ?_)
      rw [map_one, krullTopology_mem_nhds_one_iff] at hN
      obtain ⟨L, _, hL⟩ := hN
      obtain ⟨θ, rfl⟩ := L.exists_primitive_element
      refine Filter.mem_of_superset ((stabilizer_isOpen_of_isIntegral
        (v.sepClosureEmbedding θ)).mem_nhds (MulAction.mem_stabilizer_iff.2 (one_smul _ _)))
        fun τ hτ ↦ hL ?_
      rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
      refine fun x hx ↦ eqOn_adjoin (f := ((φ τ : Gal(SeparableClosure K/K)) :
        SeparableClosure K →ₐ[K] SeparableClosure K)) (g := AlgHom.id K _) (s := {θ})
        (Set.eqOn_singleton.2 (v.sepClosureEmbedding.injective ?_)) hx
      exact (AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) (SeparableClosure K) θ).trans
        hτ }

/-- The decomposition embedding is restriction along `ι = sepClosureEmbedding v`:
`ι (absoluteGaloisEmbedding v τ x) = τ (ι x)` (Mathlib's `AlgEquiv.restrictNormal_commutes`). -/
-- blueprint: def:decomposition-embedding
theorem absoluteGaloisEmbedding_apply (v : Place K)
    (τ : Gal(SeparableClosure v.completion/v.completion)) (x : SeparableClosure K) :
    v.sepClosureEmbedding (absoluteGaloisEmbedding v τ x) = τ (v.sepClosureEmbedding x) := by
  let := v.sepClosureEmbedding.toRingHom.toAlgebra
  have : IsScalarTower K (SeparableClosure K) (SeparableClosure v.completion) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (v.sepClosureEmbedding.commutes x).symm
  exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) (SeparableClosure K) x

/-- At every place `v`, the image of `Kˢᵉᵖ` generates `K_vˢᵉᵖ` over `K_v` (NSW (8.1.5):
`(k̄)_𝔭 = (k_𝔭)‾`): at a finite place by Krasner's lemma
(`SeparableClosure.adjoin_range_eq_top_of_denseRange`, with `K_v` normed by its discrete valuation,
complete, and `K` dense in it), at an infinite place by
`NumberField.InfinitePlace.Completion.adjoin_range_separableClosure_eq_top`. -/
-- blueprint: def:decomposition-embedding
theorem adjoin_range_sepClosureEmbedding_eq_top (v : Place K) :
    adjoin v.completion (Set.range v.sepClosureEmbedding) = ⊤ := by
  rcases v with w | w
  · let : (Valued.v : Valuation w.completion ℤᵐ⁰).RankOne :=
      Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two
    let : NontriviallyNormedField w.completion :=
      Valued.toNontriviallyNormedField w.completion ℤᵐ⁰
    exact SeparableClosure.adjoin_range_eq_top_of_denseRange
      (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap K w.toHeightOneSpectrum)
      (sepClosureEmbedding (Sum.inl w))
  · exact NumberField.InfinitePlace.Completion.adjoin_range_separableClosure_eq_top w
      (sepClosureEmbedding (Sum.inr w))

/-- The decomposition embedding is injective: an element `τ` of its kernel fixes `ι(Kˢᵉᵖ)`
pointwise (`absoluteGaloisEmbedding_apply`), hence the field `K_vˢᵉᵖ` it generates over `K_v`
(`adjoin_range_sepClosureEmbedding_eq_top`). (NSW (8.1.5).) -/
-- blueprint: def:decomposition-embedding
theorem absoluteGaloisEmbedding_injective (v : Place K) :
    Function.Injective (absoluteGaloisEmbedding v) := by
  refine (injective_iff_map_eq_one _).2 fun τ hτ ↦ AlgEquiv.ext fun α ↦ ?_
  have hfix : Set.EqOn ((τ : Gal(SeparableClosure v.completion/v.completion)) :
      SeparableClosure v.completion →ₐ[v.completion] SeparableClosure v.completion)
      (AlgHom.id v.completion (SeparableClosure v.completion))
      (Set.range v.sepClosureEmbedding) := by
    rintro _ ⟨x, rfl⟩
    rw [AlgEquiv.coe_toAlgHom, ← absoluteGaloisEmbedding_apply, hτ]
    rfl
  exact eqOn_adjoin hfix (adjoin_range_sepClosureEmbedding_eq_top v ▸ mem_top)

/-- The decomposition embedding is injective (Krasner: `Kˢᵉᵖ` is dense in `K_vˢᵉᵖ`, NSW (8.1.6)),
and at a finite place `v` its image is the decomposition group of the induced place of `Kˢᵉᵖ`,
whose valuation ring is `{x | ι x is integral over 𝒪_v}`. Injectivity is
`absoluteGaloisEmbedding_injective`. The image lies in the decomposition group, `K_v`-automorphisms
preserving integrality over `𝒪_v`. Conversely, for `σ` in the decomposition group,
`‖ι x‖ ≤ 1 → ‖ι (σ x)‖ ≤ 1` for the spectral norm of `K_vˢᵉᵖ`, which is `≤ 1` exactly on the
elements integral over `𝒪_v` (`spectralNorm_le_one_iff_isIntegral`); so for every `θ ∈ Kˢᵉᵖ`,
`ι (σ θ)` is a conjugate of `ι θ` over `K_v` (`minpoly.aeval_eq_zero_of_forall_norm_le_one_imp`),
i.e. some `τ ∈ G_{K_v}` has `τ ∘ ι = ι ∘ σ` on `K⟮θ⟯`. Every finite subset of `Kˢᵉᵖ` lies in some
`K⟮θ⟯` (`IntermediateField.exists_primitive_element`), and the closed sets
`{τ | τ (ι x) = ι (σ x)}` (`isClosed_setOf_apply_eq_of_isIntegral`) of the compact group
`G_{K_v}` therefore meet. (NSW (8.1.5); deviation: the surjectivity onto the decomposition group
is proved directly rather than as the limit of the finite levels `G_𝔓(K|k) = G(K_𝔓|k_𝔭)`.) -/
-- blueprint: def:decomposition-embedding
theorem range_absoluteGaloisEmbedding [IsGlobalField K] (v : Place K) :
    Function.Injective (absoluteGaloisEmbedding v) ∧
      ∀ w : FinitePlace K, v = Sum.inl w →
        Set.range (absoluteGaloisEmbedding (Sum.inl w)) =
          {σ : Gal(SeparableClosure K/K) | ∀ x : SeparableClosure K,
            IsIntegral w.integers
                (show SeparableClosure w.completion from sepClosureEmbedding (Sum.inl w) (σ x)) ↔
              IsIntegral w.integers
                (show SeparableClosure w.completion from sepClosureEmbedding (Sum.inl w) x)} := by
  refine ⟨absoluteGaloisEmbedding_injective v, fun w _ ↦ ?_⟩
  ext σ
  refine ⟨?_, fun hσ ↦ ?_⟩
  · -- `K_v`-automorphisms preserve integrality over `𝒪_v`
    rintro ⟨τ, rfl⟩ x
    let τ' : Gal(SeparableClosure w.completion/w.completion) := τ
    exact (congrArg (IsIntegral w.integers : SeparableClosure w.completion → Prop)
      (absoluteGaloisEmbedding_apply (Sum.inl w) τ x)).to_iff.trans
        (isIntegral_algEquiv (τ'.restrictScalars w.integers))
  · -- `K_v` normed by its discrete valuation, `K_vˢᵉᵖ` by the spectral norm
    let : (Valued.v : Valuation w.completion ℤᵐ⁰).RankOne :=
      Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two
    let : NontriviallyNormedField w.completion :=
      Valued.toNontriviallyNormedField w.completion ℤᵐ⁰
    let : NormedField (SeparableClosure w.completion) :=
      spectralNorm.normedField w.completion (SeparableClosure w.completion)
    let : NormedAlgebra w.completion (SeparableClosure w.completion) :=
      spectralNorm.normedAlgebra w.completion (SeparableClosure w.completion)
    let ι : SeparableClosure K →ₐ[K] SeparableClosure w.completion :=
      sepClosureEmbedding (Sum.inl w)
    have hd := IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap K w.toHeightOneSpectrum
    -- `‖y‖ ≤ 1` iff `y` is integral over `𝒪_v`
    have hint (y : SeparableClosure w.completion) : ‖y‖ ≤ 1 ↔ IsIntegral w.integers y :=
      spectralNorm_le_one_iff_isIntegral w.integers
        (fun x ↦ (Valued.toNormedField.norm_le_one_iff (x := x)).symm)
        (Algebra.IsIntegral.isIntegral y)
    have hσ' (x : SeparableClosure K) : ‖ι x‖ ≤ 1 → ‖ι (σ x)‖ ≤ 1 := fun hx ↦
      (hint _).2 ((hσ x).2 ((hint _).1 hx))
    -- `ι θ` and `ι (σ θ)` are conjugate over `K_v`
    have hconj (θ : SeparableClosure K) :
        ∃ τ : Gal(SeparableClosure w.completion/w.completion), τ (ι θ) = ι (σ θ) := by
      have h0 := minpoly.aeval_eq_zero_of_forall_norm_le_one_imp hd ι
        (ι.comp (σ : SeparableClosure K →ₐ[K] SeparableClosure K)) hσ' θ
      have h1 : IsConjRoot w.completion (ι θ) (ι (σ θ)) :=
        isConjRoot_of_aeval_eq_zero (Algebra.IsIntegral.isIntegral (ι θ)) h0
      exact h1.symm.exists_algEquiv
    -- the compactness of `G_{K_v}`
    let A (x : SeparableClosure K) : Set Gal(SeparableClosure w.completion/w.completion) :=
      {τ | τ (ι x) = ι (σ x)}
    have hfin (u : Finset (SeparableClosure K)) : (Set.univ ∩ ⋂ x ∈ u, A x).Nonempty := by
      have : FiniteDimensional K (adjoin K (u : Set (SeparableClosure K))) :=
        finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
      obtain ⟨θ, hθ⟩ := (adjoin K (u : Set (SeparableClosure K))).exists_primitive_element
      obtain ⟨τ, hτ⟩ := hconj θ
      refine ⟨τ, Set.mem_univ _, Set.mem_iInter₂.2 fun x hx ↦ ?_⟩
      exact eqOn_adjoin (f := (τ.restrictScalars K).toAlgHom.comp ι) (g := ι.comp σ.toAlgHom)
        (s := {θ}) (Set.eqOn_singleton.2 hτ) (hθ ▸ subset_adjoin _ _ hx)
    obtain ⟨τ, -, hτ⟩ := isCompact_univ.inter_iInter_nonempty A
      (fun x ↦ isClosed_setOf_apply_eq_of_isIntegral _ _) hfin
    refine ⟨τ, AlgEquiv.ext fun x ↦ ι.injective ?_⟩
    exact (absoluteGaloisEmbedding_apply (Sum.inl w) τ x).trans (Set.mem_iInter.1 hτ x)

end IsGlobalField.Place
