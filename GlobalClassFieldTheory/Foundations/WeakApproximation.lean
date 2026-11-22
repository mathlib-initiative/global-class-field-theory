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
* `IsGlobalField.Place.denseRange_algebraMap`: `K` is dense in each completion `K_v`; at an
  infinite place this is `AbsoluteValue.Completion.denseRange_algebraMap` (with
  `AbsoluteValue.Completion.algebraMap_ofAbs`: `K → K_v` is the coercion from `WithAbs`).
* `IsDedekindDomain.HeightOneSpectrum.continuous_algebraMap_comp_ofAbs`: the `v`-adic absolute
  value `b ^ (-v(x))` (Mathlib's `HeightOneSpectrum.adicAbv`, any base `b > 1`) induces a topology
  on `K` for which `K → K_v` is continuous; `HeightOneSpectrum.isNontrivial_adicAbv`,
  `HeightOneSpectrum.adicAbv_le_one_iff`, `HeightOneSpectrum.adicAbv_apply`.
* `NumberField.InfinitePlace.not_isEquiv_of_isNonarchimedean`: an archimedean place is not
  equivalent to a nonarchimedean absolute value.
* `IsGlobalField.FinitePlace.eq_of_isEquiv_adicAbv`: distinct finite places have inequivalent
  adic absolute values, a finite place being the valuation ring of its valuation
  (`IsGlobalField.FinitePlace.valuation_le_one_iff`).

## Implementation notes

This file formalises the node `thm:weak-approximation` of blueprint chapter `chap:foundations`.
To each place `v ∈ S` the proof attaches an absolute value `|·|_v` on `K`: the adic absolute value
`2 ^ (-v(x))` at a finite place (any base `> 1` defines the same topology, so the normalisation is
irrelevant here) and the archimedean absolute value itself at an infinite place. They are
nontrivial and pairwise inequivalent: two finite places are told apart by their valuation rings
`{x : |x|_v ≤ 1}`, a finite place from an infinite one by `|2|`, and two infinite places by
Mathlib's `InfinitePlace.eq_iff_isEquiv`. Mathlib's `AbsoluteValue.denseRange_algebraMap_pi` makes
`K` dense in `∏_{v ∈ S} (K, |·|_v)`, and the identity `(K, |·|_v) → K_v` is continuous with dense
image, so the composite `K → ∏_{v ∈ S} K_v` has dense image (`DenseRange.piMap`,
`DenseRange.comp`). The argument uses no arithmetic of global fields: it holds for the places
(`FinitePlace K ⊕ InfinitePlace K`) of any field, so the `[IsGlobalField K]` binder of the
blueprint-pinned statement is not used by the proof.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII
  (used throughout; not proved in NSW)

## Tags

weak approximation, completion, density
-/

@[expose] public section

open IsDedekindDomain NumberField
open scoped NNReal

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R) {b : ℝ≥0} (hb : 1 < b)

/-- The `v`-adic absolute value of `x` is `b ^ (-v(x))`, i.e. `WithZeroMulInt.toNNReal` of the
`v`-adic valuation. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:weak-approximation
theorem adicAbv_apply (x : K) :
    v.adicAbv hb x = WithZeroMulInt.toNNReal (ne_zero_of_lt hb) (v.valuation K x) :=
  rfl

/-- `|x|_v ≤ 1` for the `v`-adic absolute value iff `x` is `v`-integral: `WithZeroMulInt.toNNReal`
is strictly monotone for a base `b > 1`. (Not in NSW; standard.) -/
-- blueprint: thm:weak-approximation
theorem adicAbv_le_one_iff (x : K) : v.adicAbv hb x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  rw [adicAbv_apply, NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff hb]

/-- The `v`-adic absolute value is nontrivial: a nonzero element of the prime `v` has absolute value
`< 1`. (Not in NSW; standard.) -/
-- blueprint: thm:weak-approximation
theorem isNontrivial_adicAbv : (v.adicAbv (K := K) hb).IsNontrivial := by
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  exact ⟨algebraMap R K r, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hr0), ((v.adicAbv_coe_lt_one_iff hb r).mpr hr).ne⟩

open MonoidWithZeroHom.ValueGroup₀ in
/-- The identity of `K`, from `K` with the topology of the `v`-adic absolute value to the completion
`K_v`, is continuous: the ball `|x|_v < WithZeroMulInt.toNNReal γ` is the neighbourhood `v(x) < γ`
of `0`, `WithZeroMulInt.toNNReal` being strictly monotone. (Not in NSW; standard.) -/
-- blueprint: thm:weak-approximation
theorem continuous_algebraMap_comp_ofAbs :
    Continuous fun x : WithAbs (v.adicAbv (K := K) hb) ↦
      algebraMap K (v.adicCompletion K) x.ofAbs := by
  refine continuous_of_continuousAt_zero
    ((algebraMap K (v.adicCompletion K)).comp (WithAbs.equiv _).toRingHom) ?_
  rw [ContinuousAt, map_zero, Metric.nhds_basis_ball.tendsto_iff (Valued.hasBasis_nhds_zero _ _)]
  refine fun γ _ ↦ ⟨WithZeroMulInt.toNNReal (ne_zero_of_lt hb) (embedding γ.val),
    NNReal.coe_pos.mpr (WithZeroMulInt.toNNReal_pos _ (by simp)), fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right, WithAbs.norm_eq_apply_ofAbs, adicAbv_apply,
    NNReal.coe_lt_coe, (WithZeroMulInt.toNNReal_strictMono hb).lt_iff_lt] at hx
  rwa [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, WithAbs.equiv_apply,
    algebraMap_adicCompletion, Function.comp_apply, adicCompletion.valued_coe]

end IsDedekindDomain.HeightOneSpectrum

/-- The image of `x ∈ K` in the completion of `K` at an absolute value `v` is the coercion of
`x ∈ WithAbs v`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:weak-approximation
theorem AbsoluteValue.Completion.algebraMap_ofAbs {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (x : WithAbs v) : algebraMap K v.Completion x.ofAbs = x := by
  rw [algebraMap_def, WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply,
    WithAbs.toAbs_ofAbs]

/-- `K` is dense in its completion at an absolute value `v`: the image of `K` is that of
`WithAbs v`, which is dense (`AbsoluteValue.Completion.denseRange_coe`). (Not in NSW; standard.) -/
-- blueprint: thm:weak-approximation
theorem AbsoluteValue.Completion.denseRange_algebraMap {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) : DenseRange (algebraMap K v.Completion) :=
  (denseRange_coe v).mono <| Set.range_subset_iff.mpr fun x ↦ ⟨x.ofAbs, algebraMap_ofAbs v x⟩

/-- An archimedean place `w` is not equivalent to a nonarchimedean absolute value `a`: `a(2) ≤ 1`,
whereas `w(2) = 2`. (Not in NSW; standard.) -/
-- blueprint: thm:weak-approximation
theorem NumberField.InfinitePlace.not_isEquiv_of_isNonarchimedean {K : Type*} [Field K]
    (w : InfinitePlace K) {a : AbsoluteValue K ℝ} (ha : IsNonarchimedean a) :
    ¬a.IsEquiv w.val := by
  intro h
  have h2 : a (2 : ℕ) ≤ 1 := ha.apply_natCast_le_one (map_zero_le a 1) (map_one a)
  rw [h.le_one_iff, ← InfinitePlace.coe_apply, InfinitePlace.map_natCast] at h2
  norm_num at h2

namespace IsGlobalField

variable {K : Type*} [Field K]

/-- An element `x ∈ K` lies in the valuation ring of a finite place `v` iff its `v`-adic valuation
is `≤ 1`: the adic valuation at the maximal ideal of the discrete valuation ring `v` has valuation
ring `v` (`IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv`). (Not in NSW; bookkeeping.) -/
-- blueprint: thm:weak-approximation
theorem FinitePlace.valuation_le_one_iff (v : FinitePlace K) (x : K) :
    v.toHeightOneSpectrum.valuation K x ≤ 1 ↔ x ∈ v.val :=
  (IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv v.val).le_one_iff_le_one.trans
    (v.val.valuation_le_one_iff x)

/-- Distinct finite places have inequivalent adic absolute values: a finite place `v` is the
valuation ring `{x : |x|_v ≤ 1}`, which equivalent absolute values share. (Not in NSW; standard.) -/
-- blueprint: thm:weak-approximation
theorem FinitePlace.eq_of_isEquiv_adicAbv {v w : FinitePlace K} {b c : ℝ≥0} {hb : 1 < b}
    {hc : 1 < c}
    (h : (v.toHeightOneSpectrum.adicAbv (K := K) hb).IsEquiv (w.toHeightOneSpectrum.adicAbv hc)) :
    v = w := by
  refine Subtype.ext (SetLike.ext fun x ↦ ?_)
  rw [← v.valuation_le_one_iff, ← w.valuation_le_one_iff,
    ← HeightOneSpectrum.adicAbv_le_one_iff _ hb, ← HeightOneSpectrum.adicAbv_le_one_iff _ hc]
  exact h.le_one_iff

/-- `K` is dense in its completion `K_v` at every place `v`: Mathlib's
`HeightOneSpectrum.denseRange_algebraMap` at a finite place and
`AbsoluteValue.Completion.denseRange_algebraMap` at an infinite place. (Not in NSW; standard.) -/
-- blueprint: thm:weak-approximation
theorem Place.denseRange_algebraMap : ∀ v : Place K, DenseRange (algebraMap K v.completion)
  | .inl v => HeightOneSpectrum.denseRange_algebraMap K v.toHeightOneSpectrum
  | .inr w => AbsoluteValue.Completion.denseRange_algebraMap w.val

/-- **Weak approximation.** For a global field `K` and a finite set `S` of places, `K` is dense in
`∏_{v ∈ S} K_v`. (Not in NSW; standard.)

Each place `v ∈ S` is given by an absolute value `|·|_v` on `K` (the adic absolute value
`2 ^ (-v(x))` at a finite place, the archimedean one at an infinite place); they are nontrivial and
pairwise inequivalent, so `K` is dense in `∏_{v ∈ S} (K, |·|_v)` (Mathlib's
`AbsoluteValue.denseRange_algebraMap_pi`), and each `(K, |·|_v) → K_v` is continuous with dense
image. The proof does not use `[IsGlobalField K]`: weak approximation holds for the places of any
field (finite places are discrete valuation rings by definition); the binder is the blueprint's
pinned statement. -/
-- blueprint: thm:weak-approximation
theorem denseRange_algebraMap_pi_completion (K : Type*) [Field K] [IsGlobalField K]
    (S : Finset (Place K)) :
    DenseRange (fun (x : K) (v : S) => algebraMap K (v : Place K).completion x) := by
  -- an absolute value on `K` for each place, inducing the topology of the completion
  let a : Place K → AbsoluteValue K ℝ :=
    Sum.elim (fun v ↦ v.toHeightOneSpectrum.adicAbv (b := 2) one_lt_two) (fun w ↦ w.val)
  have hcont (v : Place K) :
      Continuous fun x : WithAbs (a v) ↦ algebraMap K v.completion x.ofAbs := by
    rcases v with v | w
    · exact HeightOneSpectrum.continuous_algebraMap_comp_ofAbs _ _
    · exact (AbsoluteValue.Completion.continuous_coe w.val).congr fun x ↦
        (AbsoluteValue.Completion.algebraMap_ofAbs w.val x).symm
  have hdense (v : Place K) :
      DenseRange fun x : WithAbs (a v) ↦ algebraMap K v.completion x.ofAbs :=
    (Place.denseRange_algebraMap v).mono <| Set.range_subset_iff.mpr fun k ↦
      ⟨WithAbs.toAbs (a v) k, rfl⟩
  have hnt (v : S) : (a v).IsNontrivial := by
    obtain ⟨v | w, _⟩ := v
    · exact HeightOneSpectrum.isNontrivial_adicAbv _ _
    · exact w.isNontrivial
  have hne : Pairwise fun v w : S ↦ ¬(a v).IsEquiv (a w) := by
    intro v w hvw h
    obtain ⟨v | v, _⟩ := v <;> obtain ⟨w | w, _⟩ := w
    · exact hvw (Subtype.ext (congrArg Sum.inl (FinitePlace.eq_of_isEquiv_adicAbv h)))
    · exact w.not_isEquiv_of_isNonarchimedean (HeightOneSpectrum.isNonarchimedean_adicAbv _ _) h
    · exact v.not_isEquiv_of_isNonarchimedean (HeightOneSpectrum.isNonarchimedean_adicAbv _ _)
        h.symm
    · exact hvw (Subtype.ext (congrArg Sum.inr (InfinitePlace.eq_iff_isEquiv.mpr h)))
  exact (DenseRange.piMap fun v : S ↦ hdense v).comp
    (AbsoluteValue.denseRange_algebraMap_pi hnt hne)
    (continuous_pi fun v ↦ (hcont v).comp (continuous_apply v))

end IsGlobalField
