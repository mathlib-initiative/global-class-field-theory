/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.FunctionFieldZeta
public import GlobalClassFieldTheory.Analytic.Density
public import GlobalClassFieldTheory.SecondInequality.Chevalley

import GlobalClassFieldTheory.FunctionField.ConstantFieldExtension

/-!
# Dirichlet densities over function fields and the places over a place

For a finite extension `L / K` of global fields, the finite places of `L` over a finite place `v`
of `K` form a finite fibre whose local degrees add up to `[L : K]`, and the residue field of a place
`w ∣ v` has `q_v ^ f(w|v)` elements; so the Dirichlet series `∑_w q_w^{-s}` of `L` can be summed
fibre by fibre over the places of `K`. For a global function field this gives an introduction
lemma for Dirichlet densities of sets of places, and, through the constant-field extension
`K 𝔽_{q^m}` (in which the places of degree divisible by `m` split completely), a lower bound
`m ∑_{m ∣ deg v} q_v^{-s} ≥ log (1 / (s - 1)) - O(1)`.

## Main definitions

None: this file only states theorems.

## Main statements

* `IsGlobalField.FinitePlace.natCard_residueField_eq_pow_inertiaDeg`: `q_w = q_v ^ f(w|v)`.
* `IsGlobalField.FinitePlace.sum_finrank_completion_eq`: `∑_{w ∣ v} [L_w : K_v] = [L : K]`, as a
  sum over the finite fibre.
* `IsGlobalField.FinitePlace.tsum_eq_tsum_sum_comap`: a summable series over the places of `L` is
  the series of its fibre sums over the places of `K`.
* `IsGlobalField.FinitePlace.tendsto_tsum_rpow_neg_atTop`: `∑_v q_v^{-s} → ∞` as `s → 1⁺`.
* `IsGlobalField.FinitePlace.hasDirichletDensity_of_isBigO`: if
  `c ∑_{v ∈ S} q_v^{-s} - ∑_v q_v^{-s}` is bounded as `s → 1⁺`, then `S` has Dirichlet density
  `1 / c`.
* `FunctionField.exists_forall_log_sub_le_mul_tsum_dvd_degree`:
  `log (1 / (s - 1)) - C ≤ m ∑_{m ∣ deg v} q_v^{-s}` as `s → 1⁺`.

## Implementation notes

This file formalises the node `thm:ff-place-fibres` of blueprint chapter `chap:analytic`, an input
of `thm:ff-constant-field-chebotarev` and of `thm:ff-chebotarev` (optional, research-level,
sequenced last). The residue field count is read off the completions, where local-cft's
`LocalField.natCard_residueField_eq_pow_inertiaDeg` applies, through the residue fields
`A ⧸ v ≃ 𝓀[K_v]` of `HeightOneSpectrum.residueFieldEquivIntegerAdicCompletion`. In the
constant-field extension `K_m = K 𝔽_{q^m}` every place is unramified with local degree
`m / gcd(m, deg v)` (`FunctionField.localDegree_constantFieldExtension`), so the fibre over `v` has
`gcd(m, deg v)` places of norm `q_v ^ (m / gcd(m, deg v))`: `m` places of norm `q_v` if
`m ∣ deg v`, and at most `m` places of norm `≤ q_v ^ {-2}` otherwise. The pole of the Dirichlet
series of `K_m` (`IsGlobalField.exists_forall_abs_tsum_rpow_neg_sub_log_le`) then gives the lower
bound.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.2), (9.1.3)
  (the analytic theory of function fields is not in NSW), Chapter VIII §1 before (8.1.9)
  (constant-field extensions)

## Tags

Dirichlet density, function field, constant field extension, places over a place
-/

@[expose] public noncomputable section

open IsDedekindDomain Filter Topology

namespace IsGlobalField.FinitePlace

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- **The residue field of a place over `v`**: `q_w = q_v ^ f(w|v)` for a finite place `w` of a
finite extension `L / K` of global fields, `v = w|_K`. Through the completions:
`#𝓀[L_w] = #𝓀[K_v] ^ f(L_w/K_v)` (local-cft's `LocalField.natCard_residueField_eq_pow_inertiaDeg`),
the residue fields of `K_v` and `L_w` being those of `v` and `w`
(`HeightOneSpectrum.residueFieldEquivIntegerAdicCompletion`) and `f(w|v)` that of `L_w / K_v`
(`inertiaDeg_eq_localField`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-place-fibres
theorem natCard_residueField_eq_pow_inertiaDeg [IsGlobalField K] [FiniteDimensional K L]
    (w : FinitePlace L) :
    Nat.card (IsLocalRing.ResidueField w.val) =
      Nat.card (IsLocalRing.ResidueField (w.comap K).val) ^ w.inertiaDeg K := by
  have := IsGlobalField.of_finiteDimensional K L
  have h := LocalField.natCard_residueField_eq_pow_inertiaDeg (w.comap K).completion w.completion
  rw [inertiaDeg_eq_localField]
  rwa [← Nat.card_congr (HeightOneSpectrum.residueFieldEquivIntegerAdicCompletion L
      w.toHeightOneSpectrum).toEquiv,
    ← Nat.card_congr (HeightOneSpectrum.residueFieldEquivIntegerAdicCompletion K
      (w.comap K).toHeightOneSpectrum).toEquiv] at h

/-- **The local degree formula over a finite place**, as a sum over the finite fibre:
`∑_{w ∣ v} [L_w : K_v] = [L : K]` (`Place.sum_localDegree_eq`). (NSW VIII §1, used in the proof of
(8.1.10).) -/
-- blueprint: thm:ff-place-fibres
theorem sum_finrank_completion_eq [IsGlobalField K] [FiniteDimensional K L] (v : FinitePlace K) :
    ∑ w ∈ (finite_comap_eq (L := L) v).toFinset,
        Module.finrank (w.comap K).completion w.completion = Module.finrank K L := by
  have h := Place.sum_localDegree_eq (L := L) (Sum.inl v)
  rwa [Place.finsum_comap_eq_inl, finsum_cond_eq_sum_of_cond_iff _
    (t := (finite_comap_eq (L := L) v).toFinset) fun {w} _ ↦ by simp] at h

/-- Every place in the fibre over `v` has local degree at most `[L : K]`, and the fibre has at most
`[L : K]` places (`sum_finrank_completion_eq`, local degrees being positive). (Not in NSW;
standard.) -/
-- blueprint: thm:ff-place-fibres
theorem card_toFinset_comap_le [IsGlobalField K] [FiniteDimensional K L] (v : FinitePlace K) :
    (finite_comap_eq (L := L) v).toFinset.card ≤ Module.finrank K L := by
  rw [← sum_finrank_completion_eq v, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun w _ ↦ Module.finrank_pos

/-- **Summing over the places of `L` fibre by fibre**: for a summable real series `f` over the
finite places of a finite extension `L / K`, `∑_w f(w) = ∑_v ∑_{w ∣ v} f(w)`, the inner sums
being over the finite fibres (`HasSum.tsum_fiberwise`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-place-fibres
theorem hasSum_sum_comap [FiniteDimensional K L] {f : FinitePlace L → ℝ} {a : ℝ}
    (hf : HasSum f a) :
    HasSum (fun v : FinitePlace K ↦ ∑ w ∈ (finite_comap_eq (L := L) v).toFinset, f w) a := by
  refine (hf.tsum_fiberwise (comap K)).congr_fun fun v ↦ ?_
  have hs : comap K ⁻¹' {v} = ((finite_comap_eq (L := L) v).toFinset : Set (FinitePlace L)) := by
    rw [Set.Finite.coe_toFinset]
    rfl
  rw [hs]
  exact (Finset.tsum_subtype _ f).symm

/-- The form of `hasSum_sum_comap` with `tsum`. (Not in NSW; standard.) -/
-- blueprint: thm:ff-place-fibres
theorem tsum_eq_tsum_sum_comap [FiniteDimensional K L] {f : FinitePlace L → ℝ}
    (hf : Summable f) :
    ∑' w, f w = ∑' v : FinitePlace K, ∑ w ∈ (finite_comap_eq (L := L) v).toFinset, f w :=
  (hasSum_sum_comap hf.hasSum).tsum_eq.symm

variable [IsGlobalField K]

/-- **The Dirichlet series of a function field tends to `∞` at `s = 1`**: `∑_v q_v^{-s} → ∞` as
`s → 1⁺`, since it is `log (1 / (s - 1)) + O(1)`
(`IsGlobalField.exists_forall_abs_tsum_rpow_neg_sub_log_le`). (NSW (9.1.2), tacitly.) -/
-- blueprint: thm:ff-place-fibres
theorem tendsto_tsum_rpow_neg_atTop (p : ℕ) [Fact p.Prime] [CharP K p] :
    Tendsto (fun s : ℝ ↦
      ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s))
      (𝓝[>] 1) atTop := by
  obtain ⟨C, hC⟩ := exists_forall_abs_tsum_rpow_neg_sub_log_le (K := K) p
  have hlog : Tendsto (fun s : ℝ ↦ Real.log (1 / (s - 1))) (𝓝[>] 1) atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    have h : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((continuous_sub_right (1 : ℝ)).tendsto' 1 0 (sub_self 1)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_pos.2 hs
    have := tendsto_inv_nhdsGT_zero.comp h
    simpa only [one_div, Function.comp_def] using this
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-C) hlog)
  filter_upwards [hC] with s hs
  have := (abs_le.1 hs).1
  linarith

/-- **A density from a comparison of Dirichlet series.** For a global function field, if `c ≠ 0`
and `c ∑_{v ∈ S} q_v^{-s} - ∑_v q_v^{-s}` is bounded as `s → 1⁺`, then `S` has Dirichlet density
`1 / c`: divide by `∑_v q_v^{-s} → ∞` (`tendsto_tsum_rpow_neg_atTop`). (Not in NSW; an
introduction lemma for the density of NSW (9.1.2), the function-field form of
`NumberField.Set.hasDirichletDensity_of_isBigO`.) -/
-- blueprint: thm:ff-place-fibres
theorem hasDirichletDensity_of_isBigO (p : ℕ) [Fact p.Prime] [CharP K p]
    {S : Set (FinitePlace K)} {c : ℝ} (hc : c ≠ 0)
    (h : (fun s : ℝ ↦ c * ∑' v : S, (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) -
      ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)) =O[𝓝[>] 1]
        (fun _ ↦ (1 : ℝ))) :
    HasDirichletDensity S (1 / c) := by
  have hP := tendsto_tsum_rpow_neg_atTop (K := K) p
  have hDP := (tendsto_inv_atTop_zero.comp hP).zero_mul_isBoundedUnder_le
    ((Asymptotics.isBigO_one_iff ℝ).mp h)
  have hlim := (hDP.const_add 1).div_const c
  rw [add_zero] at hlim
  rw [HasDirichletDensity]
  refine hlim.congr' ?_
  filter_upwards [hP.eventually_gt_atTop 0] with s hs
  simp only [Function.comp_apply]
  field_simp
  ring

end IsGlobalField.FinitePlace

namespace FunctionField

open IsGlobalField

variable {K : Type} [Field K] [IsGlobalField K]

/-- **The fibres of the constant-field extension**: for `m ≥ 1`, `s ≥ 0` and a finite place `v` of
`K`, the places `w ∣ v` of `K_m = K 𝔽_{q^m}` satisfy
`∑_{w ∣ v} q_w^{-s} ≤ m q_v^{-s} [m ∣ deg v] + m q_v^{-2s}`. Every `w ∣ v` is unramified of local
degree `f = m / gcd(m, deg v)` (`localDegree_constantFieldExtension`,
`isUnramifiedIn_constantFieldExtension`), so `q_w = q_v ^ f`
(`FinitePlace.natCard_residueField_eq_pow_inertiaDeg`) and the fibre has `m / f` places
(`FinitePlace.sum_finrank_completion_eq`): if `m ∣ deg v`, `f = 1` and the fibre sum is
`m q_v^{-s}`; otherwise `f ≥ 2` and there are at most `m` places. (NSW VIII §1 before (8.1.9).) -/
-- blueprint: thm:ff-place-fibres
theorem sum_rpow_neg_constantFieldExtension_le (p : ℕ) [Fact p.Prime] [CharP K p] {m : ℕ}
    (hm : 0 < m) [FiniteDimensional K (constantFieldExtension K m)] {s : ℝ} (hs : 0 ≤ s)
    (v : FinitePlace K) :
    ∑ w ∈ (FinitePlace.finite_comap_eq (L := constantFieldExtension K m) v).toFinset,
        (Nat.card (IsLocalRing.ResidueField w.val) : ℝ) ^ (-s) ≤
      (if m ∣ v.degree then (m : ℝ) * (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)
        else 0) + m * (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-(2 * s)) := by
  set T := (FinitePlace.finite_comap_eq (L := constantFieldExtension K m) v).toFinset
  set f := m / Nat.gcd m v.degree with hf
  have hT (w) (hw : w ∈ T) : w.comap K = v := by simpa [T] using hw
  -- every `w ∣ v` has local degree `f`, residue degree `f`, and `q_w = q_v ^ f`
  have hloc (w) (hw : w ∈ T) :
      Module.finrank (w.comap K).completion w.completion = f := by
    have h := localDegree_constantFieldExtension K p m hm w
    rw [hT w hw] at h
    exact h
  have hres (w) (hw : w ∈ T) :
      Nat.card (IsLocalRing.ResidueField w.val) =
        Nat.card (IsLocalRing.ResidueField v.val) ^ f := by
    have he := isUnramifiedIn_constantFieldExtension K p m hm v w (hT w hw)
    have hef := FinitePlace.ramificationIdx_mul_inertiaDeg K w
    rw [he, one_mul, hloc w hw] at hef
    rw [FinitePlace.natCard_residueField_eq_pow_inertiaDeg (K := K), hef, hT w hw]
  -- `#T · f = m`
  have hcard : T.card * f = m := by
    have h := FinitePlace.sum_finrank_completion_eq (L := constantFieldExtension K m) v
    rw [Finset.sum_congr rfl hloc, Finset.sum_const, smul_eq_mul,
      (isCyclic_constantFieldExtension K p m hm).2.2.2] at h
    exact h
  have hqv : (1 : ℝ) ≤ Nat.card (IsLocalRing.ResidueField v.val) := by
    exact_mod_cast (FinitePlace.natCard_residueField_pos (K := K) v)
  have hsum : ∑ w ∈ T, (Nat.card (IsLocalRing.ResidueField w.val) : ℝ) ^ (-s) =
      T.card * ((Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)) ^ f := by
    rw [Finset.sum_congr rfl fun w hw ↦ by rw [hres w hw, Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), mul_comm, Real.rpow_mul (by positivity),
      Real.rpow_natCast], Finset.sum_const, nsmul_eq_mul]
  have hq0 : (0 : ℝ) ≤ (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) := by positivity
  have hq1 : (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hqv (by linarith)
  have hq2 : (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-(2 * s)) =
      ((Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [hsum, hq2]
  split_ifs with hdvd
  · -- `m ∣ deg v`: `f = 1` and `#T = m`
    have hf1 : f = 1 := by rw [hf, Nat.gcd_eq_left hdvd, Nat.div_self hm]
    rw [hf1, mul_one] at hcard
    rw [hf1, pow_one, hcard]
    nlinarith [sq_nonneg ((Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s))]
  · -- `m ∤ deg v`: `f ≥ 2` and `#T ≤ m`
    have hf2 : 2 ≤ f := by
      have hg : Nat.gcd m v.degree < m := lt_of_le_of_ne (Nat.gcd_le_left _ hm)
        fun h ↦ hdvd (h ▸ Nat.gcd_dvd_right _ _)
      have hg0 : 0 < Nat.gcd m v.degree := Nat.gcd_pos_of_pos_left _ hm
      rw [hf, Nat.le_div_iff_mul_le hg0]
      have := Nat.gcd_dvd_left m v.degree
      obtain ⟨k, hk⟩ := this
      rcases k with _ | _ | k
      · omega
      · omega
      · nlinarith
    have hTm : (T.card : ℝ) ≤ m := by
      have h1 : T.card ≤ m := by
        calc T.card = T.card * 1 := (mul_one _).symm
          _ ≤ T.card * f := Nat.mul_le_mul_left _ (by omega)
          _ = m := hcard
      exact_mod_cast h1
    rw [zero_add]
    calc (T.card : ℝ) * ((Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)) ^ f
        ≤ m * ((Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)) ^ 2 := by
          refine mul_le_mul hTm (pow_le_pow_of_le_one hq0 hq1 hf2) (by positivity)
            (Nat.cast_nonneg _)
      _ = _ := rfl

/-- **The places of degree divisible by `m` have density at least `1 / m`**: for a global function
field `K` and `m ≥ 1`, `log (1 / (s - 1)) - C ≤ m ∑_{m ∣ deg v} q_v^{-s}` as `s → 1⁺`. The Dirichlet
series of `K_m = K 𝔽_{q^m}` is `log (1 / (s - 1)) + O(1)`
(`IsGlobalField.exists_forall_abs_tsum_rpow_neg_sub_log_le` for the global field `K_m`), and summed
fibre by fibre (`FinitePlace.tsum_eq_tsum_sum_comap`) it is at most
`m ∑_{m ∣ deg v} q_v^{-s} + m ∑_v q_v^{-2}` (`sum_rpow_neg_constantFieldExtension_le`): the places
of degree divisible by `m` are those which split completely in `K_m`. (Proof of NSW (9.1.3) for
constant-field extensions; not in NSW.) -/
-- blueprint: thm:ff-place-fibres
theorem exists_forall_log_sub_le_mul_tsum_dvd_degree (p : ℕ) [Fact p.Prime] [CharP K p] {m : ℕ}
    (hm : 0 < m) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] 1, Real.log (1 / (s - 1)) - C ≤
      m * ∑' v : {v : FinitePlace K | m ∣ v.degree},
        (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) := by
  obtain ⟨hfd, -, -, -⟩ := isCyclic_constantFieldExtension K p m hm
  have := IsGlobalField.of_finiteDimensional K (constantFieldExtension K m)
  have : CharP (constantFieldExtension K m) p :=
    charP_of_injective_algebraMap (algebraMap K (constantFieldExtension K m)).injective p
  obtain ⟨C, hC⟩ := exists_forall_abs_tsum_rpow_neg_sub_log_le (K := constantFieldExtension K m) p
  have hsum2 := summable_natCard_residueField_rpow_neg (K := K) p (s := 2) one_lt_two
  set C₂ := ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-(2 : ℝ))
  refine ⟨C + m * C₂, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
  set S : Set (FinitePlace K) := {v | m ∣ v.degree}
  set g : FinitePlace K → ℝ := fun v ↦ (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)
  set g₂ : FinitePlace K → ℝ :=
    fun v ↦ (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-(2 * s))
  have hg := summable_natCard_residueField_rpow_neg (K := K) p hs1
  have hg₂ : Summable g₂ := summable_natCard_residueField_rpow_neg (K := K) p (by linarith)
  have hqv (v : FinitePlace K) : (1 : ℝ) ≤ Nat.card (IsLocalRing.ResidueField v.val) := by
    exact_mod_cast FinitePlace.natCard_residueField_pos (K := K) v
  -- the Dirichlet series of `K_m`, summed fibre by fibre
  have hw := summable_natCard_residueField_rpow_neg (K := constantFieldExtension K m) p hs1
  have hfib := FinitePlace.hasSum_sum_comap (K := K) hw.hasSum
  have hind : Summable fun v : FinitePlace K ↦ if m ∣ v.degree then (m : ℝ) * g v else 0 :=
    Summable.of_nonneg_of_le (fun v ↦ by split_ifs <;> positivity)
      (fun v ↦ by split_ifs; exacts [le_rfl, by positivity]) (hg.mul_left (m : ℝ))
  have hle : ∑' w : FinitePlace (constantFieldExtension K m),
      (Nat.card (IsLocalRing.ResidueField w.val) : ℝ) ^ (-s) ≤
      ∑' v : FinitePlace K, ((if m ∣ v.degree then (m : ℝ) * g v else 0) + m * g₂ v) := by
    rw [← hfib.tsum_eq]
    exact hfib.summable.tsum_le_tsum
      (fun v ↦ sum_rpow_neg_constantFieldExtension_le p hm (by linarith) v)
      (hind.add (hg₂.mul_left (m : ℝ)))
  -- the right side is `m ∑_{v ∈ S} q_v^{-s} + m ∑_v q_v^{-2s}`
  have hS : ∑' v : FinitePlace K, (if m ∣ v.degree then (m : ℝ) * g v else 0) =
      m * ∑' v : S, (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) := by
    rw [← tsum_mul_left, tsum_subtype S (fun v ↦ (m : ℝ) * g v)]
    exact tsum_congr fun v ↦ by simp [Set.indicator, S]
  have h₂ : ∑' v : FinitePlace K, g₂ v ≤ C₂ :=
    hg₂.tsum_le_tsum (fun v ↦ Real.rpow_le_rpow_of_exponent_le (hqv v) (by linarith)) hsum2
  rw [hind.tsum_add (hg₂.mul_left (m : ℝ)), hS, tsum_mul_left] at hle
  have := (abs_le.1 hs).1
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith

end FunctionField
