/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.FirstInequality.Basic
public import GlobalClassFieldTheory.FunctionField.ConstantFieldExtension
import Mathlib.Algebra.Group.Int.TypeTags

/-!
# The degree of idèles is surjective (F. K. Schmidt)

For a global function field `K` with constant field `κ`, the degree `deg : J_K → ℤ` is surjective:
the degrees `[κ(v) : κ]` of the places of `K` have greatest common divisor `1`. With `d` the gcd,
every place splits completely in the constant-field extension `K_d`, so
`N_{K_d/K} C_{K_d} = C_K` and `K_d = K` by the first inequality. Hence
`0 → C_K^0 → C_K → ℤ → 0` is exact (NSW VIII §1, before (8.1.26)).

## Main definitions

None: this file only states theorems.

## Main statements

* `IsGlobalField.IdeleClassGroup.degree_surjective`: F. K. Schmidt's theorem.
* `IsGlobalField.FinitePlace.eq_one_of_forall_dvd_degree`: its gcd form, a common divisor `d ≥ 1`
  of the degrees of all places is `1`.
* On the way: `IsGlobalField.FinitePlace.exists_ord_eq_one` (an element of order `1` in `K_vˣ`),
  `IsGlobalField.IdeleGroup.toAdd_degree_ofCompletion` (`deg(ι_v x) = v(x) deg v`) and
  `IsGlobalField.IdeleGroup.ofAdd_degree_mem_range` (every place degree is the degree of an idèle).

## Implementation notes

This file formalises the node `thm:ff-degree-surjective` of blueprint chapter
`chap:ideal-theoretic`. Although stated with the degree of chapter `chap:foundations`, it is proved
with the first inequality, so it lives in a module importing `FirstInequality/Basic.lean` and the
constant-field extensions. The surjectivity is stated for `deg` on `J_K`, which factors through
`C_K` by the product formula.

The gcd form `FinitePlace.eq_one_of_forall_dvd_degree` is the blueprint's argument. Let
`d ≥ 1` divide every `deg v` and let `L = K 𝔽_{q^d}` (`FunctionField.constantFieldExtension K d`),
cyclic of degree `d` (`FunctionField.isCyclic_constantFieldExtension`) with local degree
`d / gcd(d, deg v) = 1` at every place (`FunctionField.localDegree_constantFieldExtension`; a global
field of characteristic `p` has no infinite place, `NumberField.InfinitePlace.isEmpty_of_charP`).
At a place of local degree `1` every unit is a local norm (`N(x) = x ^ 1`,
`Algebra.norm_algebraMap`), so every idèle of `K` is a norm from `J_L`
(`IsGlobalField.IdeleGroup.mem_range_norm_of_forall`) and `N_{L/K} C_L = C_K`; the first
inequality (`IsGlobalField.IdeleClassGroup.range_norm_ne_top_of_isCyclic`) gives `[L : K] = 1`,
i.e. `d = 1`.

For the surjectivity, the image of `deg` is a subgroup of `ℤ` containing every place degree: the
idèle `ι_v π_v` of a uniformiser `π_v` of `K_v` at `v` has degree `deg v`. Instead of the index of
the image (the order of NSW's `coker(deg)`) or the gcd of the infinitely many place degrees, `d` is
taken to be the least positive degree of an idèle (`Nat.find`; a function field has a finite place,
`IsGlobalField.FinitePlace.nonempty_of_charP`, of positive degree,
`IsGlobalField.FinitePlace.degree_pos`). By division with remainder `d` divides every degree of an
idèle, in particular every place degree, so `d = 1`; and an idèle of degree `1` generates `ℤ`.

Deviation from NSW: NSW reads the surjectivity off the reciprocity law (`π((α, k)) = Frob^{deg α}`
and the density of the image of the reciprocity map in `G_k^{ab}`), and notes in a footnote that it
can be seen directly, by an injection `coker(deg) ↪ Br(κ) = 0`. The argument here is such a direct
argument, the footnote's in elementary form: it needs only the first inequality and the
constant-field extensions, not the reciprocity law.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1,
  before (8.1.26), and its footnote

## Tags

function field, degree, idèle, F. K. Schmidt
-/

@[expose] public section

namespace IsGlobalField

variable {K : Type} [Field K]

/-- Every finite place `v` has an element of order `v(x) = 1` in `K_vˣ`: a uniformiser of `𝒪_v`,
of valuation `exp (-1)` (`HeightOneSpectrum.adicCompletionIntegers.exists_uniformizer`). (Not in
NSW; standard: a prime element of `K_v`.) -/
-- blueprint: thm:ff-degree-surjective
theorem FinitePlace.exists_ord_eq_one (v : FinitePlace K) :
    ∃ x : (v.completion)ˣ, v.ord x = 1 := by
  obtain ⟨π, hπ, -⟩ := IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.exists_uniformizer
    K v.toHeightOneSpectrum
  have hπ0 : (π : v.completion) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  refine ⟨Units.mk0 _ hπ0, ?_⟩
  rw [FinitePlace.ord_eq_neg_log, Units.val_mk0, hπ, WithZero.log_exp, neg_neg]

variable (K) [IsGlobalField K]

/-- The degree of the idèle `ι_v x`, with component `x ∈ K_vˣ` at a finite place `v` and `1`
elsewhere, is `deg(ι_v x) = v(x) deg v`: the only nonzero term of `∑_u u((ι_v x)_u) deg u`.
(NSW VIII §1, before (8.1.26): `deg(α) = ∑_𝔭 v_𝔭(α_𝔭) [κ(𝔭) : κ]`.) -/
-- blueprint: thm:ff-degree-surjective
theorem IdeleGroup.toAdd_degree_ofCompletion (v : FinitePlace K) (x : (v.completion)ˣ) :
    Multiplicative.toAdd (IdeleGroup.degree K (IdeleGroup.ofCompletion K (Sum.inl v) x)) =
      v.ord x * v.degree := by
  rw [IdeleGroup.toAdd_degree_apply, finsum_eq_single _ v fun u hu ↦ by
    rw [(congrArg u.ord (IdeleGroup.component_ofCompletion_of_ne (Sum.inl_injective.ne hu)
      x)).trans u.ord_one, zero_mul],
    congrArg v.ord (IdeleGroup.component_ofCompletion_self (Sum.inl v) x)]

/-- Every place degree is the degree of an idèle: `deg(ι_v π_v) = deg v` for an element `π_v` of
order `1` (`FinitePlace.exists_ord_eq_one`, `IdeleGroup.toAdd_degree_ofCompletion`). (NSW VIII §1,
before (8.1.26), implicit.) -/
-- blueprint: thm:ff-degree-surjective
theorem IdeleGroup.ofAdd_degree_mem_range (v : FinitePlace K) :
    Multiplicative.ofAdd (v.degree : ℤ) ∈ (IdeleGroup.degree K).range := by
  obtain ⟨x, hx⟩ := v.exists_ord_eq_one
  refine ⟨IdeleGroup.ofCompletion K (Sum.inl v) x, ?_⟩
  rw [← ofAdd_toAdd (IdeleGroup.degree K _), IdeleGroup.toAdd_degree_ofCompletion, hx, one_mul]

/-- **F. K. Schmidt's theorem, gcd form**: for a global function field `K` (characteristic
`p > 0`), a common divisor `d ≥ 1` of the degrees `deg v = [κ(v) : κ]` of all places is `1`.
(NSW VIII §1, before (8.1.26), and its footnote.)

In the constant-field extension `L = K 𝔽_{q^d}`, cyclic of degree `d`, every place has local
degree `d / gcd(d, deg v) = 1` (`FunctionField.localDegree_constantFieldExtension`), so every unit
of `K_v` is a norm from `L_w` (`N(x) = x ^ 1`) and every idèle of `K` is a norm from `J_L`
(`IdeleGroup.mem_range_norm_of_forall`): `N_{L/K} C_L = C_K`, and the first inequality
(`IdeleClassGroup.range_norm_ne_top_of_isCyclic`) gives `d = [L : K] = 1`. -/
-- blueprint: thm:ff-degree-surjective
theorem FinitePlace.eq_one_of_forall_dvd_degree (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ}
    (hd : 0 < d) (h : ∀ v : FinitePlace K, d ∣ v.degree) : d = 1 := by
  obtain ⟨hfd, hgal, hcyc, hfin⟩ := FunctionField.isCyclic_constantFieldExtension K p d hd
  let L := FunctionField.constantFieldExtension K d
  have : IsGlobalField L := IsGlobalField.of_finiteDimensional K L
  -- every place of `K` has local degree `d / gcd(d, deg v) = 1` in `L`
  have hloc (v : Place K) : Module.finrank v.completion (Place.over L v).completion = 1 := by
    rw [← Place.localDegree_eq_finrank]
    have hv := (Place.liesOver_over (L := L) v).comap_eq
    rcases v with v | v
    · rcases hw : Place.over L (Sum.inl v) with w | w <;> rw [hw] at hv
      · rw [FunctionField.localDegree_constantFieldExtension K p d hd w,
          show w.comap K = v from Sum.inl_injective hv, Nat.gcd_eq_left (h v), Nat.div_self hd]
      · exact (Sum.inr_ne_inl hv).elim
    · exact (NumberField.InfinitePlace.isEmpty_of_charP K p).elim v
  -- so every idèle of `K` is a norm from `J_L` (`N(x) = x ^ 1` locally), and `N_{L/K} C_L = C_K`
  have htop : (IdeleClassGroup.norm K L).range = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨α, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨β, hβ⟩ := IdeleGroup.mem_range_norm_of_forall (L := L) (α := α) fun v ↦
      ⟨Units.map (algebraMap v.completion (Place.over L v).completion : _ →* _)
        (IdeleGroup.component K v α), Units.ext (by simp [Algebra.norm_algebraMap, hloc v])⟩
    exact ⟨β, congrArg QuotientGroup.mk hβ⟩
  -- the first inequality: `[L : K] = 1`
  rw [← hfin]
  by_contra hne
  exact IdeleClassGroup.range_norm_ne_top_of_isCyclic K L hne htop

end IsGlobalField

namespace IsGlobalField.IdeleClassGroup

/-- **F. K. Schmidt's theorem**: for a global function field `K` (characteristic `p > 0`), the
degree `deg : J_K → ℤ` (which factors through `C_K` by the product formula) is surjective: the
degrees of the places of `K` have greatest common divisor `1`. (NSW VIII §1, before (8.1.26), and
its footnote.)

Let `d` be the least positive degree of an idèle (a finite place exists and has positive degree,
which is the degree of an idèle, `IdeleGroup.ofAdd_degree_mem_range`). By division with remainder
`d` divides every degree of an idèle, so every place degree, and `d = 1` by the gcd form
`FinitePlace.eq_one_of_forall_dvd_degree`; an idèle of degree `1` generates `ℤ`. -/
-- blueprint: thm:ff-degree-surjective
theorem degree_surjective (K : Type) [Field K] [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [CharP K p] : Function.Surjective (IdeleGroup.degree K) := by
  classical
  -- the least positive degree `d` of an idèle: a finite place has positive degree
  obtain ⟨v₀⟩ := FinitePlace.nonempty_of_charP K p
  have hex : ∃ n : ℕ, 0 < n ∧ Multiplicative.ofAdd (n : ℤ) ∈ (IdeleGroup.degree K).range :=
    ⟨v₀.degree, v₀.degree_pos K p, IdeleGroup.ofAdd_degree_mem_range K v₀⟩
  obtain ⟨hd0, hd⟩ := Nat.find_spec hex
  -- `d` divides every degree `n` of an idèle: the remainder `n % d ∈ [0, d)` is again one
  have hdvd (n : ℤ) (hn : Multiplicative.ofAdd n ∈ (IdeleGroup.degree K).range) :
      (Nat.find hex : ℤ) ∣ n := by
    have hr : Multiplicative.ofAdd (n % Nat.find hex) ∈ (IdeleGroup.degree K).range := by
      rw [Int.emod_def, ofAdd_sub, Int.ofAdd_mul]
      exact div_mem hn (zpow_mem hd _)
    have h0 := Int.emod_nonneg n (b := Nat.find hex) (by omega)
    have h1 := Int.emod_lt_of_pos n (b := Nat.find hex) (by omega)
    have h2 := Int.toNat_of_nonneg h0
    refine Int.dvd_of_emod_eq_zero (le_antisymm (not_lt.1 fun hpos ↦ ?_) h0)
    exact Nat.find_min hex (m := (n % Nat.find hex).toNat) (by omega) ⟨by omega, by rwa [h2]⟩
  -- so `d` divides every place degree, and `d = 1`
  have hd1 : Nat.find hex = 1 := FinitePlace.eq_one_of_forall_dvd_degree K p hd0 fun v ↦
    Int.natCast_dvd_natCast.1 (hdvd _ (IdeleGroup.ofAdd_degree_mem_range K v))
  rw [hd1] at hd
  -- an idèle `α` of degree `1` generates: `deg(α ^ n) = n`
  obtain ⟨α, hα⟩ := hd
  intro x
  refine ⟨α ^ Multiplicative.toAdd x, ?_⟩
  rw [map_zpow, hα, Nat.cast_one, ← Int.ofAdd_mul, one_mul, ofAdd_toAdd]

end IsGlobalField.IdeleClassGroup
