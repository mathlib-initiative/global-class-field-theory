/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.SecondInequality.ArtinSchreierSymbol
public import GlobalClassFieldTheory.Foundations.AdeleRing

import GlobalClassFieldTheory.IdeleCohomology.LocalFactors

/-!
# Counting Artin–Schreier classes of bounded pole order

For a nonarchimedean local field `K` of characteristic `p`, the number of Artin–Schreier classes
with a pole of order at most `k`, `[𝓂_K^{-k} : 𝓂_K^{-k} ∩ ℘(K)]`, is
`p · [𝓂_K^{-k} : 𝓂_K^{-⌊k/p⌋}]`; for a global field, the adèles with bounded poles `𝔸(n)`
satisfy `𝔸_K = K + 𝔸(n)` for `n` large, and then `[K ∩ 𝔸(n') : K ∩ 𝔸(n)] = [𝔸(n') : 𝔸(n)]`.

## Main definitions

* `LocalField.artinSchreierHom`: the Artin–Schreier map `℘(x) = xᵖ - x` as an additive map.
* `IsGlobalField.AdeleRing.poleSubgroup`: the adèles with bounded poles
  `𝔸(n) = {a : a_v ∈ 𝓂_v^{-n(v)} at every finite place v}`.

## Main statements

* `LocalField.artinSchreierRange_inf_poleSubgroup_eq_map`: `℘(K) ∩ 𝓂_K^{-k} = ℘(𝓂_K^{-⌊k/p⌋})`.
* `LocalField.relIndex_artinSchreierRange_poleSubgroup`: the local count
  `[𝓂_K^{-k} : 𝓂_K^{-k} ∩ ℘(K)] = p · [𝓂_K^{-k} : 𝓂_K^{-⌊k/p⌋}]`.
* `IsGlobalField.AdeleRing.exists_sup_poleSubgroup_eq_top`,
  `IsGlobalField.AdeleRing.relIndex_comap_poleSubgroup`: `H¹(D) = 0` for `D` large (from the
  compactness of `𝔸_K / K`) and the index formula `[L(D') : L(D)] = [𝔸(D') : 𝔸(D)]` there.

## Implementation notes

This file formalises Step 4 (the count) of the node `thm:second-inequality-artin-schreier` of
blueprint chapter `chap:second-inequality`. No Riemann–Roch theorem is used: the vanishing of
`H¹(D)` for `D` large follows from the compactness of `𝔸_K / K`. The local count compares the
towers `℘(𝒪_K) ≤ ℘(𝓂_K^{-j}) ≤ 𝓂_K^{-k}` and `℘(𝒪_K) ≤ 𝒪_K ≤ 𝓂_K^{-j} ≤ 𝓂_K^{-k}`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.1); the
  count is not in NSW

## Tags

Artin–Schreier, pole order, adèles, function field
-/

@[expose] public section

open ValuativeRel

namespace LocalField

section ArtinSchreierHom

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The Artin–Schreier map `℘(x) = xᵖ - x` as an additive homomorphism (characteristic `p`);
`artinSchreierRange K p` is its range. -/
-- blueprint: thm:second-inequality-artin-schreier
noncomputable def artinSchreierHom : K →+ K :=
  AddMonoidHom.mk' (fun b : K => b ^ p - b) fun a b => by rw [add_pow_char]; ring

-- blueprint: thm:second-inequality-artin-schreier
theorem artinSchreierHom_apply (b : K) : artinSchreierHom K p b = b ^ p - b := rfl

-- blueprint: thm:second-inequality-artin-schreier
theorem range_artinSchreierHom : (artinSchreierHom K p).range = artinSchreierRange K p := rfl

end ArtinSchreierHom

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (p : ℕ) [Fact p.Prime] [CharP K p]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharP K p] in
/-- `v(℘(b)) = v(b)ᵖ` if `v(b) > 1`. -/
-- blueprint: thm:second-inequality-artin-schreier
theorem valuation_pow_sub_self_of_one_lt {b : K} (hb : 1 < valuation K b) :
    valuation K (b ^ p - b) = valuation K b ^ p := by
  have hp1 := (Fact.out : p.Prime).one_lt
  have hlt : valuation K b < valuation K (b ^ p) := by
    rw [map_pow]
    exact lt_self_pow₀ hb hp1
  rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow]

/-- **`℘` and pole orders**: `℘(K) ∩ 𝓂_K^{-k} = ℘(𝓂_K^{-⌊k/p⌋})`: for `v(b) > 1`,
`v(℘(b)) = v(b)ᵖ`. (Not in NSW; standard.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem artinSchreierRange_inf_poleSubgroup_eq_map (k : ℕ) :
    artinSchreierRange K p ⊓ poleSubgroup K k =
      (poleSubgroup K (k / p)).map (artinSchreierHom K p) := by
  have hp := (Fact.out : p.Prime)
  set γ := valuation K (uniformizerUnit K : K)
  have hγ0 : 0 < γ := valuation_uniformizerUnit_pos K
  have hγ1 : γ < 1 := valuation_uniformizerUnit_lt_one K
  -- the pole order of a nonzero `b`
  have hval (b : K) (hb : b ≠ 0) : valuation K b = γ ^ addVal K (Additive.ofMul (Units.mk0 b hb)) :=
    valuation_eq_zpow_addVal K (Units.mk0 b hb)
  have hmem (b : K) (hb : b ≠ 0) (j : ℕ) :
      b ∈ poleSubgroup K j ↔ -(j : ℤ) ≤ addVal K (Additive.ofMul (Units.mk0 b hb)) := by
    rw [mem_poleSubgroup, hval b hb, zpow_le_zpow_iff_right_of_lt_one₀ hγ0 hγ1]
  have hone (b : K) (hb : b ≠ 0) :
      1 < valuation K b ↔ addVal K (Additive.ofMul (Units.mk0 b hb)) < 0 := by
    rw [hval b hb, one_lt_zpow_iff_right_of_lt_one₀ hγ0 hγ1]
  ext y
  simp only [AddSubgroup.mem_inf, AddSubgroup.mem_map, artinSchreierHom_apply,
    mem_artinSchreierRange]
  constructor
  · rintro ⟨⟨b, rfl⟩, hy⟩
    refine ⟨b, ?_, rfl⟩
    by_cases hb1 : valuation K b ≤ 1
    · exact poleSubgroup_mono K (Nat.zero_le _) ((mem_poleSubgroup_zero_iff K).2
        ((Valuation.mem_integer_iff _ _).2 hb1))
    push Not at hb1
    have hb : b ≠ 0 := fun h ↦ by rw [h, map_zero] at hb1; exact not_lt_of_ge zero_le hb1
    set s := addVal K (Additive.ofMul (Units.mk0 b hb))
    have hs : s < 0 := (hone b hb).1 hb1
    rw [mem_poleSubgroup, valuation_pow_sub_self_of_one_lt K p hb1, hval b hb, ← zpow_natCast,
      ← zpow_mul, zpow_le_zpow_iff_right_of_lt_one₀ hγ0 hγ1] at hy
    rw [hmem b hb]
    have hk : (p : ℤ) * ((k / p : ℕ) : ℤ) + ((k % p : ℕ) : ℤ) = k := by
      exact_mod_cast Nat.div_add_mod k p
    have hr : ((k % p : ℕ) : ℤ) < p := by exact_mod_cast Nat.mod_lt k hp.pos
    by_contra h
    push Not at h
    have h1 : s * (p : ℤ) ≤ (-((k / p : ℕ) : ℤ) - 1) * p :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    linarith
  · rintro ⟨b, hb', rfl⟩
    refine ⟨⟨b, rfl⟩, ?_⟩
    by_cases hb1 : valuation K b ≤ 1
    · refine (mem_poleSubgroup_zero_iff K).2 ((Valuation.mem_integer_iff _ _).2 ?_) |>
        poleSubgroup_mono K (Nat.zero_le k)
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ hb1)
      rw [map_pow]
      exact pow_le_one₀ zero_le hb1
    push Not at hb1
    have hb : b ≠ 0 := fun h ↦ by rw [h, map_zero] at hb1; exact not_lt_of_ge zero_le hb1
    rw [hmem b hb] at hb'
    rw [mem_poleSubgroup, valuation_pow_sub_self_of_one_lt K p hb1, hval b hb, ← zpow_natCast,
      ← zpow_mul, zpow_le_zpow_iff_right_of_lt_one₀ hγ0 hγ1]
    have hk : ((k / p : ℕ) : ℤ) * p ≤ k := by exact_mod_cast Nat.div_mul_le_self k p
    have h1 : (-((k / p : ℕ) : ℤ)) * p ≤ addVal K (Additive.ofMul (Units.mk0 b hb)) * p :=
      mul_le_mul_of_nonneg_right hb' (by positivity)
    linarith
/-- `[𝒪_K : 𝒪_K ∩ ℘(K)] = p`: at least `p` (local-cft's
`LocalField.le_relIndex_artinSchreierRange_poleSubgroup_zero`) and at most
`[Kˣ : U_K^{(1)} Kˣᵖ] ≤ p` (local Artin–Schreier duality at level `0`,
`LocalField.index_higherUnitGroup_sup_eq_relIndex_and_exists_eq`, and local-cft's
`LocalField.index_higherUnitGroup_one_sup_le`). (Not in NSW; standard.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem relIndex_artinSchreierRange_poleSubgroup_zero :
    (artinSchreierRange K p).relIndex (poleSubgroup K 0) = p := by
  refine le_antisymm ?_ (le_relIndex_artinSchreierRange_poleSubgroup_zero K p).1
  rw [← (index_higherUnitGroup_sup_eq_relIndex_and_exists_eq K p 0).1]
  exact (index_higherUnitGroup_one_sup_le K p).1

/-- `[𝓂_K^{-j} : 𝒪_K]` is finite. -/
-- blueprint: thm:second-inequality-artin-schreier
theorem relIndex_poleSubgroup_zero_ne_zero (j : ℕ) :
    (poleSubgroup K 0).relIndex (poleSubgroup K j) ≠ 0 := by
  induction j with
  | zero => rw [AddSubgroup.relIndex_self]; exact one_ne_zero
  | succ j ih =>
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ (poleSubgroup_mono K (Nat.zero_le j))
      (poleSubgroup_le_succ K j)]
    exact mul_ne_zero ih (relIndex_poleSubgroup_succ_ne_zero K j)

/-- **The local count of Artin–Schreier classes of bounded pole order**:
`[𝓂_K^{-k} : 𝓂_K^{-k} ∩ ℘(K)] = p · [𝓂_K^{-k} : 𝓂_K^{-⌊k/p⌋}]`. With `j = ⌊k/p⌋`,
`𝓂_K^{-k} ∩ ℘(K) = ℘(𝓂_K^{-j})` (`LocalField.artinSchreierRange_inf_poleSubgroup_eq_map`), the
fibres of `℘` over `℘(𝒪_K)` in `𝓂_K^{-j}` are the cosets of `𝒪_K` (`℘(x) = 0` forces
`v(x) ≤ 1`), so `[℘(𝓂_K^{-j}) : ℘(𝒪_K)] = [𝓂_K^{-j} : 𝒪_K]`, and `[𝒪_K : ℘(𝒪_K)] = p`
(`LocalField.relIndex_artinSchreierRange_poleSubgroup_zero`); compare the two towers over
`℘(𝒪_K)`. (Not in NSW; the local count in the Artin–Schreier case of NSW (8.1.1).) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem relIndex_artinSchreierRange_poleSubgroup (k : ℕ) :
    (artinSchreierRange K p).relIndex (poleSubgroup K k) =
      p * (poleSubgroup K (k / p)).relIndex (poleSubgroup K k) := by
  set j := k / p
  set f := artinSchreierHom K p
  have hAS := artinSchreierRange_inf_poleSubgroup_eq_map K p
  have hAS0 : artinSchreierRange K p ⊓ poleSubgroup K 0 = (poleSubgroup K 0).map f := by
    rw [hAS 0, Nat.zero_div]
  -- `℘(𝒪_K) ≤ ℘(𝓂_K^{-j}) ≤ 𝓂_K^{-k}` and `℘(𝒪_K) ≤ 𝒪_K ≤ 𝓂_K^{-j} ≤ 𝓂_K^{-k}`
  have h1 : (poleSubgroup K 0).map f ≤ (poleSubgroup K j).map f :=
    AddSubgroup.map_mono (poleSubgroup_mono K (Nat.zero_le j))
  have h2 : (poleSubgroup K j).map f ≤ poleSubgroup K k := by
    rw [← hAS k]; exact inf_le_right
  have h3 : (poleSubgroup K 0).map f ≤ poleSubgroup K 0 := by
    rw [← hAS0]; exact inf_le_right
  have h4 : poleSubgroup K j ≤ poleSubgroup K k := poleSubgroup_mono K (Nat.div_le_self k p)
  have h5 : poleSubgroup K 0 ≤ poleSubgroup K j := poleSubgroup_mono K (Nat.zero_le j)
  -- the fibres of `℘` over `℘(𝒪_K)` in `𝓂_K^{-j}`
  have hpre : ((poleSubgroup K 0).map f).comap f ⊓ poleSubgroup K j = poleSubgroup K 0 := by
    refine le_antisymm (fun x hx ↦ ?_) (le_inf (AddSubgroup.le_comap_map _ _) h5)
    obtain ⟨⟨o, ho, hfo⟩, -⟩ := AddSubgroup.mem_inf.1 hx
    have hxo : (x - o) ^ p = x - o := by
      have := congrArg (· - f o) hfo.symm
      simp only [sub_self, f, artinSchreierHom_apply] at this
      rw [sub_pow_char]
      linear_combination this
    have hv : valuation K (x - o) ≤ 1 := by
      by_contra h
      push Not at h
      have := lt_self_pow₀ h (Fact.out : p.Prime).one_lt
      rw [← map_pow, hxo] at this
      exact lt_irrefl _ this
    have hxo' : x - o ∈ poleSubgroup K 0 :=
      (mem_poleSubgroup_zero_iff K).2 ((Valuation.mem_integer_iff _ _).2 hv)
    simpa using add_mem hxo' ho
  have hfib : ((poleSubgroup K 0).map f).relIndex ((poleSubgroup K j).map f) =
      (poleSubgroup K 0).relIndex (poleSubgroup K j) := by
    rw [← AddSubgroup.relIndex_comap, ← AddSubgroup.inf_relIndex_right, hpre]
  have hO : ((poleSubgroup K 0).map f).relIndex (poleSubgroup K 0) = p := by
    rw [← hAS0, AddSubgroup.inf_relIndex_right, relIndex_artinSchreierRange_poleSubgroup_zero]
  have hT1 := AddSubgroup.relIndex_mul_relIndex _ _ _ h1 h2
  have hT2 := AddSubgroup.relIndex_mul_relIndex _ _ _ h3 (h5.trans h4)
  have hT3 := AddSubgroup.relIndex_mul_relIndex _ _ _ h5 h4
  rw [← AddSubgroup.inf_relIndex_right, hAS k]
  rw [hfib] at hT1
  rw [hO, ← hT3, ← hT1, ← mul_assoc, mul_comm p, mul_assoc] at hT2
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (relIndex_poleSubgroup_zero_ne_zero K j))
    hT2).symm

end LocalField

namespace IsGlobalField

section AdelicPoles

variable (K : Type) [Field K] [IsGlobalField K]

/-- The **adèles with bounded poles** `𝔸(n) = {a ∈ 𝔸_K : a_v ∈ 𝓂_v^{-n(v)} at every finite place
`v`}` for `n : FinitePlace K → ℕ` (no condition at the infinite places), an additive subgroup of
`𝔸_K`; for a function field and a finitely supported `n` it is the space `𝔸(D)` of the divisor
`D = ∑ n(v) v`, and `K ∩ 𝔸(D)` is the Riemann–Roch space `L(D)`. (Not in NSW; standard. An input of
the count of global Artin–Schreier classes of bounded conductor in the Artin–Schreier case of NSW
(8.1.1).) -/
-- blueprint: thm:second-inequality-artin-schreier
def AdeleRing.poleSubgroup (n : FinitePlace K → ℕ) : AddSubgroup (AdeleRing K) where
  carrier := {a | ∀ v : FinitePlace K,
    a (Sum.inl v) ∈ LocalField.poleSubgroup v.completion (n v)}
  add_mem' ha hb v := add_mem (ha v) (hb v)
  zero_mem' _ := zero_mem _
  neg_mem' ha v := neg_mem (ha v)

variable {K} in
/-- Membership in `𝔸(n)`. -/
-- blueprint: thm:second-inequality-artin-schreier
theorem AdeleRing.mem_poleSubgroup {n : FinitePlace K → ℕ} {a : AdeleRing K} :
    a ∈ poleSubgroup K n ↔
      ∀ v : FinitePlace K, a (Sum.inl v) ∈ LocalField.poleSubgroup v.completion (n v) :=
  Iff.rfl

/-- `𝔸(n)` increases with `n`. -/
-- blueprint: thm:second-inequality-artin-schreier
theorem AdeleRing.poleSubgroup_mono {n n' : FinitePlace K → ℕ} (h : n ≤ n') :
    poleSubgroup K n ≤ poleSubgroup K n' :=
  fun _ ha v ↦ LocalField.poleSubgroup_mono v.completion (h v) (ha v)

/-- `𝔸(0)` is the set of adèles integral at every place. -/
-- blueprint: thm:second-inequality-artin-schreier
theorem AdeleRing.coe_poleSubgroup_zero :
    (poleSubgroup K 0 : Set (AdeleRing K)) = {a | ∀ v : Place K, a.val v ∈ v.integers} := by
  ext a
  refine ⟨fun ha v ↦ ?_, fun ha v ↦ ?_⟩
  · rcases v with v | w
    · have h : (a.val (Sum.inl v) : v.completion) ∈ LocalField.poleSubgroup v.completion 0 :=
        ha v
      exact IsDedekindDomain.HeightOneSpectrum.mem_integer_adicCompletion_iff.1
        ((LocalField.mem_poleSubgroup_zero_iff _).1 h)
    · exact trivial
  · have h : (a.val (Sum.inl v) : v.completion) ∈ v.integers := ha (Sum.inl v)
    exact (LocalField.mem_poleSubgroup_zero_iff v.completion).2
      (IsDedekindDomain.HeightOneSpectrum.mem_integer_adicCompletion_iff.2 h)

/-- `𝔸(n)` is open: it contains the open subgroup `𝔸(0)` of the integral adèles
(`RestrictedProduct.isOpen_forall_mem`). -/
-- blueprint: thm:second-inequality-artin-schreier
theorem AdeleRing.isOpen_poleSubgroup (n : FinitePlace K → ℕ) :
    IsOpen (poleSubgroup K n : Set (AdeleRing K)) := by
  refine AddSubgroup.isOpen_mono (H₁ := poleSubgroup K 0)
    (poleSubgroup_mono K fun v ↦ Nat.zero_le (n v)) ?_
  rw [coe_poleSubgroup_zero]
  exact RestrictedProduct.isOpen_forall_mem Place.isOpen_integers.out

/-- Every adèle lies in some `𝔸(n)` with `n` finitely supported: it is integral at almost all
places, and every element of a completion has a pole of bounded order. -/
-- blueprint: thm:second-inequality-artin-schreier
theorem AdeleRing.exists_mem_poleSubgroup (a : AdeleRing K) :
    ∃ n : FinitePlace K → ℕ, {v | n v ≠ 0}.Finite ∧ a ∈ poleSubgroup K n := by
  classical
  choose k hk using fun v : FinitePlace K ↦
    LocalField.exists_mem_poleSubgroup v.completion (a (Sum.inl v) : v.completion)
  have hfin : {v : FinitePlace K | a.val (Sum.inl v) ∉ Place.integers (Sum.inl v)}.Finite :=
    (Filter.eventually_cofinite.1 a.property).preimage Sum.inl_injective.injOn
  refine ⟨fun v ↦ if a.val (Sum.inl v) ∈ Place.integers (Sum.inl v) then 0 else k v,
    hfin.subset fun v hv ↦ ?_, fun v ↦ ?_⟩
  · by_contra h
    exact hv (ite_eq_left_iff.2 fun h' ↦ absurd (not_not.1 h) h')
  · dsimp only
    split_ifs with h
    · have h' : (a.val (Sum.inl v) : v.completion) ∈ v.integers := h
      exact (LocalField.mem_poleSubgroup_zero_iff v.completion).2
        (IsDedekindDomain.HeightOneSpectrum.mem_integer_adicCompletion_iff.2 h')
    · exact hk v

/-- **`H¹(D) = 0` for `D` large**: there is a finitely supported `n₀` with `K + 𝔸(n) = 𝔸_K` for
every `n ≥ n₀`. The image of the open `𝔸(0)` in the compact `𝔸_K / K`
(`IsGlobalField.AdeleRing.compactSpace_quotient`) is an open subgroup, hence of finite index, so
`K + 𝔸(0)` has finite index in `𝔸_K`; finitely many representatives of `𝔸_K / (K + 𝔸(0))` lie in
some `𝔸(n₀)`. (Not in NSW; standard, the adelic finiteness of `H¹`. It replaces the Riemann–Roch
theorem in the count of global Artin–Schreier classes of bounded conductor, Artin–Schreier case
of NSW (8.1.1).) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem AdeleRing.exists_sup_poleSubgroup_eq_top :
    ∃ n₀ : FinitePlace K → ℕ, {v | n₀ v ≠ 0}.Finite ∧ ∀ n, n₀ ≤ n →
      (algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔ poleSubgroup K n = ⊤ := by
  classical
  set R := (algebraMap K (AdeleRing K)).range.toAddSubgroup
  set H := R ⊔ poleSubgroup K 0
  -- `H` has finite index: its image in the compact `𝔸_K / K` is open
  have : CompactSpace (AdeleRing K ⧸ R) := AdeleRing.compactSpace_quotient K
  set π := QuotientAddGroup.mk' R
  have hU : IsOpen ((poleSubgroup K 0).map π : Set (AdeleRing K ⧸ R)) := by
    rw [AddSubgroup.coe_map]
    exact QuotientAddGroup.isOpenMap_coe _ (isOpen_poleSubgroup K 0)
  have hfinU := AddSubgroup.quotient_finite_of_isOpen _ hU
  have hH : H = ((poleSubgroup K 0).map π).comap π := by
    rw [AddSubgroup.comap_map_eq, QuotientAddGroup.ker_mk', sup_comm]
  have hHidx : H.index ≠ 0 := by
    rw [hH, AddSubgroup.index_comap_of_surjective _ (QuotientAddGroup.mk'_surjective R)]
    exact AddSubgroup.index_ne_zero_of_finite
  have : Finite (AdeleRing K ⧸ H) := Nat.finite_of_card_ne_zero hHidx
  have : Fintype (AdeleRing K ⧸ H) := Fintype.ofFinite _
  -- representatives of `𝔸_K / H`, each in some `𝔸(n_q)`
  choose n hn ha using fun q : AdeleRing K ⧸ H ↦ exists_mem_poleSubgroup K q.out
  refine ⟨Finset.univ.sup n, ?_, fun n' hn' ↦ eq_top_iff.2 fun a _ ↦ ?_⟩
  · refine (Set.Finite.biUnion (Set.finite_univ (α := AdeleRing K ⧸ H)) fun q _ ↦ hn q).subset
      fun v hv ↦ ?_
    rw [Set.mem_iUnion₂]
    by_contra hcon
    refine hv ?_
    rw [Finset.sup_apply]
    exact (Finset.sup_eq_bot_iff _ _).2 fun q _ ↦ not_not.1 fun h ↦ hcon ⟨q, Set.mem_univ q, h⟩
  · set q : AdeleRing K ⧸ H := QuotientAddGroup.mk a
    have hq : -q.out + a ∈ H := QuotientAddGroup.eq.1 (Quotient.out_eq' q)
    have hle : H ≤ R ⊔ poleSubgroup K n' :=
      sup_le_sup_left (poleSubgroup_mono K fun v ↦ Nat.zero_le (n' v)) R
    have hout : q.out ∈ poleSubgroup K n' :=
      poleSubgroup_mono K ((Finset.le_sup (Finset.mem_univ q)).trans hn') (ha q)
    rw [← add_neg_cancel_left q.out a]
    exact add_mem (AddSubgroup.mem_sup_right hout) (hle hq)

/-- **The index formula**: if `K + 𝔸(n) = 𝔸_K` and `n ≤ n'`, then
`[K ∩ 𝔸(n') : K ∩ 𝔸(n)] = [𝔸(n') : 𝔸(n)]` (for a function field, `ℓ(D') - ℓ(D) = deg D' - deg D`
in the range where `H¹` vanishes). `L(n') → 𝔸(n') / 𝔸(n)` has kernel `L(n)` and is onto: by the
modular law `𝔸(n') = 𝔸(n) ⊔ (K ⊓ 𝔸(n'))`. (Not in NSW; standard.) -/
-- blueprint: thm:second-inequality-artin-schreier
theorem AdeleRing.relIndex_comap_poleSubgroup {n n' : FinitePlace K → ℕ} (h : n ≤ n')
    (hn : (algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔ poleSubgroup K n = ⊤) :
    ((poleSubgroup K n).comap (algebraMap K (AdeleRing K)).toAddMonoidHom).relIndex
        ((poleSubgroup K n').comap (algebraMap K (AdeleRing K)).toAddMonoidHom) =
      (poleSubgroup K n).relIndex (poleSubgroup K n') := by
  set f := (algebraMap K (AdeleRing K)).toAddMonoidHom
  have hR : f.range = (algebraMap K (AdeleRing K)).range.toAddSubgroup := rfl
  rw [AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq, hR]
  -- the modular law: `𝔸(n') = 𝔸(n) ⊔ (K ⊓ 𝔸(n'))`, as `K + 𝔸(n) = 𝔸_K`
  have hmod : (algebraMap K (AdeleRing K)).range.toAddSubgroup ⊓ poleSubgroup K n' ⊔
      poleSubgroup K n = poleSubgroup K n' := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ (poleSubgroup_mono K h), sup_comm, hn, top_inf_eq]
  rw [← AddSubgroup.relIndex_sup_right, hmod]


end AdelicPoles

end IsGlobalField
