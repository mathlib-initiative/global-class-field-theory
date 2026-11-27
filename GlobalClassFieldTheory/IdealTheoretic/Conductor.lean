/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.IdealTheoretic.CongruenceSubgroup

/-!
# Conductors of abelian extensions

For a finite abelian extension `L / K` of number fields, the conductor `𝔣(L/K)` is the smallest
modulus `𝔪` with `C_K^𝔪 ≤ N_{L/K} C_L`; a finite place divides it iff it ramifies in `L`, and a real
place belongs to it iff it becomes complex in `L`.

## Main definitions

* `NumberField.conductor`: `𝔣(L/K)`.

## Main statements

* `NumberField.congruenceSubgroup_conductor_le_range_norm`: the defining property.
* `NumberField.dvd_conductor_iff_isRamified`: the conductor detects ramification.
* `NumberField.Modulus.congruenceSubgroup_le_of_dvd`,
  `NumberField.Modulus.congruenceSubgroup_eq_sup`: `𝔪 ↦ C_K^𝔪` reverses divisibility, and
  `C_K^{gcd(𝔪, 𝔫)} = C_K^𝔪 C_K^𝔫`.

## Implementation notes

This file formalises the nodes `def:conductor` and `thm:conductor-ramified` of blueprint chapter
`chap:ideal-theoretic` (not in NSW; NSW VIII §3 cites the local theory).

The conductor is the explicit meet of the moduli `𝔪` with `C_K^𝔪 ≤ N_{L/K} C_L` (the admissible
ones): its finite part is the sum, i.e. the gcd, of their finite parts (a supremum of ideals), its
infinite part the set of real places lying in all their infinite parts. It is itself admissible —
the content of `congruenceSubgroup_conductor_le_range_norm` — because the admissible moduli are
closed under gcd (`Modulus.congruenceSubgroup_eq_sup`), there is one
(`Modulus.exists_congruenceSubgroup_le`, `N_{L/K} C_L` being open of finite index), and the gcd of
an admissible modulus with the largest finite part (`𝓞 K` is noetherian) and one with the smallest
infinite part is the meet of all of them. `C_K^{gcd(𝔪, 𝔫)} ≤ C_K^𝔪 C_K^𝔫` is checked on the idèles
(`Modulus.congruenceSubgroup_eq_map`): an idèle `α` of `J^𝔡 ∩ J_{K,∅}` is `(α γ⁻¹) γ`, where `γ` is
`α` at the places dividing `𝔪` at which `α` fails the condition of `J^𝔪` and `1` elsewhere; there
`α` satisfies the condition of `J^𝔫`, since `v_P(𝔡_f) = min(v_P(𝔪_f), v_P(𝔫_f))`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §3

## Tags

conductor, modulus, ramification, abelian extension
-/

@[expose] public noncomputable section

open NumberField IsDedekindDomain

namespace NumberField.Modulus

variable {K : Type} [Field K] [NumberField K]

/-- **`𝔪 ↦ C_K^𝔪` reverses divisibility**: if `𝔪_f ∣ 𝔫_f` and `𝔪_∞ ⊆ 𝔫_∞`, then
`C_K^𝔫 ≤ C_K^𝔪`. On the idèles (`congruenceSubgroup_eq_map`): a prime `P ∣ 𝔪_f` divides `𝔫_f`, with
`v_P(𝔪_f) ≤ v_P(𝔫_f)`, so `U_P^{(v_P(𝔫_f))} ≤ U_P^{(v_P(𝔪_f))}`, and the real places of `𝔪_∞` lie in
`𝔫_∞`. (Not in NSW; standard, cf. the congruence subgroups `U_k` of the proof of NSW (8.3.14).) -/
-- blueprint: def:conductor
theorem congruenceSubgroup_le_of_dvd {𝔪 𝔫 : Modulus K} (hf : 𝔪.finite ∣ 𝔫.finite)
    (hi : 𝔪.infinite ⊆ 𝔫.infinite) : 𝔫.congruenceSubgroup ≤ 𝔪.congruenceSubgroup := by
  classical
  rw [congruenceSubgroup_eq_map, congruenceSubgroup_eq_map]
  refine Subgroup.map_mono fun α hα ↦ ?_
  obtain ⟨hα, hαS⟩ := Subgroup.mem_inf.1 hα
  refine Subgroup.mem_inf.2 ⟨⟨fun P hP ↦ ?_, fun v hv ↦ hα.2 v (hi hv)⟩, hαS⟩
  obtain ⟨hu, hv⟩ := hα.1 P (hP.trans hf)
  refine ⟨hu, hv.trans (WithZero.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 ?_)))⟩
  exact Associates.count_le_count_of_le (Associates.mk_ne_zero.2 𝔫.finite_ne_bot)
    (Associates.irreducible_mk.2 P.irreducible) (Associates.mk_le_mk_iff_dvd.2 hf)

open Classical in
/-- **The congruence subgroup of a gcd**: if `𝔡_f = 𝔪_f + 𝔫_f` (the gcd of the finite parts) and
`𝔡_∞ = 𝔪_∞ ∩ 𝔫_∞`, then `C_K^𝔡 = C_K^𝔪 C_K^𝔫`. `⊇` is `congruenceSubgroup_le_of_dvd`. For `⊆`,
on the idèles (`congruenceSubgroup_eq_map`): write `α ∈ J^𝔡 ∩ J_{K,∅}` as `(α γ⁻¹) γ`, where `γ` is
`α` at the finitely many places dividing `𝔪` at which `α` fails the condition of `J^𝔪`, and `1`
elsewhere (`IdeleGroup.component_ofCompletion_self`, `component_ofCompletion_of_ne`). Then
`α γ⁻¹ ∈ J^𝔪`, and `γ ∈ J^𝔫`: at such a prime `P`, `v_P(𝔡_f) ≥ min(v_P(𝔪_f), v_P(𝔫_f))` (`P^k`
divides `𝔪_f` and `𝔫_f`, hence their sum, for the minimum `k`), and `v_P(𝔡_f) ≥ v_P(𝔪_f)` would put
`α_P ∈ U_P^{(v_P(𝔪_f))}`, so `α_P ∈ U_P^{(v_P(𝔡_f))} ≤ U_P^{(v_P(𝔫_f))}`; at such a real place `v`,
`α_v` is not positive, so `v ∉ 𝔡_∞`, i.e. `v ∉ 𝔫_∞`. (Not in NSW; standard, cf. the proof of NSW
(8.3.14).) -/
-- blueprint: def:conductor
theorem congruenceSubgroup_eq_sup {𝔪 𝔫 𝔡 : Modulus K} (hf : 𝔡.finite = 𝔪.finite ⊔ 𝔫.finite)
    (hi : 𝔡.infinite = 𝔪.infinite ∩ 𝔫.infinite) :
    𝔡.congruenceSubgroup = 𝔪.congruenceSubgroup ⊔ 𝔫.congruenceSubgroup := by
  refine le_antisymm ?_ (sup_le
    (congruenceSubgroup_le_of_dvd (Ideal.dvd_iff_le.2 (hf ▸ le_sup_left))
      (hi ▸ Finset.inter_subset_left))
    (congruenceSubgroup_le_of_dvd (Ideal.dvd_iff_le.2 (hf ▸ le_sup_right))
      (hi ▸ Finset.inter_subset_right)))
  -- `v_P(𝔡_f) ≥ min(v_P(𝔪_f), v_P(𝔫_f))`: `P ^ k` divides `𝔪_f` and `𝔫_f`, hence `𝔡_f`
  have hcount (P : HeightOneSpectrum (𝓞 K)) :
      (Associates.mk P.asIdeal).count (Associates.mk 𝔪.finite).factors ≤
          (Associates.mk P.asIdeal).count (Associates.mk 𝔡.finite).factors ∨
        (Associates.mk P.asIdeal).count (Associates.mk 𝔫.finite).factors ≤
          (Associates.mk P.asIdeal).count (Associates.mk 𝔡.finite).factors := by
    have h (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (k : ℕ) :
        k ≤ (Associates.mk P.asIdeal).count (Associates.mk I).factors ↔ I ≤ P.asIdeal ^ k := by
      rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.2 hI)
        (Associates.irreducible_mk.2 P.irreducible), ← Associates.mk_pow,
        Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le]
    rw [← min_le_iff, h _ 𝔡.finite_ne_bot, hf]
    exact sup_le ((h _ 𝔪.finite_ne_bot _).1 (min_le_left _ _))
      ((h _ 𝔫.finite_ne_bot _).1 (min_le_right _ _))
  rw [congruenceSubgroup_eq_map, congruenceSubgroup_eq_map, congruenceSubgroup_eq_map,
    ← Subgroup.map_sup]
  refine Subgroup.map_mono fun α hα ↦ ?_
  obtain ⟨hα, hαS⟩ := Subgroup.mem_inf.1 hα
  -- `Sf`, `Si`: the places dividing `𝔪` at which `α` fails the condition of `J^𝔪`
  let Sf : Finset (HeightOneSpectrum (𝓞 K)) :=
    (Ideal.finite_factors 𝔪.finite_ne_bot).toFinset.filter fun P ↦
      ¬ Valued.v ((IsGlobalField.IdeleGroup.finiteComponent K (P.toFinitePlace K) α :
          (P.toFinitePlace K).completion) - 1) ≤
        WithZero.exp (-((Associates.mk P.asIdeal).count (Associates.mk 𝔪.finite).factors : ℤ))
  let Si : Finset {v : InfinitePlace K // v.IsReal} := 𝔪.infinite.filter fun v ↦
    ¬ 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal v.property
      (IsGlobalField.IdeleGroup.infiniteComponent K v.val α : v.val.Completion)
  -- the same places, as places of `K`
  let fP (P : HeightOneSpectrum (𝓞 K)) : IsGlobalField.Place K := Sum.inl (P.toFinitePlace K)
  let fv (v : {v : InfinitePlace K // v.IsReal}) : IsGlobalField.Place K := Sum.inr v.val
  have hfP : Function.Injective fP :=
    Sum.inl_injective.comp (HeightOneSpectrum.toFinitePlace_injective K)
  have hfv : Function.Injective fv := Sum.inr_injective.comp Subtype.val_injective
  let I : Finset (IsGlobalField.Place K) := Sf.image fP ∪ Si.image fv
  have hIf (P : HeightOneSpectrum (𝓞 K)) : fP P ∈ I ↔ P ∈ Sf := by
    rw [Finset.mem_union, hfP.mem_finset_image, or_iff_left]
    rw [Finset.mem_image]
    rintro ⟨v, -, hv⟩
    exact Sum.inr_ne_inl hv
  have hIi (v : {v : InfinitePlace K // v.IsReal}) : fv v ∈ I ↔ v ∈ Si := by
    rw [Finset.mem_union, hfv.mem_finset_image, or_iff_right]
    rw [Finset.mem_image]
    rintro ⟨P, -, hP⟩
    exact Sum.inl_ne_inr hP
  -- `γ = ∏_{v ∈ I} α_v`: `α` at the places of `I`, `1` elsewhere
  set γ := ∏ v ∈ I, IsGlobalField.IdeleGroup.ofCompletion K v
    (IsGlobalField.IdeleGroup.component K v α)
  have hcomp (u : IsGlobalField.Place K) : IsGlobalField.IdeleGroup.component K u γ =
      if u ∈ I then IsGlobalField.IdeleGroup.component K u α else 1 := by
    rw [map_prod]
    split_ifs with hu
    · rw [Finset.prod_eq_single_of_mem u hu fun v _ hvu ↦
        IsGlobalField.IdeleGroup.component_ofCompletion_of_ne (Ne.symm hvu) _,
        IsGlobalField.IdeleGroup.component_ofCompletion_self]
    · exact Finset.prod_eq_one fun v hv ↦
        IsGlobalField.IdeleGroup.component_ofCompletion_of_ne (fun h : u = v ↦ hu (h ▸ hv)) _
  have hcompf (P : HeightOneSpectrum (𝓞 K)) :
      IsGlobalField.IdeleGroup.finiteComponent K (P.toFinitePlace K) γ =
        if P ∈ Sf then IsGlobalField.IdeleGroup.finiteComponent K (P.toFinitePlace K) α else 1 := by
    have h := hcomp (fP P)
    simp only [hIf] at h
    exact h
  have hcompi (v : {v : InfinitePlace K // v.IsReal}) :
      IsGlobalField.IdeleGroup.infiniteComponent K v.val γ =
        if v ∈ Si then IsGlobalField.IdeleGroup.infiniteComponent K v.val α else 1 := by
    have h := hcomp (fv v)
    simp only [hIi] at h
    exact h
  -- `γ` is a unit at every finite place
  have hγS : γ ∈ IsGlobalField.IdeleGroup.sIdeles K ∅ := by
    refine Subgroup.mem_iInf.2 fun u ↦ Subgroup.mem_iInf.2 fun _ ↦ ?_
    rw [Subgroup.mem_comap, hcomp]
    split_ifs
    · exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hαS u) (Finset.notMem_empty u)
    · exact one_mem _
  rw [Subgroup.mem_sup]
  refine ⟨α * γ⁻¹, Subgroup.mem_inf.2 ⟨?_, mul_mem hαS (inv_mem hγS)⟩, γ,
    Subgroup.mem_inf.2 ⟨?_, hγS⟩, inv_mul_cancel_right α γ⟩
  · -- `α γ⁻¹ ∈ J^𝔪`: it is `1` at the places of `I`, and `α` elsewhere
    refine ⟨fun P hP ↦ ?_, fun v hv ↦ ?_⟩
    · rw [map_mul, map_inv, hcompf]
      split_ifs with h
      · rw [mul_inv_cancel, Units.val_one, sub_self, Valuation.map_zero]
        exact ⟨one_mem _, zero_le⟩
      · rw [inv_one, mul_one]
        refine ⟨(Submonoid.mem_units_iff _ _).2
          (IsGlobalField.IdeleGroup.mem_sIdeles.1 hαS (Sum.inl (P.toFinitePlace K))
            (Finset.notMem_empty _)), ?_⟩
        by_contra h'
        exact h (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hP, h'⟩)
    · rw [map_mul, map_inv, hcompi]
      split_ifs with h
      · rw [mul_inv_cancel, Units.val_one, map_one]
        exact one_pos
      · rw [inv_one, mul_one]
        by_contra h'
        exact h (Finset.mem_filter.2 ⟨hv, h'⟩)
  · -- `γ ∈ J^𝔫`: at a place of `I`, `α` fails the condition of `J^𝔪`, hence satisfies that of
    -- `J^𝔫`, `𝔡` being the gcd of `𝔪` and `𝔫`
    refine ⟨fun P hP ↦ ?_, fun v hv ↦ ?_⟩
    · rw [hcompf]
      split_ifs with h
      · obtain ⟨hP𝔪, h𝔪⟩ := Finset.mem_filter.1 h
        have hP𝔡 : P.asIdeal ∣ 𝔡.finite := Ideal.dvd_iff_le.2 (hf ▸ sup_le
          (Ideal.dvd_iff_le.1 ((Set.Finite.mem_toFinset _).1 hP𝔪)) (Ideal.dvd_iff_le.1 hP))
        refine ⟨(hα.1 P hP𝔡).1, (hα.1 P hP𝔡).2.trans (WithZero.exp_le_exp.2 (neg_le_neg
          (Nat.cast_le.2 ((hcount P).resolve_left fun h1 ↦ h𝔪 ?_))))⟩
        exact (hα.1 P hP𝔡).2.trans (WithZero.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 h1)))
      · rw [Units.val_one, sub_self, Valuation.map_zero]
        exact ⟨one_mem _, zero_le⟩
    · rw [hcompi]
      split_ifs with h
      · obtain ⟨hv𝔪, h'⟩ := Finset.mem_filter.1 h
        exact absurd (hα.2 v (hi ▸ Finset.mem_inter.2 ⟨hv𝔪, hv⟩)) h'
      · rw [Units.val_one, map_one]
        exact one_pos

end NumberField.Modulus

namespace NumberField

/-- The **conductor** `𝔣(L/K)` of a finite abelian extension of number fields: the smallest
modulus `𝔪` with `C_K^𝔪 ≤ N_{L/K} C_L`, for divisibility of moduli
(`congruenceSubgroup_conductor_le_range_norm`). Explicitly, it is the meet of all such moduli: its
finite part is the sum, i.e. the gcd, of their finite parts, and its infinite part the set of real
places lying in all their infinite parts. There is such a modulus
(`Modulus.exists_congruenceSubgroup_le`: `N_{L/K} C_L` is open of finite index), so the finite part
is nonzero. (Not in NSW, which states class field theory idèlically; standard, cf. NSW (8.3.14).)
-/
-- blueprint: def:conductor
def conductor (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] : Modulus K where
  finite := ⨆ (𝔪 : Modulus K)
    (_ : 𝔪.congruenceSubgroup ≤ (IsGlobalField.IdeleClassGroup.norm K L).range), 𝔪.finite
  finite_ne_bot := by
    obtain ⟨𝔪, h𝔪⟩ := Modulus.exists_congruenceSubgroup_le _
      (IsGlobalField.IdeleClassGroup.isOpen_range_norm K L)
      (IsGlobalField.IdeleClassGroup.finiteIndex_range_norm K L)
    exact ne_bot_of_le_ne_bot 𝔪.finite_ne_bot (le_iSup₂_of_le 𝔪 h𝔪 le_rfl)
  infinite := (Set.toFinite {v : {v : InfinitePlace K // v.IsReal} | ∀ 𝔪 : Modulus K,
    𝔪.congruenceSubgroup ≤ (IsGlobalField.IdeleClassGroup.norm K L).range →
      v ∈ 𝔪.infinite}).toFinset

/-- `C_K^{𝔣(L/K)} ≤ N_{L/K} C_L`, and `𝔣(L/K)` divides every modulus `𝔪` with
`C_K^𝔪 ≤ N_{L/K} C_L`.

The divisibility is the definition of `𝔣(L/K)`, the meet of these moduli (the admissible ones).
For the first claim: the admissible moduli are closed under gcd
(`Modulus.congruenceSubgroup_eq_sup`), and there is one (`Modulus.exists_congruenceSubgroup_le`).
Take an admissible `𝔪₀` with the largest finite part (`𝓞 K` is noetherian) and an admissible `𝔪₁`
with the smallest infinite part: then `𝔪_f ≤ 𝔪₀_f` and `𝔪₁_∞ ⊆ 𝔪_∞` for every admissible `𝔪`, by
maximality, resp. minimality, against the gcd with `𝔪`, so `𝔣(L/K)` is the gcd of `𝔪₀` and `𝔪₁`,
which is admissible. (Not in NSW; standard.) -/
-- blueprint: def:conductor
theorem congruenceSubgroup_conductor_le_range_norm (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] :
    (conductor K L).congruenceSubgroup ≤ (IsGlobalField.IdeleClassGroup.norm K L).range ∧
      ∀ 𝔪 : Modulus K, 𝔪.congruenceSubgroup ≤ (IsGlobalField.IdeleClassGroup.norm K L).range →
        (conductor K L).finite ∣ 𝔪.finite ∧ (conductor K L).infinite ⊆ 𝔪.infinite := by
  classical
  set N := (IsGlobalField.IdeleClassGroup.norm K L).range
  -- `𝔣(L/K)` divides every admissible modulus, by definition
  refine ⟨?_, fun 𝔪 h𝔪 ↦ ⟨Ideal.dvd_iff_le.2 (le_iSup₂_of_le 𝔪 h𝔪 le_rfl),
    fun v hv ↦ (Set.Finite.mem_toFinset _).1 hv 𝔪 h𝔪⟩⟩
  -- the admissible moduli are closed under gcd
  have hgcd {𝔪 𝔫 : Modulus K} (h𝔪 : 𝔪.congruenceSubgroup ≤ N) (h𝔫 : 𝔫.congruenceSubgroup ≤ N) :
      ∃ 𝔡 : Modulus K, 𝔡.congruenceSubgroup ≤ N ∧ 𝔡.finite = 𝔪.finite ⊔ 𝔫.finite ∧
        𝔡.infinite = 𝔪.infinite ∩ 𝔫.infinite :=
    ⟨⟨𝔪.finite ⊔ 𝔫.finite, ne_bot_of_le_ne_bot 𝔪.finite_ne_bot le_sup_left,
      𝔪.infinite ∩ 𝔫.infinite⟩,
      (Modulus.congruenceSubgroup_eq_sup rfl rfl).trans_le (sup_le h𝔪 h𝔫), rfl, rfl⟩
  -- there is an admissible modulus (`N` is open of finite index)
  obtain ⟨𝔪', h𝔪'⟩ := Modulus.exists_congruenceSubgroup_le N
    (IsGlobalField.IdeleClassGroup.isOpen_range_norm K L)
    (IsGlobalField.IdeleClassGroup.finiteIndex_range_norm K L)
  -- an admissible modulus with the largest finite part, and one with the smallest infinite part
  obtain ⟨_, ⟨𝔪₀, h𝔪₀, rfl⟩, hmax⟩ := (wellFounded_gt (α := Ideal (𝓞 K))).has_min
    {I | ∃ 𝔪 : Modulus K, 𝔪.congruenceSubgroup ≤ N ∧ 𝔪.finite = I} ⟨_, 𝔪', h𝔪', rfl⟩
  obtain ⟨_, ⟨𝔪₁, h𝔪₁, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := Finset {v : InfinitePlace K // v.IsReal})).has_min
      {s | ∃ 𝔪 : Modulus K, 𝔪.congruenceSubgroup ≤ N ∧ 𝔪.infinite = s} ⟨_, 𝔪', h𝔪', rfl⟩
  -- by gcd-closure, `𝔪₀_f` contains every admissible finite part, and `𝔪₁_∞` is contained in
  -- every admissible infinite part
  have hf (𝔪 : Modulus K) (h𝔪 : 𝔪.congruenceSubgroup ≤ N) : 𝔪.finite ≤ 𝔪₀.finite := by
    obtain ⟨𝔡, h𝔡, h𝔡f, -⟩ := hgcd h𝔪₀ h𝔪
    by_contra hle
    exact hmax _ ⟨𝔡, h𝔡, rfl⟩ (h𝔡f ▸ left_lt_sup.2 hle)
  have hi (𝔪 : Modulus K) (h𝔪 : 𝔪.congruenceSubgroup ≤ N) : 𝔪₁.infinite ⊆ 𝔪.infinite := by
    obtain ⟨𝔡, h𝔡, -, h𝔡i⟩ := hgcd h𝔪₁ h𝔪
    by_contra hle
    exact hmin _ ⟨𝔡, h𝔡, rfl⟩ (h𝔡i ▸ inf_lt_left.2 hle)
  -- so `𝔣(L/K)` is the gcd of `𝔪₀` and `𝔪₁`, which is admissible
  have hcf : (conductor K L).finite = 𝔪₀.finite ⊔ 𝔪₁.finite :=
    le_antisymm (iSup₂_le fun 𝔪 h𝔪 ↦ le_sup_of_le_left (hf 𝔪 h𝔪))
      (sup_le (le_iSup₂_of_le 𝔪₀ h𝔪₀ le_rfl) (le_iSup₂_of_le 𝔪₁ h𝔪₁ le_rfl))
  have hci : (conductor K L).infinite = 𝔪₀.infinite ∩ 𝔪₁.infinite := by
    ext v
    exact (Set.Finite.mem_toFinset _).trans ⟨fun h ↦ Finset.mem_inter.2 ⟨h 𝔪₀ h𝔪₀, h 𝔪₁ h𝔪₁⟩,
      fun h 𝔪 h𝔪 ↦ hi 𝔪 h𝔪 (Finset.mem_inter.1 h).2⟩
  exact (Modulus.congruenceSubgroup_eq_sup hcf hci).trans_le (sup_le h𝔪₀ h𝔪₁)

/-- **The conductor detects ramification**: a finite place divides `𝔣(L/K)` iff it ramifies in `L`,
and a real place lies in `𝔣_∞` iff it becomes complex in `L`. (NSW VIII §3, citing the local
theory.) -/
-- blueprint: thm:conductor-ramified
theorem dvd_conductor_iff_isRamified (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] :
    (∀ P : HeightOneSpectrum (𝓞 K),
      P.asIdeal ∣ (conductor K L).finite ↔ ¬ (P.toFinitePlace K).IsUnramifiedIn L) ∧
    ∀ v : {v : InfinitePlace K // v.IsReal}, v ∈ (conductor K L).infinite ↔
      ∃ w : InfinitePlace L, w.comap (algebraMap K L) = v.val ∧ w.IsComplex :=
  sorry

end NumberField
