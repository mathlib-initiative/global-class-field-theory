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
* `NumberField.dvd_conductor_iff_isRamified`: the conductor detects ramification. On the way:
  `IsGlobalField.IdeleClassGroup.ofCompletion_mem_range_norm_of_isUnramifiedIn`,
  `IsGlobalField.IdeleClassGroup.ofCompletion_mem_range_norm_of_isUnramified` (the units at a
  finite place unramified in `L`, resp. all of `K_vˣ` at an infinite place which does not ramify,
  are norms), `IsGlobalField.IdeleClassGroup.localSymbol_eq_one_of_ofCompletion_mem_range_norm`
  (for `L / K` abelian, a local element which is a global norm has trivial local symbol),
  `IsGlobalField.Place.localSymbol_neg_one_ne_one_of_isRamified` (`-1` is not a norm from `ℂ`),
  `NumberField.Modulus.congruenceSubgroup_le_of_ofCompletion_mem` (a modulus differing from an
  admissible one only at a place where the local units are norms is admissible),
  `NumberField.Modulus.ofCompletion_mem_congruenceSubgroup_of_notMem`,
  `IsGlobalField.IdeleGroup.ofCompletion_mem_sIdeles`, and
  `NumberField.Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm`,
  `LocalField.isUnramified_of_forall_addVal_eq_zero_mem_range_norm` (blueprint
  `def:artin-map-ideals`).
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

That the conductor detects ramification is the statement NSW uses in the proof of (8.3.13) — the
norm residue symbol maps the units `U_P` onto the inertia group, and `K_vˣ` at a real place onto
the decomposition group — read through the norms of an abelian extension; only the finite
reciprocity law and its product formula (NSW (8.1.11), (8.1.23)) are used, not the local–global
compatibility of the Artin map. A place `v` at which the local units are norms (`v` finite and
unramified in `L`, or real with real places above it) can be removed from an admissible modulus:
`α = (α γ⁻¹) γ` with `γ = ι_v(α_v)`, as in the gcd computation
(`Modulus.congruenceSubgroup_le_of_ofCompletion_mem`); this gives `P ∤ 𝔣_f`, resp. `v ∉ 𝔣_∞`.
Conversely, if `P ∤ 𝔣_f`, every unit of `K_P` is a norm from the abelian `L_w`, which is then
unramified (`Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm`); and if a place `w ∣ v` is
complex while `v ∉ 𝔣_∞`, the local symbol of `-1` at `w` would be trivial. The last two lemmas
used, `Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm` and
`LocalField.isUnramified_of_forall_addVal_eq_zero_mem_range_norm`, belong to the node
`def:artin-map-ideals`; they were proved in `GlobalClassFieldTheory.IdealTheoretic.ArtinMapIdeals`
and moved here verbatim, that module importing this one. The places at which the idèles `ι_v x`
are taken are variables `v : Place K` with `v = Sum.inl v'` (resp. `Sum.inr w`), as in
`Place.localSymbol_eq_one_of_isUnramifiedIn`: `Sum.inl v'` has type `FinitePlace K ⊕
InfinitePlace K`, not the semireducible `Place K`, so rewriting and instance search fail on terms at
`Sum.inl v'` (see the implementation notes of `GlobalClassFieldTheory.Reciprocity.ArtinMap`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (7.1.2), (7.2.3),
  (7.2.17), VIII §1, (8.1.2), (8.1.11), (8.1.23), Chapter VIII §3, (8.3.13), (8.3.14)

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

end NumberField

/-! ### The conductor detects ramification -/

namespace IsGlobalField

/-- The idèle `ι_v x` (`x` at `v`, `1` elsewhere) of a unit `x ∈ 𝒪_vˣ` is an `S`-idèle, for every
finite set `S` of places: its components are units of the `𝒪_w`. (Not in NSW; bookkeeping, NSW VIII
§1, proof of (8.1.2): `I_K^S`.) -/
-- blueprint: thm:conductor-ramified
theorem IdeleGroup.ofCompletion_mem_sIdeles {K : Type*} [Field K] (S : Finset (Place K))
    {v : Place K} {x : (v.completion)ˣ} (hx : x ∈ v.integers.toSubmonoid.units) :
    IdeleGroup.ofCompletion K v x ∈ IdeleGroup.sIdeles K S := by
  refine Subgroup.mem_iInf.2 fun p ↦ Subgroup.mem_iInf.2 fun _ ↦ ?_
  rw [Subgroup.mem_comap]
  by_cases hp : p = v
  · rw [hp, IdeleGroup.component_ofCompletion_self]
    exact hx
  · rw [IdeleGroup.component_ofCompletion_of_ne hp]
    exact one_mem _

/-- **`-1` is not a norm from `ℂ`**: at a place `w = Sum.inr w₀` of `L` over `v`, with `w₀` an
infinite place ramified over `K` (`v` real, `w₀` complex), the local symbol `(-1, L_w/K_v)` is
nontrivial. It is the archimedean norm residue symbol (`Place.localSymbolComap_inr_apply`), which is
trivial exactly at the positive elements of `K_v ≅ ℝ`
(`InfinitePlace.IsRamified.normResidueMulEquiv_mk_eq_one_iff`). (NSW (7.2.17).) The place `w` is a
variable with `w = Sum.inr w₀`: rewriting fails on terms at `Sum.inr w₀` (see the implementation
notes of `GlobalClassFieldTheory.Reciprocity.ArtinMap`). -/
-- blueprint: thm:conductor-ramified
theorem Place.localSymbol_neg_one_ne_one_of_isRamified {K L : Type} [Field K] [Field L]
    [Algebra K L] [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] {v : Place K}
    {w : Place L} [h : w.LiesOver v] {w₀ : NumberField.InfinitePlace L} (hw : w = .inr w₀)
    (hram : w₀.IsRamified K) : Place.localSymbol v w (-1) ≠ 1 := by
  obtain ⟨rfl⟩ := h
  rw [Place.localSymbol_comap]
  subst hw
  rw [Place.localSymbolComap_inr_apply]
  let := AbsoluteValue.Completion.algebraOfLiesOver (w₀.comap (algebraMap K L)).val w₀.val
  have := NumberField.InfinitePlace.finiteDimensional_completion_of_liesOver
    (w₀.comap (algebraMap K L)) w₀
  have := isMulCommutative_of_natCard_le_two
    (NumberField.InfinitePlace.natCard_algEquiv_completion_le_two (w₀.comap (algebraMap K L)) w₀)
  intro h1
  -- the archimedean symbol of `-1` is trivial, so `-1 > 0` in `K_v ≅ ℝ`
  have h2 := Group.Abelianization.equivOfIsMulCommutative.injective (h1.trans (map_one _).symm)
  have h3 := (NumberField.InfinitePlace.IsRamified.normResidueMulEquiv_mk_eq_one_iff hram _).1 h2
  -- `-1 ∈ K_vˣ`, read in `K_v` with the instances of `InfinitePlace.Completion` (definitionally:
  -- `Place.completion (Sum.inr _)` unfolds to `InfinitePlace.Completion`), where `map_neg` applies
  have h4 : Units.val (-1 : ((Place.comap K (Sum.inr w₀ : Place L)).completion)ˣ) =
      (-1 : (w₀.comap (algebraMap K L)).Completion) :=
    rfl
  exact absurd (h3.trans_eq ((congrArg _ h4).trans ((map_neg _ 1).trans
    (congrArg Neg.neg (map_one _))))) (by norm_num)

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGlobalField K] [IsGlobalField L]
  [FiniteDimensional K L] [IsGalois K L]

/-- **Unramified local units are global norms**: for `L / K` finite Galois and a place
`v = Sum.inl v'` of `K` with `v'` unramified in `L`, the class in `C_K` of the idèle `ι_v x` (`x` at
`v`, `1` elsewhere) of a unit `x ∈ 𝒪_vˣ` lies in `N_{L/K} C_L`. Every component of `ι_v x` is a
local norm: `x` by local-cft's `LocalField.IsUnramified.norm_units_surjective`
(`Place.exists_mem_units_norm_eq_of_notMem_infiniteOrRamifiedPlaces`), and `1` at the other places;
so `ι_v x` is an idèlic norm (`IdeleGroup.mem_range_norm_of_forall`, NSW (8.1.2) in degree `0`).
(NSW VIII §1: the units of an unramified local extension are norms, (7.1.2)(i).) The place `v` is a
variable with `v = Sum.inl v'`, as in `Place.localSymbol_eq_one_of_isUnramifiedIn`. -/
-- blueprint: thm:conductor-ramified
theorem IdeleClassGroup.ofCompletion_mem_range_norm_of_isUnramifiedIn {v : Place K}
    {v' : FinitePlace K} (hv : v = .inl v') (hunr : v'.IsUnramifiedIn L) {x : (v.completion)ˣ}
    (hx : x ∈ v.integers.toSubmonoid.units) :
    IdeleClassGroup.ofCompletion K v x ∈ (IdeleClassGroup.norm K L).range := by
  -- `v` lies outside `S_∞ ∪ Ram(L/K)`
  have hS : v ∉ infiniteOrRamifiedPlaces K L := by
    intro h
    rcases (Set.Finite.mem_toFinset _).1 h with ⟨w, hw⟩ | ⟨w, hw, hwv⟩
    · exact Sum.inr_ne_inl (hw.trans hv)
    · exact hw (Sum.inl_injective (hwv.trans hv) ▸ hunr)
  -- so the components of `ι_v x` are local norms, and `ι_v x` is an idèlic norm
  obtain ⟨β, hβ⟩ := IdeleGroup.mem_range_norm_of_forall (L := L)
    (α := IdeleGroup.ofCompletion K v x) fun u ↦ by
      by_cases hu : u = v
      · rw [hu, IdeleGroup.component_ofCompletion_self]
        obtain ⟨y, -, hy⟩ :=
          Place.exists_mem_units_norm_eq_of_notMem_infiniteOrRamifiedPlaces hS (Place.over L v) hx
        exact ⟨y, hy⟩
      · rw [IdeleGroup.component_ofCompletion_of_ne hu]
        exact one_mem _
  exact ⟨QuotientGroup.mk β, congrArg QuotientGroup.mk hβ⟩

/-- **At an unramified infinite place every local element is a global norm**: for `L / K` finite
Galois, an infinite place `w` of `L` unramified over `K` and the place `v = Sum.inr (w|_K)` of `K`,
the class in `C_K` of the idèle `ι_v x` lies in `N_{L/K} C_L` for every `x ∈ K_vˣ`. The local norm
`N_{L_w/K_v}` is onto, `K_vˣ / N(L_wˣ) ≅ Gal(L_w/K_v)` being trivial
(`InfinitePlace.normResidueMulEquiv`, `InfinitePlace.IsUnramified.subsingleton_algEquiv`); the local
norm groups at the places over `v` coincide (`Place.range_unitsMap_norm_eq`), so `ι_v x` is an
idèlic norm (`IdeleGroup.mem_range_norm_of_forall`, NSW (8.1.2) in degree `0`). (NSW (7.2.17), the
case `K_𝔓 = k_𝔭` of an archimedean prime.) -/
-- blueprint: thm:conductor-ramified
theorem IdeleClassGroup.ofCompletion_mem_range_norm_of_isUnramified {v : Place K}
    (w : NumberField.InfinitePlace L) (hv : v = .inr (w.comap (algebraMap K L)))
    (hw : w.IsUnramified K) (x : (v.completion)ˣ) :
    IdeleClassGroup.ofCompletion K v x ∈ (IdeleClassGroup.norm K L).range := by
  -- the local norm of `L_w / K_v` is onto, `Gal(L_w/K_v)` being trivial
  have key (y : ((w.comap (algebraMap K L)).Completion)ˣ) :
      letI := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
      y ∈ (Units.map (Algebra.norm (w.comap (algebraMap K L)).Completion :
        w.Completion →* (w.comap (algebraMap K L)).Completion)).range := by
    let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    have := NumberField.InfinitePlace.IsUnramified.subsingleton_algEquiv
      (w.comap (algebraMap K L)) hw
    rw [← QuotientGroup.eq_one_iff]
    exact (NumberField.InfinitePlace.normResidueMulEquiv _ w).injective (Subsingleton.elim _ _)
  -- so the components of `ι_v x` are local norms, and `ι_v x` is an idèlic norm
  have hw' : Place.LiesOver (Sum.inr w : Place L) v := ⟨hv.symm⟩
  obtain ⟨β, hβ⟩ := IdeleGroup.mem_range_norm_of_forall (L := L)
    (α := IdeleGroup.ofCompletion K v x) fun u ↦ by
      by_cases hu : u = v
      · rw [hu, IdeleGroup.component_ofCompletion_self,
          Place.range_unitsMap_norm_eq v (Place.over L v) (Sum.inr w)]
        subst hv
        exact key x
      · rw [IdeleGroup.component_ofCompletion_of_ne hu]
        exact one_mem _
  exact ⟨QuotientGroup.mk β, congrArg QuotientGroup.mk hβ⟩

/-- **Global norms have trivial local symbols**: for `L / K` finite abelian, a place `w ∣ v` and
`x ∈ K_vˣ` such that the class of the idèle `ι_v x` lies in `N_{L/K} C_L`, the local symbol
`(x, L_w/K_v)` is trivial. The global symbol of the class of `ι_v x` is trivial (finite
reciprocity, `IdeleClassGroup.normResidueMulEquiv`, NSW (8.1.23)), and it is the local symbol
`(x, L_w/K_v)` mapped into `Gal(L/K)ᵃᵇ` (`IdeleClassGroup.normResidueMulEquiv_mk`,
`IdeleGroup.normResidueSymbol_ofCompletion`, NSW (8.1.11)); `Gal(L/K)` is abelian and
`Gal(L_w/K_v) → Gal(L/K)` injective (`Place.restrictGal_injective`), hence so is the map of the
abelianisations (`Group.Abelianization.map_injective_of_injective`). (NSW, proof of (8.3.13).) -/
-- blueprint: thm:conductor-ramified
theorem IdeleClassGroup.localSymbol_eq_one_of_ofCompletion_mem_range_norm
    [IsMulCommutative Gal(L/K)] (v : Place K) (w : Place L) [w.LiesOver v] {x : (v.completion)ˣ}
    (hx : IdeleClassGroup.ofCompletion K v x ∈ (IdeleClassGroup.norm K L).range) :
    Place.localSymbol v w x = 1 := by
  have h1 : IdeleGroup.normResidueSymbol K L (IdeleGroup.ofCompletion K v x) = 1 := by
    rw [← IdeleClassGroup.normResidueMulEquiv_mk L]
    exact (MulEquiv.map_eq_one_iff _).2 ((QuotientGroup.eq_one_iff _).2 hx)
  rw [IdeleGroup.normResidueSymbol_ofCompletion v w x] at h1
  exact Group.Abelianization.map_injective_of_injective _ (Place.restrictGal_injective v w)
    (h1.trans (map_one _).symm)

end IsGlobalField

namespace NumberField

section ramification

variable {K : Type} [Field K] [NumberField K]

/-- **An abelian extension of local fields in which every unit is a norm is unramified**: for a
finite Galois extension `E / F` of nonarchimedean local fields with abelian Galois group, if every
`u ∈ Fˣ` with `v_F(u) = 0` lies in `N_{E/F}(Eˣ)`, then `E / F` is unramified.

By local reciprocity (local-cft's `LocalField.normResidueMulEquiv`, NSW (7.2.3)),
`[Fˣ : N_{E/F}(Eˣ)] = #Gal(E/F)ᵃᵇ = #Gal(E/F) = [E : F] = e f`. The norm group contains the units
and `N_{E/F}(π_E)`, whose valuation is `f` (`LocalField.addVal_norm`), hence every `y ∈ Fˣ` with
`f ∣ v_F(y)`: it contains the kernel of `Fˣ → ℤ/fℤ`, `y ↦ v_F(y)`, so its index is at most `f`.
Hence `e f ≤ f`, `e = 1`. (For an abelian extension, the statement NSW uses in the proof of
(8.3.13), that the local norm residue symbol maps the units onto the inertia group, citing
Neukirch's *Algebraic Number Theory*, V (6.2); the counting proof is not in NSW. Dependency-change
candidate for local-cft, the converse of `LocalField.IsUnramified.norm_units_surjective`.) -/
-- blueprint: def:artin-map-ideals
theorem _root_.LocalField.isUnramified_of_forall_addVal_eq_zero_mem_range_norm (F E : Type)
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E]
    [ValuativeExtension F E] [FiniteDimensional F E] [IsGalois F E] [IsMulCommutative Gal(E/F)]
    (h : ∀ u : Fˣ, LocalField.addVal F (Additive.ofMul u) = 0 →
      u ∈ (Units.map (Algebra.norm F : E →* F)).range) :
    LocalField.IsUnramified F E := by
  set N := (Units.map (Algebra.norm F : E →* F)).range
  have hef := LocalField.ramificationIdx_mul_inertiaDeg F E
  have hn : 0 < Module.finrank F E := Module.finrank_pos
  set f := LocalField.inertiaDeg F E
  have hf0 : f ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hef
    omega
  have : NeZero f := ⟨hf0⟩
  -- `[Fˣ : N] = [E : F]`: `Fˣ ⧸ N ≃ Gal(E/F)ᵃᵇ ≃ Gal(E/F)`
  have hidx : N.index = Module.finrank F E := by
    rw [Subgroup.index, Nat.card_congr (LocalField.normResidueMulEquiv F E).toEquiv,
      ← Nat.card_congr Group.Abelianization.equivOfIsMulCommutative.toEquiv,
      IsGalois.card_aut_eq_finrank]
  -- `N` contains the norm `x = N(π_E)`, of valuation `f`
  set x := Units.map (Algebra.norm F : E →* F) (LocalField.uniformizerUnit E) with hxdef
  have hx : x ∈ N := ⟨_, rfl⟩
  have hxv : LocalField.addVal F (Additive.ofMul x) = f := by
    rw [hxdef, LocalField.addVal_norm, LocalField.addVal_uniformizerUnit, mul_one]
  -- so `N` contains the kernel of `φ : Fˣ → ℤ/fℤ`, `y ↦ v_F(y)`: `y x ^ (-k)` is a unit for
  -- `v_F(y) = f k`
  let φ : Fˣ →* Multiplicative (ZMod f) :=
    AddMonoidHom.toMultiplicativeRight ((Int.castAddHom (ZMod f)).comp (LocalField.addVal F))
  have hker : φ.ker ≤ N := by
    intro y hy
    have hdvd : (f : ℤ) ∣ LocalField.addVal F (Additive.ofMul y) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hy
    obtain ⟨k, hk⟩ := hdvd
    have hu : LocalField.addVal F (Additive.ofMul (y * x ^ (-k))) = 0 := by
      rw [ofMul_mul, map_add, ofMul_zpow, map_zsmul, hxv, hk, smul_eq_mul]
      ring
    have := mul_mem (h _ hu) (zpow_mem hx k)
    rwa [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one] at this
  -- hence `[Fˣ : N] ≤ [Fˣ : ker φ] = #(range φ) ≤ f`
  have hle : N.index ≤ f := by
    have h1 := Subgroup.index_dvd_of_le hker
    rw [Subgroup.index_ker] at h1
    have h2 : Nat.card φ.range ≤ f :=
      (Subgroup.card_le_card_group _).trans_eq (by simp [Nat.card_eq_fintype_card])
    exact (Nat.le_of_dvd Nat.card_pos h1).trans h2
  -- `e f = [E : F] = [Fˣ : N] ≤ f`, so `e = 1`
  rw [LocalField.isUnramified_iff_ramificationIdx_eq_one]
  have he0 : LocalField.ramificationIdx F E ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hef
    omega
  have h3 : LocalField.ramificationIdx F E * f ≤ 1 * f := by
    rw [hef, one_mul, ← hidx]
    exact hle
  have := Nat.le_of_mul_le_mul_right h3 (Nat.pos_of_ne_zero hf0)
  omega

/-- **Primes not dividing an admissible modulus are unramified**: for `L / K` abelian and a
modulus `𝔪` with `C_K^𝔪 ≤ N_{L/K} C_L` (for instance `𝔣(L/K) ∣ 𝔪`), every prime `P ∤ 𝔪_f` is
unramified in `L`.

The units of `K_P` lie in `C_K^𝔪` (`ofCompletion_mem_rayIdeles`, `congruenceSubgroup_eq_map`), so
the global norm residue symbol of `ι_P u` is trivial for every unit `u`. It is the local symbol
`(u, L_w/K_P)`, mapped into `Gal(L/K)` (`IsGlobalField.IdeleClassGroup.normResidueMulEquiv_mk`,
`IsGlobalField.IdeleGroup.normResidueSymbol_ofCompletion`, NSW (8.1.11)); as `Gal(L/K)` is abelian
and `Gal(L_w/K_P) → Gal(L/K)` is injective, the local symbol is trivial
(`Group.Abelianization.map_injective_of_injective`), i.e. `u` is a norm from `L_w` (local-cft's
`LocalField.normResidueMulEquiv`). So every unit of `K_P` is a norm from the abelian `L_w`, which
is therefore unramified (`LocalField.isUnramified_of_forall_addVal_eq_zero_mem_range_norm`). (NSW,
proof of (8.3.13): the units `U_P` map onto the inertia group. This is the `⇐` half of
`dvd_conductor_iff_isRamified` at finite places, without local–global compatibility.) -/
-- blueprint: def:artin-map-ideals
theorem Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm {𝔪 : Modulus K} (L : Type)
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (h𝔪 : 𝔪.congruenceSubgroup ≤ (IsGlobalField.IdeleClassGroup.norm K L).range)
    {P : HeightOneSpectrum (𝓞 K)} (hP : ¬ P.asIdeal ∣ 𝔪.finite) :
    (P.toFinitePlace K).IsUnramifiedIn L := by
  -- the units of `K_P` lie in `C_K^𝔪`, hence are norms
  have hunits (u : ((P.toFinitePlace K).completion)ˣ)
      (hu : LocalField.addVal (P.toFinitePlace K).completion (Additive.ofMul u) = 0) :
      IsGlobalField.IdeleClassGroup.ofCompletion K (Sum.inl (P.toFinitePlace K)) u ∈
        (IsGlobalField.IdeleClassGroup.norm K L).range := by
    refine h𝔪 ?_
    rw [Modulus.congruenceSubgroup_eq_map]
    refine ⟨_, Subgroup.mem_inf.2 ⟨Modulus.ofCompletion_mem_rayIdeles 𝔪 hP u, ?_⟩, rfl⟩
    -- `u` is a unit of `𝒪_P`, and `ι_P u` is a unit at every finite place
    have hu' : u ∈ (P.toFinitePlace K).integers.toSubring.toSubmonoid.units := by
      have h0 : Valued.v (u : (P.toFinitePlace K).completion) ≠ 0 :=
        (Valuation.ne_zero_iff _).2 u.ne_zero
      rw [IsGlobalField.FinitePlace.addVal_eq_ord, IsGlobalField.FinitePlace.ord_eq_neg_log,
        neg_eq_zero] at hu
      rw [IsGlobalField.FinitePlace.mem_units_integers_iff, ← WithZero.exp_log h0, hu,
        WithZero.exp_zero]
    have hS (v : IsGlobalField.Place K) (x : (v.completion)ˣ)
        (hx : x ∈ v.integers.toSubmonoid.units) :
        IsGlobalField.IdeleGroup.ofCompletion K v x ∈ IsGlobalField.IdeleGroup.sIdeles K ∅ := by
      refine Subgroup.mem_iInf.2 fun p ↦ Subgroup.mem_iInf.2 fun _ ↦ ?_
      rw [Subgroup.mem_comap]
      by_cases hp : p = v
      · subst hp
        rw [IsGlobalField.IdeleGroup.component_ofCompletion_self]
        exact hx
      · rw [IsGlobalField.IdeleGroup.component_ofCompletion_of_ne hp]
        exact one_mem _
    exact hS (Sum.inl (P.toFinitePlace K)) u hu'
  intro w hw
  rw [← hw] at hunits
  rw [IsGlobalField.FinitePlace.isUnramified_completion_iff]
  -- `haveI` in term mode, not `have`: inlined, the instance of `L_w / K_v` being Galois agrees
  -- syntactically with the one of `IsGlobalField.Place.localSymbolComap_inl_apply`; `have`-bound,
  -- the kernel unfolds `LocalField.normResidueMulEquiv` to compare them (6 s instead of 0.1 s)
  exact haveI := IsGlobalField.FinitePlace.isGalois_completion K w
    -- `Gal(L_w/K_v)` embeds into the abelian `Gal(L/K)` (`restrictDecompositionGroup`)
    haveI : IsMulCommutative Gal(w.completion/(w.comap K).completion) :=
      ⟨⟨fun σ τ ↦ IsGlobalField.FinitePlace.restrictDecompositionGroup_injective K w
        (Subtype.ext (by rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, mul_comm']))⟩⟩
    LocalField.isUnramified_of_forall_addVal_eq_zero_mem_range_norm _ _ fun u hu ↦ by
      -- the global symbol of `ι_v u` is trivial, and it is the local symbol `(u, L_w/K_v)`
      have h1 : IsGlobalField.IdeleGroup.normResidueSymbol K L
          (IsGlobalField.IdeleGroup.ofCompletion K (Sum.inl (w.comap K)) u) = 1 := by
        rw [← IsGlobalField.IdeleClassGroup.normResidueMulEquiv_mk L]
        exact (MulEquiv.map_eq_one_iff _).2 ((QuotientGroup.eq_one_iff _).2 (hunits u hu))
      rw [IsGlobalField.IdeleGroup.normResidueSymbol_ofCompletion (Sum.inl (w.comap K))
        (Sum.inl w) (h := IsGlobalField.Place.liesOver_comap (Sum.inl w)) u] at h1
      -- `Gal(L/K)` is abelian and `Gal(L_w/K_v) → Gal(L/K)` injective: the local symbol is `1`
      have h2 := Group.Abelianization.map_injective_of_injective _
        (IsGlobalField.Place.restrictGal_injective _ _
          (h := IsGlobalField.Place.liesOver_comap (Sum.inl w))) (h1.trans (map_one _).symm)
      -- it is local-cft's norm residue symbol of `L_w / K_v` at `u`, so `u` is a norm
      have h3 : LocalField.normResidueMulEquiv (w.comap K).completion w.completion
          (QuotientGroup.mk u) = 1 :=
        (IsGlobalField.Place.localSymbolComap_inl_apply K w u).symm.trans h2
      exact (QuotientGroup.eq_one_iff u).1 ((MulEquiv.map_eq_one_iff _).1 h3)

open Classical in
/-- **Removing a place from an admissible modulus**: let `u` be a place of `K`, `𝔫` a modulus with
`C_K^𝔫 ≤ N`, and `𝔪` a modulus imposing at every place other than `u` the conditions of `𝔫`
(`Q ∣ 𝔪_f` with `v_Q(𝔫_f) ≤ v_Q(𝔪_f)` at the primes `Q ∣ 𝔫_f`, `Q ≠ u`, and `𝔫_∞ \ {u} ⊆ 𝔪_∞`). If
`N` contains the classes of the idèles `ι_u x` of the units `x ∈ 𝒪_uˣ` (all of `K_uˣ` at an
infinite place), then `C_K^𝔪 ≤ N`. On the idèles (`congruenceSubgroup_eq_map`): an idèle
`α ∈ J^𝔪 ∩ J_{K,∅}` is `(α γ⁻¹) γ` with `γ = ι_u(α_u)`, and `α γ⁻¹ ∈ J^𝔫 ∩ J_{K,∅}`, being `1`
at `u` and `α` elsewhere. (Not in NSW; standard, cf. the proof of NSW (8.3.14).) -/
-- blueprint: thm:conductor-ramified
theorem Modulus.congruenceSubgroup_le_of_ofCompletion_mem {𝔪 𝔫 : Modulus K}
    {N : Subgroup (IsGlobalField.IdeleClassGroup K)} (u : IsGlobalField.Place K)
    (hf : ∀ Q : HeightOneSpectrum (𝓞 K), Sum.inl (Q.toFinitePlace K) ≠ u →
      Q.asIdeal ∣ 𝔫.finite → Q.asIdeal ∣ 𝔪.finite ∧
        (Associates.mk Q.asIdeal).count (Associates.mk 𝔫.finite).factors ≤
          (Associates.mk Q.asIdeal).count (Associates.mk 𝔪.finite).factors)
    (hi : ∀ v ∈ 𝔫.infinite, Sum.inr v.val ≠ u → v ∈ 𝔪.infinite)
    (h𝔫 : 𝔫.congruenceSubgroup ≤ N)
    (hu : ∀ x : (u.completion)ˣ, x ∈ u.integers.toSubmonoid.units →
      IsGlobalField.IdeleClassGroup.ofCompletion K u x ∈ N) :
    𝔪.congruenceSubgroup ≤ N := by
  rw [congruenceSubgroup_eq_map]
  rintro _ ⟨α, hα, rfl⟩
  obtain ⟨⟨hαf, hαi⟩, hαS⟩ := Subgroup.mem_inf.1 hα
  -- `α_u` is a unit of `𝒪_u`; `γ = ι_u(α_u)` is `α` at `u` and `1` elsewhere
  have hαu : IsGlobalField.IdeleGroup.component K u α ∈ u.integers.toSubmonoid.units :=
    Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hαS u) (Finset.notMem_empty u)
  set γ := IsGlobalField.IdeleGroup.ofCompletion K u (IsGlobalField.IdeleGroup.component K u α)
  have hcomp (p : IsGlobalField.Place K) : IsGlobalField.IdeleGroup.component K p (α * γ⁻¹) =
      if p = u then 1 else IsGlobalField.IdeleGroup.component K p α := by
    split_ifs with hp
    · rw [hp, map_mul, map_inv, IsGlobalField.IdeleGroup.component_ofCompletion_self,
        mul_inv_cancel]
    · rw [map_mul, map_inv, IsGlobalField.IdeleGroup.component_ofCompletion_of_ne hp, inv_one,
        mul_one]
  -- `α γ⁻¹ ∈ J^𝔫 ∩ J_{K,∅}`: it is `1` at `u`, and `α ∈ J^𝔪` elsewhere
  have hβ : α * γ⁻¹ ∈ 𝔫.rayIdeles ⊓ IsGlobalField.IdeleGroup.sIdeles K ∅ := by
    refine Subgroup.mem_inf.2 ⟨⟨fun Q hQ ↦ ?_, fun v hv ↦ ?_⟩,
      mul_mem hαS (inv_mem (IsGlobalField.IdeleGroup.ofCompletion_mem_sIdeles ∅ hαu))⟩
    · have h : IsGlobalField.IdeleGroup.finiteComponent K (Q.toFinitePlace K) (α * γ⁻¹) =
          if Sum.inl (Q.toFinitePlace K) = u then 1 else
            IsGlobalField.IdeleGroup.finiteComponent K (Q.toFinitePlace K) α :=
        hcomp (Sum.inl (Q.toFinitePlace K))
      rw [h]
      split_ifs with hQu
      · rw [Units.val_one, sub_self, Valuation.map_zero]
        exact ⟨one_mem _, zero_le⟩
      · obtain ⟨hQ𝔪, hcount⟩ := hf Q hQu hQ
        exact ⟨(hαf Q hQ𝔪).1, (hαf Q hQ𝔪).2.trans
          (WithZero.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 hcount)))⟩
    · have h : IsGlobalField.IdeleGroup.infiniteComponent K v.val (α * γ⁻¹) =
          if Sum.inr v.val = u then 1 else
            IsGlobalField.IdeleGroup.infiniteComponent K v.val α :=
        hcomp (Sum.inr v.val)
      rw [h]
      split_ifs with hvu
      · rw [Units.val_one, map_one]
        exact one_pos
      · exact hαi v (hi v hv hvu)
  -- so the class of `α` is `[α γ⁻¹] [γ] ∈ N`
  have key : QuotientGroup.mk' (IsGlobalField.IdeleGroup.principalSubgroup K) α =
      QuotientGroup.mk' _ (α * γ⁻¹) * QuotientGroup.mk' _ γ := by
    rw [← map_mul, inv_mul_cancel_right]
  rw [key]
  refine mul_mem (h𝔫 ?_) (hu _ hαu)
  rw [congruenceSubgroup_eq_map]
  exact ⟨_, hβ, rfl⟩

/-- The class of the idèle `ι_u x` (`x` at the place `u = Sum.inr v` of a real place `v ∉ 𝔪_∞`,
`1` elsewhere) lies in `C_K^𝔪`: `ι_u x` is `1` at the finite places and at the places of `𝔪_∞`, and
a unit at every place (`𝒪_u = K_u`). (Not in NSW; the archimedean analogue of
`ofCompletion_mem_rayIdeles`.) The place `u` is a variable with `u = Sum.inr v`. -/
-- blueprint: thm:conductor-ramified
theorem Modulus.ofCompletion_mem_congruenceSubgroup_of_notMem (𝔪 : Modulus K)
    {u : IsGlobalField.Place K} {v : {v : InfinitePlace K // v.IsReal}}
    (hu : u = Sum.inr v.val) (hv : v ∉ 𝔪.infinite) (x : (u.completion)ˣ) :
    IsGlobalField.IdeleClassGroup.ofCompletion K u x ∈ 𝔪.congruenceSubgroup := by
  rw [congruenceSubgroup_eq_map]
  refine ⟨_, Subgroup.mem_inf.2 ⟨⟨fun Q _ ↦ ?_, fun v' hv' ↦ ?_⟩, ?_⟩, rfl⟩
  · have h1 : IsGlobalField.IdeleGroup.finiteComponent K (Q.toFinitePlace K)
        (IsGlobalField.IdeleGroup.ofCompletion K u x) = 1 :=
      IsGlobalField.IdeleGroup.component_ofCompletion_of_ne
        (fun h ↦ Sum.inl_ne_inr (h.trans hu)) x
    rw [h1, Units.val_one, sub_self, Valuation.map_zero]
    exact ⟨one_mem _, zero_le⟩
  · have h1 : IsGlobalField.IdeleGroup.infiniteComponent K v'.val
        (IsGlobalField.IdeleGroup.ofCompletion K u x) = 1 :=
      IsGlobalField.IdeleGroup.component_ofCompletion_of_ne
        (fun h ↦ hv (Subtype.ext (Sum.inr_injective (h.trans hu)) ▸ hv')) x
    rw [h1, Units.val_one, map_one]
    exact one_pos
  · -- `𝒪_u = K_u` at the infinite place `u`
    have htop : u.integers = ⊤ := by
      subst hu
      rfl
    refine IsGlobalField.IdeleGroup.ofCompletion_mem_sIdeles ∅
      ((Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩) <;>
    · rw [Subring.mem_toSubmonoid, htop]
      exact Subring.mem_top _

end ramification

/-- **The conductor detects ramification**: a finite place divides `𝔣(L/K)` iff it ramifies in `L`,
and a real place lies in `𝔣_∞` iff it becomes complex in `L`. (NSW VIII §3, citing the local
theory.)

The statement NSW uses, in the proof of (8.3.13), is that the norm residue symbol maps the units
`U_P` onto the inertia group and `K_vˣ` at a real place onto the decomposition group; here, for an
abelian extension, through the norms. At a finite place `P`: if `P ∤ 𝔣_f`, `P` is unramified
(`Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm`, `C_K^𝔣 ≤ N_{L/K} C_L`); if `P` is
unramified, write `𝔣_f = P ^ n J` with `P ∤ J` (Mathlib's `WfDvdMonoid.max_power_factor`), then the
modulus `(J, 𝔣_∞)` is admissible (`Modulus.congruenceSubgroup_le_of_ofCompletion_mem`: away from `P`
it has the conditions of `𝔣`, and the units of `K_P` are norms,
`IsGlobalField.IdeleClassGroup.ofCompletion_mem_range_norm_of_isUnramifiedIn`), so `𝔣_f ∣ J` and
`P ∤ 𝔣_f`. At a real place `v`: if the places over `v` are real, `(𝔣_f, 𝔣_∞ \ {v})` is admissible
(every element of `K_v` is a norm,
`IsGlobalField.IdeleClassGroup.ofCompletion_mem_range_norm_of_isUnramified`), so `v ∉ 𝔣_∞`; if a
place `w ∣ v` is complex and `v ∉ 𝔣_∞`, then `ι_v(-1) ∈ C_K^𝔣 ≤ N_{L/K} C_L`
(`Modulus.ofCompletion_mem_congruenceSubgroup_of_notMem`), so the local symbol of `-1` at `w` is
trivial (`IsGlobalField.IdeleClassGroup.localSymbol_eq_one_of_ofCompletion_mem_range_norm`, NSW
(8.1.11)), whereas `-1` is not a norm from `ℂ`
(`IsGlobalField.Place.localSymbol_neg_one_ne_one_of_isRamified`). Deviation from the blueprint's
first sketch: the local–global compatibility of the Artin map is not needed, the finite reciprocity
law and its product formula (NSW (8.1.11), (8.1.23)) suffice. -/
-- blueprint: thm:conductor-ramified
theorem dvd_conductor_iff_isRamified (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] :
    (∀ P : HeightOneSpectrum (𝓞 K),
      P.asIdeal ∣ (conductor K L).finite ↔ ¬ (P.toFinitePlace K).IsUnramifiedIn L) ∧
    ∀ v : {v : InfinitePlace K // v.IsReal}, v ∈ (conductor K L).infinite ↔
      ∃ w : InfinitePlace L, w.comap (algebraMap K L) = v.val ∧ w.IsComplex := by
  classical
  obtain ⟨h𝔣, hmin⟩ := congruenceSubgroup_conductor_le_range_norm K L
  refine ⟨fun P ↦ ⟨fun hP hunr ↦ ?_, fun hram ↦ ?_⟩, fun v ↦ ⟨fun hv ↦ ?_, ?_⟩⟩
  · -- `P` unramified: `𝔣_f = P ^ n J` with `P ∤ J`, and `(J, 𝔣_∞)` is admissible, the units of
    -- `K_P` being norms; so `𝔣_f ∣ J`, and `P ∤ 𝔣_f`
    obtain ⟨n, J, hPJ, hfJ⟩ :=
      WfDvdMonoid.max_power_factor (conductor K L).finite_ne_bot P.irreducible
    have hJ : J ≠ ⊥ := fun h ↦ (conductor K L).finite_ne_bot (by rw [hfJ, h, Ideal.mul_bot])
    refine hPJ (hP.trans (hmin ⟨J, hJ, (conductor K L).infinite⟩
      (Modulus.congruenceSubgroup_le_of_ofCompletion_mem (𝔫 := conductor K L)
        (Sum.inl (P.toFinitePlace K)) (fun Q hQP hQ ↦ ?_) (fun v hv _ ↦ hv) h𝔣 fun x hx ↦
          IsGlobalField.IdeleClassGroup.ofCompletion_mem_range_norm_of_isUnramifiedIn rfl hunr
            hx)).1)
    -- away from `P`, `𝔣_f` and `J` have the same valuations
    have hQP' : Associates.mk Q.asIdeal ≠ Associates.mk P.asIdeal := by
      rw [Ne, Associates.mk_eq_mk_iff_associated, associated_iff_eq]
      exact fun h ↦ hQP (congrArg (fun P : HeightOneSpectrum (𝓞 K) ↦
        (Sum.inl (P.toFinitePlace K) : IsGlobalField.Place K)) (HeightOneSpectrum.ext h))
    have hcount : (Associates.mk Q.asIdeal).count (Associates.mk (conductor K L).finite).factors =
        (Associates.mk Q.asIdeal).count (Associates.mk J).factors := by
      rw [hfJ, ← Associates.mk_mul_mk, Associates.mk_pow,
        Associates.count_mul (pow_ne_zero _ (Associates.mk_ne_zero.2 P.ne_bot))
          (Associates.mk_ne_zero.2 hJ) (Associates.irreducible_mk.2 Q.irreducible),
        Associates.count_pow (Associates.mk_ne_zero.2 P.ne_bot)
          (Associates.irreducible_mk.2 Q.irreducible),
        Associates.count_eq_zero_of_ne (Associates.irreducible_mk.2 Q.irreducible)
          (Associates.irreducible_mk.2 P.irreducible) hQP', mul_zero, zero_add]
    refine ⟨?_, hcount.le⟩
    rw [← Associates.count_ne_zero_iff_dvd hJ Q.irreducible, ← hcount]
    exact (Associates.count_ne_zero_iff_dvd (conductor K L).finite_ne_bot Q.irreducible).2 hQ
  · -- `P ∤ 𝔣_f`: `P` is unramified
    by_contra hP
    exact hram (Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm L h𝔣 hP)
  · -- the places over `v` real: `(𝔣_f, 𝔣_∞ \ {v})` is admissible, every element of `K_v` being a
    -- norm; so `v ∉ 𝔣_∞`
    by_contra hw
    obtain ⟨w, hwv⟩ := InfinitePlace.comap_surjective (K := L) v.val
    have hunr : w.IsUnramified K := InfinitePlace.isUnramified_iff.2
      (Or.inl (InfinitePlace.not_isComplex_iff_isReal.1 fun hc ↦ hw ⟨w, hwv, hc⟩))
    have h𝔪 := hmin ⟨(conductor K L).finite, (conductor K L).finite_ne_bot,
      (conductor K L).infinite.erase v⟩
      (Modulus.congruenceSubgroup_le_of_ofCompletion_mem (𝔫 := conductor K L) (Sum.inr v.val)
        (fun _ _ hQ ↦ ⟨hQ, le_rfl⟩)
        (fun v' hv' hv'v ↦ Finset.mem_erase.2 ⟨fun h ↦ hv'v (h ▸ rfl), hv'⟩) h𝔣 fun x _ ↦
          IsGlobalField.IdeleClassGroup.ofCompletion_mem_range_norm_of_isUnramified w
            (congrArg Sum.inr hwv).symm hunr x)
    exact Finset.notMem_erase v _ (h𝔪.2 hv)
  · -- a place `w ∣ v` complex: if `v ∉ 𝔣_∞`, then `ι_v(-1) ∈ C_K^𝔣 ≤ N_{L/K} C_L`, so the local
    -- symbol of `-1` at `w` is trivial, whereas `-1` is not a norm from `ℂ`
    rintro ⟨w, hwv, hwc⟩
    by_contra hv
    have hram : w.IsRamified K := InfinitePlace.isRamified_iff.2 ⟨hwc, hwv ▸ v.property⟩
    obtain ⟨u, hu⟩ : ∃ u : IsGlobalField.Place K, u = Sum.inr v.val := ⟨_, rfl⟩
    obtain ⟨w', hw'⟩ : ∃ w' : IsGlobalField.Place L, w' = Sum.inr w := ⟨_, rfl⟩
    have : w'.LiesOver u := ⟨by
      subst hu hw'
      exact congrArg Sum.inr hwv⟩
    exact IsGlobalField.Place.localSymbol_neg_one_ne_one_of_isRamified hw' hram
      (IsGlobalField.IdeleClassGroup.localSymbol_eq_one_of_ofCompletion_mem_range_norm u w'
        (h𝔣 (Modulus.ofCompletion_mem_congruenceSubgroup_of_notMem _ hu hv (-1))))

end NumberField
