/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Galois.PlacesOver
public import LocalClassFieldTheory.Unramified.Basic
public import Mathlib.NumberTheory.NumberField.Completion.Ramification
public import Mathlib.RingTheory.Frobenius
public import Mathlib.Topology.Algebra.Valued.WithZeroMulInt

import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Decomposition groups are local Galois groups

For a finite Galois extension `L / K` of global fields and a finite place `w ∣ v`, restriction
`Gal(L_w / K_v) → G_w` is an isomorphism (NSW VIII §1: `G_𝔭(K|k) = G(K_𝔭|k_𝔭)`); likewise at the
archimedean places. The intrinsic ramification indices and residue degrees of places agree with
local-cft's `LocalField.ramificationIdx`/`LocalField.inertiaDeg` of the completions, and the
local Frobenius of local-cft restricts to an arithmetic Frobenius of `L / K`.

## Main definitions

* `IsGlobalField.FinitePlace.restrictDecompositionGroup`: `Gal(L_w/K_v) →* G_w`.
* `IsGlobalField.FinitePlace.decompositionGroupMulEquivGal`: `G_w ≃* Gal(L_w/K_v)`.
* `IsGlobalField.FinitePlace.frobenius`: the Frobenius `Frob_w ∈ Gal(L/K)`.
* `AbsoluteValue.Completion.congr`: a ring isomorphism `f : K ≃+* L` with `w (f x) = v x` extends
  to `v.Completion ≃+* w.Completion`.
* `NumberField.InfinitePlace.extendDecompositionGroup`: `G_w →* Gal(L_w/K_v)`, `σ ↦ σ̂`, at an
  infinite place.
* `NumberField.InfinitePlace.decompositionGroupMulEquivGal`: the archimedean analogue.
* `IsGlobalField.Place.restrictGal`: `Gal(L_w/K_v) →* Gal(L/K)` at every place `w ∣ v`,
  transported from `IsGlobalField.Place.restrictGalComap` at `w|_K`.
* `IsDedekindDomain.HeightOneSpectrum.residueFieldEquivIntegerAdicCompletion`: `R ⧸ v ≃+* 𝓀[K_v]`
  for the integers `𝒪[K_v]` of the valuative relation of `K_v`.

## Main statements

* `IsGlobalField.FinitePlace.restrictDecompositionGroup_injective`,
  `IsGlobalField.FinitePlace.restrictDecompositionGroup_commutes`: restriction is injective and
  `τ|_L (x) = τ(x)` on `L ⊆ L_w`.
* `IsGlobalField.FinitePlace.continuous_algEquiv_completion`,
  `IsGlobalField.FinitePlace.algEquiv_mem_integers_iff`: every `τ ∈ Gal(L_w/K_v)` is continuous and
  preserves `𝒪_w`; on the way
  `IsDedekindDomain.HeightOneSpectrum.adicCompletion.continuous_linearMap_of_finiteDimensional`
  (linear maps out of finite-dimensional `K_v`-spaces are continuous) and
  `Valued.v_map_le_one_iff_of_continuous` (homeomorphic ring isomorphisms of valued fields preserve
  the valuation rings).
* `IsGlobalField.FinitePlace.card_decompositionGroup`: `#G_w = [L_w : K_v]`; on the way
  `IsGlobalField.FinitePlace.finrank_completion_eq_of_isGalois` (in a Galois extension all finite
  places `w ∣ v` have the same local degree).
* `IsGlobalField.FinitePlace.isGalois_completion`, `IsGlobalField.Place.isGalois_completion`:
  `L_w / K_v` is Galois at every place; on the way
  `IsDedekindDomain.HeightOneSpectrum.adicCompletion.isGalois_of_liesOver` (Dedekind form) and
  `IsGalois.of_adjoin_range_eq_top` (the base change of a finite Galois extension is Galois).
* `IsGlobalField.FinitePlace.decompositionGroupMulEquivGal_apply`: `σ̂(x) = σ(x)` on `L ⊆ L_w`.
* `IsGlobalField.Place.restrictGal_injective`, `IsGlobalField.Place.range_restrictGal`: at every
  place, restriction `Gal(L_w/K_v) → Gal(L/K)` is injective with image `G_w`;
  `IsGlobalField.Place.restrictGal_comap`: the `LiesOver` transport of `restrictGal` unfolds by
  `rfl` at `w|_K`.
* `ValuativeRel.isDiscreteValuationRing_integer`, `ValuativeRel.mem_maximalIdeal_pow_iff`,
  `ValuativeRel.ramificationIdx_maximalIdeal_integer_eq`: for a surjective compatible valuation
  with values in `ℤᵐ⁰`, `𝒪[F]` is a discrete valuation ring with `𝓂[F] ^ n = {u ≤ exp (-n)}`, and
  ramification indices are read off the valuations.
* `IsDedekindDomain.HeightOneSpectrum.ramificationIdx_adicCompletion_eq`,
  `IsDedekindDomain.HeightOneSpectrum.inertiaDeg_adicCompletion_eq`: completion does not change
  `e` and `f` (Dedekind form).
* `IsGlobalField.FinitePlace.ramificationIdx_eq_localField`,
  `IsGlobalField.FinitePlace.inertiaDeg_eq_localField`,
  `IsGlobalField.FinitePlace.isUnramified_completion_iff`,
  `IsDedekindDomain.HeightOneSpectrum.ramificationIdx_toFinitePlace` (Dedekind form),
  `NumberField.ramificationIdx_toFinitePlace`: the two ramification vocabularies agree.
* `IsGlobalField.FinitePlace.isArithFrobAt_frobenius`: `Frob_w(x) ≡ x ^ #κ(w|_K) (mod 𝔪_w)` for
  `x ∈ 𝒪_w`; `NumberField.arithFrobAt_eq_frobenius`: for number fields and `𝔓` unramified, `Frob_w`
  is Mathlib's `arithFrobAt (𝓞 K) Gal(L/K) 𝔓`; on the way
  `NumberField.isUnramifiedIn_comap_toFinitePlace` (`𝔓` unramified over `𝓞 K` ⇒ the place under
  `𝔓` is unramified in `L`).
* `IsDedekindDomain.HeightOneSpectrum.finite_setOf_not_isUnramifiedAt`: in a finite extension of
  Dedekind domains with separable fraction fields, almost all primes are unramified;
  `IsDedekindDomain.HeightOneSpectrum.comap_toFinitePlace`: `B_P ∩ K = A_{P ∩ A}`.
* `IsDedekindDomain.HeightOneSpectrum.finite_setOf_not_isUnramifiedIn_toFinitePlace`,
  `IsGlobalField.FinitePlace.finite_setOf_not_isUnramifiedIn`: almost all places are unramified.
* `NumberField.InfinitePlace.card_stabilizer_eq_finrank`,
  `NumberField.InfinitePlace.isGalois_completion`,
  `NumberField.InfinitePlace.decompositionGroupMulEquivGal_apply`: at an infinite place,
  `#G_w = [L_w : K_v]`, `L_w / K_v` is Galois and `G_w ≃* Gal(L_w/K_v)` extends `σ ∈ G_w`.

## Implementation notes

This file formalises the second half of blueprint chapter `chap:galois` (nodes
`thm:decomposition-restrict`, `thm:decomposition-card`, `thm:decomposition-equiv-local-galois`,
`thm:isUnramified-compare`, `thm:frobenius-compare`, `thm:almost-all-unramified`,
`thm:arch-galois`). The restriction `Gal(L_w / K_v) → G_w` at a finite place is built
explicitly: `τ`, viewed as a `K`-automorphism of `L_w` (`AlgEquiv.restrictScalarsHom`), preserves
the image of the normal extension `L` and restricts to `τ|_L ∈ Gal(L/K)` (Mathlib's
`AlgEquiv.restrictNormalHom`), and `τ|_L` fixes `w`: `τ` is continuous, `L_w` being
finite-dimensional over the complete field `K_v`, so `τ` and `τ⁻¹` preserve the topologically
nilpotent elements, i.e. those of valuation `< 1`, hence `𝒪_w`, whose trace on `L` is `w`.
Injectivity is density of `L` in `L_w`; `restrictDecompositionGroup_commutes` is the pin. The order
`#G_w = [L_w : K_v]` is counted before the isomorphism, which it makes bijective: orbit–stabiliser
for the transitive action on the places over `v`, the local degree formula
`∑_{w ∣ v} [L_w : K_v] = [L : K]` of `PlacesOver.lean`, and the equality of the local degrees of
the places over `v`, which are `e(Q) f(Q)` for the conjugate primes `Q` of the integral closure of
`v` in `L` (Mathlib's `Ideal.ramificationIdx_eq_of_isGaloisGroup`,
`Ideal.inertiaDeg_eq_of_isGaloisGroup`). `L_w / K_v` is Galois as the base change of `L / K`
(`IsGalois.of_adjoin_range_eq_top`, with its Dedekind form
`HeightOneSpectrum.adicCompletion.isGalois_of_liesOver`, both Mathlib-shaped,
`dashboard/upstream-suggestions.md` S11: `L_w` is generated over `K_v` by `L`, hence is the
splitting field over `K_v` of a separable polynomial with splitting field `L` over `K`), so
`#Gal(L_w/K_v) = [L_w : K_v] = #G_w` and the injective restriction is bijective;
`decompositionGroupMulEquivGal` is its inverse, and its pin `decompositionGroupMulEquivGal_apply`
is `restrictDecompositionGroup_commutes`. The archimedean isomorphism (between groups of order at
most two, hence unique) is the explicit continuous extension `σ ↦ σ̂`: an element `σ` of `G_w`
preserves `w`, so it is an isometry of `L` for `w` and extends to the completion
(`AbsoluteValue.Completion.congr`, the completion of `WithAbs.congr`), `K_v`-linearly because `K`
is dense in `K_v`; it is injective as `L → L_w` is, and `#G_w = [L_w : K_v] ≥ #Gal(L_w/K_v)`
makes it bijective and `L_w / K_v` Galois. At the level of all places, `Place.restrictGal` is the
`LiesOver` transport of `Place.restrictGalComap` along `w|_K = v`, unfolded at `w|_K` by the `rfl`
lemma `Place.restrictGal_comap`. Statements about local fields at places of `L` take
`[IsGlobalField L]` (derivable by `IsGlobalField.of_finiteDimensional`). The Galois property of
`L_w / K_v` and the injectivity of the restriction hold for any field `K`; the global-field
hypothesis enters through the count `#G_w = [L_w : K_v]`, i.e. into
`decompositionGroupMulEquivGal` and the image `G_w` (`range_restrictGal`).

The comparison of the ramification vocabularies (`thm:isUnramified-compare`) unfolds local-cft's
`LocalField.ramificationIdx` and `LocalField.inertiaDeg`, which are by definition Mathlib's
`Ideal.ramificationIdx` and `Ideal.inertiaDeg` of `𝓂[L_w]` over `𝒪[K_v]` (no local-cft change is
needed). The integers `𝒪[·]` of the valuative relations are described through Mathlib's
`Valued.v`, which is compatible and surjective onto `ℤᵐ⁰`, so neither `e` nor `f` uses the local
field structure of the completions: `e` is read off `w = v ^ e(w|v)` on `K_v`
(`adicCompletion.valued_liesOver`), `f` off the residue fields `A ⧸ v ≃ 𝓀[K_v]`; both are proved
here in the Dedekind setting of `PlacesOver.lean` (`A ⊆ B`, `w ∣ v`) and specialised to the discrete
valuation rings of places.
Only `isUnramified_completion_iff` needs `K_v` and `L_w` to be local fields (local-cft's
`isUnramified_iff_ramificationIdx_eq_one`), hence the gateway instance of `LocalFieldAtPlace.lean`;
`ramificationIdx_eq_localField` and `inertiaDeg_eq_localField` hold for any field `K`.
In the Dedekind proof of `inertiaDeg_adicCompletion_eq` the locality of `K_v → L_w` is stated
directly: instance search for it times out on the adic completions. The `ValuativeRel` and
Dedekind-form helpers are Mathlib-shaped (`dashboard/upstream-suggestions.md`, S48). The comparison
of Mathlib's `Ideal.ramificationIdx` with the intrinsic `e` is proved in the Dedekind form
`HeightOneSpectrum.ramificationIdx_toFinitePlace` (`A ⊆ B`, `B` integral over `A`), read off the
valuation of a prime of `B` on `K`; the number-field lemma is the case `𝓞 K ⊆ 𝓞 L`.

Almost all places are unramified (`thm:almost-all-unramified`) through the different ideal, in
place of NSW's discriminant: for a finite extension of Dedekind domains with separable fraction
fields, the ramified primes divide the nonzero different ideal (Mathlib's
`dvd_differentIdeal_iff`, `differentIdeal_ne_bot`), and a finite place over a localisation `A_v`
is a localisation of the integral closure of `A` with the same ramification index. The finite
places of a global field are localisations of `𝓞 K` (number fields), resp. of the ring of
integers or the ring of integers at infinity of a separable presentation over `𝔽_p(t)` (function
fields), so one Dedekind argument serves both. The Dedekind lemma
`finite_setOf_not_isUnramifiedAt` is Mathlib-shaped (`dashboard/upstream-suggestions.md`, S51).

The Frobenius `Frob_w` (`thm:frobenius-compare`) is DEFINED as the transport of local-cft's
`LocalField.frobenius K_v L_w`, which is Mathlib's `arithFrobAt 𝒪[K_v] Gal(L_w/K_v) 𝓂[L_w]`, along
`decompositionGroupMulEquivGal`; so its congruence `isArithFrobAt_frobenius` is the local one
(`LocalField.isArithFrobAt_frobenius`) restricted from `𝒪[L_w]` to `𝒪_w`, through the residue field
`A ⧸ v ≃ 𝓀[K_v]` of the ramification comparison and the valuation of `L_w` on `L`. The congruence
holds at every finite place: the pinned hypothesis that `w|_K` is unramified in `L` is unused
(binder `_h`, `dashboard/upstream-suggestions.md` S11: the Mathlib form drops it). Unramifiedness
is what the comparison with Mathlib's `arithFrobAt (𝓞 K) Gal(L/K) 𝔓` for number fields needs: an
arithmetic Frobenius at an unramified prime is unique (`AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt`).
There the hypothesis of the pinned congruence is supplied by
`NumberField.isUnramifiedIn_comap_toFinitePlace`, the primes of `𝓞 L` over `𝔓 ∩ 𝓞 K` being
conjugate (`Ideal.ramificationIdx_eq_of_isGaloisGroup`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1,
  and the paragraph before (9.1.3)

## Tags

decomposition group, local Galois group, Frobenius, ramification
-/

@[expose] public noncomputable section

open IsDedekindDomain NumberField

namespace Valued

open Filter Topology

variable {R S Γ₀ Γ₀' : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [LinearOrderedCommGroupWithZero Γ₀']

/-- If the powers of `x` tend to `0` in a valued ring, then `v x < 1`: the ball `{y | v y < 1}` is
a neighbourhood of `0`, and `v x ^ n ≥ 1` for all `n` if `v x ≥ 1`. (The converse of Mathlib's
`Valued.tendsto_zero_pow_of_v_lt_one`; not in NSW.) -/
-- blueprint: thm:decomposition-restrict
theorem v_lt_one_of_tendsto_zero_pow [Ring R] [Valued R Γ₀] {x : R}
    (h : Tendsto (fun n : ℕ ↦ x ^ n) atTop (𝓝 0)) : v x < 1 := by
  have hU : {y : R | v y < 1} ∈ 𝓝 (0 : R) :=
    mem_nhds_zero.2 ⟨1, fun y hy ↦ (Valuation.restrict_lt_one_iff _).1 hy⟩
  obtain ⟨n, hn⟩ := (h.eventually hU).exists
  by_contra! h1
  exact (one_le_pow_of_one_le' h1 n).not_gt (by simpa only [map_pow] using hn)

/-- A continuous ring homomorphism of valued rings maps elements of valuation `< 1` to elements of
valuation `< 1`: for an archimedean value group of the source these are the topologically nilpotent
elements (`Valued.tendsto_zero_pow_of_v_lt_one`, `v_lt_one_of_tendsto_zero_pow`). -/
-- blueprint: thm:decomposition-restrict
theorem v_map_lt_one_of_continuous [Ring R] [Ring S] [Valued R Γ₀] [Valued S Γ₀']
    [MulArchimedean Γ₀] {f : R →+* S} (hf : Continuous f) {x : R} (hx : v x < 1) :
    v (f x) < 1 :=
  v_lt_one_of_tendsto_zero_pow <| by
    simpa only [Function.comp_def, map_pow, map_zero] using
      (hf.tendsto 0).comp (tendsto_zero_pow_of_v_lt_one hx)

/-- A ring isomorphism `e` of valued fields with continuous inverse maps the valuation ring into
the valuation ring (for an archimedean value group of the target): if `v (e x) > 1`, then
`v (e x)⁻¹ < 1`, hence `v x⁻¹ < 1` by `v_map_lt_one_of_continuous` for `e.symm`. -/
-- blueprint: thm:decomposition-restrict
theorem v_map_le_one_of_continuous_symm [Field R] [Field S] [Valued R Γ₀] [Valued S Γ₀']
    [MulArchimedean Γ₀'] (e : R ≃+* S) (he : Continuous e.symm) {x : R} (hx : v x ≤ 1) :
    v (e x) ≤ 1 := by
  by_contra! h
  have h0 : e x ≠ 0 := fun h0 ↦ by simp [h0] at h
  have := v_map_lt_one_of_continuous (f := e.symm.toRingHom) he (x := (e x)⁻¹)
    (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h)
  rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀, RingEquiv.symm_apply_apply,
    map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 ((map_ne_zero e).1 h0))] at this
  exact hx.not_gt this

/-- A ring isomorphism of valued fields with archimedean value groups which is a homeomorphism
preserves the valuation rings: `v (e x) ≤ 1 ↔ v x ≤ 1` (`v_map_le_one_of_continuous_symm` for `e`
and `e.symm`). -/
-- blueprint: thm:decomposition-restrict
theorem v_map_le_one_iff_of_continuous [Field R] [Field S] [Valued R Γ₀] [Valued S Γ₀']
    [MulArchimedean Γ₀] [MulArchimedean Γ₀'] (e : R ≃+* S) (he : Continuous e)
    (he' : Continuous e.symm) {x : R} : v (e x) ≤ 1 ↔ v x ≤ 1 :=
  ⟨fun h ↦ by simpa using v_map_le_one_of_continuous_symm e.symm he h,
    v_map_le_one_of_continuous_symm e he'⟩

end Valued

namespace IsDedekindDomain.HeightOneSpectrum

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {v : HeightOneSpectrum R}

open scoped WithZero in
/-- Every `K_v`-linear map out of a finite-dimensional Hausdorff topological vector space over the
completion `K_v` is continuous: `K_v` is a complete nontrivially normed field for a rank-one
normalisation of its valuation (`‖x‖ = 2 ^ (-v(x))`, inducing its own topology), and Mathlib's
`LinearMap.continuous_of_finiteDimensional` applies. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:decomposition-restrict
theorem adicCompletion.continuous_linearMap_of_finiteDimensional {E F : Type*} [AddCommGroup E]
    [Module (v.adicCompletion K) E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul (v.adicCompletion K) E] [T2Space E] [FiniteDimensional (v.adicCompletion K) E]
    [AddCommGroup F] [Module (v.adicCompletion K) F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul (v.adicCompletion K) F]
    (f : E →ₗ[v.adicCompletion K] F) : Continuous f := by
  -- `K_v` as a complete nontrivially normed field, as in
  -- `adicCompletion.span_range_algebraMap_eq_top`, normalising the discrete valuation
  -- (`adicCompletion.instIsRankOneDiscrete`)
  let : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two
  let : NontriviallyNormedField (v.adicCompletion K) :=
    Valued.toNontriviallyNormedField (v.adicCompletion K) ℤᵐ⁰
  exact LinearMap.continuous_of_finiteDimensional f

end IsDedekindDomain.HeightOneSpectrum

namespace IsGlobalField.FinitePlace

variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]

variable {K} in
/-- For `L / K` finite and finite places `w ∣ v`, every `K_v`-automorphism of `L_w` is continuous:
`L_w` is a finite-dimensional Hausdorff topological vector space over `K_v`
(`HeightOneSpectrum.adicCompletion.continuous_linearMap_of_finiteDimensional`). -/
-- blueprint: thm:decomposition-restrict
theorem continuous_algEquiv_completion [FiniteDimensional K L] {v : FinitePlace K}
    {w : FinitePlace L} [w.LiesOver v] (τ : Gal(w.completion/v.completion)) : Continuous τ :=
  HeightOneSpectrum.adicCompletion.continuous_linearMap_of_finiteDimensional τ.toLinearMap

variable {K} in
/-- For `L / K` finite and finite places `w ∣ v`, every `K_v`-automorphism `τ` of `L_w` preserves
the valuation ring `𝒪_w`: `τ` and `τ⁻¹` are continuous (`continuous_algEquiv_completion`), so `τ`
preserves the topologically nilpotent elements, those of valuation `< 1`, hence the valuation ring
(`Valued.v_map_le_one_iff_of_continuous`). (NSW VIII §1, implicit in `G(K_𝔓|k_𝔭) ⊆ G_𝔓(K|k)`.) -/
-- blueprint: thm:decomposition-restrict
theorem algEquiv_mem_integers_iff [FiniteDimensional K L] {v : FinitePlace K}
    {w : FinitePlace L} [w.LiesOver v] (τ : Gal(w.completion/v.completion)) (y : w.completion) :
    τ y ∈ w.integers ↔ y ∈ w.integers :=
  Valued.v_map_le_one_iff_of_continuous τ.toRingEquiv (continuous_algEquiv_completion τ)
    (continuous_algEquiv_completion τ.symm)

/-- For `L / K` finite Galois and a finite place `w` of `L`, the restriction `τ|_L` of a
`K_v`-automorphism `τ` of `L_w` (Mathlib's `AlgEquiv.restrictNormal`, `L / K` being normal) lies in
the decomposition group `G_w`: `τ` preserves `𝒪_w` (`algEquiv_mem_integers_iff`) and `𝒪_w ∩ L = w`
(`algebraMap_mem_integers_iff`), so `τ|_L (w) = w`. -/
-- blueprint: thm:decomposition-restrict
theorem restrictNormal_mem_decompositionGroup [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) (τ : Gal(w.completion/(w.comap K).completion)) :
    (τ.restrictScalars K).restrictNormal L ∈ Place.decompositionGroup K (Sum.inl w) := by
  have hσ (x : L) : (τ.restrictScalars K).restrictNormal L x ∈ w.val ↔ x ∈ w.val := by
    rw [← algebraMap_mem_integers_iff, ← algebraMap_mem_integers_iff,
      AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictScalars_apply, algEquiv_mem_integers_iff]
  refine MulAction.mem_stabilizer_iff.2
    (congrArg Sum.inl (Subtype.ext (SetLike.ext fun x ↦ ?_)))
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← hσ, AlgEquiv.smul_def,
    AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]

/-- For `L / K` finite Galois and a finite place `w` of `L` over `v`, restriction `τ ↦ τ|_L` is a
homomorphism `Gal(L_w / K_v) → G_w`: every `τ`, a `K`-automorphism of `L_w`, preserves the image of
`L` (`L / K` is normal: Mathlib's `AlgEquiv.restrictNormalHom`), and `τ|_L` fixes `w` because `τ`
is continuous (`restrictNormal_mem_decompositionGroup`). Pinned by
`restrictDecompositionGroup_commutes`. (NSW VIII §1: `G(K_𝔓|k_𝔭) → G_𝔓(K|k)`; hard node 1 (b).) -/
-- blueprint: thm:decomposition-restrict
def restrictDecompositionGroup [FiniteDimensional K L] [IsGalois K L] (w : FinitePlace L) :
    Gal(w.completion/(w.comap K).completion) →* Place.decompositionGroup K (Sum.inl w) :=
  ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K)).codRestrict _
    (restrictNormal_mem_decompositionGroup K w)

/-- The characterisation of `restrictDecompositionGroup`: `τ|_L (x) = τ(x)` for `x ∈ L ⊆ L_w`. -/
-- blueprint: thm:decomposition-restrict
@[simp]
theorem restrictDecompositionGroup_commutes [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) (τ : Gal(w.completion/(w.comap K).completion)) (x : L) :
    algebraMap L w.completion ((restrictDecompositionGroup K w τ : Gal(L/K)) x) =
      τ (algebraMap L w.completion x) :=
  AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) L x

/-- Restriction `Gal(L_w / K_v) → G_w` is injective: if `τ|_L = 1`, then the continuous `τ`
(`continuous_algEquiv_completion`) is the identity on the dense image of `L` in `L_w`, hence the
identity. (NSW VIII §1.) -/
-- blueprint: thm:decomposition-restrict
theorem restrictDecompositionGroup_injective [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) : Function.Injective (restrictDecompositionGroup K w) := by
  refine (injective_iff_map_eq_one _).2 fun τ hτ ↦ AlgEquiv.ext <| congrFun <|
    (HeightOneSpectrum.denseRange_algebraMap L w.toHeightOneSpectrum).equalizer
      (continuous_algEquiv_completion τ) continuous_id (funext fun x ↦ ?_)
  rw [Function.comp_apply, ← restrictDecompositionGroup_commutes, hτ]
  rfl

variable {K} in
/-- For `L / K` finite Galois, all finite places `w ∣ v` of `L` have the same local degree
`[L_w : K_v]`. With `B` the integral closure of the discrete valuation ring `v` in `L`, the places
`w, w'` over `v` are the localisations `B_Q`, `B_Q'` at primes over `𝔪_v`
(`ValuationSubring.exists_heightOneSpectrum_of_comap_eq`), with local degrees `e(Q) f(Q)` and
`e(Q') f(Q')` (`finrank_completion_toFinitePlace`,
`HeightOneSpectrum.finrank_adicCompletion_eq_ramificationIdx_mul_inertiaDeg`); `Gal(L/K)` acts on
`B` as a Galois group over `v` (`IsGaloisGroup.of_isFractionRing`), so the conjugate primes `Q`,
`Q'` have the same `e` and `f` (Mathlib's `Ideal.ramificationIdx_eq_of_isGaloisGroup`,
`Ideal.inertiaDeg_eq_of_isGaloisGroup`). (NSW VIII §1: the conjugate primes `σ𝔓 ∣ 𝔭` have the
same local degree.) -/
-- blueprint: thm:decomposition-card
theorem finrank_completion_eq_of_isGalois [FiniteDimensional K L] [IsGalois K L]
    (v : FinitePlace K) (w w' : FinitePlace L) [w.LiesOver v] [w'.LiesOver v] :
    Module.finrank v.completion w.completion = Module.finrank v.completion w'.completion := by
  let A := v.val
  let B := integralClosure A L
  have : IsDedekindDomain B := integralClosure.isDedekindDomain A K L
  have : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  let := IsIntegralClosure.MulSemiringAction A K L B
  have : IsGaloisGroup Gal(L/K) A B := IsGaloisGroup.of_isFractionRing _ _ _ K L
  have hA : A ≠ ⊤ := v.val.ne_top_of_isDiscreteValuationRing
  -- the local degree at the place `B_Q` over `v` is `e(Q) f(Q)`
  have hdeg (Q : HeightOneSpectrum B) [Q.asIdeal.LiesOver v.toHeightOneSpectrum.asIdeal]
      [(Q.toFinitePlace L).LiesOver v] :
      Module.finrank v.completion (Q.toFinitePlace L).completion =
        Q.asIdeal.ramificationIdx A * Q.asIdeal.inertiaDeg A :=
    (finrank_completion_toFinitePlace v Q).trans
      (HeightOneSpectrum.finrank_adicCompletion_eq_ramificationIdx_mul_inertiaDeg K L
        v.toHeightOneSpectrum Q)
  obtain ⟨Q, hQ, hQw⟩ := A.exists_heightOneSpectrum_of_comap_eq (B := B) hA (W := w.val)
    ‹w.LiesOver v›.comap_eq
  obtain ⟨Q', hQ', hQw'⟩ := A.exists_heightOneSpectrum_of_comap_eq (B := B) hA (W := w'.val)
    ‹w'.LiesOver v›.comap_eq
  have : Q.asIdeal.LiesOver v.toHeightOneSpectrum.asIdeal := hQ
  have : Q'.asIdeal.LiesOver v.toHeightOneSpectrum.asIdeal := hQ'
  obtain rfl : Q.toFinitePlace L = w := Subtype.ext hQw
  obtain rfl : Q'.toFinitePlace L = w' := Subtype.ext hQw'
  rw [hdeg Q, hdeg Q', Ideal.ramificationIdx_eq_of_isGaloisGroup (IsLocalRing.maximalIdeal A)
    Q.asIdeal Q'.asIdeal Gal(L/K), Ideal.inertiaDeg_eq_of_isGaloisGroup
    (IsLocalRing.maximalIdeal A) Q.asIdeal Q'.asIdeal Gal(L/K)]

/-- **The order of the decomposition group.** For `L / K` finite Galois and a finite place `w` of
`L` over `v = w|_K`, `#G_w = [L_w : K_v]`. Orbit–stabiliser: the orbit of `w` is the set of places
`w' ∣ v` (`Place.exists_smul_eq_of_comap_eq`, `Place.comap_smul`), so
`#{w' ∣ v} · #G_w = #Gal(L/K) = [L : K]`; all `[L_{w'} : K_v]` are equal
(`finrank_completion_eq_of_isGalois`), so `∑_{w' ∣ v} [L_{w'} : K_v] = [L : K]`
(`Place.sum_localDegree_eq`) reads `#{w' ∣ v} · [L_w : K_v] = [L : K]`. (NSW VIII §1, where
`G_𝔓(K|k) = G(K_𝔓|k_𝔭)`, hence `#G_𝔓(K|k) = [K_𝔓 : k_𝔭]`, is recalled from algebraic number
theory; hard node 1 (c). Deviation: the order is counted directly, and then gives the bijectivity
of the restriction `Gal(L_w/K_v) → G_w`, `decompositionGroupMulEquivGal`.) -/
-- blueprint: thm:decomposition-card
theorem card_decompositionGroup [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) :
    Nat.card (Place.decompositionGroup K (Sum.inl w)) =
      Module.finrank (w.comap K).completion w.completion := by
  -- the orbit of `w` is the fibre over `w|_K`
  have horbit : MulAction.orbit Gal(L/K) (α := Place L) (Sum.inl w) =
      {w' : Place L | w'.comap K = Place.comap K (Sum.inl w)} := by
    ext w'
    refine ⟨?_, fun hw' ↦ Place.exists_smul_eq_of_comap_eq _ _ hw'.symm⟩
    rintro ⟨σ, rfl⟩
    exact Place.comap_smul σ _
  -- every place of the fibre has local degree `[L_w : K_v]`
  have hdeg (w' : Place L) (hw' : w'.comap K = Place.comap K (Sum.inl w)) :
      w'.localDegree K = Module.finrank (w.comap K).completion w.completion := by
    rcases w' with w' | w'
    · have : w'.LiesOver (w.comap K) := ⟨congrArg Subtype.val (Sum.inl_injective hw')⟩
      exact (finrank_comap_completion w').trans (finrank_completion_eq_of_isGalois _ w' w)
    · exact (Sum.inr_ne_inl hw').elim
  -- `∑_{w' ∣ v} [L_{w'} : K_v] = [L : K]`, a sum of `#{w' ∣ v}` equal terms
  set T := (Place.finite_comap_eq (L := L) (Place.comap K (Sum.inl w))).toFinset
  have hsum := Place.sum_localDegree_eq (L := L) (Place.comap K (Sum.inl w))
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := T) fun {w'} _ ↦ by simp [T],
    Finset.sum_congr rfl fun w' hw' ↦ hdeg w' (by simpa [T] using hw'), Finset.sum_const,
    smul_eq_mul] at hsum
  -- orbit–stabiliser: `#{w' ∣ v} · #G_w = #Gal(L/K) = [L : K]`
  have hcard : Nat.card (MulAction.orbit Gal(L/K) (α := Place L) (Sum.inl w)) *
      Nat.card (Place.decompositionGroup K (Sum.inl w)) = Module.finrank K L := by
    rw [← Nat.card_prod, ← IsGalois.card_aut_eq_finrank]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup Gal(L/K) (X := Place L)
      (Sum.inl w))
  rw [horbit, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (Place.finite_comap_eq _), ← hsum]
    at hcard
  exact Nat.eq_of_mul_eq_mul_left (Finset.card_pos.2 ⟨Sum.inl w, (Set.Finite.mem_toFinset _).2 rfl⟩)
    hcard

end IsGlobalField.FinitePlace

namespace IsGalois

/-- **Base change of a Galois extension.** Let `E / F` be a finite Galois extension and `M / K` an
extension of fields, with compatible maps `F → K` and `E → M` (`F → E → M = F → K → M`). If `M` is
generated over `K` by the image of `E`, then `M / K` is Galois: `E` is the splitting field over
`F` of a separable polynomial `T` (Mathlib's `IsGalois.is_separable_splitting_field`), and `M` is
the splitting field over `K` of the image of `T`, which is separable: `T` splits in `M` because it
splits in `E`, and its roots in `M`, the images of its roots in `E`, generate the image of `E` over
`F`, hence `M` over `K`. (The form of Mathlib's `IsGalois.sup_right` for an abstract extension
`M / K`; not in NSW.) -/
-- blueprint: thm:decomposition-equiv-local-galois
theorem of_adjoin_range_eq_top {F E K M : Type*} [Field F] [Field E] [Field K] [Field M]
    [Algebra F E] [Algebra F K] [Algebra F M] [Algebra E M] [Algebra K M] [IsScalarTower F E M]
    [IsScalarTower F K M] [FiniteDimensional F E] [IsGalois F E]
    (h : Algebra.adjoin K (Set.range (algebraMap E M)) = ⊤) : IsGalois K M := by
  obtain ⟨T, hT, hTE⟩ := IsGalois.is_separable_splitting_field F E
  have hTM : (T.map (algebraMap F M)).Splits := by
    rw [IsScalarTower.algebraMap_eq F E M, ← Polynomial.map_map]
    exact hTE.splits.map _
  have : (T.map (algebraMap F K)).IsSplittingField K M := by
    refine ⟨by rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq], ?_⟩
    -- the image of `E` lies in the `K`-algebra generated by the roots of `T` in `M`
    rw [Polynomial.rootSet_map, eq_top_iff, ← h, Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    have hx : algebraMap E M x ∈
        (Algebra.adjoin F (T.rootSet E)).map (IsScalarTower.toAlgHom F E M) := by
      rw [hTE.adjoin_rootSet]
      exact ⟨x, trivial, rfl⟩
    rw [← Algebra.adjoin_image, hTE.splits.image_rootSet] at hx
    exact Algebra.adjoin_le (S := (Algebra.adjoin K (T.rootSet M)).restrictScalars F)
      Algebra.subset_adjoin hx
  exact of_separable_splitting_field (p := T.map (algebraMap F K)) hT.map

end IsGalois

namespace IsDedekindDomain.HeightOneSpectrum

variable {A : Type*} (K L : Type*) {B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Field K] [Field L] [Algebra K L]
  [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L] [Algebra B L]
  [IsFractionRing B L] [IsScalarTower A B L] (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
  [w.asIdeal.LiesOver v.asIdeal]

/-- For Dedekind `A ⊆ B` with fraction fields `K ⊆ L`, `L / K` finite Galois and height-one primes
`w ∣ v`, `L_w / K_v` is Galois: `L_w` is spanned over `K_v` by `L`
(`adicCompletion.span_range_algebraMap_eq_top`), hence generated by `L` as a `K_v`-algebra, and the
base change of the Galois extension `L / K` is Galois (`IsGalois.of_adjoin_range_eq_top`: `L_w` is
the splitting field over `K_v` of a separable polynomial with splitting field `L` over `K`).
(NSW VIII §1, where `K_𝔓 | k_𝔭` is Galois with group `G_𝔓(K|k)`, recalled from algebraic number
theory. Deviation: stated for any Dedekind `A ⊆ B`, without NSW's global-field hypothesis.) -/
-- blueprint: thm:decomposition-equiv-local-galois
theorem adicCompletion.isGalois_of_liesOver [FiniteDimensional K L] [IsGalois K L] :
    letI := adicCompletion.algebraOfLiesOver K L v w
    IsGalois (v.adicCompletion K) (w.adicCompletion L) := by
  let := adicCompletion.algebraOfLiesOver K L v w
  have := adicCompletion.isScalarTower_of_liesOver K L v w
  refine IsGalois.of_adjoin_range_eq_top (F := K) (E := L)
    (Algebra.toSubmodule_eq_top.1 (eq_top_iff.2 ?_))
  refine (adicCompletion.span_range_algebraMap_eq_top K L v w
    (Module.finBasis K L)).symm.le.trans ?_
  exact (Submodule.span_mono (Set.range_comp_subset_range _ _)).trans (Algebra.span_le_adjoin _ _)

end IsDedekindDomain.HeightOneSpectrum

namespace IsGlobalField.FinitePlace

variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]

/-- For `L / K` finite Galois and a finite place `w ∣ v`, `L_w / K_v` is Galois: the Dedekind form
`HeightOneSpectrum.adicCompletion.isGalois_of_liesOver` for the discrete valuation rings `A = v`,
`B = w` (`L_w` is the base change of the Galois extension `L / K`). (NSW VIII §1, where
`K_𝔓 | k_𝔭` is Galois with group `G_𝔓(K|k)`, recalled from algebraic number theory. Deviation:
Galois-ness is proved directly, and then gives the bijectivity of the restriction
`Gal(L_w/K_v) → G_w`, `decompositionGroupMulEquivGal`; the base change needs no global-field
hypothesis, so `K` is any field.) -/
-- blueprint: thm:decomposition-equiv-local-galois
theorem isGalois_completion [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) : IsGalois (w.comap K).completion w.completion :=
  let := algebraOfLiesOver (w.comap K) w
  HeightOneSpectrum.adicCompletion.isGalois_of_liesOver K L (w.comap K).toHeightOneSpectrum
    w.toHeightOneSpectrum

/-- **Decomposition groups are local Galois groups.** For `L / K` finite Galois and a finite place
`w ∣ v`, the inverse `σ ↦ σ̂` of the restriction isomorphism `Gal(L_w / K_v) ≅ G_w`
(`decompositionGroupMulEquivGal_apply`: `σ̂(x) = σ(x)` for `x ∈ L`). The restriction
`restrictDecompositionGroup` is injective (`restrictDecompositionGroup_injective`) between groups of
the same order `#Gal(L_w/K_v) = [L_w : K_v] = #G_w` (`isGalois_completion`,
`card_decompositionGroup`), hence bijective. (NSW VIII §1; hard node 1.) -/
-- blueprint: thm:decomposition-equiv-local-galois
def decompositionGroupMulEquivGal [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) :
    Place.decompositionGroup K (Sum.inl w) ≃* Gal(w.completion/(w.comap K).completion) :=
  (MulEquiv.ofBijective (restrictDecompositionGroup K w)
    ((restrictDecompositionGroup_injective K w).bijective_of_nat_card_le <| by
      have := isGalois_completion K w
      rw [card_decompositionGroup, IsGalois.card_aut_eq_finrank])).symm

/-- The characterisation of `decompositionGroupMulEquivGal`: `σ̂(x) = σ(x)` for `x ∈ L ⊆ L_w`. -/
-- blueprint: thm:decomposition-equiv-local-galois
theorem decompositionGroupMulEquivGal_apply [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (w : FinitePlace L) (σ : Place.decompositionGroup K (Sum.inl w)) (x : L) :
    decompositionGroupMulEquivGal K w σ (algebraMap L w.completion x) =
      algebraMap L w.completion ((σ : Gal(L/K)) x) := by
  have h : restrictDecompositionGroup K w (decompositionGroupMulEquivGal K w σ) = σ :=
    MulEquiv.ofBijective_apply_symm_apply _ _
  rw [← restrictDecompositionGroup_commutes, h]

end IsGlobalField.FinitePlace

/-! ### The integers of a valuative relation with a discrete compatible valuation

local-cft's `LocalField.ramificationIdx` and `LocalField.inertiaDeg` of `L_w / K_v` are Mathlib's
`Ideal.ramificationIdx` and `Ideal.inertiaDeg` of `𝓂[L_w]` over `𝒪[K_v]`, for the integers `𝒪[·]`
of the valuative relations of the completions. These integers are described by any compatible
valuation (for an adic completion: Mathlib's `Valued.v`); when it is surjective onto `ℤᵐ⁰`, `𝒪[F]`
is a discrete valuation ring whose ideals `𝓂[F] ^ n` are the balls `{x | u x ≤ exp (-n)}`. -/

namespace ValuativeRel

open scoped WithZero

variable {F : Type*} [Field F] [ValuativeRel F]

section Compatible

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (u : Valuation F Γ₀) [u.Compatible]

/-- The integers `𝒪[F]` of a valuative relation are the `u`-integers, for any compatible valuation
`u`. (Not in NSW; standard.) -/
-- blueprint: thm:isUnramified-compare
theorem mem_integer_iff_le_one (x : F) : x ∈ 𝒪[F] ↔ u x ≤ 1 := by
  rw [Valuation.mem_integer_iff, ← (valuation F).vle_one_iff, u.vle_one_iff]

/-- The maximal ideal `𝓂[F]` consists of the integers of `u`-valuation `< 1`, for any compatible
valuation `u`. (Not in NSW; standard.) -/
-- blueprint: thm:isUnramified-compare
theorem mem_maximalIdeal_iff_lt_one (x : 𝒪[F]) : x ∈ 𝓂[F] ↔ u x < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one, ← (valuation F).vlt_one_iff, u.vlt_one_iff]

/-- Divisibility in `𝒪[F]` compares `u`-valuations, for any compatible valuation `u`: `x ∣ y` iff
`u y ≤ u x`. (Not in NSW; standard.) -/
-- blueprint: thm:isUnramified-compare
theorem integer_dvd_iff_le (x y : 𝒪[F]) : x ∣ y ↔ u y ≤ u x := by
  rw [(Valuation.integer.integers (valuation F)).dvd_iff_le]
  exact ValuativeRel.isEquiv (valuation F) u _ _

end Compatible

section WithZeroMulInt

variable {u : Valuation F ℤᵐ⁰} [u.Compatible]

/-- An integer `ϖ` with `u ϖ = exp (-1)` generates `𝓂[F]`, for a compatible `u : Valuation F ℤᵐ⁰`:
an integer `x` lies in `𝓂[F]` iff `u x < 1`, i.e. iff `u x ≤ exp (-1) = u ϖ`, i.e. iff `ϖ ∣ x`.
(Not in NSW; standard.) -/
-- blueprint: thm:isUnramified-compare
theorem maximalIdeal_eq_span_singleton {ϖ : 𝒪[F]} (hϖ : u ϖ = WithZero.exp (-1)) :
    𝓂[F] = Ideal.span {ϖ} := by
  ext x
  rw [mem_maximalIdeal_iff_lt_one u, Ideal.mem_span_singleton, integer_dvd_iff_le u, hϖ,
    ← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add, neg_add_cancel,
    WithZero.exp_zero]

/-- A surjective compatible `u : Valuation F ℤᵐ⁰` takes the value `exp (-1)` on an integer, a
uniformiser of `𝒪[F]`. (Not in NSW; standard.) -/
-- blueprint: thm:isUnramified-compare
theorem exists_valuation_eq_exp_neg_one (hu : Function.Surjective u) :
    ∃ ϖ : 𝒪[F], u ϖ = WithZero.exp (-1) := by
  obtain ⟨π, hπ⟩ := hu (WithZero.exp (-1))
  refine ⟨⟨π, (mem_integer_iff_le_one u π).2 ?_⟩, hπ⟩
  rw [hπ, WithZero.exp_le_one_iff]
  norm_num

/-- For a surjective compatible `u : Valuation F ℤᵐ⁰`, `𝓂[F] ^ n` is the ball
`{x ∈ 𝒪[F] | u x ≤ exp (-n)}`: it is generated by `ϖ ^ n` for a uniformiser `ϖ`
(`maximalIdeal_eq_span_singleton`). (Not in NSW; standard.) -/
-- blueprint: thm:isUnramified-compare
theorem mem_maximalIdeal_pow_iff (hu : Function.Surjective u) {n : ℕ} {x : 𝒪[F]} :
    x ∈ 𝓂[F] ^ n ↔ u x ≤ WithZero.exp (-(n : ℤ)) := by
  obtain ⟨ϖ, hϖ⟩ := exists_valuation_eq_exp_neg_one hu
  rw [maximalIdeal_eq_span_singleton hϖ, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    integer_dvd_iff_le u, SubmonoidClass.coe_pow, map_pow, hϖ, ← WithZero.exp_nsmul, nsmul_eq_mul,
    mul_neg, mul_one]

/-- For a surjective compatible `u : Valuation F ℤᵐ⁰`, `𝒪[F]` is a discrete valuation ring: a
uniformiser `ϖ` is irreducible, `𝓂[F]` being `(ϖ)`, and a nonzero integer `x` is associated to
`ϖ ^ n` for `u x = exp (-n)`. (Not in NSW; standard.) -/
-- blueprint: thm:isUnramified-compare
theorem isDiscreteValuationRing_integer (hu : Function.Surjective u) :
    IsDiscreteValuationRing 𝒪[F] := by
  obtain ⟨ϖ, hϖ⟩ := exists_valuation_eq_exp_neg_one hu
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    exact WithZero.exp_ne_zero (hϖ.symm.trans (by simp))
  refine .ofHasUnitMulPowIrreducibleFactorization ⟨ϖ,
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal ϖ hϖ0
      (maximalIdeal_eq_span_singleton hϖ), fun {x} hx ↦ ?_⟩
  have hx0 : u x ≠ 0 := by simpa using hx
  have hm : 0 ≤ -WithZero.log (u x) := neg_nonneg.2 <|
    (WithZero.log_le_iff_le_exp hx0).2 ((mem_integer_iff_le_one u x).1 x.property)
  have key : u ((ϖ ^ (-WithZero.log (u x)).toNat : 𝒪[F]) : F) = u x := by
    rw [SubmonoidClass.coe_pow, map_pow, hϖ, ← WithZero.exp_nsmul, nsmul_eq_mul,
      Int.toNat_of_nonneg hm, mul_neg_one, neg_neg, WithZero.exp_log hx0]
  exact ⟨_, associated_of_dvd_dvd ((integer_dvd_iff_le u _ _).2 key.ge)
    ((integer_dvd_iff_le u _ _).2 key.le)⟩

/-- **Ramification indices from valuations.** Let `E / F` be a valuative extension of fields whose
valuative relations have surjective compatible valuations `u`, `uE` with values in `ℤᵐ⁰`. If `uE`
restricts to `u ^ n` on `F`, then the ramification index of `𝓂[E]` over `𝒪[F]` is `n`: `𝓂[F]` maps
into `𝓂[E] ^ n`, the ball of radius `exp (-n)` (`mem_maximalIdeal_pow_iff`), and a uniformiser of
`F` does not map into `𝓂[E] ^ (n + 1)`. (Not in NSW; standard.) -/
-- blueprint: thm:isUnramified-compare
theorem ramificationIdx_maximalIdeal_integer_eq (hu : Function.Surjective u) {E : Type*}
    [Field E] [ValuativeRel E] [Algebra F E] [ValuativeExtension F E] {uE : Valuation E ℤᵐ⁰}
    [uE.Compatible] (huE : Function.Surjective uE) {n : ℕ}
    (h : ∀ x, uE (algebraMap F E x) = u x ^ n) :
    (𝓂[E]).ramificationIdx 𝒪[F] = n := by
  have := isDiscreteValuationRing_integer huE
  obtain ⟨ϖ, hϖ⟩ := exists_valuation_eq_exp_neg_one hu
  have hϖm : ϖ ∈ 𝓂[F] := by
    rw [mem_maximalIdeal_iff_lt_one u, hϖ, WithZero.exp_lt_one_iff]
    norm_num
  have hbot : 𝓂[F] ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.mem_bot] at hϖm
    exact WithZero.exp_ne_zero (hϖ.symm.trans (by rw [hϖm]; simp))
  have hmapbot : (𝓂[F]).map (algebraMap 𝒪[F] 𝒪[E]) ≠ ⊥ := fun hb ↦
    hbot ((Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective 𝒪[F] 𝒪[E])).1 hb)
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity 𝓂[F] 𝓂[E] hmapbot]
  refine multiplicity_eq_of_dvd_of_not_dvd (Ideal.dvd_iff_le.2 ?_) fun hdvd ↦ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, mem_maximalIdeal_pow_iff huE, Valuation.HasExtension.val_algebraMap, h]
    have hx := (mem_maximalIdeal_pow_iff hu (n := 1)).1 (by simpa using hx)
    calc u x ^ n ≤ WithZero.exp (-1) ^ n := pow_le_pow_left₀ zero_le (by simpa using hx) n
      _ = WithZero.exp (-(n : ℤ)) := by rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
  · have hle := Ideal.dvd_iff_le.1 hdvd
    have := hle (Ideal.mem_map_of_mem _ hϖm)
    rw [mem_maximalIdeal_pow_iff huE, Valuation.HasExtension.val_algebraMap, h, hϖ,
      ← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul, mul_neg, mul_one, neg_le_neg_iff,
      Nat.cast_le] at this
    omega

end WithZeroMulInt

end ValuativeRel

namespace IsDedekindDomain.HeightOneSpectrum

open ValuativeRel

section adicCompletion

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The ring map `R → 𝒪[K_v]` into the integers of the valuative relation of the completion `K_v`:
the elements of `R` have valuation `≤ 1`. -/
-- blueprint: thm:isUnramified-compare
def toIntegerAdicCompletion : R →+* 𝒪[v.adicCompletion K] :=
  (algebraMap R (v.adicCompletion K)).codRestrict 𝒪[v.adicCompletion K] fun r ↦
    (mem_integer_iff_le_one Valued.v _).2
      ((mem_adicCompletionIntegers R K v).1 (coe_mem_adicCompletionIntegers v r))

/-- `toIntegerAdicCompletion` is the map `R → K_v`. -/
-- blueprint: thm:isUnramified-compare
@[simp]
theorem coe_toIntegerAdicCompletion (r : R) :
    (toIntegerAdicCompletion K v r : v.adicCompletion K) = algebraMap R (v.adicCompletion K) r :=
  rfl

/-- The kernel of `R → 𝒪[K_v] → 𝓀[K_v]` is `v`: `r ∈ R` lies in `𝓂[K_v]` iff its `v`-adic
valuation is `< 1`. (Not in NSW; standard.) -/
-- blueprint: thm:isUnramified-compare
theorem ker_residue_comp_toIntegerAdicCompletion :
    RingHom.ker ((IsLocalRing.residue 𝒪[v.adicCompletion K]).comp
      (toIntegerAdicCompletion K v)) = v.asIdeal := by
  ext r
  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
    mem_maximalIdeal_iff_lt_one Valued.v, coe_toIntegerAdicCompletion,
    valuedAdicCompletion_eq_valuation, valuation_of_algebraMap, intValuation_lt_one_iff_mem]

/-- The map `R → 𝒪[K_v] → 𝓀[K_v]` is surjective: `𝒪[K_v]` has the elements of `𝒪_v`, its maximal
ideal those of the maximal ideal of `𝒪_v` (both: `Valued.v x < 1`), and `R → 𝒪_v → κ(𝒪_v)` is
surjective (`residue_comp_algebraMap_adicCompletionIntegers_surjective`). (Not in NSW;
standard.) -/
-- blueprint: thm:isUnramified-compare
theorem residue_comp_toIntegerAdicCompletion_surjective :
    Function.Surjective ((IsLocalRing.residue 𝒪[v.adicCompletion K]).comp
      (toIntegerAdicCompletion K v)) := by
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  have hx : (x : v.adicCompletion K) ∈ v.adicCompletionIntegers K :=
    (mem_adicCompletionIntegers R K v).2 ((mem_integer_iff_le_one Valued.v _).1 x.property)
  obtain ⟨r, hr⟩ := residue_comp_algebraMap_adicCompletionIntegers_surjective K v
    (IsLocalRing.residue _ ⟨x, hx⟩)
  refine ⟨r, ?_⟩
  rw [RingHom.comp_apply] at hr ⊢
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff] at hr ⊢
  rw [mem_maximalIdeal_iff_lt_one Valued.v]
  exact (Valuation.mem_maximalIdeal_iff (v := Valued.v)).1 hr

/-- The residue field of the integers `𝒪[K_v]` of the valuative relation of `K_v` is `R ⧸ v`: the
map `R → 𝒪[K_v] → 𝓀[K_v]` is surjective with kernel `v` (the analogue of
`residueFieldEquivAdicCompletion` for `𝒪[K_v]`). (Not in NSW; standard.) -/
-- blueprint: thm:isUnramified-compare
def residueFieldEquivIntegerAdicCompletion : R ⧸ v.asIdeal ≃+* 𝓀[v.adicCompletion K] :=
  (Ideal.quotEquivOfEq (ker_residue_comp_toIntegerAdicCompletion K v).symm).trans
    (RingHom.quotientKerEquivOfSurjective (residue_comp_toIntegerAdicCompletion_surjective K v))

/-- `residueFieldEquivIntegerAdicCompletion` sends the class of `r ∈ R` to the residue class of
`r ∈ 𝒪[K_v]`. -/
-- blueprint: thm:isUnramified-compare
@[simp]
theorem residueFieldEquivIntegerAdicCompletion_mk (r : R) :
    residueFieldEquivIntegerAdicCompletion K v (Ideal.Quotient.mk v.asIdeal r) =
      IsLocalRing.residue 𝒪[v.adicCompletion K] (toIntegerAdicCompletion K v r) :=
  rfl

end adicCompletion

section AKLB

variable {A : Type*} (K L : Type*) {B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Field K] [Field L] [Algebra K L]
  [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L] [Algebra B L]
  [IsFractionRing B L] [IsScalarTower A B L] (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
  [w.asIdeal.LiesOver v.asIdeal]

/-- **Completion does not change the ramification index.** For Dedekind `A ⊆ B` with fraction
fields `K ⊆ L` and height-one primes `w ∣ v`, the ramification index of `𝓂[L_w]` over `𝒪[K_v]`
(local-cft's `LocalField.ramificationIdx K_v L_w`, unfolded) is `e(w|v)`: the valuation of `L_w`
restricts to the `e(w|v)`-th power of that of `K_v` (`adicCompletion.valued_liesOver`), and both are
surjective onto `ℤᵐ⁰` (`ValuativeRel.ramificationIdx_maximalIdeal_integer_eq`). (Not in NSW;
bookkeeping. Deviation: stated for any Dedekind `A ⊆ B`.) -/
-- blueprint: thm:isUnramified-compare
theorem ramificationIdx_adicCompletion_eq :
    letI := adicCompletion.algebraOfLiesOver K L v w
    haveI := adicCompletion.valuativeExtension_of_liesOver K L v w
    (𝓂[w.adicCompletion L]).ramificationIdx 𝒪[v.adicCompletion K] =
      w.asIdeal.ramificationIdx A := by
  let := adicCompletion.algebraOfLiesOver K L v w
  have := adicCompletion.valuativeExtension_of_liesOver K L v w
  exact ValuativeRel.ramificationIdx_maximalIdeal_integer_eq (valuedAdicCompletion_surjective K v)
    (valuedAdicCompletion_surjective L w) fun x ↦ (adicCompletion.valued_liesOver K L v w x).symm

/-- **Completion does not change the residue degree.** For Dedekind `A ⊆ B` with fraction fields
`K ⊆ L` and height-one primes `w ∣ v`, the inertia degree of `𝓂[L_w]` over `𝒪[K_v]` (local-cft's
`LocalField.inertiaDeg K_v L_w`, unfolded) is `f(w|v)`: the residue fields of `𝒪[K_v]` and
`𝒪[L_w]` are `A ⧸ v` and `B ⧸ w` (`residueFieldEquivIntegerAdicCompletion`), compatibly with
`K_v → L_w`, which extends `K → L` (`adicCompletion.algebraMap_coe_of_liesOver`). (Not in NSW;
bookkeeping. Deviation: stated for any Dedekind `A ⊆ B`.) -/
-- blueprint: thm:isUnramified-compare
theorem inertiaDeg_adicCompletion_eq :
    letI := adicCompletion.algebraOfLiesOver K L v w
    haveI := adicCompletion.valuativeExtension_of_liesOver K L v w
    (𝓂[w.adicCompletion L]).inertiaDeg 𝒪[v.adicCompletion K] = w.asIdeal.inertiaDeg A := by
  let := adicCompletion.algebraOfLiesOver K L v w
  have := adicCompletion.valuativeExtension_of_liesOver K L v w
  have := v.isMaximal
  have := w.isMaximal
  -- a ring map between fields is local (stated directly: the instance search times out here)
  have : IsLocalHom (algebraMap (v.adicCompletion K) (w.adicCompletion L)) :=
    ⟨fun a ha ↦ isUnit_iff_ne_zero.2 fun h ↦ by simp [h] at ha⟩
  refine (Ideal.inertiaDeg_eq_of_isMaximal 𝓂[v.adicCompletion K] 𝓂[w.adicCompletion L]).trans
    (.trans ?_ (Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal w.asIdeal).symm)
  refine (Algebra.finrank_eq_of_equiv_equiv (residueFieldEquivIntegerAdicCompletion K v)
    (residueFieldEquivIntegerAdicCompletion L w) ?_).symm
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ ?_)
  refine congrArg (Ideal.Quotient.mk 𝓂[w.adicCompletion L]) (Subtype.ext ?_)
  rw [Valuation.HasExtension.val_algebraMap, coe_toIntegerAdicCompletion,
    coe_toIntegerAdicCompletion, algebraMap_adicCompletion, algebraMap_adicCompletion,
    Function.comp_apply, Function.comp_apply, adicCompletion.algebraMap_coe_of_liesOver,
    Equiv.refl_apply, Equiv.refl_apply, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

end AKLB

end IsDedekindDomain.HeightOneSpectrum

namespace IsGlobalField.FinitePlace

variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]

/-- The intrinsic ramification index of a finite place `w ∣ v` is local-cft's ramification index
of `L_w / K_v` (completion does not change `e`):
`HeightOneSpectrum.ramificationIdx_adicCompletion_eq` for the discrete valuation rings `A = v`,
`B = w`, local-cft's `LocalField.ramificationIdx` being by definition Mathlib's
`Ideal.ramificationIdx` of `𝓂[L_w]` over `𝒪[K_v]`; for any field `K`, as the comparison does not
use the local-field structure of the completions. (Not in NSW; bookkeeping. Dependency-change
candidate: the local half belongs in local-cft.) -/
-- blueprint: thm:isUnramified-compare
theorem ramificationIdx_eq_localField [FiniteDimensional K L]
    (w : FinitePlace L) :
    w.ramificationIdx K = LocalField.ramificationIdx (w.comap K).completion w.completion := by
  let := algebraOfLiesOver (w.comap K) w
  exact (HeightOneSpectrum.ramificationIdx_adicCompletion_eq K L (w.comap K).toHeightOneSpectrum
    w.toHeightOneSpectrum).symm

/-- The intrinsic residue degree of a finite place `w ∣ v` is local-cft's inertia degree of
`L_w / K_v` (completion does not change `f`): `HeightOneSpectrum.inertiaDeg_adicCompletion_eq` for
the discrete valuation rings `A = v`, `B = w`; for any field `K`, like
`ramificationIdx_eq_localField`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:isUnramified-compare
theorem inertiaDeg_eq_localField [FiniteDimensional K L] (w : FinitePlace L) :
    w.inertiaDeg K = LocalField.inertiaDeg (w.comap K).completion w.completion := by
  let := algebraOfLiesOver (w.comap K) w
  exact (HeightOneSpectrum.inertiaDeg_adicCompletion_eq K L (w.comap K).toHeightOneSpectrum
    w.toHeightOneSpectrum).symm

/-- `e(w|v) = 1` iff `L_w / K_v` is unramified in the sense of local-cft:
`ramificationIdx_eq_localField` and local-cft's
`LocalField.isUnramified_iff_ramificationIdx_eq_one`, which needs `K_v` and `L_w` to be local
fields (`FinitePlace.instIsNonarchimedeanLocalFieldCompletion`, `L` being a global field by
`IsGlobalField.of_finiteDimensional`). (Not in NSW; bookkeeping.) -/
-- blueprint: thm:isUnramified-compare
theorem isUnramified_completion_iff [IsGlobalField K] [FiniteDimensional K L]
    (w : FinitePlace L) :
    w.ramificationIdx K = 1 ↔ LocalField.IsUnramified (w.comap K).completion w.completion := by
  have := IsGlobalField.of_finiteDimensional K L
  rw [ramificationIdx_eq_localField, LocalField.isUnramified_iff_ramificationIdx_eq_one]

/-- The **Frobenius** `Frob_w ∈ G_w ≤ Gal(L/K)` of a finite place `w` of a Galois extension: the
preimage under `decompositionGroupMulEquivGal` of local-cft's Frobenius of `L_w / K_v` (meaningful
when `w|_K` is unramified in `L`). (NSW, the paragraph before (9.1.3): `Frob_𝔭`.) -/
-- blueprint: thm:frobenius-compare
def frobenius [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) : Gal(L/K) :=
  haveI := isGalois_completion K w
  ((decompositionGroupMulEquivGal K w).symm
    (LocalField.frobenius (w.comap K).completion w.completion) : Gal(L/K))

open ValuativeRel in
/-- For `w|_K` unramified in `L`, `Frob_w` is an arithmetic Frobenius at `w`:
`Frob_w(x) ≡ x^q (mod 𝔪_w)` for every `x ∈ 𝒪_w`, `q = #κ(w|_K)` (the localisation at `𝔪_w` of
`AlgHom.IsArithFrobAt` over the integral closure of `w|_K` in `L`). Local-cft's Frobenius of
`L_w / K_v` is an arithmetic Frobenius at `𝓂[L_w]` (`LocalField.isArithFrobAt_frobenius`) and is
`Frob_w` on `L ⊆ L_w` (`decompositionGroupMulEquivGal_apply`), so the congruence restricts from
`𝒪[L_w]` to `𝒪_w`: `#𝓀[K_v] = q`, the residue field of `𝒪[K_v]` being that of `w|_K`
(`HeightOneSpectrum.residueFieldEquivIntegerAdicCompletion`), and the valuation of `L_w` restricts
to that of `w` on `L`. The hypothesis that `w|_K` is unramified in `L` is not used, hence the binder
name `_h`: local-cft's Frobenius, Mathlib's `arithFrobAt` of `L_w / K_v` (a choice), satisfies the
congruence at every finite place; at unramified places it is unique, which makes `Frob_w`
canonical (`NumberField.arithFrobAt_eq_frobenius`). (NSW, the paragraph before (9.1.3):
`Frob_𝔭`.) -/
-- blueprint: thm:frobenius-compare
theorem isArithFrobAt_frobenius [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (w : FinitePlace L) (_h : (w.comap K).IsUnramifiedIn L) :
    ∀ x ∈ w.val, w.val.valuation
      (frobenius K w x - x ^ Nat.card (IsLocalRing.ResidueField (w.comap K).val)) < 1 := by
  intro x hx
  have := isGalois_completion K w
  set q := Nat.card (IsLocalRing.ResidueField (w.comap K).val)
  -- local-cft's Frobenius of `L_w / K_v` is `Frob_w` on `L ⊆ L_w`
  have hσ : LocalField.frobenius (w.comap K).completion w.completion
      (algebraMap L w.completion x) = algebraMap L w.completion (frobenius K w x) := by
    have := decompositionGroupMulEquivGal_apply K w
      ((decompositionGroupMulEquivGal K w).symm
        (LocalField.frobenius (w.comap K).completion w.completion)) x
    rwa [MulEquiv.apply_symm_apply] at this
  -- the congruence modulo `𝓂[L_w]` at `x ∈ 𝒪[L_w]`, with `#𝓀[K_v] = q`
  have hxw : algebraMap L w.completion x ∈ 𝒪[w.completion] :=
    (mem_integer_iff_le_one Valued.v _).2 ((w.algebraMap_mem_integers_iff x).2 hx)
  have hfrob := LocalField.isArithFrobAt_frobenius (w.comap K).completion w.completion
    ⟨algebraMap L w.completion x, hxw⟩
  rw [← Ideal.over_def 𝓂[w.completion] 𝓂[(w.comap K).completion],
    mem_maximalIdeal_iff_lt_one Valued.v] at hfrob
  have hq : Nat.card (𝒪[(w.comap K).completion] ⧸ 𝓂[(w.comap K).completion]) = q :=
    (Nat.card_congr (HeightOneSpectrum.residueFieldEquivIntegerAdicCompletion K
      (w.comap K).toHeightOneSpectrum).toEquiv).symm
  have hlt : Valued.v (algebraMap L w.completion (frobenius K w x - x ^ q)) < 1 := by
    rw [map_sub, map_pow, ← hσ, ← hq]
    exact hfrob
  -- the valuation of `L_w` restricts to the valuation of `w` on `L`
  have hval : Valued.v (algebraMap L w.completion (frobenius K w x - x ^ q)) =
      w.toHeightOneSpectrum.valuation L (frobenius K w x - x ^ q) :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ _
  rw [hval] at hlt
  exact (IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv w.val).lt_one_iff_lt_one.1 hlt

end IsGlobalField.FinitePlace

/-! ### Almost all places are unramified

For a Dedekind domain `A` with fraction field `K`, the localisations `A_v` that ramify in a finite
separable `L / K` lie under the prime divisors of the different ideal of the integral closure of
`A` in `L`; the finite places of a global field are such localisations of one Dedekind domain
(number fields) or of two (function fields). -/

namespace IsDedekindDomain.HeightOneSpectrum

section toFinitePlace

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Algebra.IsIntegral A B] (K L : Type) [Field K] [Field L] [Algebra K L]
  [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L] [Algebra B L]
  [IsFractionRing B L] [IsScalarTower A B L] [Algebra.IsAlgebraic K L]

/-- For Dedekind `A ⊆ B`, `B` integral over `A`, with fraction fields `K ⊆ L`, Mathlib's
`Ideal.ramificationIdx` of a height-one prime `P` of `B` over `A` is the intrinsic ramification
index of the finite place `w = B_P` of `L` over `w|_K`. Both are read off the valuation of `P` on
`K` (Mathlib's `HeightOneSpectrum.valuation_liesOver`): it is `v_𝔭 ^ e(P|𝔭)` for `𝔭 = P ∩ A`, and
`v_{w|_K} ^ e(w|w|_K)` for the discrete valuation rings `w|_K ⊆ w`
(`valuation_toHeightOneSpectrum_toFinitePlace`: `w` has the valuation of `P`). So `v_𝔭` and
`v_{w|_K}` are equivalent, hence equal (`Valuation.IsEquiv.eq_of_surjective`), and the exponents
agree at an element of valuation `exp (-1)`. (Not in NSW; bookkeeping. The Dedekind form of
`NumberField.ramificationIdx_toFinitePlace`.) -/
-- blueprint: thm:isUnramified-compare
theorem ramificationIdx_toFinitePlace [Module.IsTorsionFree A B] (P : HeightOneSpectrum B) :
    P.asIdeal.ramificationIdx A = (P.toFinitePlace L).ramificationIdx K := by
  set w := P.toFinitePlace L
  set v := w.comap K
  let := IsGlobalField.FinitePlace.algebraOfLiesOver v w
  -- `P ∣ 𝔭 := P ∩ A` and `w ∣ v` both restrict the valuation of `P` to a power of a valuation of
  -- `K`
  have : P.asIdeal.LiesOver (P.under A).asIdeal := ⟨rfl⟩
  have h₁ := valuation_liesOver (K := K) L (P.under A) P
  have h₂ := valuation_liesOver (K := K) L v.toHeightOneSpectrum w.toHeightOneSpectrum
  rw [valuation_toHeightOneSpectrum_toFinitePlace] at h₂
  have he₁ := (Ideal.ramificationIdx_pos_of_isDedekindDomain' P.asIdeal (P.under A).ne_bot).ne'
  have he₂ := (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.toHeightOneSpectrum.asIdeal
    v.toHeightOneSpectrum.ne_bot).ne'
  -- so the two valuations of `K` are equivalent, hence equal
  have heq : (P.under A).valuation K = v.toHeightOneSpectrum.valuation K := by
    refine Valuation.IsEquiv.eq_of_surjective (fun x y ↦ ?_) (valuation_surjective K _)
      (valuation_surjective K _)
    rw [← pow_le_pow_iff_left₀ zero_le zero_le he₁, h₁, h₁, ← h₂, ← h₂,
      pow_le_pow_iff_left₀ zero_le zero_le he₂]
  -- compare the exponents at an element of valuation `exp (-1)`
  obtain ⟨π, hπ⟩ := valuation_surjective K (P.under A) (WithZero.exp (-1))
  have h := (h₁ π).trans (h₂ π).symm
  rw [← heq, hπ, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_inj, smul_neg,
    smul_neg, neg_inj, nsmul_one, nsmul_one, Nat.cast_inj] at h
  exact h

/-- For Dedekind `A ⊆ B`, `B` integral over `A`, with fraction fields `K ⊆ L` and `L / K`
algebraic, the finite place `B_P` of `L` at a height-one prime `P` of `B` restricts to the finite
place `A_𝔭` of `K` at `𝔭 = P ∩ A`: `A_𝔭 ⊆ B_P ∩ K`, as `A ⊆ B` and the elements of `A ∖ 𝔭` are
units of `B_P`, and the discrete valuation ring `A_𝔭` has no valuation overring other than itself
and `K` (`ValuationSubring.eq_of_le_of_ne_top`), while `B_P ∩ K ≠ K`. (Not in NSW;
bookkeeping.) -/
-- blueprint: thm:almost-all-unramified
theorem comap_toFinitePlace (P : HeightOneSpectrum B) :
    (P.toFinitePlace L).comap K = (P.under A).toFinitePlace K := by
  refine Subtype.ext ((ValuationSubring.eq_of_le_of_ne_top _
    (valuationSubringAtPrime_le _ (fun a ↦ ?_) fun s hs ↦ ?_) ?_).symm :
      (P.valuationSubringAtPrime L).comap (algebraMap K L) = (P.under A).valuationSubringAtPrime K)
  · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A B L]
    exact P.algebraMap_mem_valuationSubringAtPrime _
  · rw [ValuationSubring.mem_comap, map_inv₀, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A B L]
    exact P.inv_algebraMap_mem_valuationSubringAtPrime hs
  · exact ValuationSubring.comap_algebraMap_ne_top
      (toFinitePlace L P).val.ne_top_of_isDiscreteValuationRing

end toFinitePlace

section AKLB

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.IsTorsionFree A B] (K L : Type*) [Field K] [Field L] [Algebra K L]
  [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L] [Algebra B L]
  [IsFractionRing B L] [IsScalarTower A B L]

/-- **Almost all primes are unramified.** For a finite extension `B / A` of Dedekind domains
whose fraction fields `L / K` are separable, only finitely many height-one primes of `B` are
ramified over `A`: they are the prime divisors of the different ideal `𝔇_{B/A}` (Mathlib's
`dvd_differentIdeal_iff`), which is nonzero (`differentIdeal_ne_bot`; the separability is
transported from `L / K` to the fraction rings of `A` and `B`). (NSW VIII §1, implicit; standard.
Deviation: the different ideal in place of NSW's discriminant, which is its norm.) -/
-- blueprint: thm:almost-all-unramified
theorem finite_setOf_not_isUnramifiedAt [Module.Finite A B] [Algebra.IsSeparable K L] :
    {P : HeightOneSpectrum B | ¬ Algebra.IsUnramifiedAt A P.asIdeal}.Finite := by
  -- the separability of `L / K`, for the fraction rings of `A` and `B`
  let := FractionRing.liftAlgebra A (FractionRing B)
  have : Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
    have H : RingHom.comp (algebraMap (FractionRing A) (FractionRing B))
        ↑(FractionRing.algEquiv A K).symm.toRingEquiv =
          RingHom.comp ↑(FractionRing.algEquiv B L).symm.toRingEquiv (algebraMap K L) := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors A)
      ext
      simp only [RingHom.coe_comp, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, Function.comp_apply,
        AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
      rw [IsScalarTower.algebraMap_apply A B L, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
    exact Algebra.IsSeparable.of_equiv_equiv _ _ H
  exact (Ideal.finite_factors differentIdeal_ne_bot).subset fun P hP ↦ dvd_differentIdeal_iff.2 hP

end AKLB

/-- **Almost all places are unramified** (Dedekind form). For a Dedekind domain `A` with fraction
field `K` and `L / K` finite separable, only finitely many height-one primes `v` of `A` have a
finite place `w` of `L` over the place `A_v` with `e(w|v) ≠ 1`. Let `B` be the integral closure of
`A` in `L`, a Dedekind domain finite over `A`. A place `w` over `A_v` contains `A`, hence `B`
(valuation rings are integrally closed), so it is the localisation `B_P` at `P = 𝔪_w ∩ B`
(`exists_toFinitePlace_eq`), and `P ∩ A = v` (`comap_toFinitePlace`); `e(P|v) = e(w|v) ≠ 1`
(`ramificationIdx_toFinitePlace`), so `P` is ramified over `A` (Mathlib's
`Ideal.ramificationIdx_eq_one`), and finitely many `P` are (`finite_setOf_not_isUnramifiedAt`).
(NSW VIII §1, implicit; standard.) -/
-- blueprint: thm:almost-all-unramified
theorem finite_setOf_not_isUnramifiedIn_toFinitePlace {A : Type*} [CommRing A]
    [IsDedekindDomain A] (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra A K]
    [IsFractionRing A K] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    {v : HeightOneSpectrum A | ¬ (v.toFinitePlace K).IsUnramifiedIn L}.Finite := by
  -- the integral closure `B` of `A` in `L`: a Dedekind domain, finite over `A`
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := .of_algebraMap_eq fun _ ↦ rfl
  let B := integralClosure A L
  have : IsDedekindDomain B := integralClosure.isDedekindDomain A K L
  have : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  have : Module.Finite A B := IsIntegralClosure.finite A K L B
  have : Module.IsTorsionFree A L := Module.isTorsionFree_iff_algebraMap_injective.2
    ((algebraMap K L).injective.comp (IsFractionRing.injective A K))
  have : Module.IsTorsionFree A B := IsIntegralClosure.isTorsionFree A L
  refine ((finite_setOf_not_isUnramifiedAt (A := A) (B := B) K L).image (under A)).subset
    fun v hv ↦ ?_
  obtain ⟨w, hw, he⟩ := not_forall₂.1 hv
  -- `w` contains `A`, hence `B`, so it is the localisation of `B` at a height-one prime `P`
  have hA (a : A) : algebraMap A L a ∈ w.val :=
    (hw ▸ algebraMap_mem_toFinitePlace K v a : algebraMap A K a ∈ (w.comap K).val)
  obtain ⟨P, rfl⟩ := exists_toFinitePlace_eq (R := B) w fun b ↦
    w.val.mem_of_isIntegral hA b.property
  -- `P` lies over `v`, and it is ramified over `A`: `e(P|v) = e(w|v) ≠ 1`
  obtain rfl : P.under A = v :=
    toFinitePlace_injective K ((comap_toFinitePlace K L P).symm.trans hw)
  refine ⟨P, fun h ↦ he ?_, rfl⟩
  rw [← ramificationIdx_toFinitePlace (A := A) K L P]
  exact Ideal.ramificationIdx_eq_one P.asIdeal A

end IsDedekindDomain.HeightOneSpectrum

namespace IsGlobalField.FinitePlace

variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]

/-- **Almost all places are unramified**: for `L / K` finite separable, only finitely many finite
places of `K` ramify in `L`. (NSW VIII §1, used in (8.1.2).) Every finite place of `K` is the
localisation `A_v` of a Dedekind domain `A` with fraction field `K` at a height-one prime: of `𝓞 K`
for a number field (`NumberField.finitePlaceEquiv`), of the ring of integers or the ring of
integers at infinity of a separable presentation of `K` over `𝔽_p(t)` for a function field
(`exists_isSeparable_functionField`, `FunctionField.finitePlaceEquiv`); and for each such `A` only
finitely many `A_v` ramify in `L`
(`HeightOneSpectrum.finite_setOf_not_isUnramifiedIn_toFinitePlace`). Deviation: the different
ideal in place of NSW's discriminant, uniformly for number fields and function fields. -/
-- blueprint: thm:almost-all-unramified
theorem finite_setOf_not_isUnramifiedIn [IsGlobalField K] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] : {v : FinitePlace K | ¬ v.IsUnramifiedIn L}.Finite := by
  obtain _ | ⟨p, _, alg, hfin⟩ := IsGlobalField.out (K := K)
  · -- number fields: the finite places are the `(𝓞 K)_v`
    refine ((HeightOneSpectrum.finite_setOf_not_isUnramifiedIn_toFinitePlace (A := 𝓞 K) K
      L).image (HeightOneSpectrum.toFinitePlace K)).subset fun w hw ↦ ?_
    obtain ⟨v, rfl⟩ := (NumberField.finitePlaceEquiv K).surjective w
    exact ⟨v, hw, rfl⟩
  -- function fields: the finite places are the localisations of the two rings of integers
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) K).injective p
  clear hfin alg
  obtain ⟨_, _, _⟩ := exists_isSeparable_functionField K p
  let : Algebra (Polynomial (ZMod p)) K :=
    ((algebraMap (RatFunc (ZMod p)) K).comp (algebraMap (Polynomial (ZMod p)) _)).toAlgebra
  have : IsScalarTower (Polynomial (ZMod p)) (RatFunc (ZMod p)) K :=
    .of_algebraMap_eq fun _ ↦ rfl
  classical
  refine (((HeightOneSpectrum.finite_setOf_not_isUnramifiedIn_toFinitePlace
      (A := FunctionField.ringOfIntegers (ZMod p) K) K L).image
        (HeightOneSpectrum.toFinitePlace K)).union
    ((HeightOneSpectrum.finite_setOf_not_isUnramifiedIn_toFinitePlace
      (A := FunctionField.ringOfIntegersAtInfinity (ZMod p) K) K L).image
        (HeightOneSpectrum.toFinitePlace K))).subset fun w hw ↦ ?_
  obtain ⟨v | v, rfl⟩ := (FunctionField.finitePlaceEquiv (ZMod p) K).surjective w
  · exact .inl ⟨v, hw, rfl⟩
  · exact .inr ⟨v, hw, rfl⟩

end IsGlobalField.FinitePlace

namespace NumberField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- For number fields, Mathlib's `Ideal.ramificationIdx` of a prime `𝔓` of `𝓞 L` over `𝓞 K` is the
intrinsic ramification index of the corresponding finite place `w = (𝓞 L)_𝔓`: the Dedekind form
`HeightOneSpectrum.ramificationIdx_toFinitePlace` for `𝓞 K ⊆ 𝓞 L`, both indices being read off the
valuation of `𝔓` on `K`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:isUnramified-compare
theorem ramificationIdx_toFinitePlace [NumberField K] [NumberField L] [FiniteDimensional K L]
    (P : HeightOneSpectrum (𝓞 L)) :
    P.asIdeal.ramificationIdx (𝓞 K) = (P.toFinitePlace L).ramificationIdx K :=
  HeightOneSpectrum.ramificationIdx_toFinitePlace K L P

/-- For number fields and `L / K` Galois, if a prime `𝔓` of `𝓞 L` is unramified over `𝓞 K`, then
the finite place `w|_K` under `w = (𝓞 L)_𝔓` is unramified in `L`. A place `w' ∣ w|_K` of `L`
contains `𝓞 L`, so it is `(𝓞 L)_𝔔` for a prime `𝔔` of `𝓞 L`
(`HeightOneSpectrum.exists_toFinitePlace_eq`), lying over `𝔭 = 𝔓 ∩ 𝓞 K` because
`w'|_K = w|_K` (`HeightOneSpectrum.comap_toFinitePlace`); the primes over `𝔭` are conjugate under
`Gal(L/K)`, so `e(w'|w|_K) = e(𝔔|𝔭) = e(𝔓|𝔭) = 1` (`ramificationIdx_toFinitePlace`, Mathlib's
`Ideal.ramificationIdx_eq_of_isGaloisGroup` and `Ideal.ramificationIdx_eq_one`). (NSW VIII §1,
implicit; standard.) -/
-- blueprint: thm:frobenius-compare
theorem isUnramifiedIn_comap_toFinitePlace [NumberField K] [NumberField L]
    [FiniteDimensional K L] [IsGalois K L] (P : HeightOneSpectrum (𝓞 L))
    (h : Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal) :
    ((P.toFinitePlace L).comap K).IsUnramifiedIn L := by
  intro w' hw'
  -- `w'` contains `𝓞 L`, so it is the localisation at a prime `𝔔` of `𝓞 L`, over `𝔓 ∩ 𝓞 K`
  obtain ⟨Q, rfl⟩ := HeightOneSpectrum.exists_toFinitePlace_eq w'
    (RingOfIntegers.algebraMap_mem_valuationSubring w'.val)
  have hQP : Q.under (𝓞 K) = P.under (𝓞 K) :=
    HeightOneSpectrum.toFinitePlace_injective K
      ((HeightOneSpectrum.comap_toFinitePlace K L Q).symm.trans
        (hw'.trans (HeightOneSpectrum.comap_toFinitePlace K L P)))
  have : Q.asIdeal.LiesOver (P.under (𝓞 K)).asIdeal :=
    ⟨congrArg HeightOneSpectrum.asIdeal hQP.symm⟩
  have : P.asIdeal.LiesOver (P.under (𝓞 K)).asIdeal := ⟨rfl⟩
  -- conjugate primes have the same ramification index
  rw [← ramificationIdx_toFinitePlace, Ideal.ramificationIdx_eq_of_isGaloisGroup
    (P.under (𝓞 K)).asIdeal Q.asIdeal P.asIdeal Gal(L/K)]
  exact Ideal.ramificationIdx_eq_one P.asIdeal (𝓞 K)

/-- For number fields and `𝔓` unramified over `𝓞 K`, Mathlib's `arithFrobAt (𝓞 K) Gal(L/K) 𝔓` is
the Frobenius `IsGlobalField.FinitePlace.frobenius` of the corresponding finite place. The place
`w|_K` under `w = (𝓞 L)_𝔓` is unramified in `L` (`isUnramifiedIn_comap_toFinitePlace`), so
`Frob_w` is an arithmetic Frobenius at `w` (`IsGlobalField.FinitePlace.isArithFrobAt_frobenius`),
hence at `𝔓`: `𝓞 L ⊆ w`, an element of `𝓞 L` lies in `𝔓` iff its `w`-valuation is `< 1`
(`HeightOneSpectrum.algebraMap_mem_nonunits_valuationSubringAtPrime_iff`), and the residue field
of `w|_K = (𝓞 K)_𝔭` is `𝓞 K ⧸ 𝔭`, `𝔭 = 𝔓 ∩ 𝓞 K`. An arithmetic Frobenius at an unramified
prime is unique (Mathlib's `AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt`; `𝓞 L` is noetherian), and
`Gal(L/K)` acts faithfully on `𝓞 L`. (NSW, the paragraph before (9.1.3).) -/
-- blueprint: thm:frobenius-compare
theorem arithFrobAt_eq_frobenius [NumberField K] [NumberField L] [FiniteDimensional K L]
    [IsGalois K L] (P : HeightOneSpectrum (𝓞 L)) (h : Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal) :
    arithFrobAt (𝓞 K) Gal(L/K) P.asIdeal = (P.toFinitePlace L).frobenius K := by
  -- `Frob_w` is an arithmetic Frobenius at `𝔓`
  have hfrob : IsArithFrobAt (𝓞 K) ((P.toFinitePlace L).frobenius K) P.asIdeal := by
    intro x
    have hx := IsGlobalField.FinitePlace.isArithFrobAt_frobenius K (P.toFinitePlace L)
      (isUnramifiedIn_comap_toFinitePlace P h) (x : L)
      (HeightOneSpectrum.algebraMap_mem_toFinitePlace L P x)
    have hq : Nat.card (IsLocalRing.ResidueField ((P.toFinitePlace L).comap K).val) =
        Nat.card (𝓞 K ⧸ P.asIdeal.under (𝓞 K)) := by
      rw [HeightOneSpectrum.comap_toFinitePlace (A := 𝓞 K) K L P,
        HeightOneSpectrum.coe_toFinitePlace]
      exact Nat.card_congr (IsLocalization.AtPrime.equivQuotMaximalIdeal (P.under (𝓞 K)).asIdeal
        ((P.under (𝓞 K)).valuationSubringAtPrime K)).toEquiv.symm
    rw [hq] at hx
    rw [← HeightOneSpectrum.algebraMap_mem_nonunits_valuationSubringAtPrime_iff (K := L),
      ValuationSubring.mem_nonunits_iff, map_sub, map_pow]
    exact hx
  -- the Frobenius at an unramified prime is unique, and `Gal(L/K)` acts faithfully on `𝓞 L`
  have := IsGaloisGroup.faithful (G := Gal(L/K)) (A := 𝓞 K) (B := 𝓞 L)
  exact MulSemiringAction.toAlgHom_injective _ _
    ((IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) P.asIdeal).eq_of_isUnramifiedAt hfrob
      P.asIdeal.primeCompl_le_nonZeroDivisors)

namespace InfinitePlace

instance liesOver_comap (w : InfinitePlace L) : w.val.LiesOver (w.comap (algebraMap K L)).val :=
  ⟨rfl⟩

end InfinitePlace

end NumberField

namespace WithAbs

variable {K L : Type*} [Field K] [Field L] {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ}

/-- A ring isomorphism `f : K ≃+* L` with `w (f x) = v x` is an isometry
`WithAbs v ≃+* WithAbs w`. -/
-- blueprint: thm:arch-galois
theorem isometry_congr (f : K ≃+* L) (hf : ∀ x, w (f x) = v x) : Isometry (congr v w f) :=
  AddMonoidHomClass.isometry_of_norm _ fun x ↦ by simp [norm_eq_apply_ofAbs, hf]

end WithAbs

namespace AbsoluteValue.Completion

variable {J K L : Type*} [Field J] [Field K] [Field L] {u : AbsoluteValue J ℝ}
  {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ}

/-- A ring isomorphism `f : K ≃+* L` carrying `w` to `v` (`w (f x) = v x`) extends to a ring
isomorphism `v.Completion ≃+* w.Completion` of the completions: the completion of the isometry
`WithAbs.congr v w f`, transported along `AbsoluteValue.Completion.equiv`. -/
-- blueprint: thm:arch-galois
def congr (f : K ≃+* L) (hf : ∀ x, w (f x) = v x) : v.Completion ≃+* w.Completion :=
  ((equiv v).trans (UniformSpace.Completion.mapRingEquiv (WithAbs.congr v w f)
    (WithAbs.isometry_congr f hf).continuous
    (WithAbs.isometry_congr f.symm fun x ↦ by
      rw [← hf, RingEquiv.apply_symm_apply]).continuous)).trans (equiv w).symm

/-- `congr f hf` is the completion `UniformSpace.Completion.map` of `WithAbs.congr v w f`. -/
-- blueprint: thm:arch-galois
theorem coe_congr (f : K ≃+* L) (hf : ∀ x, w (f x) = v x) :
    ⇑(congr f hf) = ofCompletion ∘ UniformSpace.Completion.map (WithAbs.congr v w f) ∘
      toCompletion := by
  ext x
  simp only [congr, RingEquiv.coe_trans, Function.comp_apply, equiv_apply, equiv_symm_apply]
  exact congrArg ofCompletion (UniformSpace.Completion.mapRingEquiv_apply _ _ _ _)

/-- `congr f hf` extends `f`. -/
-- blueprint: thm:arch-galois
@[simp]
theorem congr_coe (f : K ≃+* L) (hf : ∀ x, w (f x) = v x) (x : WithAbs v) :
    congr f hf x = (WithAbs.congr v w f x : w.Completion) := by
  rw [coe_congr, Function.comp_apply, Function.comp_apply, toCompletion_coe,
    UniformSpace.Completion.map_coe (WithAbs.isometry_congr f hf).uniformContinuous,
    ofCompletion_coe]

/-- `congr f hf` is an isometry. -/
-- blueprint: thm:arch-galois
theorem isometry_congr (f : K ≃+* L) (hf : ∀ x, w (f x) = v x) : Isometry (congr f hf) := by
  rw [coe_congr]
  exact (isometry_ofCompletion w).comp <|
    (WithAbs.isometry_congr f hf).completion_map.comp (isometry_toCompletion v)

/-- `congr f hf` is continuous. -/
-- blueprint: thm:arch-galois
theorem continuous_congr (f : K ≃+* L) (hf : ∀ x, w (f x) = v x) : Continuous (congr f hf) :=
  (isometry_congr f hf).continuous

/-- The extension of the identity is the identity. -/
-- blueprint: thm:arch-galois
@[simp]
theorem congr_refl : congr (RingEquiv.refl K) (fun _ ↦ rfl) = RingEquiv.refl v.Completion :=
  RingEquiv.ext <| congrFun <| ext (continuous_congr _ _) continuous_id fun a ↦ congr_coe _ _ a

/-- The extension of a composite is the composite of the extensions. -/
-- blueprint: thm:arch-galois
theorem congr_trans (f : J ≃+* K) (hf : ∀ x, v (f x) = u x) (g : K ≃+* L)
    (hg : ∀ x, w (g x) = v x) :
    (congr f hf).trans (congr g hg) =
      congr (f.trans g) fun x ↦ by rw [RingEquiv.trans_apply, hg, hf] :=
  RingEquiv.ext <| congrFun <| ext ((continuous_congr g hg).comp (continuous_congr f hf))
    (continuous_congr _ _) fun a ↦ by
      rw [RingEquiv.coe_trans, Function.comp_apply, congr_coe, congr_coe, congr_coe]
      rfl

end AbsoluteValue.Completion

namespace NumberField.InfinitePlace

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- An element `σ` of the decomposition group `G_w` of an infinite place preserves `w`:
`w (σ x) = w x`. -/
-- blueprint: thm:arch-galois
theorem apply_eq_of_mem_stabilizer {w : InfinitePlace L} {σ : Gal(L/K)}
    (hσ : σ ∈ MulAction.stabilizer Gal(L/K) w) (x : L) : w (σ x) = w x :=
  calc w (σ x) = (σ • w) (σ x) := by rw [MulAction.mem_stabilizer_iff.mp hσ]
    _ = w x := by rw [smul_apply, AlgEquiv.symm_apply_apply]

/-- At an infinite place `w ∣ v`, `L_w` is finite-dimensional over `K_v` (of dimension `1` or `2`,
by Mathlib's `mult_mul_finrank`: `mult v · [L_w : K_v] = mult w`). -/
-- blueprint: thm:arch-galois
theorem finiteDimensional_completion (w : InfinitePlace L) :
    letI := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    FiniteDimensional (w.comap (algebraMap K L)).Completion w.Completion := by
  let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
  refine .of_finrank_pos (Nat.pos_of_ne_zero fun h ↦ (mult_pos (w := w)).ne' ?_)
  rw [← mult_mul_finrank (w.comap (algebraMap K L)) w, h, mul_zero]

variable (K) in
/-- For `L / K` Galois and an infinite place `w ∣ v`, the continuous extension `σ ↦ σ̂` of the
elements of `G_w` to `L_w`, a homomorphism `G_w →* Gal(L_w / K_v)`: `σ` preserves `w`
(`apply_eq_of_mem_stabilizer`), hence extends to `L_w` (`AbsoluteValue.Completion.congr`), and
`σ̂` is `K_v`-linear because it fixes `K`, which is dense in `K_v`. (NSW VIII §1.) -/
-- blueprint: thm:arch-galois
def extendDecompositionGroup (w : InfinitePlace L) :
    letI := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    MulAction.stabilizer Gal(L/K) w →* Gal(w.Completion/(w.comap (algebraMap K L)).Completion) :=
  letI := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
  { toFun σ := AlgEquiv.ofCommutes
      (AbsoluteValue.Completion.congr (σ : Gal(L/K)).toRingEquiv
        (apply_eq_of_mem_stabilizer σ.property)) fun x ↦ by
      rw [AbsoluteValue.Completion.algebraMap_apply_of_liesOver]
      refine congrFun (AbsoluteValue.Completion.ext
        (f := fun x ↦ AbsoluteValue.Completion.congr _ _ (AbsoluteValue.Completion.map _ _ x))
        ((AbsoluteValue.Completion.continuous_congr _ _).comp
          (AbsoluteValue.Completion.continuous_map _ _))
        (AbsoluteValue.Completion.continuous_map _ _) fun a ↦ ?_) x
      simp
    map_one' := AlgEquiv.ext fun x ↦ congr($(AbsoluteValue.Completion.congr_refl) x)
    map_mul' σ τ := AlgEquiv.ext fun x ↦
      congr($(AbsoluteValue.Completion.congr_trans _ (apply_eq_of_mem_stabilizer τ.property) _
        (apply_eq_of_mem_stabilizer σ.property)) x).symm }

/-- `σ̂` extends `σ`: `σ̂(x) = σ(x)` for `x ∈ L ⊆ L_w`. -/
-- blueprint: thm:arch-galois
theorem extendDecompositionGroup_algebraMap (w : InfinitePlace L)
    (σ : MulAction.stabilizer Gal(L/K) w) (x : L) :
    extendDecompositionGroup K w σ (algebraMap L w.Completion x) =
      algebraMap L w.Completion ((σ : Gal(L/K)) x) := by
  simp [extendDecompositionGroup, AbsoluteValue.Completion.algebraMap_def,
    WithAbs.algebraMap_right_apply]

/-- `σ ↦ σ̂` is injective, `L → L_w` being injective. -/
-- blueprint: thm:arch-galois
theorem extendDecompositionGroup_injective (w : InfinitePlace L) :
    Function.Injective (extendDecompositionGroup K w) := fun σ τ h ↦ by
  ext x
  have := congr($h (algebraMap L w.Completion x))
  rw [extendDecompositionGroup_algebraMap, extendDecompositionGroup_algebraMap] at this
  exact (algebraMap L w.Completion).injective this

variable (K) in
/-- `#G_w = [L_w : K_v]` at an infinite place `w ∣ v` of a Galois extension: both are `1` if `w` is
unramified over `K` and `2` otherwise (Mathlib's `card_stabilizer`, `IsUnramified.finrank_eq_one`,
`IsRamified.finrank_eq_two`). (NSW VIII §1.) -/
-- blueprint: thm:arch-galois
theorem card_stabilizer_eq_finrank [IsGalois K L] (w : InfinitePlace L) :
    letI := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    Nat.card (MulAction.stabilizer Gal(L/K) w) =
      Module.finrank (w.comap (algebraMap K L)).Completion w.Completion := by
  let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
  rw [card_stabilizer]
  split_ifs with h
  · exact (h.finrank_eq_one _).symm
  · exact (IsRamified.finrank_eq_two _ h).symm

/-- `σ ↦ σ̂` is bijective: it is injective, and `#Gal(L_w / K_v) ≤ [L_w : K_v] = #G_w`. -/
-- blueprint: thm:arch-galois
theorem bijective_extendDecompositionGroup [IsGalois K L] (w : InfinitePlace L) :
    Function.Bijective (extendDecompositionGroup K w) := by
  let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
  have := finiteDimensional_completion (K := K) w
  refine (extendDecompositionGroup_injective w).bijective_of_nat_card_le ?_
  rw [card_stabilizer_eq_finrank, Nat.card_eq_fintype_card]
  exact AlgEquiv.card_le

/-- For `L / K` Galois and an infinite place `w ∣ v`, `L_w / K_v` is Galois (of degree `1` or `2`):
`#Gal(L_w / K_v) = #G_w = [L_w : K_v]`. (NSW VIII §1.) -/
-- blueprint: thm:arch-galois
theorem isGalois_completion [FiniteDimensional K L] [IsGalois K L] (w : InfinitePlace L) :
    letI := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    IsGalois (w.comap (algebraMap K L)).Completion w.Completion := by
  let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
  have := finiteDimensional_completion (K := K) w
  refine IsGalois.of_card_aut_eq_finrank _ _ ?_
  rw [← card_stabilizer_eq_finrank]
  exact (Nat.card_congr (Equiv.ofBijective _ (bijective_extendDecompositionGroup w))).symm

/-- For `L / K` Galois and an infinite place `w ∣ v`, `G_w ≅ Gal(L_w / K_v)` (groups of order `1` or
`2`, so the isomorphism is unique; it is compatible with `L ⊆ L_w`,
`decompositionGroupMulEquivGal_apply`): the continuous extension `σ ↦ σ̂`
(`extendDecompositionGroup`), whose inverse is restriction to `L`. (NSW VIII §1.) -/
-- blueprint: thm:arch-galois
def decompositionGroupMulEquivGal [FiniteDimensional K L] [IsGalois K L] (w : InfinitePlace L) :
    letI := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    MulAction.stabilizer Gal(L/K) w ≃* Gal(w.Completion/(w.comap (algebraMap K L)).Completion) :=
  MulEquiv.ofBijective (extendDecompositionGroup K w) (bijective_extendDecompositionGroup w)

/-- The characterisation of `decompositionGroupMulEquivGal`: `σ̂(x) = σ(x)` for `x ∈ L ⊆ L_w`. -/
-- blueprint: thm:arch-galois
theorem decompositionGroupMulEquivGal_apply [FiniteDimensional K L] [IsGalois K L]
    (w : InfinitePlace L) (σ : MulAction.stabilizer Gal(L/K) w) (x : L) :
    decompositionGroupMulEquivGal w σ (algebraMap L w.Completion x) =
      algebraMap L w.Completion ((σ : Gal(L/K)) x) :=
  extendDecompositionGroup_algebraMap w σ x

end NumberField.InfinitePlace

namespace IsGlobalField.Place

variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]

/-- For `L / K` finite Galois and a place `w` of `L` over `v`, `L_w / K_v` is Galois: after
substituting `v := w|_K`, `FinitePlace.isGalois_completion` at finite places and
`NumberField.InfinitePlace.isGalois_completion` at infinite places. (NSW VIII §1. Deviation: for
any field `K`, as neither needs a global-field hypothesis.) -/
-- blueprint: thm:decomposition-equiv-local-galois
instance isGalois_completion [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (w : Place L) [w.LiesOver v] : IsGalois v.completion w.completion := by
  obtain ⟨rfl⟩ := ‹w.LiesOver v›
  rcases w with w | w
  · exact FinitePlace.isGalois_completion K w
  · exact NumberField.InfinitePlace.isGalois_completion w

/-- The restriction `Gal(L_w / K_{w|_K}) →* Gal(L/K)` at every place `w` of a finite Galois
extension `L / K` of any field `K`: `restrictDecompositionGroup` at finite places and the inverse
of `NumberField.InfinitePlace.decompositionGroupMulEquivGal` at infinite places. -/
-- blueprint: thm:decomposition-equiv-local-galois
def restrictGalComap [FiniteDimensional K L] [IsGalois K L] :
    (w : Place L) → Gal(w.completion/(w.comap K).completion) →* Gal(L/K)
  | .inl w => (decompositionGroup K (.inl w)).subtype.comp
      (FinitePlace.restrictDecompositionGroup K w)
  | .inr w => (MulAction.stabilizer Gal(L/K) w).subtype.comp
      (NumberField.InfinitePlace.decompositionGroupMulEquivGal w).symm.toMonoidHom

variable {K}

/-- The restriction `Gal(L_w / K_v) →* Gal(L/K)` at a place `w` over `v` of a finite Galois
extension (injective, with image `G_w`), transported from `restrictGalComap` along `w|_K = v`. -/
-- blueprint: thm:decomposition-equiv-local-galois
def restrictGal [FiniteDimensional K L] [IsGalois K L] (v : Place K)
    (w : Place L) [h : w.LiesOver v] : Gal(w.completion/v.completion) →* Gal(L/K) := by
  obtain rfl := h.comap_eq
  exact restrictGalComap K w

/-- At the canonical `w|_K`, the transported restriction `restrictGal` is `restrictGalComap`
(the unfolding lemma of the `LiesOver` transport, by `rfl`). -/
-- blueprint: thm:decomposition-equiv-local-galois
theorem restrictGal_comap [FiniteDimensional K L] [IsGalois K L]
    (w : Place L) : restrictGal (w.comap K) w = restrictGalComap K w :=
  rfl

variable (K) in
/-- `restrictGalComap` is injective: restriction `Gal(L_w/K_v) → G_w` is injective at finite places
(`FinitePlace.restrictDecompositionGroup_injective`) and the inverse of an isomorphism at infinite
places. -/
-- blueprint: thm:decomposition-equiv-local-galois
theorem restrictGalComap_injective [FiniteDimensional K L] [IsGalois K L]
    (w : Place L) : Function.Injective (restrictGalComap K w) := by
  rcases w with w | w
  · exact Subtype.val_injective.comp (FinitePlace.restrictDecompositionGroup_injective K w)
  · exact Subtype.val_injective.comp
      (NumberField.InfinitePlace.decompositionGroupMulEquivGal w).symm.injective

variable (K) in
/-- The image of `restrictGalComap` is the decomposition group `G_w`: at finite places restriction
`Gal(L_w/K_v) → G_w` is onto (its inverse is `FinitePlace.decompositionGroupMulEquivGal`), at
infinite places it is the inverse of `NumberField.InfinitePlace.decompositionGroupMulEquivGal`, and
`σ` fixes the place `w` iff it fixes the infinite place `w`. (The global-field hypothesis enters
through the order `#G_w = [L_w : K_v]` behind `FinitePlace.decompositionGroupMulEquivGal`.) -/
-- blueprint: thm:decomposition-equiv-local-galois
theorem range_restrictGalComap [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (w : Place L) : (restrictGalComap K w).range = decompositionGroup K w := by
  ext σ
  rcases w with w | w
  · refine ⟨?_, fun hσ ↦ ⟨FinitePlace.decompositionGroupMulEquivGal K w ⟨σ, hσ⟩,
      congrArg Subtype.val (MulEquiv.ofBijective_apply_symm_apply _ _)⟩⟩
    rintro ⟨τ, rfl⟩
    exact (FinitePlace.restrictDecompositionGroup K w τ).property
  · have hstab : σ ∈ decompositionGroup K (.inr w) ↔ σ ∈ MulAction.stabilizer Gal(L/K) w :=
      MulAction.mem_stabilizer_iff.trans (Sum.inr_injective.eq_iff.trans
        MulAction.mem_stabilizer_iff.symm)
    rw [hstab]
    refine ⟨?_, fun hσ ↦ ⟨NumberField.InfinitePlace.decompositionGroupMulEquivGal w ⟨σ, hσ⟩,
      congrArg Subtype.val (MulEquiv.symm_apply_apply _ _)⟩⟩
    rintro ⟨τ, rfl⟩
    exact ((NumberField.InfinitePlace.decompositionGroupMulEquivGal w).symm τ).property

/-- `restrictGal` is injective (`restrictGalComap_injective`). -/
-- blueprint: thm:decomposition-equiv-local-galois
theorem restrictGal_injective [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (w : Place L) [h : w.LiesOver v] : Function.Injective (restrictGal v w) := by
  obtain ⟨rfl⟩ := h
  exact restrictGalComap_injective K w

/-- The image of `restrictGal` is the decomposition group `G_w` (`range_restrictGalComap`). -/
-- blueprint: thm:decomposition-equiv-local-galois
theorem range_restrictGal [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (w : Place L) [h : w.LiesOver v] :
    (restrictGal v w).range = decompositionGroup K w := by
  obtain ⟨rfl⟩ := h
  exact range_restrictGalComap K w

end IsGlobalField.Place
