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
* `IsGlobalField.FinitePlace.card_decompositionGroup`: `#G_w = [L_w : K_v]`.
* `IsGlobalField.FinitePlace.decompositionGroupMulEquivGal_apply`: `σ̂(x) = σ(x)` on `L ⊆ L_w`.
* `IsGlobalField.FinitePlace.ramificationIdx_eq_localField`,
  `IsGlobalField.FinitePlace.isUnramified_completion_iff`: the two ramification vocabularies agree.
* `IsGlobalField.FinitePlace.isArithFrobAt_frobenius`, `NumberField.arithFrobAt_eq_frobenius`.
* `IsGlobalField.FinitePlace.finite_setOf_not_isUnramifiedIn`: almost all places are unramified.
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
Injectivity is density of `L` in `L_w`; `restrictDecompositionGroup_commutes` is the pin. The
archimedean isomorphism (between groups of order at most two, hence unique) is the explicit
continuous extension `σ ↦ σ̂`: an element `σ` of `G_w` preserves `w`, so it is an isometry of `L`
for `w` and extends to the completion (`AbsoluteValue.Completion.congr`, the completion of
`WithAbs.congr`), `K_v`-linearly because `K` is dense in `K_v`; it is injective as `L → L_w` is,
and `#G_w = [L_w : K_v] ≥ #Gal(L_w/K_v)` makes it bijective and `L_w / K_v` Galois. Statements
about local fields at places of `L` take `[IsGlobalField L]` (derivable by
`IsGlobalField.of_finiteDimensional`).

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
  -- `adicCompletion.finiteDimensional_of_liesOver` (Mathlib's `IsRankOneDiscrete` instance lives in
  -- `NumberTheory/NumberField/Completion/FinitePlace`, not imported here; upstream suggestion S10)
  have : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).IsRankOneDiscrete := by
    have h : (v.valuation K).IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' _
    exact ⟨⟨h.generator, by rw [h.generator_zpowers_eq_valueGroup,
      adicCompletion_valueGroup_eq], h.generator_lt_one⟩⟩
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

/-- `#G_w = [L_w : K_v]` (orbit–stabiliser and `∑_{w' ∣ v} [L_{w'} : K_v] = [L : K]`). (Hard node 1
(c).) -/
-- blueprint: thm:decomposition-card
theorem card_decompositionGroup [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) :
    Nat.card (Place.decompositionGroup K (Sum.inl w)) =
      Module.finrank (w.comap K).completion w.completion :=
  sorry

/-- For `L / K` finite Galois and a finite place `w ∣ v`, `L_w / K_v` is Galois. (NSW VIII §1.) -/
-- blueprint: thm:decomposition-equiv-local-galois
theorem isGalois_completion [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) : IsGalois (w.comap K).completion w.completion :=
  sorry

/-- **Decomposition groups are local Galois groups.** For `L / K` finite Galois and a finite place
`w ∣ v`, the inverse `σ ↦ σ̂` of the restriction isomorphism `Gal(L_w / K_v) ≅ G_w`
(`decompositionGroupMulEquivGal_apply`: `σ̂(x) = σ(x)` for `x ∈ L`). (NSW VIII §1; hard node 1.) -/
-- blueprint: thm:decomposition-equiv-local-galois
def decompositionGroupMulEquivGal [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) :
    Place.decompositionGroup K (Sum.inl w) ≃* Gal(w.completion/(w.comap K).completion) :=
  (MulEquiv.ofBijective (restrictDecompositionGroup K w)
    ⟨restrictDecompositionGroup_injective K w, sorry⟩).symm

/-- The characterisation of `decompositionGroupMulEquivGal`: `σ̂(x) = σ(x)` for `x ∈ L ⊆ L_w`. -/
-- blueprint: thm:decomposition-equiv-local-galois
theorem decompositionGroupMulEquivGal_apply [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (w : FinitePlace L) (σ : Place.decompositionGroup K (Sum.inl w)) (x : L) :
    decompositionGroupMulEquivGal K w σ (algebraMap L w.completion x) =
      algebraMap L w.completion ((σ : Gal(L/K)) x) :=
  sorry

/-- The intrinsic ramification index of a finite place `w ∣ v` is local-cft's ramification index
of `L_w / K_v` (completion does not change `e`). (Not in NSW; bookkeeping. Dependency-change
candidate: the local half belongs in local-cft.) -/
-- blueprint: thm:isUnramified-compare
theorem ramificationIdx_eq_localField [IsGlobalField K] [FiniteDimensional K L]
    (w : FinitePlace L) :
    w.ramificationIdx K = LocalField.ramificationIdx (w.comap K).completion w.completion :=
  sorry

/-- The intrinsic residue degree of a finite place `w ∣ v` is local-cft's inertia degree of
`L_w / K_v`. -/
-- blueprint: thm:isUnramified-compare
theorem inertiaDeg_eq_localField [IsGlobalField K] [FiniteDimensional K L] (w : FinitePlace L) :
    w.inertiaDeg K = LocalField.inertiaDeg (w.comap K).completion w.completion :=
  sorry

/-- `e(w|v) = 1` iff `L_w / K_v` is unramified in the sense of local-cft. -/
-- blueprint: thm:isUnramified-compare
theorem isUnramified_completion_iff [IsGlobalField K] [FiniteDimensional K L]
    (w : FinitePlace L) :
    w.ramificationIdx K = 1 ↔ LocalField.IsUnramified (w.comap K).completion w.completion :=
  sorry

/-- The **Frobenius** `Frob_w ∈ G_w ≤ Gal(L/K)` of a finite place `w` of a Galois extension: the
preimage under `decompositionGroupMulEquivGal` of local-cft's Frobenius of `L_w / K_v` (meaningful
when `w|_K` is unramified in `L`). (NSW, the paragraph before (9.1.3): `Frob_𝔭`.) -/
-- blueprint: thm:frobenius-compare
def frobenius [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) : Gal(L/K) :=
  haveI := isGalois_completion K w
  ((decompositionGroupMulEquivGal K w).symm
    (LocalField.frobenius (w.comap K).completion w.completion) : Gal(L/K))

/-- For `w|_K` unramified in `L`, `Frob_w` is an arithmetic Frobenius at `w`:
`Frob_w(x) ≡ x^q (mod 𝔪_w)` for every `x ∈ 𝒪_w`, `q = #κ(w|_K)` (the localisation at `𝔪_w` of
`AlgHom.IsArithFrobAt` over the integral closure of `w|_K` in `L`). -/
-- blueprint: thm:frobenius-compare
theorem isArithFrobAt_frobenius [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (w : FinitePlace L) (h : (w.comap K).IsUnramifiedIn L) :
    ∀ x ∈ w.val, w.val.valuation
      (frobenius K w x - x ^ Nat.card (IsLocalRing.ResidueField (w.comap K).val)) < 1 :=
  sorry

/-- **Almost all places are unramified**: for `L / K` finite separable, only finitely many finite
places of `K` ramify in `L`. (NSW VIII §1, used in (8.1.2).) -/
-- blueprint: thm:almost-all-unramified
theorem finite_setOf_not_isUnramifiedIn [IsGlobalField K] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] : {v : FinitePlace K | ¬ v.IsUnramifiedIn L}.Finite :=
  sorry

end IsGlobalField.FinitePlace

namespace NumberField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- For number fields, Mathlib's `Ideal.ramificationIdx` of a prime `𝔓` of `𝓞 L` over `𝓞 K` is the
intrinsic ramification index of the corresponding finite place. -/
-- blueprint: thm:isUnramified-compare
theorem ramificationIdx_toFinitePlace [NumberField K] [NumberField L] [FiniteDimensional K L]
    (P : HeightOneSpectrum (𝓞 L)) :
    P.asIdeal.ramificationIdx (𝓞 K) = (P.toFinitePlace L).ramificationIdx K :=
  sorry

/-- For number fields and `𝔓` unramified over `𝓞 K`, Mathlib's `arithFrobAt (𝓞 K) Gal(L/K) 𝔓` is
the Frobenius `IsGlobalField.FinitePlace.frobenius` of the corresponding finite place. (NSW, the
paragraph before (9.1.3).) -/
-- blueprint: thm:frobenius-compare
theorem arithFrobAt_eq_frobenius [NumberField K] [NumberField L] [FiniteDimensional K L]
    [IsGalois K L] (P : HeightOneSpectrum (𝓞 L)) (h : Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal) :
    arithFrobAt (𝓞 K) Gal(L/K) P.asIdeal = (P.toFinitePlace L).frobenius K :=
  sorry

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
  { toFun σ := AlgEquiv.ofRingEquiv
      (f := AbsoluteValue.Completion.congr (σ : Gal(L/K)).toRingEquiv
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

/-- For `L / K` finite Galois and a place `w` of `L` over `v`, `L_w / K_v` is Galois
(`FinitePlace.isGalois_completion`, `NumberField.InfinitePlace.isGalois_completion`). -/
-- blueprint: thm:decomposition-equiv-local-galois
instance isGalois_completion [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (w : Place L) [w.LiesOver v] : IsGalois v.completion w.completion :=
  sorry

/-- The restriction `Gal(L_w / K_{w|_K}) →* Gal(L/K)` at every place `w` of a finite Galois
extension: `restrictDecompositionGroup` at finite places and the inverse of
`NumberField.InfinitePlace.decompositionGroupMulEquivGal` at infinite places. -/
def restrictGalComap [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] :
    (w : Place L) → Gal(w.completion/(w.comap K).completion) →* Gal(L/K)
  | .inl w => (decompositionGroup K (.inl w)).subtype.comp
      (FinitePlace.restrictDecompositionGroup K w)
  | .inr w => (MulAction.stabilizer Gal(L/K) w).subtype.comp
      (NumberField.InfinitePlace.decompositionGroupMulEquivGal w).symm.toMonoidHom

variable {K}

/-- The restriction `Gal(L_w / K_v) →* Gal(L/K)` at a place `w` over `v` of a finite Galois
extension (injective, with image `G_w`), transported from `restrictGalComap` along `w|_K = v`. -/
def restrictGal [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (v : Place K)
    (w : Place L) [h : w.LiesOver v] : Gal(w.completion/v.completion) →* Gal(L/K) := by
  obtain rfl := h.comap_eq
  exact restrictGalComap K w

end IsGlobalField.Place
