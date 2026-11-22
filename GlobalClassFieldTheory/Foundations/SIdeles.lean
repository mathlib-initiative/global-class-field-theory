/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.AdeleRing

import Mathlib.NumberTheory.ClassNumber.FunctionField
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# `S`-idèles and `S`-units

For a finite set `S` of places of a field `K`, the `S`-idèles
`J_{K,S} = ∏_{v ∈ S} K_vˣ × ∏_{v ∉ S} 𝒪_vˣ` form an open subgroup of `J_K`, and `J_K` is the
directed union of the `J_{K,S}`. The `S`-units `K_Sˣ` are the elements of `Kˣ` which are units at
every finite place outside `S`; for a global field and `S` large, `C_K = J_{K,S} / K_Sˣ`.

## Main definitions

* `IsGlobalField.IdeleGroup.sIdeles`: `J_{K,S} ≤ J_K`.
* `IsGlobalField.sUnits`: `K_Sˣ ≤ Kˣ`.
* `IsGlobalField.IdeleClassGroup.sIdelesQuotEquiv`: `J_{K,S} / K_Sˣ ≃* C_K` for `S` large.

## Main statements

* `IsGlobalField.IdeleGroup.isOpen_sIdeles`, `IsGlobalField.IdeleGroup.iSup_sIdeles_eq_top`: the
  `J_{K,S}` are open, and `J_K` is their union, directed by `IsGlobalField.IdeleGroup.sIdeles_mono`.
* `IsGlobalField.IdeleGroup.unitEmbedding_mem_sIdeles_iff`: `x ∈ K_Sˣ` iff its principal idèle
  lies in `J_{K,S}`.
* `IsGlobalField.IdeleGroup.exists_finset_mul_sIdeles_eq_top`: `J_K = Kˣ J_{K,S}` for `S` large;
  `IsGlobalField.IdeleGroup.exists_finset_mul_sIdeles_eq_top_of_finite_classGroup`: the same for any
  global field containing a Dedekind domain with fraction field `K` and finite class group which
  lies in almost all finite places.
* `IsGlobalField.IdeleClassGroup.sIdelesQuotEquiv_mk`: `J_{K,S} / K_Sˣ ≃* C_K` sends the class of
  an `S`-idèle to its idèle class.
* `ClassGroup.exists_finite_forall_exists_valuation_eq`: a Dedekind domain with finite class group
  has a finite set `P` of primes away from which every divisor is principal;
  `FractionalIdeal.count_spanSingleton_eq_neg_log_valuation`: the order of `(x)` at `v` is the
  `v`-adic order of `x`.

## Implementation notes

This file formalises the section "`S`-idèles and `S`-units" of blueprint chapter
`chap:foundations` (nodes `def:s-ideles`, `thm:ideles-union-s-ideles`, `def:s-units`,
`thm:idele-class-finite-index-S`). Both `J_{K,S}` and `K_Sˣ` are explicit infima of subgroups.
The generic `ValuationSubring.mem_unitGroup_iff_mem_and_inv_mem` (stated in the namespace Mathlib
would use, directly above its user `IsGlobalField.mem_sUnits`; upstream suggestion S32) puts `K_Sˣ`
in the same unit-of-a-submonoid form as `J_{K,S}` (`IsGlobalField.IdeleGroup.mem_sIdeles`), so that
`IsGlobalField.IdeleGroup.unitEmbedding_mem_sIdeles_iff` is a place-by-place comparison.

`J_K = Kˣ J_{K,S}` is proved without an idèle-to-ideal map: for a Dedekind domain `R ⊆ K` with
fraction field `K` and finite class group, `ClassGroup.exists_finite_forall_exists_valuation_eq`
gives a finite set `P` of primes such that any prescribed orders at the primes outside `P` are those
of some `a ∈ Kˣ`; prescribing the opposites of the orders of the components of an idèle `x` gives
`a` with `a x ∈ J_{K,S}`. The two general Dedekind-domain lemmas (`FractionalIdeal.count_*`,
`ClassGroup.*`; upstream suggestion S37) are stated in the namespaces Mathlib would use, directly
above their user. `R` is `𝓞 K` for a number field and the ring of integers of a separable
presentation over `𝔽_p(t)` for a function field, whose class groups are finite in Mathlib.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1
  (proof of (8.1.2)) and §3

## Tags

`S`-idèles, `S`-units, idèle class group
-/

@[expose] public noncomputable section

namespace IsGlobalField

variable (K : Type*) [Field K]

namespace IdeleGroup

/-- The **`S`-idèles** `J_{K,S} = ∏_{v ∈ S} K_vˣ × ∏_{v ∉ S} 𝒪_vˣ ≤ J_K` for a finite set `S` of
places: the idèles whose component at every `v ∉ S` is a unit of `𝒪_v`. (NSW VIII §1, proof of
(8.1.2): `I_K^S`.) -/
-- blueprint: def:s-ideles
def sIdeles (S : Finset (Place K)) : Subgroup (IdeleGroup K) :=
  ⨅ (v : Place K) (_ : v ∉ S), (v.integers.toSubmonoid.units).comap (component K v)

variable {K} in
/-- An idèle `x` is an `S`-idèle iff `x_v ∈ 𝒪_v` and `(x⁻¹)_v ∈ 𝒪_v` at every place `v ∉ S`,
i.e. `x_v ∈ 𝒪_vˣ` for all `v ∉ S` (NSW VIII §1, proof of (8.1.2)). -/
-- blueprint: def:s-ideles
theorem mem_sIdeles {S : Finset (Place K)} {x : IdeleGroup K} :
    x ∈ sIdeles K S ↔ ∀ v ∉ S, (x : AdeleRing K) v ∈ v.integers ∧
      ((x⁻¹ : IdeleGroup K) : AdeleRing K) v ∈ v.integers := by
  simp only [sIdeles, Subgroup.mem_iInf, Subgroup.mem_comap, Submonoid.mem_units_iff]
  rfl

/-- `J_{K,S}` is open in `J_K` (NSW VIII §1, proof of (8.1.2)). The set
`U_S = ∏_{v ∈ S} K_v × ∏_{v ∉ S} 𝒪_v` is open in the restricted product `𝔸_K` (every `𝒪_v` is
open in `K_v`), the topology of `J_K = 𝔸_Kˣ` is induced by `x ↦ (x, x⁻¹)`, and
`J_{K,S} = {x : x ∈ U_S ∧ x⁻¹ ∈ U_S}` (`mem_sIdeles`). -/
-- blueprint: def:s-ideles
theorem isOpen_sIdeles (S : Finset (Place K)) : IsOpen (sIdeles K S : Set (IdeleGroup K)) := by
  have hU : IsOpen {a : AdeleRing K | ∀ v, v ∉ S → a v ∈ v.integers} :=
    RestrictedProduct.isOpen_forall_imp_mem Place.isOpen_integers.out
  have h : (sIdeles K S : Set (IdeleGroup K)) =
      Units.val ⁻¹' {a : AdeleRing K | ∀ v, v ∉ S → a v ∈ v.integers} ∩
        (fun x : IdeleGroup K ↦ ((x⁻¹ : IdeleGroup K) : AdeleRing K)) ⁻¹'
          {a : AdeleRing K | ∀ v, v ∉ S → a v ∈ v.integers} :=
    Set.ext fun _ ↦ mem_sIdeles.trans forall₂_and
  exact h ▸ (hU.preimage Units.continuous_val).inter (hU.preimage Units.continuous_coe_inv)

/-- The `S`-idèles grow with `S`: `J_{K,S} ≤ J_{K,T}` for `S ⊆ T`, so the `J_{K,S}` form a directed
family (`Monotone.directed_le`). (NSW (8.1.2) proof: the transition maps of `I_K = lim_S I_K^S`
are the inclusions.) -/
-- blueprint: thm:ideles-union-s-ideles
theorem sIdeles_mono : Monotone (sIdeles K) :=
  fun _ _ hST _ hx ↦ mem_sIdeles.2 fun v hv ↦ mem_sIdeles.1 hx v fun h ↦ hv (hST h)

/-- `J_K` is the directed union of the `J_{K,S}`: an idèle is a unit at almost all places. (NSW
(8.1.2) proof: `I_K = lim_S I_K^S`.) An idèle `x` lies in `J_{K,S}` for `S` the finite set of
places at which `x` or `x⁻¹` is not integral: both are adèles, integral at all but finitely many
places. The family is directed (`sIdeles_mono`), so this supremum is the union
(`Subgroup.coe_iSup_of_directed`). Deviation from NSW: `S` runs through all finite sets of places,
not only those containing the infinite places; the union is the same, since `𝒪_v = K_v` at an
infinite place `v`, so that `J_{K,S} = J_{K,S ∪ S_∞}`. -/
-- blueprint: thm:ideles-union-s-ideles
theorem iSup_sIdeles_eq_top : ⨆ S : Finset (Place K), sIdeles K S = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  -- the places at which `x` or `x⁻¹` is not integral: finitely many (restricted product)
  have hx : {v : Place K | ¬((x : AdeleRing K) v ∈ v.integers ∧
      ((x⁻¹ : IdeleGroup K) : AdeleRing K) v ∈ v.integers)}.Finite :=
    Filter.eventually_cofinite.1 <|
      (x : AdeleRing K).property.and ((x⁻¹ : IdeleGroup K) : AdeleRing K).property
  exact Subgroup.mem_iSup_of_mem hx.toFinset <| mem_sIdeles.2 fun v hv ↦
    not_not.1 fun h ↦ hv (hx.mem_toFinset.2 h)

end IdeleGroup

/-- The **`S`-units** `K_Sˣ = {x ∈ Kˣ : x ∈ 𝒪_vˣ for all finite v ∉ S}` for a set `S` of places.
For number fields with `S ⊇ S_∞` this is Mathlib's `Set.unit` along `NumberField.finitePlaceEquiv`.
(NSW VIII §3: `𝒪_{K,S}ˣ`.) -/
-- blueprint: def:s-units
def sUnits (S : Set (Place K)) : Subgroup Kˣ :=
  ⨅ (v : FinitePlace K) (_ : Sum.inl v ∉ S), v.val.unitGroup

/-- An element `x` of `Fˣ` lies in the unit group of a valuation subring `A` of a field `F` iff
`x` and `x⁻¹` both lie in `A`: `A.valuation x = 1` iff `A.valuation x ≤ 1` and
`A.valuation x⁻¹ = (A.valuation x)⁻¹ ≤ 1`. So `A.unitGroup` is the group of units of `A` viewed as
a submonoid of `F`, in the form of `Submonoid.mem_units_iff`. (Not in NSW; standard. Upstream
suggestion S32.) -/
-- blueprint: def:s-units
theorem _root_.ValuationSubring.mem_unitGroup_iff_mem_and_inv_mem {F : Type*} [Field F]
    (A : ValuationSubring F) (x : Fˣ) :
    x ∈ A.unitGroup ↔ (x : F) ∈ A ∧ ((x⁻¹ : Fˣ) : F) ∈ A := by
  rw [A.mem_unitGroup_iff, le_antisymm_iff, Units.val_inv_eq_inv_val, A.valuation_le_one_iff,
    Valuation.one_le_val_iff _ x.ne_zero, A.valuation_le_one_iff]

variable {K} in
/-- An element `x ∈ Kˣ` is an `S`-unit iff `x` and `x⁻¹` lie in the valuation subring `v` of `K`
at every finite place `v ∉ S` (NSW VIII §3: `𝒪_{K,S}ˣ` is the unit group of the ring of `S`-integers
`𝒪_{K,S} = {a ∈ K : v_𝔓(a) ≥ 0 for all 𝔓 ∉ S}`). -/
-- blueprint: def:s-units
theorem mem_sUnits {S : Set (Place K)} {x : Kˣ} :
    x ∈ sUnits K S ↔
      ∀ v : FinitePlace K, Sum.inl v ∉ S → (x : K) ∈ v.val ∧ ((x⁻¹ : Kˣ) : K) ∈ v.val := by
  simp only [sUnits, Subgroup.mem_iInf, ValuationSubring.mem_unitGroup_iff_mem_and_inv_mem]

/-- An element `x ∈ Kˣ` is an `S`-unit iff its principal idèle is an `S`-idèle:
`K_Sˣ = Kˣ ∩ J_{K,S}` (NSW VIII §3: `𝒪_{K,S}ˣ`, with `J_{K,S}` the `I_K^S` of the proof of
(8.1.2)). Both sides are conditions at the places `v ∉ S` (`IdeleGroup.mem_sIdeles`,
`mem_sUnits`). At a finite place `v` the components of the principal idèle of `x` and of its
inverse are `x, x⁻¹ ∈ K ⊆ K_v`, which lie in `𝒪_v` iff they lie in the valuation subring `v`
(`FinitePlace.algebraMap_mem_integers_iff`); at an infinite place `𝒪_v = K_v`, so there is no
condition. Deviation from NSW: `S` is any finite set of places (NSW takes `S ⊇ S_∞`); whether `S`
contains the infinite places is irrelevant on both sides. -/
-- blueprint: def:s-units
theorem IdeleGroup.unitEmbedding_mem_sIdeles_iff [IsGlobalField K] (S : Finset (Place K))
    (x : Kˣ) : IdeleGroup.unitEmbedding K x ∈ IdeleGroup.sIdeles K S ↔ x ∈ sUnits K S := by
  rw [IdeleGroup.mem_sIdeles, mem_sUnits]
  refine ⟨fun h v hv ↦ ?_, ?_⟩
  · -- a finite place `v ∉ S`: the components of the principal idèle of `x` and of its inverse
    exact ⟨(v.algebraMap_mem_integers_iff _).1 (h (.inl v) hv).1,
      (v.algebraMap_mem_integers_iff _).1 (h (.inl v) hv).2⟩
  · rintro h (v | w) hv
    · exact ⟨(v.algebraMap_mem_integers_iff _).2 (h v hv).1,
        (v.algebraMap_mem_integers_iff _).2 (h v hv).2⟩
    · -- an infinite place `w`: `𝒪_w = K_w` (`Place.integers (.inr w) = ⊤`), no condition
      exact ⟨trivial, trivial⟩

open IsDedekindDomain nonZeroDivisors in
/-- The order at `v` of the principal fractional ideal `(x)` of a Dedekind domain `R` with fraction
field `F` is the `v`-adic order of `x`: `count F v (x) = -log v(x)`, where `log : ℤᵐ⁰ → ℤ` sends
`exp n` to `n` and `0` to `0` (so both sides vanish at `x = 0`). Write `x = r / s` with
`r, s ∈ R`; then `(x) = (s)⁻¹ (r)`, and both sides are `ord_v(r) - ord_v(s)`
(`FractionalIdeal.count_well_defined`, `HeightOneSpectrum.intValuation_if_neg`). (Not in NSW;
Dedekind-domain arithmetic. Upstream suggestion S37.) -/
-- blueprint: thm:idele-class-finite-index-S
theorem _root_.FractionalIdeal.count_spanSingleton_eq_neg_log_valuation {R : Type*} [CommRing R]
    [IsDedekindDomain R] {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
    (v : HeightOneSpectrum R) (x : F) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton R⁰ x) =
      -WithZero.log (v.valuation F x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [FractionalIdeal.count_zero]
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective R x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hx
  -- `(r / s) = (s)⁻¹ (r)`
  have h : FractionalIdeal.spanSingleton R⁰ (algebraMap R F r / algebraMap R F s) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R F s)⁻¹ * ↑(Ideal.span {r}) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, ← map_mul, div_eq_inv_mul]
  rw [FractionalIdeal.count_well_defined F v
      (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]) h,
    map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap, v.intValuation_if_neg hr0,
    v.intValuation_if_neg hs0, ← WithZero.exp_sub, WithZero.log_exp]
  ring

open IsDedekindDomain FractionalIdeal nonZeroDivisors in
/-- **A finite class group dies away from finitely many primes.** If the class group of a Dedekind
domain `R` with fraction field `F` is finite, there is a finite set `P` of height-one primes away
from which every divisor is principal: for every finitely supported `f` on the height-one primes
there is `a ∈ Fˣ` of order `f(v)` at every `v ∉ P`, i.e. `v(a) = exp(-f(v))`. In other words the
class group of the ring of `P`-integers is trivial.

Take a representative `I_c` of every ideal class `c` (`ClassGroup.induction`) and let `P` be the
union of their (finite) supports. For `f`, the fractional ideal `J = ∏ v ^ f(v)` has order `f(v)` at
`v` (`FractionalIdeal.count_finprod`); `J I_c⁻¹` is principal for `c` the class of `J`
(`ClassGroup.mk_eq_one_iff`), say `(a)`, and `ord_v(a) = f(v) - ord_v(I_c) = f(v)` for `v ∉ P`
(`FractionalIdeal.count_spanSingleton_eq_neg_log_valuation`). (NSW VIII §3 uses it: "`Cl_S` is
finite", with `S` large. Upstream suggestion S37.) -/
-- blueprint: thm:idele-class-finite-index-S
theorem _root_.ClassGroup.exists_finite_forall_exists_valuation_eq (R : Type*) [CommRing R]
    [IsDedekindDomain R] (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    [Finite (ClassGroup R)] :
    ∃ P : Set (HeightOneSpectrum R), P.Finite ∧ ∀ f : HeightOneSpectrum R → ℤ,
      (∀ᶠ v in Filter.cofinite, f v = 0) →
        ∃ a : F, a ≠ 0 ∧ ∀ v ∉ P, v.valuation F a = WithZero.exp (-f v) := by
  -- a representative `I c` of every ideal class `c`
  have hrep (c : ClassGroup R) : ∃ I : (FractionalIdeal R⁰ F)ˣ, ClassGroup.mk F I = c :=
    ClassGroup.induction F (fun I ↦ ⟨I, rfl⟩) c
  choose I hI using hrep
  refine ⟨⋃ c, {v | count F v (I c : FractionalIdeal R⁰ F) ≠ 0},
    Set.finite_iUnion fun c ↦ Filter.eventually_cofinite.1 (finite_factors _), fun f hf ↦ ?_⟩
  -- the fractional ideal `J = ∏ v ^ f(v)` and its class `c`
  set J : FractionalIdeal R⁰ F :=
    ∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ F) ^ f v
  have hJ0 : J ≠ 0 := finprod_induction (· ≠ 0) one_ne_zero (fun _ _ ↦ mul_ne_zero)
    fun v ↦ zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot)
  set c := ClassGroup.mk F (Units.mk0 J hJ0)
  -- `J (I c)⁻¹` is principal, generated by `a`
  have hprin : ((Units.mk0 J hJ0 * (I c)⁻¹ : (FractionalIdeal R⁰ F)ˣ) :
      Submodule R F).IsPrincipal := by
    rw [← ClassGroup.mk_eq_one_iff, map_mul, map_inv, hI, mul_inv_cancel]
  obtain ⟨a, ha⟩ := hprin.principal
  have ha' : J * ((I c)⁻¹ : (FractionalIdeal R⁰ F)ˣ) = spanSingleton R⁰ a :=
    coeToSubmodule_injective (ha.trans (coeToSubmodule_spanSingleton _ a).symm)
  have hIc : ((I c)⁻¹ : (FractionalIdeal R⁰ F)ˣ) ≠ (0 : FractionalIdeal R⁰ F) := Units.ne_zero _
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hJ0 hIc (ha'.trans (map_zero _))
  refine ⟨a, ha0, fun v hv ↦ ?_⟩
  have hv' : count F v (I c : FractionalIdeal R⁰ F) = 0 := by
    simpa using fun h ↦ hv (Set.mem_iUnion.2 ⟨c, h⟩)
  -- `ord_v(a) = ord_v(J) - ord_v(I c) = f(v)`
  have hcount : count F v (spanSingleton R⁰ a) = f v := by
    rw [← ha', count_mul F v hJ0 hIc, count_finprod F v f hf, Units.val_inv_eq_inv_val, count_inv,
      hv', neg_zero, add_zero]
  rw [count_spanSingleton_eq_neg_log_valuation, neg_eq_iff_eq_neg] at hcount
  rw [← hcount, WithZero.exp_log ((_root_.map_ne_zero _).2 ha0)]

open IsDedekindDomain in
/-- `J_K = Kˣ J_{K,S}` for all finite `S` containing a suitable finite nonempty `S₀ ⊇ S_∞`, given a
Dedekind domain `R ⊆ K` with fraction field `K`, not a field, with finite class group, which is
contained in every finite place outside a finite set `T` of finite places.

`S₀ = S_∞ ∪ T ∪ {𝔭₀} ∪ P` will do, where `P` is a finite set of height-one primes of `R` away from
which every divisor is principal (`ClassGroup.exists_finite_forall_exists_valuation_eq`) and `𝔭₀` is
any height-one prime of `R` (there is one, `R` not being a field), which makes `S₀` nonempty. For
`x ∈ J_K`, the exponents `f(𝔭) = log v_𝔭(x_𝔭)` vanish for almost all `𝔭` (an idèle is a unit at
almost all places); take `a ∈ Kˣ` of valuation `v_𝔭(a) = v_𝔭(x_𝔭)⁻¹` at every `𝔭 ∉ P`. Then
`a x ∈ J_{K,S}`: at an infinite place there is no condition, and a finite place `w ∉ S` contains `R`
(`w ∉ T`), so it is the localisation `R_𝔭` at a height-one prime `𝔭 ∉ P`
(`HeightOneSpectrum.exists_toFinitePlace_eq`), whose valuation on `K` is `v_𝔭`
(`HeightOneSpectrum.valuation_toHeightOneSpectrum_toFinitePlace`); so `(a x)_w` has valuation `1`,
i.e. is a unit of `𝒪_w`. (NSW VIII §3: "`Cl_S` is finite".) -/
-- blueprint: thm:idele-class-finite-index-S
theorem IdeleGroup.exists_finset_mul_sIdeles_eq_top_of_finite_classGroup [IsGlobalField K]
    (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
    [Finite (ClassGroup R)] (hR : ¬IsField R) {T : Set (FinitePlace K)} (hT : T.Finite)
    (hRT : ∀ v ∉ T, ∀ r : R, algebraMap R K r ∈ v.val) :
    ∃ S₀ : Finset (Place K), infinitePlaces K ⊆ S₀ ∧ S₀.Nonempty ∧
      ∀ S : Finset (Place K), S₀ ⊆ S →
        IdeleGroup.principalSubgroup K ⊔ IdeleGroup.sIdeles K S = ⊤ := by
  classical
  have := finite_infinitePlace K
  obtain ⟨P, hP, hPf⟩ := ClassGroup.exists_finite_forall_exists_valuation_eq R K
  -- a height-one prime `𝔭₀` of `R`, which is not a field
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  let 𝔭₀ : HeightOneSpectrum R := ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM hR⟩
  -- `S₀ = S_∞ ∪ T ∪ {𝔭₀} ∪ P`
  let ι : HeightOneSpectrum R → Place K := fun 𝔭 ↦ .inl (𝔭.toFinitePlace K)
  let S₀ : Finset (Place K) := (Set.finite_range Sum.inr).toFinset ∪ hT.toFinset.image Sum.inl ∪
    insert (ι 𝔭₀) (hP.toFinset.image ι)
  refine ⟨S₀, fun v hv ↦ Finset.mem_union_left _ (Finset.mem_union_left _
    ((Set.finite_range _).mem_toFinset.2 hv)), ⟨ι 𝔭₀, by simp [S₀]⟩,
    fun S hS ↦ eq_top_iff.2 fun x _ ↦ ?_⟩
  -- the component `y_w ∈ K_w` of an idèle `y` at a finite place `w`
  let c (y : IdeleGroup K) (w : FinitePlace K) : w.completion := (y : AdeleRing K) (.inl w)
  have hc_mul (y z : IdeleGroup K) (w : FinitePlace K) : c (y * z) w = c y w * c z w := rfl
  have hc_mul_inv (y : IdeleGroup K) (w : FinitePlace K) : c y w * c y⁻¹ w = 1 := by
    rw [← hc_mul, mul_inv_cancel]
    rfl
  have hc_ne (y : IdeleGroup K) (w : FinitePlace K) : c y w ≠ 0 :=
    left_ne_zero_of_mul_eq_one (hc_mul_inv y w)
  have hc_emb (b : Kˣ) (w : FinitePlace K) :
      c (unitEmbedding K b) w = algebraMap K w.completion b :=
    rfl
  -- `y_w` is a unit of `𝒪_w` iff it has valuation `1`
  have hunit (y : IdeleGroup K) (w : FinitePlace K) :
      Valued.v (c y w) = 1 ↔ c y w ∈ w.integers ∧ c y⁻¹ w ∈ w.integers := by
    rw [← inv_eq_of_mul_eq_one_right (hc_mul_inv y w), HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.mem_adicCompletionIntegers, le_antisymm_iff,
      Valued.v.one_le_val_iff (hc_ne y w)]
  -- the exponents `f(𝔭) = log v_𝔭(x_𝔭)`, almost all zero
  let f : HeightOneSpectrum R → ℤ := fun 𝔭 ↦ WithZero.log (Valued.v (c x (𝔭.toFinitePlace K)))
  have hf : ∀ᶠ 𝔭 in Filter.cofinite, f 𝔭 = 0 := by
    have hx : {v : Place K | ¬((x : AdeleRing K) v ∈ v.integers ∧
        ((x⁻¹ : IdeleGroup K) : AdeleRing K) v ∈ v.integers)}.Finite :=
      Filter.eventually_cofinite.1 <|
        (x : AdeleRing K).property.and ((x⁻¹ : IdeleGroup K) : AdeleRing K).property
    refine Filter.eventually_cofinite.2 ((hx.preimage (Sum.inl_injective.comp
      (HeightOneSpectrum.toFinitePlace_injective K)).injOn).subset fun 𝔭 h𝔭 h ↦ h𝔭 ?_)
    simp only [f, (hunit x _).2 h, WithZero.log_one]
  -- `a ∈ Kˣ` with `v_𝔭(a) = v_𝔭(x_𝔭)⁻¹` for `𝔭 ∉ P`; then `x = a⁻¹ (a x)` with `a x ∈ J_{K,S}`
  obtain ⟨a, ha0, ha⟩ := hPf f hf
  refine Subgroup.mem_sup.2 ⟨unitEmbedding K (Units.mk0 a ha0)⁻¹, ⟨_, rfl⟩,
    unitEmbedding K (Units.mk0 a ha0) * x, ?_, by rw [map_inv, inv_mul_cancel_left]⟩
  rw [mem_sIdeles]
  rintro (w | w) hw
  · -- `w = toFinitePlace 𝔭` with `𝔭 ∉ P`, and `v_𝔭((a x)_w) = v_𝔭(a) v_𝔭(x_w) = 1`
    have hwT : w ∉ T := fun h ↦ hw (hS (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (hT.mem_toFinset.2 h)))))
    obtain ⟨𝔭, rfl⟩ := HeightOneSpectrum.exists_toFinitePlace_eq w (hRT w hwT)
    have h𝔭 : 𝔭 ∉ P := fun h ↦ hw (hS (Finset.mem_union_right _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (hP.mem_toFinset.2 h)))))
    have hval : Valued.v (algebraMap K (𝔭.toFinitePlace K).completion a) = 𝔭.valuation K a := by
      rw [← HeightOneSpectrum.valuation_toHeightOneSpectrum_toFinitePlace K 𝔭]
      exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ a
    have hx0 : Valued.v (c x (𝔭.toFinitePlace K)) ≠ 0 := Valued.v.ne_zero_iff.2 (hc_ne x _)
    refine (hunit _ _).1 ?_
    rw [hc_mul, hc_emb, Valuation.map_mul, Units.val_mk0, hval, ha 𝔭 h𝔭, WithZero.exp_neg,
      WithZero.exp_log hx0, inv_mul_cancel₀ hx0]
  · -- an infinite place `w`: `𝒪_w = K_w`, no condition
    exact ⟨trivial, trivial⟩

open NumberField Polynomial in
/-- For a global field there is a finite nonempty set `S₀ ⊇ S_∞` of places such that
`J_K = Kˣ J_{K,S}` for every finite `S ⊇ S₀` (NSW VIII §3: "`Cl_S` is finite"): `J_K / Kˣ J_{K,S}`
is the class group of the ring of `S`-integers, a quotient of a finite class group, which vanishes
once `S` contains enough primes. This is `exists_finset_mul_sIdeles_eq_top_of_finite_classGroup`
for `R = 𝓞 K` if `K` is a number field (every valuation subring of `K` contains `𝓞 K`,
`NumberField.RingOfIntegers.algebraMap_mem_valuationSubring`, so `T = ∅`), and for the ring of
integers `R` of a separable presentation `𝔽_p(t) ⊆ K` (`exists_isSeparable_functionField`) if `K`
has characteristic `p`: `R` lies in every finite place containing `t`
(`FunctionField.algebraMap_ringOfIntegers_mem_of_X_mem`), and `t` lies in all but finitely many
finite places (`FinitePlace.finite_setOf_notMem`), so `T` is the finite set of places over `∞`. Both
class groups are finite (Mathlib's `NumberField.RingOfIntegers.instFintypeClassGroup` and its
function-field analogue). -/
-- blueprint: thm:idele-class-finite-index-S
theorem IdeleGroup.exists_finset_mul_sIdeles_eq_top [IsGlobalField K] :
    ∃ S₀ : Finset (Place K), infinitePlaces K ⊆ S₀ ∧ S₀.Nonempty ∧
      ∀ S : Finset (Place K), S₀ ⊆ S →
        IdeleGroup.principalSubgroup K ⊔ IdeleGroup.sIdeles K S = ⊤ := by
  obtain _ | ⟨p, _, alg, hfin⟩ := IsGlobalField.out (K := K)
  · -- number fields: `𝓞 K` lies in every finite place
    exact IdeleGroup.exists_finset_mul_sIdeles_eq_top_of_finite_classGroup K (𝓞 K)
      (RingOfIntegers.not_isField K) Set.finite_empty
      fun v _ ↦ RingOfIntegers.algebraMap_mem_valuationSubring v.val
  -- function fields: the ring of integers of a separable presentation over `𝔽_p(t)` lies in every
  -- finite place containing `t`, and `t` lies in all but finitely many finite places
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) K).injective p
  clear hfin alg
  obtain ⟨_, _, _⟩ := exists_isSeparable_functionField K p
  let : Algebra (ZMod p)[X] K :=
    ((algebraMap (RatFunc (ZMod p)) K).comp (algebraMap (ZMod p)[X] _)).toAlgebra
  have : IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) K := .of_algebraMap_eq fun _ ↦ rfl
  exact IdeleGroup.exists_finset_mul_sIdeles_eq_top_of_finite_classGroup K
    (FunctionField.ringOfIntegers (ZMod p) K) (FunctionField.ringOfIntegers.not_isField _ _)
    (FinitePlace.finite_setOf_notMem (algebraMap (RatFunc (ZMod p)) K RatFunc.X))
    fun v hv ↦ FunctionField.algebraMap_ringOfIntegers_mem_of_X_mem (not_not.1 hv)

/-- If `J_K = Kˣ J_{K,S}`, then `C_K ≅ J_{K,S} / K_Sˣ`: the map `J_{K,S} → C_K` is onto with kernel
the principal `S`-idèles (`= K_Sˣ` by `unitEmbedding_mem_sIdeles_iff`). (NSW VIII §3.) The kernel of
`J_{K,S} → J_K → C_K` is the preimage `Kˣ ∩ J_{K,S}` of the kernel `Kˣ` of `J_K → C_K`
(`MonoidHom.comap_ker`, `QuotientGroup.ker_mk'`), and the map is onto because every idèle is
`y z` with `y ∈ Kˣ` and `z ∈ J_{K,S}` (`Subgroup.mem_sup`), so that its class is that of `z`.
Computed by `sIdelesQuotEquiv_mk`. -/
-- blueprint: thm:idele-class-finite-index-S
def IdeleClassGroup.sIdelesQuotEquiv [IsGlobalField K] (S : Finset (Place K))
    (hS : IdeleGroup.principalSubgroup K ⊔ IdeleGroup.sIdeles K S = ⊤) :
    IdeleGroup.sIdeles K S ⧸
        (IdeleGroup.principalSubgroup K).subgroupOf (IdeleGroup.sIdeles K S) ≃*
      IdeleClassGroup K :=
  (QuotientGroup.quotientMulEquivOfEq (by
      rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
      rfl :
      (IdeleGroup.principalSubgroup K).subgroupOf (IdeleGroup.sIdeles K S) =
        ((QuotientGroup.mk' (IdeleGroup.principalSubgroup K)).comp
          (IdeleGroup.sIdeles K S).subtype).ker)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (by
      rintro ⟨x⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup.1 (hS ▸ Subgroup.mem_top x)
      refine ⟨⟨z, hz⟩, (QuotientGroup.eq.2 ?_).symm⟩
      simpa [mul_assoc] using hy : Function.Surjective
      ((QuotientGroup.mk' (IdeleGroup.principalSubgroup K)).comp
        (IdeleGroup.sIdeles K S).subtype)))

/-- `sIdelesQuotEquiv` sends the class of an `S`-idèle to its idèle class. -/
-- blueprint: thm:idele-class-finite-index-S
@[simp]
theorem IdeleClassGroup.sIdelesQuotEquiv_mk [IsGlobalField K] (S : Finset (Place K))
    (hS : IdeleGroup.principalSubgroup K ⊔ IdeleGroup.sIdeles K S = ⊤)
    (x : IdeleGroup.sIdeles K S) :
    IdeleClassGroup.sIdelesQuotEquiv K S hS (QuotientGroup.mk x) =
      QuotientGroup.mk (x : IdeleGroup K) :=
  rfl

end IsGlobalField
