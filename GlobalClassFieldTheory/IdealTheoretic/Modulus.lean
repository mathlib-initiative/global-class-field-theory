/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Moduli and ray class groups

For a number field `K`, a modulus `𝔪 = (𝔪_f, 𝔪_∞)` is a nonzero ideal of `𝓞 K` together with a set
of real places, and the ray class group `Cl_𝔪 = I^𝔪 / P_{𝔪,1}` is the group of fractional ideals
prime to `𝔪_f` modulo the principal ideals `(a)` with `a ≡ 1 mod^× 𝔪_f` and `a` positive at the
places of `𝔪_∞`. It is finite, and surjects onto the class group.

## Main definitions

* `NumberField.Modulus`: moduli.
* `NumberField.Modulus.idealsCoprime`, `NumberField.Modulus.raySubgroup`: `I^𝔪` and `K_{𝔪,1}`.
* `NumberField.RayClassGroup`: `Cl_𝔪`; `NumberField.RayClassGroup.mk`: the class of an ideal.
* `NumberField.RayClassGroup.toClassGroup`: `Cl_𝔪 → Cl(𝓞 K)`.

## Main statements

* `NumberField.RayClassGroup.finite`, `NumberField.RayClassGroup.toClassGroup_surjective`.
* `NumberField.Modulus.mem_idealsCoprime_iff_isCoprime`: an integral ideal lies in `I^𝔪` iff it is
  prime to `𝔪_f`.
* `IsDedekindDomain.exists_div_eq_of_count_nonneg`: in a Dedekind domain, an element without poles
  at the primes dividing a nonzero ideal `I` is a fraction `y / c` with `c ≡ 1 mod I`.

## Implementation notes

This file formalises the nodes `def:modulus`, `def:ray-class-group` and
`thm:ray-class-group-finite` of blueprint chapter `chap:ideal-theoretic` (not in NSW, which states
class field theory idèlically; NSW (8.3.14) identifies `I_k / kˣ U_k` with the narrow class group).
`a ≡ 1 mod^× 𝔪_f` means `a = b / c` with `b, c ∈ 𝓞 K`, `c` prime to `𝔪_f` and `b ≡ c mod 𝔪_f`.

Finiteness of `Cl_𝔪`: the map `Cl_𝔪 → Cl(𝓞 K)` is onto (every ideal class contains an integral
ideal prime to `𝔪_f`, Mathlib's `ClassGroup.exists_mk0_eq_and_isCoprime`), and its kernel consists
of the classes of principal ideals `(a)` prime to `𝔪_f`. Writing `a = s / c` with `c ≡ 1 mod 𝔪_f`
(`IsDedekindDomain.exists_div_eq_of_count_nonneg`), `c²` lies in `K_{𝔪,1}`, so the class of `(a)` is
the class of the integral ideal `(c s)`; and the class of an integral `(b)` prime to `𝔪_f` depends
only on `b mod 𝔪_f` and the signs of `b` at the real places. So the kernel injects into the finite
set `𝓞 K ⧸ 𝔪_f × ({real places} → Prop)`, a form of the classical exact sequence
`(𝓞 K / 𝔪_f)ˣ × {±1}^{𝔪_∞} → Cl_𝔪 → Cl(𝓞 K) → 1`.

The general Dedekind-domain lemmas `FractionalIdeal.count_coeIdeal_eq_zero_iff`,
`FractionalIdeal.count_spanSingleton_algebraMap_eq_zero_iff`,
`FractionalIdeal.count_spanSingleton_algebraMap_eq_zero_of_notMem`,
`IsDedekindDomain.isCoprime_iff_forall_not_dvd` and `IsDedekindDomain.exists_div_eq_of_count_nonneg`
belong next to `FractionalIdeal.count_coeIdeal` in Mathlib's
`Mathlib/RingTheory/DedekindDomain/Factorization.lean`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.3.14)

## Tags

modulus, ray class group, class group, number field
-/

@[expose] public noncomputable section

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

/-! ### Valuations of integral ideals in a Dedekind domain -/

namespace FractionalIdeal

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The valuation `v(J)` of a nonzero integral ideal `J` vanishes iff `v ∤ J`. (Not in NSW;
Dedekind-domain arithmetic.) -/
-- blueprint: def:ray-class-group
theorem count_coeIdeal_eq_zero_iff {J : Ideal R} (hJ : J ≠ 0) :
    count K v (J : FractionalIdeal R⁰ K) = 0 ↔ ¬v.asIdeal ∣ J := by
  classical
  rw [count_coeIdeal K v hJ, Nat.cast_eq_zero, ← not_iff_not, not_not]
  exact Associates.count_ne_zero_iff_dvd hJ v.irreducible

/-- The principal fractional ideal of a nonzero `x ∈ R` has valuation `0` at `v` iff `x ∉ v`. (Not
in NSW; Dedekind-domain arithmetic.) -/
-- blueprint: def:ray-class-group
theorem count_spanSingleton_algebraMap_eq_zero_iff {x : R} (hx : x ≠ 0) :
    count K v (spanSingleton R⁰ (algebraMap R K x)) = 0 ↔ x ∉ v.asIdeal := by
  rw [← coeIdeal_span_singleton, count_coeIdeal_eq_zero_iff K v (by simpa using hx),
    Ideal.dvd_span_singleton]

/-- An element of `R` outside `v` generates a fractional ideal of valuation `0` at `v`. (Not in
NSW; Dedekind-domain arithmetic.) -/
-- blueprint: def:ray-class-group
theorem count_spanSingleton_algebraMap_eq_zero_of_notMem {x : R} (hx : x ∉ v.asIdeal) :
    count K v (spanSingleton R⁰ (algebraMap R K x)) = 0 :=
  (count_spanSingleton_algebraMap_eq_zero_iff K v (x := x) fun h ↦ hx (h ▸ v.asIdeal.zero_mem)).2 hx

end FractionalIdeal

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- In a Dedekind domain, an ideal `J` is coprime to a nonzero ideal `I` iff no height-one prime
dividing `I` divides `J` (a maximal ideal containing `I + J` is a height-one prime, as `I ≠ 0`).
(Not in NSW; Dedekind-domain arithmetic.) -/
-- blueprint: def:ray-class-group
theorem isCoprime_iff_forall_not_dvd {I J : Ideal R} (hI : I ≠ ⊥) :
    IsCoprime J I ↔ ∀ v : HeightOneSpectrum R, v.asIdeal ∣ I → ¬v.asIdeal ∣ J := by
  simp only [Ideal.dvd_iff_le, Ideal.isCoprime_iff_sup_eq]
  refine ⟨fun h v hv hJ ↦ v.isPrime.ne_top (top_le_iff.mp (h ▸ sup_le hJ hv)), fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
  exact h ⟨P, hP.isPrime, fun hP0 ↦ hI (le_bot_iff.mp (hP0 ▸ le_sup_right.trans hle))⟩
    (le_sup_right.trans hle) (le_sup_left.trans hle)

open FractionalIdeal in
/-- **Clearing denominators prime to an ideal.** In a Dedekind domain `R` with fraction field `K`,
an element `x ∈ K` of nonnegative valuation at every height-one prime dividing the nonzero ideal `I`
is a fraction `y / c` with `c ≠ 0` and `c ≡ 1 mod I`. Write `x = p / q` and `(p) = G X`,
`(q) = G Y` with `G = (p) + (q)`, so that `X + Y = R`; then `Y` is prime to `I` (at `v ∣ I` with
`v ∣ Y` one would get `v(x) = v(X) - v(Y) < 0`), and any `c ∈ Y` with `c ≡ 1 mod I` has
`c p ∈ G Y = (q)`. (Not in NSW; the approximation step behind the finiteness of ray class groups,
cf. NSW (8.3.14).) -/
-- blueprint: thm:ray-class-group-finite
theorem exists_div_eq_of_count_nonneg {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {I : Ideal R} (hI : I ≠ ⊥) {x : K}
    (hx : ∀ v : HeightOneSpectrum R, v.asIdeal ∣ I → 0 ≤ count K v (spanSingleton R⁰ x)) :
    ∃ y c : R, c ≠ 0 ∧ c - 1 ∈ I ∧ algebraMap R K y / algebraMap R K c = x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, 1, one_ne_zero, by simp, by simp⟩
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective R x
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hx0
  have hspan {z : R} (hz : z ≠ 0) : Ideal.span {z} ≠ 0 := by simpa using hz
  -- `G = (p) + (q)`, `(p) = G X`, `(q) = G Y` and `X + Y = R`
  obtain ⟨X, hX⟩ := Ideal.dvd_iff_le.mpr
    (le_sup_left : Ideal.span {p} ≤ Ideal.span {p} ⊔ Ideal.span {q})
  obtain ⟨Y, hY⟩ := Ideal.dvd_iff_le.mpr
    (le_sup_right : Ideal.span {q} ≤ Ideal.span {p} ⊔ Ideal.span {q})
  set G := Ideal.span {p} ⊔ Ideal.span {q}
  have hG0 : G ≠ 0 := by
    rw [Ideal.zero_eq_bot]
    exact ne_bot_of_le_ne_bot (hspan hp0) le_sup_left
  have hX0 : X ≠ 0 := by
    rintro rfl
    exact hspan hp0 (by rw [hX, mul_zero])
  have hY0 : Y ≠ 0 := by
    rintro rfl
    exact hspan hq0 (by rw [hY, mul_zero])
  have hXY : X ⊔ Y = ⊤ := mul_left_cancel₀ hG0 (by rw [Ideal.mul_sup, ← hX, ← hY, Ideal.mul_top])
  -- `Y` is prime to `I`
  have hYI : IsCoprime Y I := by
    refine (isCoprime_iff_forall_not_dvd hI).2 fun v hv hYv ↦ ?_
    have hXv : ¬v.asIdeal ∣ X := fun hXv ↦ v.isPrime.ne_top <| top_le_iff.mp <|
      hXY ▸ sup_le (Ideal.le_of_dvd hXv) (Ideal.le_of_dvd hYv)
    have hG0' : (G : FractionalIdeal R⁰ K) ≠ 0 := coeIdeal_ne_zero.mpr hG0
    have hX0' : (X : FractionalIdeal R⁰ K) ≠ 0 := coeIdeal_ne_zero.mpr hX0
    have hY0' : (Y : FractionalIdeal R⁰ K) ≠ 0 := coeIdeal_ne_zero.mpr hY0
    -- `v(p / q) = v(X) - v(Y)`, with `v(X) = 0` and `v(Y) ≥ 1`
    have hcount : count K v (spanSingleton R⁰ (algebraMap R K p / algebraMap R K q)) =
        count K v (X : FractionalIdeal R⁰ K) - count K v (Y : FractionalIdeal R⁰ K) := by
      rw [div_eq_mul_inv, map_mul, ← spanSingleton_inv, ← coeIdeal_span_singleton,
        ← coeIdeal_span_singleton, hX, hY, coeIdeal_mul, coeIdeal_mul,
        count_mul K v (mul_ne_zero hG0' hX0') (inv_ne_zero (mul_ne_zero hG0' hY0')), count_inv,
        count_mul K v hG0' hX0', count_mul K v hG0' hY0']
      ring
    have hX1 : count K v (X : FractionalIdeal R⁰ K) = 0 :=
      (count_coeIdeal_eq_zero_iff K v hX0).2 hXv
    have hY1 : 1 ≤ count K v (Y : FractionalIdeal R⁰ K) := count_self K v ▸
      count_mono K v hY0' ((coeIdeal_le_coeIdeal K).mpr (Ideal.le_of_dvd hYv))
    have := hx v hv
    omega
  obtain ⟨c, hc, m, hm, hcm⟩ := Ideal.isCoprime_iff_exists.mp hYI
  rcases eq_or_ne c 0 with rfl | hc0
  · -- then `1 = m ∈ I`, so `I = R` and the denominator `q` will do
    rw [zero_add] at hcm
    have hItop : I = ⊤ := I.eq_top_iff_one.mpr (hcm ▸ hm)
    exact ⟨p, q, hq0, hItop ▸ Submodule.mem_top, rfl⟩
  -- `c p ∈ G Y = (q)`
  have hcp : c * p ∈ Ideal.span {q} := by
    rw [hY, mul_comm]
    exact Ideal.mul_mem_mul hc (Ideal.mem_sup_left (Ideal.mem_span_singleton_self p))
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hcp
  refine ⟨y, c, hc0, ?_, ?_⟩
  · rw [show c - 1 = -m by linear_combination hcm]
    exact I.neg_mem hm
  · rw [div_eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hc0)
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq), ← map_mul, ← map_mul, hy,
      mul_comm]

end IsDedekindDomain

namespace NumberField

variable (K : Type) [Field K] [NumberField K]

/-- A **modulus** `𝔪 = (𝔪_f, 𝔪_∞)` of a number field: a nonzero ideal of `𝓞 K` and a finite set of
real places. (Function fields: `𝔪_∞ = ∅`.) -/
-- blueprint: def:modulus
structure Modulus where
  /-- The finite part `𝔪_f`, a nonzero ideal of `𝓞 K`. -/
  finite : Ideal (𝓞 K)
  /-- The finite part is nonzero. -/
  finite_ne_bot : finite ≠ ⊥
  /-- The infinite part `𝔪_∞`, a finite set of real places. -/
  infinite : Finset {v : InfinitePlace K // v.IsReal}

variable {K}

/-- `I^𝔪`: the invertible fractional ideals of `𝓞 K` prime to `𝔪_f` (valuation zero at every prime
dividing `𝔪_f`). (Not in NSW; cf. the proof of NSW (8.3.14).) -/
-- blueprint: def:ray-class-group
def Modulus.idealsCoprime (𝔪 : Modulus K) : Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ where
  carrier := {I | ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔪.finite →
    FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) = 0}
  one_mem' v _ := FractionalIdeal.count_one K v
  mul_mem' {I J} hI hJ v hv := by
    rw [Units.val_mul, FractionalIdeal.count_mul K v I.ne_zero J.ne_zero, hI v hv, hJ v hv,
      add_zero]
  inv_mem' {I} hI v hv := by
    rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, hI v hv, neg_zero]

/-- Membership in `I^𝔪`: valuation zero at every prime dividing `𝔪_f`. -/
-- blueprint: def:ray-class-group
theorem Modulus.mem_idealsCoprime {𝔪 : Modulus K} {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} :
    I ∈ 𝔪.idealsCoprime ↔ ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔪.finite →
      FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) = 0 :=
  Iff.rfl

/-- An invertible fractional ideal given by an integral ideal `J` lies in `I^𝔪` iff `J` is prime to
`𝔪_f` (`(J) + 𝔪_f = (1)`). (Not in NSW; cf. the proof of NSW (8.3.14).) -/
-- blueprint: def:ray-class-group
theorem Modulus.mem_idealsCoprime_iff_isCoprime {𝔪 : Modulus K}
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {J : Ideal (𝓞 K)}
    (hIJ : (I : FractionalIdeal (𝓞 K)⁰ K) = J) :
    I ∈ 𝔪.idealsCoprime ↔ IsCoprime J 𝔪.finite := by
  have hJ : J ≠ 0 := by
    rintro rfl
    exact I.ne_zero (by rw [hIJ, Ideal.zero_eq_bot, FractionalIdeal.coeIdeal_bot])
  rw [Modulus.mem_idealsCoprime, isCoprime_iff_forall_not_dvd 𝔪.finite_ne_bot, hIJ]
  exact forall₂_congr fun v _ ↦ FractionalIdeal.count_coeIdeal_eq_zero_iff K v hJ

/-- `K_{𝔪,1}`: the elements `a ∈ Kˣ` with `a ≡ 1 mod^× 𝔪_f` (`a = b / c`, `c` prime to `𝔪_f`,
`b ≡ c mod 𝔪_f`) which are positive at the real places of `𝔪_∞`. It is closed under products since
`bb' - cc' = b (b' - c') + c' (b - c)`, and under inverses since `a⁻¹ = c / b` with `b` prime to
`𝔪_f` (as `c ≡ b mod 𝔪_f`). (Not in NSW; cf. the proof of NSW (8.3.14).) -/
-- blueprint: def:ray-class-group
def Modulus.raySubgroup (𝔪 : Modulus K) : Subgroup Kˣ where
  carrier := {a | (∃ b c : 𝓞 K, IsCoprime (Ideal.span {c}) 𝔪.finite ∧ b - c ∈ 𝔪.finite ∧
      (a : K) = algebraMap (𝓞 K) K b / algebraMap (𝓞 K) K c) ∧
    ∀ v ∈ 𝔪.infinite, 0 < InfinitePlace.embedding_of_isReal v.property (a : K)}
  one_mem' := by
    refine ⟨⟨1, 1, ?_, by simp, by simp⟩, fun v _ ↦ by simp⟩
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top]
    exact isCoprime_one_left
  mul_mem' := by
    rintro a a' ⟨⟨b, c, hc, hbc, ha⟩, hpos⟩ ⟨⟨b', c', hc', hbc', ha'⟩, hpos'⟩
    refine ⟨⟨b * b', c * c', ?_, ?_, ?_⟩, fun v hv ↦ ?_⟩
    · rw [← Ideal.span_singleton_mul_span_singleton]
      exact hc.mul_left hc'
    · -- `bb' - cc' = b (b' - c') + c' (b - c)`
      rw [show b * b' - c * c' = b * (b' - c') + c' * (b - c) by ring]
      exact 𝔪.finite.add_mem (𝔪.finite.mul_mem_left _ hbc') (𝔪.finite.mul_mem_left _ hbc)
    · rw [Units.val_mul, ha, ha', map_mul, map_mul, div_mul_div_comm]
    · rw [Units.val_mul, map_mul]
      exact mul_pos (hpos v hv) (hpos' v hv)
  inv_mem' := by
    rintro a ⟨⟨b, c, hc, hbc, ha⟩, hpos⟩
    refine ⟨⟨c, b, ?_, ?_, ?_⟩, fun v hv ↦ ?_⟩
    · -- `(b) + 𝔪_f ⊇ (c) + 𝔪_f = (1)`, since `c = b - (b - c)` with `b - c ∈ 𝔪_f`
      rw [Ideal.isCoprime_iff_sup_eq] at hc ⊢
      rw [eq_top_iff, ← hc]
      refine sup_le ?_ le_sup_right
      rw [Ideal.span_le, Set.singleton_subset_iff, show c = b - (b - c) by ring]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self b))
        (Ideal.mem_sup_right hbc)
    · rw [← neg_sub]
      exact 𝔪.finite.neg_mem hbc
    · rw [Units.val_inv_eq_inv_val, ha, inv_div]
    · rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_pos.mpr (hpos v hv)

omit [NumberField K] in
/-- Membership in `K_{𝔪,1}`: `a = b / c` with `c` prime to `𝔪_f` and `b ≡ c mod 𝔪_f`, and `a`
positive at the real places of `𝔪_∞`. -/
-- blueprint: def:ray-class-group
theorem Modulus.mem_raySubgroup {𝔪 : Modulus K} {a : Kˣ} :
    a ∈ 𝔪.raySubgroup ↔ (∃ b c : 𝓞 K, IsCoprime (Ideal.span {c}) 𝔪.finite ∧ b - c ∈ 𝔪.finite ∧
      (a : K) = algebraMap (𝓞 K) K b / algebraMap (𝓞 K) K c) ∧
      ∀ v ∈ 𝔪.infinite, 0 < InfinitePlace.embedding_of_isReal v.property (a : K) :=
  Iff.rfl

/-- `P_{𝔪,1} ≤ I^𝔪`: the principal ideal `(a)` of `a ∈ K_{𝔪,1}` is prime to `𝔪_f`. Writing
`a = b / c`, neither `c` (as `(c) + 𝔪_f = (1)`) nor `b` (as `b ≡ c mod 𝔪_f`) lies in a prime
`𝔭 ∣ 𝔪_f`, so `v_𝔭(a) = v_𝔭(b) - v_𝔭(c) = 0`. -/
-- blueprint: def:ray-class-group
theorem Modulus.map_raySubgroup_le_idealsCoprime (𝔪 : Modulus K) :
    𝔪.raySubgroup.map (toPrincipalIdeal (𝓞 K) K) ≤ 𝔪.idealsCoprime := by
  rintro _ ⟨a, ⟨⟨b, c, hc, hbc, ha⟩, -⟩, rfl⟩ v hv
  have hv' : 𝔪.finite ≤ v.asIdeal := Ideal.le_of_dvd hv
  have hcv : c ∉ v.asIdeal := fun hcv ↦ v.isPrime.ne_top <| eq_top_iff.2 <|
    (Ideal.isCoprime_iff_sup_eq.1 hc).symm.le.trans
      (sup_le ((Ideal.span_singleton_le_iff_mem _).2 hcv) hv')
  have hbv : b ∉ v.asIdeal := fun hbv ↦ hcv <| by
    simpa using v.asIdeal.sub_mem hbv (hv' hbc)
  have hne (x : 𝓞 K) (hx : x ∉ v.asIdeal) :
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K x) ≠ 0 := by
    rw [FractionalIdeal.spanSingleton_ne_zero_iff, ne_eq, FaithfulSMul.algebraMap_eq_zero_iff]
    rintro rfl
    exact hx v.asIdeal.zero_mem
  rw [coe_toPrincipalIdeal, ha, map_div₀, div_eq_mul_inv,
    FractionalIdeal.count_mul K v (hne b hbv) (inv_ne_zero (hne c hcv)),
    FractionalIdeal.count_inv,
    FractionalIdeal.count_spanSingleton_algebraMap_eq_zero_of_notMem K v hbv,
    FractionalIdeal.count_spanSingleton_algebraMap_eq_zero_of_notMem K v hcv, neg_zero, add_zero]

/-- The **ray class group** `Cl_𝔪 = I^𝔪 / P_{𝔪,1}`: fractional ideals prime to `𝔪_f` modulo the
principal ideals generated by elements of `K_{𝔪,1}`. (Not in NSW, which works idèlically; cf. NSW
(8.3.14), whose proof identifies `I_k / kˣ U_k` with the narrow class group.) -/
-- blueprint: def:ray-class-group
def RayClassGroup (𝔪 : Modulus K) : Type :=
  𝔪.idealsCoprime ⧸ (𝔪.raySubgroup.map (toPrincipalIdeal (𝓞 K) K)).subgroupOf 𝔪.idealsCoprime

instance (𝔪 : Modulus K) : CommGroup (RayClassGroup 𝔪) :=
  inferInstanceAs <| CommGroup (𝔪.idealsCoprime ⧸
    (𝔪.raySubgroup.map (toPrincipalIdeal (𝓞 K) K)).subgroupOf 𝔪.idealsCoprime)

/-- The class in `Cl_𝔪` of a fractional ideal prime to `𝔪_f`. -/
-- blueprint: def:ray-class-group
def RayClassGroup.mk (𝔪 : Modulus K) : 𝔪.idealsCoprime →* RayClassGroup 𝔪 :=
  QuotientGroup.mk' _

/-- Every ray class is the class of a fractional ideal prime to `𝔪_f`. -/
-- blueprint: def:ray-class-group
theorem RayClassGroup.mk_surjective (𝔪 : Modulus K) : Function.Surjective (mk 𝔪) :=
  QuotientGroup.mk'_surjective _

/-- Two fractional ideals prime to `𝔪_f` have the same ray class iff they differ by the principal
ideal of an element of `K_{𝔪,1}`. -/
-- blueprint: def:ray-class-group
theorem RayClassGroup.mk_eq_mk_iff {𝔪 : Modulus K} {I J : 𝔪.idealsCoprime} :
    mk 𝔪 I = mk 𝔪 J ↔ ∃ a ∈ 𝔪.raySubgroup,
      (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) * toPrincipalIdeal (𝓞 K) K a = J := by
  refine QuotientGroup.eq.trans
    ⟨fun ⟨a, ha, haIJ⟩ ↦ ⟨a, ha, ?_⟩, fun ⟨a, ha, haIJ⟩ ↦ ⟨a, ha, ?_⟩⟩
  · rw [haIJ, Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
  · rw [Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inv, ← haIJ, inv_mul_cancel_left]

/-- A fractional ideal prime to `𝔪_f` has trivial ray class iff it lies in `P_{𝔪,1}`. -/
-- blueprint: def:ray-class-group
theorem RayClassGroup.mk_eq_one_iff {𝔪 : Modulus K} {I : 𝔪.idealsCoprime} :
    mk 𝔪 I = 1 ↔
      (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) ∈ 𝔪.raySubgroup.map (toPrincipalIdeal (𝓞 K) K) :=
  QuotientGroup.eq_one_iff I

/-- The natural map `Cl_𝔪 → Cl(𝓞 K)`, induced by the inclusion of `I^𝔪` in the invertible
fractional ideals; it is well defined since `P_{𝔪,1}` consists of principal ideals. (Not in NSW;
cf. NSW (8.3.14).) -/
-- blueprint: thm:ray-class-group-finite
def RayClassGroup.toClassGroup (𝔪 : Modulus K) : RayClassGroup 𝔪 →* ClassGroup (𝓞 K) :=
  QuotientGroup.lift _ ((ClassGroup.mk K).comp 𝔪.idealsCoprime.subtype) <| by
    rintro ⟨_, -⟩ ⟨a, -, rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, ClassGroup.mk_eq_one_iff,
      coe_toPrincipalIdeal, FractionalIdeal.coeToSubmodule_spanSingleton]
    exact ⟨⟨a, rfl⟩⟩

/-- `Cl_𝔪 → Cl(𝓞 K)` sends the ray class of `I` to its ideal class. -/
-- blueprint: thm:ray-class-group-finite
@[simp]
theorem RayClassGroup.toClassGroup_mk (𝔪 : Modulus K) (I : 𝔪.idealsCoprime) :
    toClassGroup 𝔪 (mk 𝔪 I) = ClassGroup.mk K (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :=
  rfl

/-- **Ray class groups are finite.** The map `Cl_𝔪 → Cl(𝓞 K)` has finite image, and its kernel is
finite: a kernel class is the class of a principal ideal `(a)` prime to `𝔪_f`; writing `a = s / c`
with `c ≡ 1 mod 𝔪_f` (`IsDedekindDomain.exists_div_eq_of_count_nonneg`), `c² ∈ K_{𝔪,1}` and
`(c²) (a) = (c s)`, so it is the class of an integral ideal `(b)` prime to `𝔪_f`, and the class of
such a `(b)` only depends on `b mod 𝔪_f` and on the signs of `b` at the real places (if they agree
for `b` and `b'`, then `b' / b ∈ K_{𝔪,1}`). Hence the kernel injects into the finite set
`𝓞 K ⧸ 𝔪_f × ({real places} → Prop)`; it is a quotient of `(𝓞 K / 𝔪_f)ˣ × {±1}^{𝔪_∞}`. (Not in
NSW; NSW (8.3.14) quotes as known the finiteness of the narrow class group `Cl⁰(k)`, the case
`𝔪_f = 𝓞 K` with `𝔪_∞` all real places.) -/
-- blueprint: thm:ray-class-group-finite
theorem RayClassGroup.finite (𝔪 : Modulus K) : Finite (RayClassGroup 𝔪) := by
  refine (MonoidHom.finite_iff_finite_ker_range (toClassGroup 𝔪)).2 ⟨?_, inferInstance⟩
  have := Ring.HasFiniteQuotients.finiteQuotient 𝔪.finite_ne_bot
  -- every class in the kernel is the class of an integral principal ideal `(b)`
  have key (x : (toClassGroup 𝔪).ker) : ∃ (b : 𝓞 K) (J : 𝔪.idealsCoprime),
      ((J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton _ (algebraMap (𝓞 K) K b) ∧
      (x : RayClassGroup 𝔪) = mk 𝔪 J := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨I, rfl⟩ := mk_surjective 𝔪 x
    rw [MonoidHom.mem_ker, toClassGroup_mk, ClassGroup.mk_eq_one_iff] at hx
    obtain ⟨a, ha⟩ := hx.principal
    replace ha : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton _ a := by
      rw [← FractionalIdeal.coeToSubmodule_inj, ha, FractionalIdeal.coeToSubmodule_spanSingleton]
    -- `a = s / c` with `c ≡ 1 mod 𝔪_f`
    obtain ⟨s, c, hc0, hc1, hsc⟩ := exists_div_eq_of_count_nonneg 𝔪.finite_ne_bot (x := a)
      fun v hv ↦ (ha ▸ I.property v hv).ge
    have hc0' : algebraMap (𝓞 K) K c ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hc0
    -- `t = c²` lies in `K_{𝔪,1}`, and `(t) (a) = (c s)`
    let t : Kˣ := Units.mk0 (algebraMap (𝓞 K) K (c * c)) (by
      rw [map_mul]
      exact mul_ne_zero hc0' hc0')
    have ht : t ∈ 𝔪.raySubgroup := by
      refine ⟨⟨c * c, 1, ?_, ?_, by simp [t]⟩, fun v _ ↦ ?_⟩
      · rw [Ideal.span_singleton_one, ← Ideal.one_eq_top]
        exact isCoprime_one_left
      · rw [show c * c - 1 = (c + 1) * (c - 1) by ring]
        exact 𝔪.finite.mul_mem_left _ hc1
      · simp only [t, Units.val_mk0, map_mul]
        exact mul_self_pos.mpr ((map_ne_zero _).mpr hc0')
    refine ⟨c * s, ⟨toPrincipalIdeal _ K t, 𝔪.map_raySubgroup_le_idealsCoprime ⟨t, ht, rfl⟩⟩ * I,
      ?_, ?_⟩
    · rw [Subgroup.coe_mul, Units.val_mul, coe_toPrincipalIdeal, ha, ← map_mul, ← hsc]
      congr 1
      simp only [t, Units.val_mk0, map_mul]
      field_simp
    · rw [map_mul, eq_comm, mul_eq_right, mk_eq_one_iff]
      exact ⟨t, ht, rfl⟩
  choose b J hJ hxJ using key
  refine Finite.of_injective (fun x ↦ (Ideal.Quotient.mk 𝔪.finite (b x),
    fun v : {v : InfinitePlace K // v.IsReal} ↦
      0 < InfinitePlace.embedding_of_isReal v.property (algebraMap (𝓞 K) K (b x)))) fun x y hxy ↦ ?_
  obtain ⟨hres, hsign⟩ := Prod.mk.inj hxy
  -- the generators `b x`, `b y` are nonzero and prime to `𝔪_f`
  have hb0 (z) : algebraMap (𝓞 K) K (b z) ≠ 0 := fun h ↦
    (J z : (FractionalIdeal (𝓞 K)⁰ K)ˣ).ne_zero (by rw [hJ z, h, map_zero])
  have hbcop (z) : IsCoprime (Ideal.span {b z}) 𝔪.finite :=
    (Modulus.mem_idealsCoprime_iff_isCoprime
      ((hJ z).trans (FractionalIdeal.coeIdeal_span_singleton _).symm)).1 (J z).property
  apply Subtype.ext
  rw [hxJ x, hxJ y, mk_eq_mk_iff]
  -- `u = b y / b x` lies in `K_{𝔪,1}`, and `(b x) (u) = (b y)`
  refine ⟨Units.mk0 (algebraMap _ K (b y) / algebraMap _ K (b x)) (div_ne_zero (hb0 y) (hb0 x)),
    ⟨⟨b y, b x, hbcop x, Ideal.Quotient.eq.mp hres.symm, rfl⟩, fun v _ ↦ ?_⟩, ?_⟩
  · have hsv := (congrFun hsign v).to_iff
    have hx0 := (map_ne_zero (InfinitePlace.embedding_of_isReal v.property)).mpr (hb0 x)
    have hy0 := (map_ne_zero (InfinitePlace.embedding_of_isReal v.property)).mpr (hb0 y)
    rw [Units.val_mk0, map_div₀]
    rcases hx0.lt_or_gt with h | h
    · exact div_pos_of_neg_of_neg (hy0.lt_or_gt.resolve_right fun h' ↦ h.not_gt (hsv.mpr h')) h
    · exact div_pos (hsv.mp h) h
  · apply Units.ext
    rw [Units.val_mul, coe_toPrincipalIdeal, hJ x, hJ y, Units.val_mk0, ← map_mul]
    congr 1
    field_simp [hb0 x]

/-- `Cl_𝔪 → Cl(𝓞 K)` is surjective: every ideal class contains an integral ideal prime to `𝔪_f`
(Mathlib's `ClassGroup.exists_mk0_eq_and_isCoprime`), which lies in `I^𝔪`. Its kernel is a quotient
of `(𝓞 K / 𝔪_f)ˣ × {±1}^{𝔪_∞}` (see `RayClassGroup.finite`). (Not in NSW; cf. NSW (8.3.14).) -/
-- blueprint: thm:ray-class-group-finite
theorem RayClassGroup.toClassGroup_surjective (𝔪 : Modulus K) :
    Function.Surjective (RayClassGroup.toClassGroup 𝔪) := by
  intro C
  obtain ⟨I, rfl, hI⟩ := ClassGroup.exists_mk0_eq_and_isCoprime C 𝔪.finite_ne_bot
  exact ⟨mk 𝔪 ⟨FractionalIdeal.mk0 K I, (Modulus.mem_idealsCoprime_iff_isCoprime
    (FractionalIdeal.coe_mk0 K I)).2 hI⟩, ClassGroup.mk_mk0 K I⟩

end NumberField
