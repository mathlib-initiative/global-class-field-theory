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
* `NumberField.RayClassGroup`: `Cl_𝔪`.
* `NumberField.RayClassGroup.toClassGroup`: `Cl_𝔪 → Cl(𝓞 K)`.

## Main statements

* `NumberField.RayClassGroup.finite`, `NumberField.RayClassGroup.toClassGroup_surjective`.

## Implementation notes

This file formalises the nodes `def:modulus`, `def:ray-class-group` and
`thm:ray-class-group-finite` of blueprint chapter `chap:ideal-theoretic` (not in NSW, which states
class field theory idèlically; NSW (8.3.14) identifies `I_k / kˣ U_k` with the narrow class group).
`a ≡ 1 mod^× 𝔪_f` means `a = b / c` with `b, c ∈ 𝓞 K`, `c` prime to `𝔪_f` and `b ≡ c mod 𝔪_f`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.3.14)

## Tags

modulus, ray class group, class group, number field
-/

@[expose] public noncomputable section

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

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
  -- an element of `𝓞 K` outside `𝔭` generates a fractional ideal of valuation `0` at `𝔭`
  have key (x : 𝓞 K) (hx : x ∉ v.asIdeal) :
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K x)) =
        0 := by
    have hx0 : Ideal.span {x} ≠ 0 := by
      rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
      rintro rfl
      exact hx v.asIdeal.zero_mem
    rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coeIdeal K v hx0,
      Nat.cast_eq_zero]
    by_contra h
    exact hx <| (Ideal.span_singleton_le_iff_mem _).1 <| Ideal.le_of_dvd <|
      (Associates.count_ne_zero_iff_dvd hx0 v.irreducible).1 h
  have hne (x : 𝓞 K) (hx : x ∉ v.asIdeal) :
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K x) ≠ 0 := by
    rw [FractionalIdeal.spanSingleton_ne_zero_iff, ne_eq, FaithfulSMul.algebraMap_eq_zero_iff]
    rintro rfl
    exact hx v.asIdeal.zero_mem
  rw [coe_toPrincipalIdeal, ha, map_div₀, div_eq_mul_inv,
    FractionalIdeal.count_mul K v (hne b hbv) (inv_ne_zero (hne c hcv)),
    FractionalIdeal.count_inv, key b hbv, key c hcv, neg_zero, add_zero]

/-- The **ray class group** `Cl_𝔪 = I^𝔪 / P_{𝔪,1}`: fractional ideals prime to `𝔪_f` modulo the
principal ideals generated by elements of `K_{𝔪,1}`. (Not in NSW, which works idèlically; cf. NSW
(8.3.14), whose proof identifies `I_k / kˣ U_k` with the narrow class group.) -/
-- blueprint: def:ray-class-group
def RayClassGroup (𝔪 : Modulus K) : Type :=
  𝔪.idealsCoprime ⧸ (𝔪.raySubgroup.map (toPrincipalIdeal (𝓞 K) K)).subgroupOf 𝔪.idealsCoprime

instance (𝔪 : Modulus K) : CommGroup (RayClassGroup 𝔪) :=
  inferInstanceAs <| CommGroup (𝔪.idealsCoprime ⧸
    (𝔪.raySubgroup.map (toPrincipalIdeal (𝓞 K) K)).subgroupOf 𝔪.idealsCoprime)

/-- The natural map `Cl_𝔪 → Cl(𝓞 K)`. -/
-- blueprint: thm:ray-class-group-finite
def RayClassGroup.toClassGroup (𝔪 : Modulus K) : RayClassGroup 𝔪 →* ClassGroup (𝓞 K) :=
  QuotientGroup.lift _ ((ClassGroup.mk K).comp 𝔪.idealsCoprime.subtype) sorry

/-- **Ray class groups are finite**. -/
-- blueprint: thm:ray-class-group-finite
theorem RayClassGroup.finite (𝔪 : Modulus K) : Finite (RayClassGroup 𝔪) :=
  sorry

/-- `Cl_𝔪 → Cl(𝓞 K)` is surjective (every ideal class contains ideals prime to `𝔪_f`), with kernel a
quotient of `(𝓞 K / 𝔪_f)ˣ × {±1}^{𝔪_∞}`. -/
-- blueprint: thm:ray-class-group-finite
theorem RayClassGroup.toClassGroup_surjective (𝔪 : Modulus K) :
    Function.Surjective (RayClassGroup.toClassGroup 𝔪) :=
  sorry

end NumberField
