/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.FundamentalConeCount
public import GlobalClassFieldTheory.Analytic.RayClassCharacter

/-!
# Ideals of bounded norm in a ray class

For a modulus `𝔪` of a number field `K` and a ray class `c ∈ Cl_𝔪`, the number of nonzero integral
ideals prime to `𝔪_f` in `c`, of norm `≤ x`, is asymptotic to
`κ_K φ(𝔪_f) x / (N 𝔪_f · #Cl_𝔪)`, where `κ_K = res_{s=1} ζ_K` and `φ(𝔪_f) = #(𝓞 K / 𝔪_f)ˣ`: every
ray class has the same share of the ideals prime to `𝔪_f`. This is the input of the residues of
the partial zeta functions (`NumberField.partialZeta_residue`).

## Main definitions

* `NumberField.Modulus.residueSign`: the residue modulo `𝔪_f` and the signs at the real places of
  `𝔪_∞` of an integer.
* `NumberField.Modulus.IsRayOne`: `α ≡ 1 mod 𝔪_f` and `α ≫ 0` at `𝔪_∞`.
* `NumberField.Modulus.unitResidueSigns`, `NumberField.Modulus.coprimeResidueSigns`: the
  residue-sign data of the units, and of the integers prime to `𝔪_f`.

## Main statements

* `NumberField.RayClassGroup.tendsto_card_ofIdeal_eq_div`: the count of the ideals of a ray class.
* `NumberField.RayClassGroup.exists_ofIdeal_eq`: every ray class contains a nonzero integral ideal
  prime to `𝔪_f`.
* `NumberField.Modulus.isCoprime_and_ofIdeal_eq_one_iff`: the nonzero integral ideals prime to
  `𝔪_f` with trivial ray class are the principal ideals `(α)` with `α ≡ 1 mod^× 𝔪`.
* `NumberField.Modulus.tendsto_card_integerSet_residueSign_mem_div`: lattice-point counting by
  residue-sign data in the fundamental cone.

## Implementation notes

This file formalises the node `thm:ray-class-ideal-count` of blueprint chapter `chap:analytic`
(sequenced last: no node of chapters 8–10 depends on it). Lattice-point counting in ray classes,
as for Mathlib's `NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop`. For an integral ideal
`J` prime to `𝔪_f` in the class `c⁻¹`, `𝔞 ↦ 𝔞 J` maps the ideals of `c` onto the principal
ideals `(α) ⊆ J` with `α ≡ 1 mod^× 𝔪`; counting their generators in the fundamental cone (up to
the torsion), the condition becomes: the residue-sign data of `α` is that of a unit
(`Modulus.unitResidueSigns`). The elements of `J` with given residue-sign data are the points of a
translate of the lattice of `J 𝔪_f` in an orthant of the fundamental cone
(`NumberField.mixedEmbedding.tendsto_card_le_div_vadd_realOrthant`), so the density of the ray class
`c` is `∑_{t ∈ unitResidueSigns} vol(normLeOne ∩ orthant t) / (w_K N 𝔪_f 2^{-r₂} √|d_K|)`,
independent of `c` (the covolume of `J 𝔪_f` is `N J N 𝔪_f 2^{-r₂} √|d_K|`). The same count for the
ideals prime to `𝔪_f` of an ideal class (`Modulus.coprimeResidueSigns`, through the partition of the
mixed space into orthants) gives the density
`φ(𝔪_f) vol(normLeOne) / (w_K N 𝔪_f 2^{-r₂} √|d_K|)`, and `vol(normLeOne) = 2^{r₁} π^{r₂} R_K`
(`volume_normLeOne`). Both sums count the ideals prime to `𝔪_f`, so `#Cl_𝔪` times the density of a
ray class is `h_K` times that of an ideal class, which is `κ_K φ(𝔪_f) / N 𝔪_f`: no exact sequence
`(𝓞 K / 𝔪_f)ˣ × {±1}^{𝔪_∞} → Cl_𝔪 → Cl(𝓞 K) → 1` is needed.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.2), (9.1.3)
  (statements only; the analytic theory is not in NSW)

## Tags

ray class group, lattice points, ideal counting, Dedekind zeta function
-/

@[expose] public noncomputable section

open scoped Topology
open Filter MeasureTheory

/-! ### Units modulo an ideal -/

namespace Ideal

variable {R : Type*} [CommRing R]

/-- An element is a unit modulo `I` iff it generates an ideal coprime to `I`. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem isUnit_quotient_mk_iff_isCoprime {I : Ideal R} (γ : R) :
    IsUnit (Ideal.Quotient.mk I γ) ↔ IsCoprime (Ideal.span {γ}) I := by
  rw [Ideal.isCoprime_iff_exists]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (R ⧸ I)ˣ).val
    have h1 : Ideal.Quotient.mk I (γ * y) = 1 := by
      rw [map_mul, hy, ← hu, Units.mul_inv]
    refine ⟨γ * y, Ideal.mem_span_singleton.mpr (dvd_mul_right γ y), 1 - γ * y, ?_, by ring⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h1, sub_self]
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp ha
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I y) ?_
    rw [← map_mul, show γ * y = 1 - b by linear_combination hab, map_sub, map_one,
      Ideal.Quotient.eq_zero_iff_mem.mpr hb, sub_zero]

/-- An element congruent to `1` modulo `I` generates an ideal coprime to `I`. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem isCoprime_span_singleton_of_sub_one_mem {I : Ideal R} {α : R}
    (hα : α - 1 ∈ I) : IsCoprime (Ideal.span {α}) I := by
  rw [Ideal.isCoprime_iff_exists]
  exact ⟨α, Ideal.mem_span_singleton_self α, -(α - 1), I.neg_mem hα, by ring⟩

/-- If `c` generates an ideal coprime to `I` and `c y ∈ I`, then `y ∈ I`. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem mem_of_mul_mem_of_isCoprime {I : Ideal R} {c y : R}
    (hc : IsCoprime (Ideal.span {c}) I) (h : c * y ∈ I) : y ∈ I := by
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp hc
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp ha
  rw [show y = z * (c * y) + y * b by linear_combination (-y) * hab]
  exact I.add_mem (I.mul_mem_left z h) (I.mul_mem_left y hb)

end Ideal

/-- Splitting a count along a nowhere-zero `ℕ`-valued map with finite fibres: the elements with
value `≤ n` are those with value in `[1, n]`. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem Nat.card_le_eq_sum_Icc_card_eq {S : Type*} (N : S → ℕ) (hN : ∀ s, N s ≠ 0)
    (hfin : ∀ n, Finite {s // N s = n}) (n : ℕ) :
    Nat.card {s // N s ≤ n} = ∑ k ∈ Finset.Icc 1 n, Nat.card {s // N s = k} := by
  let f : {s // N s ≤ n} → Finset.Icc 1 n := fun s ↦
    ⟨N s.val, Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (hN s.val), s.prop⟩⟩
  have hfib (k : Finset.Icc 1 n) : {s // f s = k} ≃ {s // N s = k} :=
    { toFun := fun s ↦ ⟨s.val.val, congrArg Subtype.val s.prop⟩
      invFun := fun s ↦ ⟨⟨s.val, by rw [s.prop]; exact (Finset.mem_Icc.mp k.prop).2⟩,
        Subtype.ext s.prop⟩
      left_inv := fun s ↦ rfl
      right_inv := fun s ↦ rfl }
  have : ∀ k, Finite {s // f s = k} := fun k ↦ Finite.of_equiv _ (hfib k).symm
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma,
    ← Finset.sum_coe_sort (Finset.Icc 1 n) (fun k ↦ Nat.card {s // N s = k})]
  exact Fintype.sum_congr _ _ fun k ↦ Nat.card_congr (hfib k)

namespace NumberField

open mixedEmbedding fundamentalCone NumberField.Units InfinitePlace
open scoped nonZeroDivisors Pointwise

variable {K : Type} [Field K] [NumberField K]

/-- The residue modulo `𝔪_f` and the signs at the real places of `𝔪_∞` of an integer: the data
on which the ray class of a principal ideal `(a)` prime to `𝔪_f` depends. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
def Modulus.residueSign (𝔪 : Modulus K) (a : 𝓞 K) : (𝓞 K ⧸ 𝔪.finite) × (𝔪.infinite → Bool) :=
  (Ideal.Quotient.mk 𝔪.finite a,
    fun w ↦ decide (0 < InfinitePlace.embedding_of_isReal w.val.prop (a : K)))

omit [NumberField K] in
/-- For `J` prime to `𝔪_f` and `β ∈ J` with `β ≡ r mod 𝔪_f`, the elements of `J` congruent to `r`
modulo `𝔪_f` are the translate `β + J 𝔪_f`. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem Modulus.mem_and_sub_mem_iff (𝔪 : Modulus K) {J : Ideal (𝓞 K)} (hJ : IsCoprime J 𝔪.finite)
    {β r : 𝓞 K} (hβJ : β ∈ J) (hβr : β - r ∈ 𝔪.finite) (γ : 𝓞 K) :
    (γ ∈ J ∧ γ - r ∈ 𝔪.finite) ↔ γ - β ∈ J * 𝔪.finite := by
  rw [Ideal.mul_eq_inf_of_isCoprime hJ, Submodule.mem_inf]
  refine ⟨fun ⟨hγJ, hγr⟩ ↦ ⟨J.sub_mem hγJ hβJ, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [show γ - β = (γ - r) - (β - r) by ring]
    exact 𝔪.finite.sub_mem hγr hβr
  · rw [show γ = β + (γ - β) by ring]
    exact J.add_mem hβJ h1
  · rw [show γ - r = (γ - β) + (β - r) by ring]
    exact 𝔪.finite.add_mem h2 hβr

open scoped Classical in
/-- The elements of `integerSet K` lying in `J`, of norm `≤ T`, whose preimage has residue `r` mod
`𝔪_f` and signs `ε` at `𝔪_∞`, are the points of the translate `β + J 𝔪_f` of the lattice of
`J 𝔪_f` (for `β ∈ J`, `β ≡ r mod 𝔪_f`) in the orthant `ε` of the fundamental cone of norm `≤ T`.
(Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem Modulus.card_integerSet_residueSign_eq (𝔪 : Modulus K) {J : Ideal (𝓞 K)}
    (hJ : IsCoprime J 𝔪.finite) (hJ𝔫 : J * 𝔪.finite ∈ (Ideal (𝓞 K))⁰) {β r : 𝓞 K} (hβJ : β ∈ J)
    (hβr : β - r ∈ 𝔪.finite) (ε : 𝔪.infinite → Bool) (T : ℝ) :
    Nat.card {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ J ∧
      𝔪.residueSign (preimageOfMemIntegerSet a) = (Ideal.Quotient.mk _ r, ε) ∧
      mixedEmbedding.norm (a : mixedSpace K) ≤ T} =
    Nat.card ({x ∈ fundamentalCone K ∩ realOrthant 𝔪.infinite ε | mixedEmbedding.norm x ≤ T} ∩
      (mixedEmbedding K β +ᵥ (idealLattice K (FractionalIdeal.mk0 K ⟨J * 𝔪.finite, hJ𝔫⟩) :
        Set (mixedSpace K))) : Set (mixedSpace K)) := by
  -- the conditions on `γ = preimage a`, in terms of `x = mixedEmbedding γ`
  have key (γ : 𝓞 K) : (γ ∈ J ∧ 𝔪.residueSign γ = (Ideal.Quotient.mk _ r, ε)) ↔
      (mixedEmbedding K γ ∈ realOrthant 𝔪.infinite ε ∧
        mixedEmbedding K γ ∈ mixedEmbedding K β +ᵥ
          (idealLattice K (FractionalIdeal.mk0 K ⟨J * 𝔪.finite, hJ𝔫⟩) : Set (mixedSpace K))) := by
    have hΛ (y : 𝓞 K) : mixedEmbedding K (y : K) ∈ (idealLattice K
        (FractionalIdeal.mk0 K ⟨J * 𝔪.finite, hJ𝔫⟩) : Set (mixedSpace K)) ↔
          y ∈ J * 𝔪.finite := by
      rw [SetLike.mem_coe, mem_idealLattice]
      constructor
      · rintro ⟨z, hz, hzy⟩
        rw [(mixedEmbedding_injective K) hzy, SetLike.mem_coe, FractionalIdeal.coe_mk0,
          FractionalIdeal.mem_coeIdeal] at hz
        obtain ⟨y', hy', hy'y⟩ := hz
        rw [RingOfIntegers.coe_eq_algebraMap, (IsFractionRing.injective (𝓞 K) K).eq_iff] at hy'y
        exact hy'y ▸ hy'
      · intro hy
        refine ⟨y, ?_, rfl⟩
        rw [SetLike.mem_coe, FractionalIdeal.coe_mk0, RingOfIntegers.coe_eq_algebraMap]
        exact FractionalIdeal.mem_coeIdeal_of_mem _ hy
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, ← map_sub,
      show (γ : K) - (β : K) = ((γ - β : 𝓞 K) : K) by push_cast; ring, hΛ,
      ← 𝔪.mem_and_sub_mem_iff hJ hβJ hβr, Modulus.residueSign, Prod.mk.injEq,
      Ideal.Quotient.eq, funext_iff, mem_realOrthant]
    simp only [mixedEmbedding_apply_isReal]
    constructor
    · rintro ⟨hγJ, hγr, hε⟩
      exact ⟨fun w ↦ by rw [← hε w, decide_eq_true_iff], hγJ, hγr⟩
    · rintro ⟨hε, hγJ, hγr⟩
      exact ⟨hγJ, hγr, fun w ↦ Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff]; exact hε w)⟩
  -- the points of the translate are images of integers
  have hpt (x : mixedSpace K) (hx : x ∈ mixedEmbedding K β +ᵥ
      (idealLattice K (FractionalIdeal.mk0 K ⟨J * 𝔪.finite, hJ𝔫⟩) : Set (mixedSpace K))) :
      ∃ γ : 𝓞 K, mixedEmbedding K γ = x := by
    obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.mp hx
    obtain ⟨z, hz, rfl⟩ := (mem_idealLattice K _).mp hy
    rw [SetLike.mem_coe, FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hz
    obtain ⟨δ, -, rfl⟩ := hz
    exact ⟨β + δ, by rw [vadd_eq_add, ← map_add]; push_cast; rfl⟩
  refine Nat.card_congr (Equiv.ofBijective (fun a ↦ ⟨a.val.val, ?_⟩) ⟨fun a b h ↦ ?_, fun x ↦ ?_⟩)
  · have h := (key _).mp ⟨a.prop.1, a.prop.2.1⟩
    rw [mixedEmbedding_preimageOfMemIntegerSet] at h
    exact ⟨⟨⟨a.val.prop.1, h.1⟩, a.prop.2.2⟩, h.2⟩
  · have h' := congrArg Subtype.val h
    simp only at h'
    exact Subtype.ext (Subtype.ext h')
  · obtain ⟨⟨⟨hxF, hxO⟩, hxT⟩, hxΛ⟩ := x.prop
    obtain ⟨γ, hγ⟩ := hpt x hxΛ
    have hxI : x.val ∈ integerSet K := mem_integerSet.mpr ⟨hxF, γ, hγ⟩
    have hpre : (preimageOfMemIntegerSet ⟨x.val, hxI⟩ : 𝓞 K) = γ := by
      apply RingOfIntegers.coe_injective
      apply mixedEmbedding_injective K
      rw [mixedEmbedding_preimageOfMemIntegerSet, hγ]
    obtain ⟨hγJ, hγt⟩ := (key γ).mpr ⟨hγ ▸ hxO, hγ ▸ hxΛ⟩
    exact ⟨⟨⟨x.val, hxI⟩, hpre ▸ hγJ, hpre ▸ hγt, hxT⟩, rfl⟩

/-- The count of the elements of `integerSet K` in `J`, of norm `≤ T`, with residue-sign data in a
finite set `W`, splits along `W`. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem Modulus.card_integerSet_residueSign_mem (𝔪 : Modulus K) (J : Ideal (𝓞 K))
    (W : Finset ((𝓞 K ⧸ 𝔪.finite) × (𝔪.infinite → Bool))) (T : ℝ) :
    Nat.card {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ J ∧
      𝔪.residueSign (preimageOfMemIntegerSet a) ∈ W ∧ mixedEmbedding.norm (a : mixedSpace K) ≤ T} =
    ∑ t ∈ W, Nat.card {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ J ∧
      𝔪.residueSign (preimageOfMemIntegerSet a) = t ∧
        mixedEmbedding.norm (a : mixedSpace K) ≤ T} := by
  have hfin := finite_integerSet_norm_le (K := K) T
  let X := {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ J ∧
    𝔪.residueSign (preimageOfMemIntegerSet a) ∈ W ∧ mixedEmbedding.norm (a : mixedSpace K) ≤ T}
  let f : X → W := fun a ↦ ⟨𝔪.residueSign (preimageOfMemIntegerSet a.val), a.prop.2.1⟩
  have hfib (t : W) : {x : X // f x = t} ≃ {a : integerSet K //
      (preimageOfMemIntegerSet a : 𝓞 K) ∈ J ∧ 𝔪.residueSign (preimageOfMemIntegerSet a) = t ∧
        mixedEmbedding.norm (a : mixedSpace K) ≤ T} :=
    { toFun := fun x ↦ ⟨x.val.val, x.val.prop.1, congrArg Subtype.val x.prop, x.val.prop.2.2⟩
      invFun := fun a ↦ ⟨⟨a.val, a.prop.1, by rw [a.prop.2.1]; exact t.prop, a.prop.2.2⟩,
        Subtype.ext a.prop.2.1⟩
      left_inv := fun x ↦ rfl
      right_inv := fun a ↦ rfl }
  have : ∀ t : W, Finite {x : X // f x = t} := fun t ↦
    Finite.of_injective (fun x ↦ (⟨x.val.val, x.val.prop.2.2⟩ :
      {a : integerSet K // mixedEmbedding.norm (a : mixedSpace K) ≤ T}))
      fun x y h ↦ by
        have h' := congrArg Subtype.val h
        simp only at h'
        exact Subtype.ext (Subtype.ext h')
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, ← Finset.sum_coe_sort W]
  exact Finset.sum_congr rfl fun t _ ↦ Nat.card_congr (hfib t)

open scoped Classical in
/-- **Counting by residue-sign data.** For `J` prime to `𝔪_f` and a finite set `W` of residues mod
`𝔪_f` with signs at `𝔪_∞`, the number of elements of `integerSet K` in `J`, of norm `≤ T` and with
residue-sign data in `W`, divided by `T`, tends to `∑_{t ∈ W} vol(normLeOne ∩ orthant t) /
covolume (J 𝔪_f)`: each class is a translate of the lattice of `J 𝔪_f` (in the orthant of its
signs). (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem Modulus.tendsto_card_integerSet_residueSign_mem_div (𝔪 : Modulus K) {J : Ideal (𝓞 K)}
    (hJ : IsCoprime J 𝔪.finite) (hJ𝔫 : J * 𝔪.finite ∈ (Ideal (𝓞 K))⁰)
    (W : Finset ((𝓞 K ⧸ 𝔪.finite) × (𝔪.infinite → Bool))) :
    Tendsto (fun T : ℝ ↦ (Nat.card {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ J ∧
      𝔪.residueSign (preimageOfMemIntegerSet a) ∈ W ∧
      mixedEmbedding.norm (a : mixedSpace K) ≤ T} : ℝ) / T) atTop
      (𝓝 ((∑ t ∈ W, volume.real (normLeOne K ∩ realOrthant 𝔪.infinite t.2)) /
        ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K ⟨J * 𝔪.finite, hJ𝔫⟩)))) := by
  -- a point `β_t ∈ J` in the residue class of every `t`
  have hβ (t : (𝓞 K ⧸ 𝔪.finite) × (𝔪.infinite → Bool)) :
      ∃ β r : 𝓞 K, β ∈ J ∧ β - r ∈ 𝔪.finite ∧ Ideal.Quotient.mk _ r = t.1 := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective t.1
    obtain ⟨j, hj, m, hm, hjm⟩ := Ideal.isCoprime_iff_exists.mp hJ
    refine ⟨r * j, r, J.mul_mem_left r hj, ?_, hr⟩
    rw [show r * j - r = -(r * m) by linear_combination r * hjm]
    exact 𝔪.finite.neg_mem (𝔪.finite.mul_mem_left r hm)
  choose β r hβJ hβr hr using hβ
  simp_rw [𝔪.card_integerSet_residueSign_mem J W, Nat.cast_sum, Finset.sum_div]
  refine tendsto_finsetSum _ fun t _ ↦ ?_
  refine (tendsto_card_le_div_vadd_realOrthant
    (idealLattice K (FractionalIdeal.mk0 K ⟨J * 𝔪.finite, hJ𝔫⟩)) (mixedEmbedding K (β t))
    t.2).congr fun T ↦ ?_
  rw [← 𝔪.card_integerSet_residueSign_eq hJ hJ𝔫 (hβJ t) (hβr t) t.2 T, hr t]

/-- The condition `α ≡ 1 mod 𝔪_f`, `α ≫ 0` at `𝔪_∞` on an integer: the principal ideal `(α)` of such
an `α` is trivial in `Cl_𝔪`. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
def Modulus.IsRayOne (𝔪 : Modulus K) (α : 𝓞 K) : Prop :=
  α - 1 ∈ 𝔪.finite ∧ ∀ w ∈ 𝔪.infinite, 0 < InfinitePlace.embedding_of_isReal w.prop (α : K)

/-- **The trivial ray class.** A nonzero integral ideal `𝔞` is prime to `𝔪_f` with trivial ray class
iff `𝔞 = (α)` for an integer `α ≡ 1 mod 𝔪_f`, positive at `𝔪_∞` (`P_{𝔪,1}` among the integral
ideals). (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem Modulus.isCoprime_and_ofIdeal_eq_one_iff (𝔪 : Modulus K) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (IsCoprime I 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 I = 1) ↔
      ∃ α : 𝓞 K, I = Ideal.span {α} ∧ 𝔪.IsRayOne α := by
  constructor
  · rintro ⟨hcop, h1⟩
    rw [RayClassGroup.ofIdeal_eq_mk 𝔪 ⟨hI, hcop⟩, RayClassGroup.mk_eq_one_iff] at h1
    obtain ⟨a, ⟨⟨b, c, hc, hbc, hab⟩, hpos⟩, ha⟩ := h1
    -- `(I) = (a)` with `a ∈ I` integral
    have haI : (I : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) := by
      rw [← coe_toPrincipalIdeal, ha, Units.val_mk0]
    have hmem : (a : K) ∈ (I : FractionalIdeal (𝓞 K)⁰ K) :=
      haI ▸ FractionalIdeal.mem_spanSingleton_self _ _
    obtain ⟨α, -, hα⟩ := (FractionalIdeal.mem_coeIdeal _).mp hmem
    have hIα : I = Ideal.span {α} := by
      apply FractionalIdeal.coeIdeal_injective (K := K)
      simp only
      rw [haI, FractionalIdeal.coeIdeal_span_singleton, hα]
    refine ⟨α, hIα, ?_, fun w hw ↦ ?_⟩
    · -- `α c = b`, so `c (α - 1) = b - c ∈ 𝔪_f`
      have hc0 : algebraMap (𝓞 K) K c ≠ 0 := by
        intro h0
        rw [h0, div_zero] at hab
        exact a.ne_zero hab
      have hαc : α * c = b := by
        apply IsFractionRing.injective (𝓞 K) K
        rw [map_mul, hα, hab, div_mul_cancel₀ _ hc0]
      refine Ideal.mem_of_mul_mem_of_isCoprime hc ?_
      rw [mul_sub, mul_one, mul_comm, hαc]
      exact hbc
    · have := hpos w hw
      rwa [← hα, ← RingOfIntegers.coe_eq_algebraMap] at this
  · rintro ⟨α, rfl, hα1, hpos⟩
    have hcop := Ideal.isCoprime_span_singleton_of_sub_one_mem hα1
    refine ⟨hcop, ?_⟩
    have hα0 : (α : K) ≠ 0 := by
      intro h0
      exact hI (by rw [Ideal.span_singleton_eq_bot]; exact RingOfIntegers.coe_eq_zero_iff.mp h0)
    rw [RayClassGroup.ofIdeal_eq_mk 𝔪 ⟨hI, hcop⟩, RayClassGroup.mk_eq_one_iff]
    refine ⟨Units.mk0 (α : K) hα0, ⟨⟨α, 1, ?_, by simpa using hα1, by simp⟩, fun w hw ↦ ?_⟩, ?_⟩
    · rw [Ideal.span_singleton_one, ← Ideal.one_eq_top]
      exact isCoprime_one_left
    · simpa using hpos w hw
    · apply Units.ext
      rw [coe_toPrincipalIdeal, Units.val_mk0, Units.val_mk0,
        FractionalIdeal.coeIdeal_span_singleton,
        RingOfIntegers.coe_eq_algebraMap]

/-- **Every ray class contains a nonzero integral ideal prime to `𝔪_f`.** Given `𝔞 ∈ I^𝔪`, take an
integral ideal `I₀` prime to `𝔪_f` in the ideal class of `𝔞`
(`ClassGroup.exists_mk0_eq_and_isCoprime`), so `𝔞 = I₀ (x)`; `x` has valuation `0` at the primes
dividing `𝔪_f`, so `x = s / c` with `c ≡ 1 mod 𝔪_f`
(`IsDedekindDomain.exists_div_eq_of_count_nonneg`),
`c² ∈ K_{𝔪,1}`, and `(c²) 𝔞 = I₀ (c s)` is integral. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem RayClassGroup.exists_ofIdeal_eq (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ IsCoprime J 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 J = c := by
  obtain ⟨𝔞, rfl⟩ := RayClassGroup.mk_surjective 𝔪 c
  obtain ⟨I₀, hI₀, hI₀c⟩ := ClassGroup.exists_mk0_eq_and_isCoprime
    (ClassGroup.mk K (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) 𝔪.finite_ne_bot
  -- `𝔞 I₀⁻¹ = (x)` is principal
  have hprin : ClassGroup.mk K ((𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) *
      (FractionalIdeal.mk0 K I₀)⁻¹) = 1 := by
    rw [map_mul, map_inv, ClassGroup.mk_mk0, hI₀, mul_inv_cancel]
  rw [ClassGroup.mk_eq_one_iff] at hprin
  obtain ⟨x, hx⟩ := hprin.principal
  replace hx : ((𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton _ x *
        ((I₀ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    have h1 : (((𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) * (FractionalIdeal.mk0 K I₀)⁻¹ :
        (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton _ x := by
      rw [← FractionalIdeal.coeToSubmodule_inj, hx, FractionalIdeal.coeToSubmodule_spanSingleton]
    rw [← h1, ← FractionalIdeal.coe_mk0 K I₀, ← Units.val_mul, inv_mul_cancel_right]
  have hI₀0 : ((I₀ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.coe_ne_zero I₀)
  have hx0 : FractionalIdeal.spanSingleton (𝓞 K)⁰ x ≠ 0 := by
    intro h0
    exact (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ).ne_zero (by rw [hx, h0, zero_mul])
  -- `x` has valuation `0` at the primes dividing `𝔪_f`
  have hcount (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hv : v.asIdeal ∣ 𝔪.finite) :
      0 ≤ FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x) := by
    have h𝔞 := 𝔞.prop v hv
    rw [hx, FractionalIdeal.count_mul K v hx0 hI₀0,
      (FractionalIdeal.count_coeIdeal_eq_zero_iff K v (nonZeroDivisors.coe_ne_zero I₀)).mpr
        fun h ↦ ?_, add_zero] at h𝔞
    · exact h𝔞.ge
    · exact (IsDedekindDomain.isCoprime_iff_forall_not_dvd 𝔪.finite_ne_bot).mp hI₀c v hv h
  obtain ⟨s, c, hc0, hc1, hsc⟩ := IsDedekindDomain.exists_div_eq_of_count_nonneg
    𝔪.finite_ne_bot hcount
  have hc0' : algebraMap (𝓞 K) K c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hc0
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hsc
    exact hx0 (by rw [← hsc, map_zero])
  -- `t = c²` lies in `K_{𝔪,1}`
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
  -- `(t) 𝔞 = I₀ (c s)`
  let 𝔱 : 𝔪.idealsCoprime :=
    ⟨toPrincipalIdeal _ K t, 𝔪.map_raySubgroup_le_idealsCoprime ⟨t, ht, rfl⟩⟩
  have hJ : (((𝔱 * 𝔞 : 𝔪.idealsCoprime) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = ((I₀ * Ideal.span {c * s} : Ideal (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K) := by
    rw [Subgroup.coe_mul, Units.val_mul, coe_toPrincipalIdeal, hx, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_span_singleton, ← mul_assoc, ← map_mul, mul_comm, ← hsc]
    congr 2
    simp only [t, Units.val_mk0, map_mul]
    field_simp
  have hJ0 : I₀ * Ideal.span {c * s} ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, not_or, Ideal.span_singleton_eq_bot]
    exact ⟨nonZeroDivisors.coe_ne_zero I₀, mul_ne_zero hc0 hs0⟩
  have hJcop : IsCoprime (I₀ * Ideal.span {c * s}) 𝔪.finite :=
    (Modulus.mem_idealsCoprime_iff_isCoprime hJ).mp (𝔱 * 𝔞).prop
  refine ⟨_, hJ0, hJcop, ?_⟩
  rw [RayClassGroup.ofIdeal_eq_mk 𝔪 ⟨hJ0, hJcop⟩]
  trans RayClassGroup.mk 𝔪 (𝔱 * 𝔞)
  · congr 1
    exact Subtype.ext (Units.ext (by rw [Units.val_mk0, hJ]))
  · rw [map_mul, RayClassGroup.mk_eq_one_iff.mpr ⟨t, ht, rfl⟩, one_mul]

omit [NumberField K] in
/-- The unit-saturated condition `∃ u, u α ≡ 1 mod 𝔪_f, u α ≫ 0 at 𝔪_∞` on a nonzero integer `α`
depends only on its residue-sign data, through the residue-sign data of the units. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem Modulus.exists_isRayOne_iff (𝔪 : Modulus K) {γ : 𝓞 K} (hγ : γ ≠ 0) :
    (∃ u : (𝓞 K)ˣ, 𝔪.IsRayOne (u * γ)) ↔ ∃ v : (𝓞 K)ˣ, 𝔪.residueSign γ = 𝔪.residueSign v := by
  -- the real embedding at `w` of a nonzero integer is nonzero
  have hne (w : 𝔪.infinite) {x : 𝓞 K} (hx : x ≠ 0) :
      InfinitePlace.embedding_of_isReal w.val.prop (x : K) ≠ 0 :=
    (map_ne_zero _).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx)
  have hunit (w : 𝔪.infinite) (u : (𝓞 K)ˣ) :
      InfinitePlace.embedding_of_isReal w.val.prop ((u : 𝓞 K) : K) *
        InfinitePlace.embedding_of_isReal w.val.prop (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    rw [← map_mul, ← algebraMap.coe_mul, Units.mul_inv, algebraMap.coe_one, map_one]
  simp only [Modulus.IsRayOne, Modulus.residueSign, Prod.mk.injEq, Ideal.Quotient.eq, funext_iff]
  constructor
  · rintro ⟨u, hu1, hpos⟩
    refine ⟨u⁻¹, ?_, fun w ↦ Bool.eq_iff_iff.mpr ?_⟩
    · rw [show γ - ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (u * γ - 1) by
        rw [mul_sub, ← mul_assoc, Units.inv_mul, one_mul, mul_one]]
      exact 𝔪.finite.mul_mem_left _ hu1
    · simp only [decide_eq_true_iff]
      have h1 := hpos w.val w.prop
      have h2 := hunit w u
      push_cast at h1
      rw [map_mul] at h1
      constructor
      · intro hg
        have ha : 0 < InfinitePlace.embedding_of_isReal w.val.prop ((u : 𝓞 K) : K) :=
          pos_of_mul_pos_left h1 hg.le
        nlinarith
      · intro hb
        have ha : 0 < InfinitePlace.embedding_of_isReal w.val.prop ((u : 𝓞 K) : K) := by
          nlinarith
        exact pos_of_mul_pos_right h1 ha.le
  · rintro ⟨v, hv1, hv2⟩
    refine ⟨v⁻¹, ?_, fun w hw ↦ ?_⟩
    · rw [show ((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * γ - 1 = ((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (γ - v) by
        rw [mul_sub, Units.inv_mul]]
      exact 𝔪.finite.mul_mem_left _ hv1
    · have h1 := hv2 ⟨w, hw⟩
      have h2 := hunit ⟨w, hw⟩ v
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff] at h1
      push_cast
      rw [map_mul]
      have hg0 := hne ⟨w, hw⟩ hγ
      have hv0 := hne ⟨w, hw⟩ (Units.ne_zero v)
      rcases hg0.lt_or_gt with hg | hg
      · have hv : InfinitePlace.embedding_of_isReal w.prop ((v : 𝓞 K) : K) < 0 :=
          hv0.lt_or_gt.resolve_right fun h ↦ hg.not_gt (h1.mpr h)
        have : InfinitePlace.embedding_of_isReal w.prop (((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) < 0 := by
          nlinarith
        exact mul_pos_of_neg_of_neg this hg
      · have hv := h1.mp hg
        have : 0 < InfinitePlace.embedding_of_isReal w.prop (((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) := by
          nlinarith
        exact mul_pos this hg

/-- The residue-sign data of the units of `𝓞 K` (`Modulus.residueSign`): the image of `(𝓞 K)ˣ` in
`(𝓞 K / 𝔪_f) × {±1}^{𝔪_∞}`, a finite set. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
def Modulus.unitResidueSigns (𝔪 : Modulus K) : Finset ((𝓞 K ⧸ 𝔪.finite) × (𝔪.infinite → Bool)) :=
  have := Ring.HasFiniteQuotients.finiteQuotient 𝔪.finite_ne_bot
  (Set.range fun v : (𝓞 K)ˣ ↦ 𝔪.residueSign v).toFinite.toFinset

/-- Membership in `Modulus.unitResidueSigns`. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem Modulus.mem_unitResidueSigns (𝔪 : Modulus K) {t : (𝓞 K ⧸ 𝔪.finite) × (𝔪.infinite → Bool)} :
    t ∈ 𝔪.unitResidueSigns ↔ ∃ v : (𝓞 K)ˣ, 𝔪.residueSign v = t := by
  rw [Modulus.unitResidueSigns, Set.Finite.mem_toFinset, Set.mem_range]

/-- **Counting the ideals of a ray class.** For an integral ideal `J ≠ 0` prime to `𝔪_f` in the ray
class `c⁻¹`, `𝔞 ↦ 𝔞 J` is a bijection from the nonzero integral ideals prime to `𝔪_f` in the class
`c`, of norm `≤ x`, onto the principal ideals `(α) ⊆ J` with `α ≡ 1 mod^× 𝔪`, of norm `≤ x N J`;
counting their generators in the fundamental cone, the number of these ideals, times the order of
the torsion, is the number of elements of `integerSet K` in `J`, of norm `≤ x N J`, whose
residue-sign data is that of a unit. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem Modulus.card_ofIdeal_eq_mul_torsionOrder (𝔪 : Modulus K) {c : RayClassGroup 𝔪}
    {J : Ideal (𝓞 K)} (hJ0 : J ≠ ⊥) (hJ : IsCoprime J 𝔪.finite)
    (hJc : RayClassGroup.ofIdeal 𝔪 J = c⁻¹) (x : ℝ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // IsCoprime (I : Ideal (𝓞 K)) 𝔪.finite ∧
      RayClassGroup.ofIdeal 𝔪 I = c ∧ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x} * torsionOrder K =
    Nat.card {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ J ∧
      𝔪.residueSign (preimageOfMemIntegerSet a) ∈ 𝔪.unitResidueSigns ∧
      mixedEmbedding.norm (a : mixedSpace K) ≤ x * Ideal.absNorm J} := by
  let J' : (Ideal (𝓞 K))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩
  have hJN : (0 : ℝ) < Ideal.absNorm J := Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J')
  -- the unit-saturated condition on the generators
  let P : 𝓞 K → Prop := fun α ↦ ∃ u : (𝓞 K)ˣ, 𝔪.IsRayOne (u * α)
  have hP (u : (𝓞 K)ˣ) (α : 𝓞 K) : P (u * α) ↔ P α :=
    ⟨fun ⟨u', h⟩ ↦ ⟨u' * u, by rwa [Units.val_mul, mul_assoc]⟩,
      fun ⟨u', h⟩ ↦ ⟨u' * u⁻¹, by rwa [Units.val_mul, mul_assoc, ← mul_assoc (u⁻¹ : (𝓞 K)ˣ).val,
        Units.inv_mul, one_mul]⟩⟩
  -- `𝔞 ↦ 𝔞 J` onto the principal ideals `(α) ⊆ J` with `α ≡ 1 mod^× 𝔪`
  have hbij : Nat.card {I : (Ideal (𝓞 K))⁰ // IsCoprime (I : Ideal (𝓞 K)) 𝔪.finite ∧
      RayClassGroup.ofIdeal 𝔪 I = c ∧ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x} =
      Nat.card {I : (Ideal (𝓞 K))⁰ // J ∣ (I : Ideal (𝓞 K)) ∧
        (∃ α : 𝓞 K, (I : Ideal (𝓞 K)) = Ideal.span {α} ∧ P α) ∧
        Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x * Ideal.absNorm J} := by
    refine Nat.card_congr (((Equiv.dvd J').subtypeEquiv
      (q := fun I : {a // J' ∣ a} ↦ (∃ α : 𝓞 K, (I.val : Ideal (𝓞 K)) = Ideal.span {α} ∧ P α) ∧
        Ideal.absNorm (I.val : Ideal (𝓞 K)) ≤ x * Ideal.absNorm J) fun I ↦ ?_).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter (fun I ↦ J' ∣ I)
        (fun I : (Ideal (𝓞 K))⁰ ↦ (∃ α : 𝓞 K, (I : Ideal (𝓞 K)) = Ideal.span {α} ∧ P α) ∧
          Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x * Ideal.absNorm J)).trans
        (Equiv.subtypeEquivRight fun I ↦ ?_)))
    · have hI0 : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
      have hJI0 : J * (I : Ideal (𝓞 K)) ≠ ⊥ := by
        rw [Ne, Ideal.mul_eq_bot, not_or]
        exact ⟨hJ0, hI0⟩
      simp only [Equiv.dvd_apply, Submonoid.coe_mul, map_mul, Nat.cast_mul]
      rw [mul_comm x, mul_le_mul_iff_of_pos_left hJN, ← and_assoc]
      refine and_congr_left fun _ ↦ ?_
      -- the class condition on `𝔞` is the trivial class condition on `𝔞 J`
      have h1 : (IsCoprime (I : Ideal (𝓞 K)) 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 I = c) ↔
          (IsCoprime (J * (I : Ideal (𝓞 K))) 𝔪.finite ∧
            RayClassGroup.ofIdeal 𝔪 (J * (I : Ideal (𝓞 K))) = 1) := by
        constructor
        · rintro ⟨hIc, hIo⟩
          refine ⟨hJ.mul_left hIc, ?_⟩
          rw [RayClassGroup.ofIdeal_mul 𝔪 ⟨hJ0, hJ⟩ ⟨hI0, hIc⟩, hJc, hIo, inv_mul_cancel]
        · rintro ⟨hJIc, hJIo⟩
          have hIc : IsCoprime (I : Ideal (𝓞 K)) 𝔪.finite := hJIc.of_mul_left_right
          refine ⟨hIc, ?_⟩
          rwa [RayClassGroup.ofIdeal_mul 𝔪 ⟨hJ0, hJ⟩ ⟨hI0, hIc⟩, hJc, inv_mul_eq_one,
            eq_comm] at hJIo
      rw [h1, 𝔪.isCoprime_and_ofIdeal_eq_one_iff hJI0]
      constructor
      · rintro ⟨α, hα, hα1⟩
        exact ⟨α, hα, 1, by rwa [Units.val_one, one_mul]⟩
      · rintro ⟨α, hα, u, hu⟩
        exact ⟨u * α, hα.trans (Ideal.span_singleton_mul_left_unit u.isUnit α).symm, hu⟩
    · rw [nonZeroDivisors_dvd_iff_dvd_coe]
  rw [hbij, card_isPrincipal_dvd_norm_le_and J P hP]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ ?_)
  rw [𝔪.mem_unitResidueSigns]
  have h := 𝔪.exists_isRayOne_iff (nonZeroDivisors.coe_ne_zero (preimageOfMemIntegerSet a))
  simp only [P, h, eq_comm]

/-- The residue-sign data of the integers prime to `𝔪_f`: the pairs `(r, ε)` with `r` a unit of
`𝓞 K / 𝔪_f`. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
def Modulus.coprimeResidueSigns (𝔪 : Modulus K) :
    Finset ((𝓞 K ⧸ 𝔪.finite) × (𝔪.infinite → Bool)) :=
  have := Ring.HasFiniteQuotients.finiteQuotient 𝔪.finite_ne_bot
  {t : (𝓞 K ⧸ 𝔪.finite) × (𝔪.infinite → Bool) | IsUnit t.1}.toFinite.toFinset

/-- Membership in `Modulus.coprimeResidueSigns`. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem Modulus.mem_coprimeResidueSigns (𝔪 : Modulus K)
    {t : (𝓞 K ⧸ 𝔪.finite) × (𝔪.infinite → Bool)} :
    t ∈ 𝔪.coprimeResidueSigns ↔ IsUnit t.1 := by
  rw [Modulus.coprimeResidueSigns, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- **Counting the ideals prime to `𝔪_f` of an ideal class.** For `J` prime to `𝔪_f` in the ideal
class `C⁻¹`, `𝔞 ↦ 𝔞 J` is a bijection from the nonzero integral ideals prime to `𝔪_f` in the class
`C`, of norm `≤ x`, onto the principal ideals `(α) ⊆ J` prime to `𝔪_f`, of norm `≤ x N J`; counting
their generators in the fundamental cone, the number of these ideals, times the order of the
torsion, is the number of elements of `integerSet K` in `J`, of norm `≤ x N J`, which are units
modulo `𝔪_f`. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem Modulus.card_classGroup_mk0_eq_mul_torsionOrder (𝔪 : Modulus K) {C : ClassGroup (𝓞 K)}
    {J : (Ideal (𝓞 K))⁰} (hJ : IsCoprime (J : Ideal (𝓞 K)) 𝔪.finite)
    (hJC : ClassGroup.mk0 J = C⁻¹) (x : ℝ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // IsCoprime (I : Ideal (𝓞 K)) 𝔪.finite ∧
      ClassGroup.mk0 I = C ∧ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x} * torsionOrder K =
    Nat.card {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ (J : Ideal (𝓞 K)) ∧
      𝔪.residueSign (preimageOfMemIntegerSet a) ∈ 𝔪.coprimeResidueSigns ∧
      mixedEmbedding.norm (a : mixedSpace K) ≤ x * Ideal.absNorm (J : Ideal (𝓞 K))} := by
  have hJN : (0 : ℝ) < Ideal.absNorm (J : Ideal (𝓞 K)) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)
  let P : 𝓞 K → Prop := fun α ↦ IsCoprime (Ideal.span {α}) 𝔪.finite
  have hP (u : (𝓞 K)ˣ) (α : 𝓞 K) : P (u * α) ↔ P α := by
    simp only [P, Ideal.span_singleton_mul_left_unit u.isUnit α]
  -- `𝔞 ↦ 𝔞 J` onto the principal ideals `(α) ⊆ J` prime to `𝔪_f`
  have hbij : Nat.card {I : (Ideal (𝓞 K))⁰ // IsCoprime (I : Ideal (𝓞 K)) 𝔪.finite ∧
      ClassGroup.mk0 I = C ∧ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x} =
      Nat.card {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)) ∧
        (∃ α : 𝓞 K, (I : Ideal (𝓞 K)) = Ideal.span {α} ∧ P α) ∧
        Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x * Ideal.absNorm (J : Ideal (𝓞 K))} := by
    refine Nat.card_congr (((Equiv.dvd J).subtypeEquiv
      (q := fun I : {a // J ∣ a} ↦ (∃ α : 𝓞 K, (I.val : Ideal (𝓞 K)) = Ideal.span {α} ∧ P α) ∧
        Ideal.absNorm (I.val : Ideal (𝓞 K)) ≤ x * Ideal.absNorm (J : Ideal (𝓞 K))) fun I ↦ ?_).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter (fun I ↦ J ∣ I)
        (fun I : (Ideal (𝓞 K))⁰ ↦ (∃ α : 𝓞 K, (I : Ideal (𝓞 K)) = Ideal.span {α} ∧ P α) ∧
          Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x * Ideal.absNorm (J : Ideal (𝓞 K)))).trans
        (Equiv.subtypeEquivRight fun I ↦ ?_)))
    · simp only [Equiv.dvd_apply, Submonoid.coe_mul, map_mul, Nat.cast_mul]
      rw [mul_comm x, mul_le_mul_iff_of_pos_left hJN, ← and_assoc]
      refine and_congr_left fun _ ↦ ?_
      constructor
      · rintro ⟨hIc, hIC⟩
        have h1 : ClassGroup.mk0 (J * I) = 1 := by rw [map_mul, hJC, hIC, inv_mul_cancel]
        obtain ⟨α, hα⟩ := ((ClassGroup.mk0_eq_one_iff (J * I).prop).mp h1).principal
        refine ⟨α, hα, ?_⟩
        change IsCoprime (Ideal.span {α}) 𝔪.finite
        rw [show Ideal.span {α} = (J : Ideal (𝓞 K)) * I from hα.symm]
        exact hJ.mul_left hIc
      · rintro ⟨α, hα, hαc⟩
        change IsCoprime (Ideal.span {α}) 𝔪.finite at hαc
        rw [← hα] at hαc
        refine ⟨hαc.of_mul_left_right, ?_⟩
        have h1 : ClassGroup.mk0 (J * I) = 1 :=
          (ClassGroup.mk0_eq_one_iff (J * I).prop).mpr ⟨α, hα⟩
        rwa [map_mul, hJC, inv_mul_eq_one, eq_comm] at h1
    · rw [nonZeroDivisors_dvd_iff_dvd_coe]
  rw [hbij, card_isPrincipal_dvd_norm_le_and (J : Ideal (𝓞 K)) P hP]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ ?_)
  rw [𝔪.mem_coprimeResidueSigns]
  simp only [P, Modulus.residueSign, Ideal.isUnit_quotient_mk_iff_isCoprime]

open scoped Classical in
/-- **From counts to densities.** If `f x · w_K` counts the elements of `integerSet K` in `J`, of
norm `≤ x N J`, with residue-sign data in `W` (for `J ≠ 0` prime to `𝔪_f`), then `f x / x` tends to
`∑_{t ∈ W} vol(normLeOne ∩ orthant t) / (w_K N 𝔪_f 2^{-r₂} √|d_K|)`, independently of `J`: the
covolume of `J 𝔪_f` is `N J N 𝔪_f 2^{-r₂} √|d_K|`. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem Modulus.tendsto_div_of_card_mul_torsionOrder (𝔪 : Modulus K) {J : Ideal (𝓞 K)}
    (hJ0 : J ≠ ⊥) (hJ : IsCoprime J 𝔪.finite)
    (W : Finset ((𝓞 K ⧸ 𝔪.finite) × (𝔪.infinite → Bool))) (f : ℝ → ℕ)
    (hf : ∀ x, f x * torsionOrder K = Nat.card {a : integerSet K //
      (preimageOfMemIntegerSet a : 𝓞 K) ∈ J ∧ 𝔪.residueSign (preimageOfMemIntegerSet a) ∈ W ∧
      mixedEmbedding.norm (a : mixedSpace K) ≤ x * Ideal.absNorm J}) :
    Tendsto (fun x ↦ (f x : ℝ) / x) atTop
      (𝓝 ((∑ t ∈ W, volume.real (normLeOne K ∩ realOrthant 𝔪.infinite t.2)) /
        (torsionOrder K * Ideal.absNorm 𝔪.finite *
          ((2⁻¹ : ℝ) ^ nrComplexPlaces K * √|discr K|)))) := by
  have hJ𝔫 : J * 𝔪.finite ∈ (Ideal (𝓞 K))⁰ := by
    refine mem_nonZeroDivisors_of_ne_zero ?_
    rw [Ne, Ideal.zero_eq_bot, Ideal.mul_eq_bot, not_or]
    exact ⟨hJ0, 𝔪.finite_ne_bot⟩
  have hJN : (0 : ℝ) < Ideal.absNorm J :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors ⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩)
  have hw : (0 : ℝ) < torsionOrder K := Nat.cast_pos.mpr (torsionOrder_pos K)
  have hcov : ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K ⟨J * 𝔪.finite, hJ𝔫⟩)) =
      Ideal.absNorm J * Ideal.absNorm 𝔪.finite * ((2⁻¹ : ℝ) ^ nrComplexPlaces K * √|discr K|) := by
    rw [covolume_idealLattice, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, map_mul]
    push_cast
    ring
  have := ((𝔪.tendsto_card_integerSet_residueSign_mem_div hJ hJ𝔫 W).comp
    (tendsto_id.atTop_mul_const' hJN)).mul_const ((Ideal.absNorm J : ℝ) / torsionOrder K)
  rw [hcov] at this
  have hc₀ : (0 : ℝ) < (2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(discr K : ℝ)| :=
    mul_pos (by positivity) (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr
      (discr_ne_zero K))))
  have h𝔫 : (0 : ℝ) < Ideal.absNorm 𝔪.finite := Nat.cast_pos.mpr
    (Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨𝔪.finite, mem_nonZeroDivisors_of_ne_zero 𝔪.finite_ne_bot⟩)
  convert this using 2 with x
  · simp only [Function.comp_apply, id]
    rw [← hf x]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · push_cast
      field_simp
  · field_simp

open scoped Classical in
/-- The residue-sign data of the integers prime to `𝔪_f` carry the total volume
`φ(𝔪_f) vol(normLeOne)`, `φ(𝔪_f) = #(𝓞 K / 𝔪_f)ˣ`. (Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem Modulus.sum_volume_coprimeResidueSigns (𝔪 : Modulus K) :
    ∑ t ∈ 𝔪.coprimeResidueSigns, volume.real (normLeOne K ∩ realOrthant 𝔪.infinite t.2) =
      Nat.card (𝓞 K ⧸ 𝔪.finite)ˣ * volume.real (normLeOne K) := by
  have := Ring.HasFiniteQuotients.finiteQuotient 𝔪.finite_ne_bot
  have := Fintype.ofFinite (𝓞 K ⧸ 𝔪.finite)
  have hW : 𝔪.coprimeResidueSigns =
      (Finset.univ.filter fun r : 𝓞 K ⧸ 𝔪.finite ↦ IsUnit r) ×ˢ Finset.univ := by
    ext t
    simp [Modulus.mem_coprimeResidueSigns]
  rw [hW, Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, sum_volume_real_inter_realOrthant _ (measurableSet_normLeOne K)
      (by
        rw [volume_normLeOne]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
          (ENNReal.pow_ne_top ENNReal.coe_ne_top)) ENNReal.ofReal_ne_top),
    nsmul_eq_mul]
  congr 2
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun r ↦ r.prop.unit, fun u ↦ ⟨u, u.isUnit⟩, fun r ↦ rfl,
    fun u ↦ Units.ext rfl⟩

/-- There are finitely many nonzero integral ideals of norm `≤ x` (satisfying any condition).
(Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem finite_ideal_absNorm_le (p : (Ideal (𝓞 K))⁰ → Prop) (x : ℝ) :
    Finite {I : (Ideal (𝓞 K))⁰ // p I ∧ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x} := by
  have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ ⌊x⌋₊} :=
    (Ring.HasFiniteQuotients.finite_absNorm_le _).to_subtype
  exact Finite.of_injective (β := {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ ⌊x⌋₊})
    (fun I ↦ ⟨I.val.val, Nat.le_floor I.prop.2⟩)
    fun I J h ↦ by
      have h' := congrArg Subtype.val h
      simp only at h'
      exact Subtype.ext (Subtype.ext h')

/-- Splitting a count of the nonzero integral ideals of norm `≤ x` along a map to a finite type.
(Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem card_ideal_eq_sum_card_fiber {G : Type*} [Fintype G] (f : (Ideal (𝓞 K))⁰ → G)
    (p : (Ideal (𝓞 K))⁰ → Prop) (x : ℝ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // p I ∧ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x} =
      ∑ g, Nat.card {I : (Ideal (𝓞 K))⁰ //
        p I ∧ f I = g ∧ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x} := by
  have := finite_ideal_absNorm_le p x
  let X := {I : (Ideal (𝓞 K))⁰ // p I ∧ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x}
  have hfib (g : G) : {I : X // f I.val = g} ≃
      {I : (Ideal (𝓞 K))⁰ // p I ∧ f I = g ∧ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x} :=
    { toFun := fun I ↦ ⟨I.val.val, I.val.prop.1, I.prop, I.val.prop.2⟩
      invFun := fun I ↦ ⟨⟨I.val, I.prop.1, I.prop.2.2⟩, I.prop.2.1⟩
      left_inv := fun I ↦ rfl
      right_inv := fun I ↦ rfl }
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv fun I : X ↦ f I.val), Nat.card_sigma]
  exact Finset.sum_congr rfl fun g _ ↦ Nat.card_congr (hfib g)

open scoped Classical in
/-- **Ideals of bounded norm in a ray class.** The number of nonzero integral ideals prime to `𝔪_f`
in a ray class `c`, of norm `≤ x`, is asymptotic to `κ_K φ(𝔪_f) x / (N 𝔪_f · #Cl_𝔪)`, where `κ_K` is
the residue of the Dedekind zeta function: by lattice-point counting each ray class has the same
density, and the ideals prime to `𝔪_f` in an ideal class have density `κ_K φ(𝔪_f) / (h_K N 𝔪_f)`.
(Not in NSW.) -/
-- blueprint: thm:ray-class-ideal-count
theorem RayClassGroup.tendsto_card_ofIdeal_eq_div (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
    Tendsto (fun x : ℝ ↦ (Nat.card {I : (Ideal (𝓞 K))⁰ // IsCoprime (I : Ideal (𝓞 K)) 𝔪.finite ∧
      RayClassGroup.ofIdeal 𝔪 I = c ∧ Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x} : ℝ) / x) atTop
      (𝓝 (dedekindZeta_residue K * Nat.card (𝓞 K ⧸ 𝔪.finite)ˣ /
        (Ideal.absNorm 𝔪.finite * Nat.card (RayClassGroup 𝔪)))) := by
  set c₀ : ℝ := (2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(discr K : ℝ)| with hc₀
  set D₀ : ℝ := torsionOrder K * Ideal.absNorm 𝔪.finite * c₀ with hD₀
  set L₀ : ℝ := (∑ t ∈ 𝔪.unitResidueSigns,
    volume.real (normLeOne K ∩ realOrthant 𝔪.infinite t.2)) / D₀ with hL₀
  set L₁ : ℝ := (∑ t ∈ 𝔪.coprimeResidueSigns,
    volume.real (normLeOne K ∩ realOrthant 𝔪.infinite t.2)) / D₀ with hL₁
  -- every ray class has the density `L₀`
  have hray (c' : RayClassGroup 𝔪) : Tendsto (fun x : ℝ ↦ (Nat.card {I : (Ideal (𝓞 K))⁰ //
      IsCoprime (I : Ideal (𝓞 K)) 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 I = c' ∧
      Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x} : ℝ) / x) atTop (𝓝 L₀) := by
    obtain ⟨J, hJ0, hJ, hJc⟩ := RayClassGroup.exists_ofIdeal_eq 𝔪 c'⁻¹
    exact 𝔪.tendsto_div_of_card_mul_torsionOrder hJ0 hJ _ _
      (𝔪.card_ofIdeal_eq_mul_torsionOrder hJ0 hJ hJc)
  -- the ideals prime to `𝔪_f` in every ideal class have the density `L₁`
  have hcls (C : ClassGroup (𝓞 K)) : Tendsto (fun x : ℝ ↦ (Nat.card {I : (Ideal (𝓞 K))⁰ //
      IsCoprime (I : Ideal (𝓞 K)) 𝔪.finite ∧ ClassGroup.mk0 I = C ∧
      Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x} : ℝ) / x) atTop (𝓝 L₁) := by
    obtain ⟨J, hJC, hJ⟩ := ClassGroup.exists_mk0_eq_and_isCoprime C⁻¹ 𝔪.finite_ne_bot
    exact 𝔪.tendsto_div_of_card_mul_torsionOrder (nonZeroDivisors.coe_ne_zero J) hJ _ _
      (𝔪.card_classGroup_mk0_eq_mul_torsionOrder hJ hJC)
  -- both sums count the ideals prime to `𝔪_f` of norm `≤ x`
  have := RayClassGroup.finite 𝔪
  have := Fintype.ofFinite (RayClassGroup 𝔪)
  have hsum (x : ℝ) : ∑ c' : RayClassGroup 𝔪, (Nat.card {I : (Ideal (𝓞 K))⁰ //
      IsCoprime (I : Ideal (𝓞 K)) 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 I = c' ∧
      Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x} : ℝ) / x =
      ∑ C : ClassGroup (𝓞 K), (Nat.card {I : (Ideal (𝓞 K))⁰ //
      IsCoprime (I : Ideal (𝓞 K)) 𝔪.finite ∧ ClassGroup.mk0 I = C ∧
      Ideal.absNorm (I : Ideal (𝓞 K)) ≤ x} : ℝ) / x := by
    have h := (card_ideal_eq_sum_card_fiber
      (fun I : (Ideal (𝓞 K))⁰ ↦ RayClassGroup.ofIdeal 𝔪 (I : Ideal (𝓞 K)))
      (fun I : (Ideal (𝓞 K))⁰ ↦ IsCoprime (I : Ideal (𝓞 K)) 𝔪.finite) x).symm.trans
      (card_ideal_eq_sum_card_fiber (fun I : (Ideal (𝓞 K))⁰ ↦ ClassGroup.mk0 I) _ x)
    rw [← Finset.sum_div, ← Finset.sum_div, ← Nat.cast_sum, ← Nat.cast_sum]
    exact congrArg (fun n : ℕ ↦ (n : ℝ) / x) h
  have h1 := tendsto_finsetSum Finset.univ fun c' _ ↦ hray c'
  have h2 := tendsto_finsetSum Finset.univ fun C _ ↦ hcls C
  simp_rw [hsum] at h1
  have heq := tendsto_nhds_unique h1 h2
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, nsmul_eq_mul,
    nsmul_eq_mul] at heq
  -- the common density: `#Cl_𝔪 L₀ = h_K L₁ = κ_K φ(𝔪_f) / N 𝔪_f`
  have hvol : volume.real (normLeOne K) =
      2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K * regulator K := by
    rw [measureReal_def, volume_normLeOne, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.coe_toReal,
      NNReal.coe_real_pi, ENNReal.toReal_ofReal (regulator_pos K).le]
  have hL₁' : L₁ = Nat.card (𝓞 K ⧸ 𝔪.finite)ˣ * volume.real (normLeOne K) / D₀ := by
    rw [hL₁, 𝔪.sum_volume_coprimeResidueSigns]
  have hh : (0 : ℝ) < Fintype.card (RayClassGroup 𝔪) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : (0 : ℝ) < torsionOrder K := Nat.cast_pos.mpr (torsionOrder_pos K)
  have h𝔫 : (0 : ℝ) < Ideal.absNorm 𝔪.finite := Nat.cast_pos.mpr
    (Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨𝔪.finite, mem_nonZeroDivisors_of_ne_zero 𝔪.finite_ne_bot⟩)
  have hD : (0 : ℝ) < √|(discr K : ℝ)| :=
    Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have hL₀' : L₀ = Fintype.card (ClassGroup (𝓞 K)) * L₁ / Fintype.card (RayClassGroup 𝔪) := by
    rw [eq_div_iff hh.ne', mul_comm]
    exact heq
  convert hray c using 2
  rw [hL₀', hL₁', hvol, hD₀, hc₀, dedekindZeta_residue_def, classNumber,
    Nat.card_eq_fintype_card (α := RayClassGroup 𝔪), mul_pow, inv_pow]
  field_simp

end NumberField
