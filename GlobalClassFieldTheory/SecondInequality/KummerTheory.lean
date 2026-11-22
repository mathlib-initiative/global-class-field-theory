/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-!
# Non-cyclic Kummer theory

Let `n` be invertible in a field `K` containing the `n`-th roots of unity, `Ω` a separably closed
extension of `K`, and `Kˣⁿ ≤ Δ ≤ Kˣ` with `Δ / Kˣⁿ` finite. The Kummer extension
`K(Δ^{1/n}) ⊆ Ω` is finite abelian of exponent dividing `n`, the Kummer pairing
`Gal(K(Δ^{1/n})/K) × Δ → μ_n`, `(σ, a) ↦ σ(α)/α` for `αⁿ = a`, is perfect, so
`Gal(K(Δ^{1/n})/K) ≅ Hom(Δ/Kˣⁿ, μ_n)` and `[K(Δ^{1/n}) : K] = [Δ : Kˣⁿ]`, and every finite abelian
extension of exponent dividing `n` arises this way. Mathlib has the cyclic case
(`isCyclic_tfae`, `autEquivRootsOfUnity`).

## Main definitions

* `Field.kummerExtension`: `K(Δ^{1/n})` inside `Ω`.
* `Field.kummerRootOfUnity`: for `σ ∈ Gal(L/K)` and `αⁿ ∈ Kˣ`, the root of unity `σ(α)/α ∈ μ_n(K)`.
* `Field.kummerPairing`: the Kummer pairing.
* `Field.kummerGalEquiv`: `Gal(K(Δ^{1/n})/K) ≃* Hom(Δ/Kˣⁿ, μ_n)`.

## Main statements

* `Field.apply_div_self_eq_of_pow_eq`: `σ(α)/α` only depends on `αⁿ`.
* `Field.isGalois_kummerExtension`, `Field.isAbelianGalois_kummerExtension`.
* `Field.kummerPairing_spec_of_forall_exists_pow_eq`, `Field.kummerPairing_spec`,
  `Field.kummerPairing_nondegenerate`.
* `Field.finrank_kummerExtension`, `Field.exists_kummerExtension_eq`.

## Implementation notes

This file formalises the nodes `def:kummer-pairing`, `thm:kummer-galois-abelian` and
`thm:kummer-correspondence` of blueprint chapter `chap:second-inequality` (hard node 4). The Kummer
pairing is explicit data: `⟨σ, a⟩ = σ(α)/α` for a chosen `n`-th root `α ∈ K(Δ^{1/n})` of each
`a ∈ Δ` (`Field.kummerRootOfUnity`; independent of the choice by
`Field.apply_div_self_eq_of_pow_eq`) when every element of `Δ` has one and `n ≠ 0`, and the trivial
pairing otherwise; `Field.kummerPairing_spec_of_forall_exists_pow_eq` is its defining property,
and `Field.kummerPairing_spec` its form under the node's hypotheses (`Ω` separably closed, `n`
invertible in `K`). The hypotheses of the non-cyclic theory are recorded as explicit binders.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (6.2.2); the
  finite-`Δ` form is its standard finite-level version

## Tags

Kummer theory, Kummer extension, Kummer pairing, roots of unity
-/

@[expose] public noncomputable section

namespace Field

variable (K : Type*) [Field K] (Ω : Type*) [Field Ω] [Algebra K Ω]

/-- The **Kummer extension** `K(Δ^{1/n}) ⊆ Ω`: the subfield generated over `K` by all `α ∈ Ω` with
`αⁿ ∈ Δ`. -/
-- blueprint: def:kummer-pairing
def kummerExtension (Δ : Subgroup Kˣ) (n : ℕ) : IntermediateField K Ω :=
  IntermediateField.adjoin K {α : Ω | ∃ a ∈ Δ, α ^ n = algebraMap K Ω (a : K)}

section KummerCharacter

variable {K Ω}

/-- An `n`-th root in `Ω` of an element of `Δ` lies in the Kummer extension `K(Δ^{1/n})`. -/
-- blueprint: def:kummer-pairing
theorem mem_kummerExtension_of_pow_eq {Δ : Subgroup Kˣ} {n : ℕ} {a : Kˣ} (ha : a ∈ Δ) {α : Ω}
    (hα : α ^ n = algebraMap K Ω (a : K)) : α ∈ kummerExtension K Ω Δ n :=
  IntermediateField.subset_adjoin K _ ⟨a, ha, hα⟩

variable {L : Type*} [Field L] [Algebra K L] {n : ℕ}

/-- For `αⁿ = a ∈ Kˣ` and `σ ∈ Gal(L/K)`, `σ(α)/α` is an `n`-th root of unity. -/
-- blueprint: def:kummer-pairing
theorem apply_div_self_pow_eq_one {α : L} {a : Kˣ} (hα : α ^ n = algebraMap K L (a : K))
    (σ : Gal(L/K)) : (σ α / α) ^ n = 1 := by
  rw [div_pow, ← map_pow, hα, AlgEquiv.commutes, div_self ((map_ne_zero _).2 a.ne_zero)]

variable [NeZero n] [HasEnoughRootsOfUnity K n]

/-- If `K` contains the `n`-th roots of unity, then for `σ ∈ Gal(L/K)` the quotient `σ(α)/α`
only depends on `αⁿ`: two `n`-th roots of the same element differ by an `n`-th root of unity,
which lies in `K` and is therefore fixed by `σ`. -/
-- blueprint: def:kummer-pairing
theorem apply_div_self_eq_of_pow_eq {α β : L} (hα : α ≠ 0) (h : β ^ n = α ^ n)
    (σ : Gal(L/K)) : σ β / β = σ α / α := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one
    (ξ := β / α) (by rw [div_pow, h, div_self (pow_ne_zero n hα)])
  have hc : algebraMap K L (ζ ^ i) ≠ 0 :=
    (map_ne_zero _).2 (pow_ne_zero i (hζ.ne_zero (NeZero.ne n)))
  rw [← map_pow] at hi
  rw [show β = algebraMap K L (ζ ^ i) * α by rw [hi, div_mul_cancel₀ β hα], map_mul,
    AlgEquiv.commutes, mul_div_mul_left _ _ hc]

/-- The **Kummer character** value: for `αⁿ = a ∈ Kˣ` and `σ ∈ Gal(L/K)`, the `n`-th root of
unity `σ(α)/α`, as an element of `μ_n(K)` (the `n`-th roots of unity of `L` are those of `K`). -/
-- blueprint: def:kummer-pairing
def kummerRootOfUnity (σ : Gal(L/K)) {α : L} {a : Kˣ}
    (hα : α ^ n = algebraMap K L (a : K)) : rootsOfUnity n K :=
  (rootsOfUnityEquivOfPrimitiveRoots (algebraMap K L).injective
      (Finset.nonempty_def.2 ⟨_, (mem_primitiveRoots (NeZero.pos n)).2
        (HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n).choose_spec⟩)).symm
    (rootsOfUnity.mkOfPowEq _ (apply_div_self_pow_eq_one hα σ))

/-- The Kummer character value is `σ(α)/α`. -/
-- blueprint: def:kummer-pairing
theorem algebraMap_kummerRootOfUnity (σ : Gal(L/K)) {α : L} {a : Kˣ}
    (hα : α ^ n = algebraMap K L (a : K)) :
    algebraMap K L ((kummerRootOfUnity σ hα : Kˣ) : K) = σ α / α := by
  rw [kummerRootOfUnity, rootsOfUnityEquivOfPrimitiveRoots_symm_apply,
    rootsOfUnity.val_mkOfPowEq_coe]

/-- The Kummer character value is multiplicative in the root: if `αⁿ = a`, `βⁿ = b` and
`γⁿ = ab`, then `σ(γ)/γ = (σ(α)/α)(σ(β)/β)`. -/
-- blueprint: def:kummer-pairing
theorem kummerRootOfUnity_mul_right (σ : Gal(L/K)) {α β γ : L} {a b : Kˣ}
    (hα : α ^ n = algebraMap K L (a : K)) (hβ : β ^ n = algebraMap K L (b : K))
    (hγ : γ ^ n = algebraMap K L ((a * b : Kˣ) : K)) :
    kummerRootOfUnity σ hγ = kummerRootOfUnity σ hα * kummerRootOfUnity σ hβ := by
  have hα0 : α ≠ 0 := ne_zero_pow (NeZero.ne n) (hα ▸ (map_ne_zero _).2 a.ne_zero)
  have hβ0 : β ≠ 0 := ne_zero_pow (NeZero.ne n) (hβ ▸ (map_ne_zero _).2 b.ne_zero)
  refine Subtype.ext <| Units.ext <| (algebraMap K L).injective ?_
  simp only [Subgroup.coe_mul, Units.val_mul, map_mul, algebraMap_kummerRootOfUnity]
  rw [apply_div_self_eq_of_pow_eq (mul_ne_zero hα0 hβ0)
    (by rw [hγ, mul_pow, hα, hβ, Units.val_mul, map_mul]), map_mul, mul_div_mul_comm]

/-- The Kummer character value is multiplicative in the automorphism:
`(στ)(α)/α = (σ(α)/α)(τ(α)/α)`. -/
-- blueprint: def:kummer-pairing
theorem kummerRootOfUnity_mul_left (σ τ : Gal(L/K)) {α : L} {a : Kˣ}
    (hα : α ^ n = algebraMap K L (a : K)) :
    kummerRootOfUnity (σ * τ) hα = kummerRootOfUnity σ hα * kummerRootOfUnity τ hα := by
  have hα0 : α ≠ 0 := ne_zero_pow (NeZero.ne n) (hα ▸ (map_ne_zero _).2 a.ne_zero)
  have hτ : τ α = algebraMap K L ((kummerRootOfUnity τ hα : Kˣ) : K) * α := by
    rw [algebraMap_kummerRootOfUnity, div_mul_cancel₀ _ hα0]
  refine Subtype.ext <| Units.ext <| (algebraMap K L).injective ?_
  simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
  rw [algebraMap_kummerRootOfUnity (σ * τ), algebraMap_kummerRootOfUnity σ, AlgEquiv.mul_apply,
    hτ, map_mul, AlgEquiv.commutes]
  ring

end KummerCharacter

open scoped Classical in
/-- The **Kummer pairing** `Gal(K(Δ^{1/n})/K) × Δ → μ_n`, `(σ, a) ↦ σ(α)/α` for any `α` with
`αⁿ = a` (bimultiplicative and independent of `α`, `Field.apply_div_self_eq_of_pow_eq`).

The formula needs an `n`-th root of every `a ∈ Δ` in `K(Δ^{1/n})`, equivalently in `Ω` (e.g. `Ω`
separably closed and `n ≠ 0` in `K`, the blueprint's setting). When some `a ∈ Δ` has none, or
`n = 0`, the pairing is defined to be trivial: the formula then only lives on the subgroup of
those `a` that have a root, and need not extend to a bimultiplicative pairing on `Δ` (see the
necessity remark on `Field.kummerPairing_spec`). Characterised by
`Field.kummerPairing_spec_of_forall_exists_pow_eq`, and by `Field.kummerPairing_spec` for `Ω`
separably closed. (NSW (6.2.2).) -/
-- blueprint: def:kummer-pairing
def kummerPairing (Δ : Subgroup Kˣ) (n : ℕ) [HasEnoughRootsOfUnity K n] :
    Gal(kummerExtension K Ω Δ n/K) →* (Δ →* rootsOfUnity n K) :=
  if h : NeZero n ∧
      ∀ a : Δ, ∃ α : kummerExtension K Ω Δ n, α ^ n = algebraMap K _ ((a : Kˣ) : K) then
    haveI := h.1
    MonoidHom.mk'
      (fun σ ↦ MonoidHom.mk' (fun a ↦ kummerRootOfUnity σ (h.2 a).choose_spec) fun a b ↦
        kummerRootOfUnity_mul_right σ (h.2 a).choose_spec (h.2 b).choose_spec
          (h.2 (a * b)).choose_spec)
      fun σ τ ↦ MonoidHom.ext fun a ↦ kummerRootOfUnity_mul_left σ τ (h.2 a).choose_spec
  else 1

/-- The defining property of the Kummer pairing, whenever every element of `Δ` has an `n`-th root
in `Ω` (e.g. `Ω` separably closed and `n ≠ 0` in `K`): `σ(α) = ⟨σ, a⟩ · α` for every
`α ∈ K(Δ^{1/n})` with `αⁿ = a`. -/
-- blueprint: def:kummer-pairing
theorem kummerPairing_spec_of_forall_exists_pow_eq (Δ : Subgroup Kˣ) (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (hΔ : ∀ a : Δ, ∃ α : Ω, α ^ n = algebraMap K Ω ((a : Kˣ) : K))
    (σ : Gal(kummerExtension K Ω Δ n/K)) (a : Δ) (α : kummerExtension K Ω Δ n)
    (hα : α ^ n = algebraMap K _ ((a : Kˣ) : K)) :
    σ α = algebraMap K _ (((kummerPairing K Ω Δ n σ a : Kˣ)) : K) * α := by
  have h : NeZero n ∧ ∀ a : Δ, ∃ α : kummerExtension K Ω Δ n,
      α ^ n = algebraMap K _ ((a : Kˣ) : K) := ⟨inferInstance, fun a ↦ by
    obtain ⟨α, hα⟩ := hΔ a
    exact ⟨⟨α, mem_kummerExtension_of_pow_eq a.property hα⟩, Subtype.ext (by simpa using hα)⟩⟩
  have hα0 : α ≠ 0 := ne_zero_pow (NeZero.ne n) (hα ▸ (map_ne_zero _).2 (a : Kˣ).ne_zero)
  rw [kummerPairing, dite_eq_left h]
  simp only [MonoidHom.mk'_apply]
  rw [algebraMap_kummerRootOfUnity,
    apply_div_self_eq_of_pow_eq hα0 ((h.2 a).choose_spec.trans hα.symm), div_mul_cancel₀ _ hα0]

/-- The defining property of the Kummer pairing under the node's hypotheses (`Ω` separably closed,
`n` invertible in `K`): `σ(α) = ⟨σ, a⟩ · α` whenever `αⁿ = a`. The form without `[IsSepClosed Ω]`
is `Field.kummerPairing_spec_of_forall_exists_pow_eq`.

Some such hypothesis on `Ω` is necessary: for `K = ℚ(i)`, `n = 4`, `Δ = ⟨3⟩ Kˣ⁴` and `Ω = K(√3)`,
the involution `τ : √3 ↦ -√3` would force `-1 = ⟨τ, 3²⟩ = ⟨τ, 3⟩² = ⟨τ², 3⟩ = 1`. -/
-- blueprint: def:kummer-pairing
theorem kummerPairing_spec [IsSepClosed Ω] (Δ : Subgroup Kˣ) (n : ℕ) [HasEnoughRootsOfUnity K n]
    (hn : (n : K) ≠ 0) (σ : Gal(kummerExtension K Ω Δ n/K)) (a : Δ)
    (α : kummerExtension K Ω Δ n) (hα : α ^ n = algebraMap K _ ((a : Kˣ) : K)) :
    σ α = algebraMap K _ (((kummerPairing K Ω Δ n σ a : Kˣ)) : K) * α :=
  haveI : NeZero n := ⟨by rintro rfl; exact hn Nat.cast_zero⟩
  haveI : NeZero (n : Ω) := ⟨by rwa [← map_natCast (algebraMap K Ω), map_ne_zero]⟩
  kummerPairing_spec_of_forall_exists_pow_eq K Ω Δ n
    (fun _ ↦ IsSepClosed.exists_pow_nat_eq _ n) σ a α hα

/-- For `n` invertible in `K`, `μ_n ⊆ K`, `Ω` separably closed and `Kˣⁿ ≤ Δ` with `Δ/Kˣⁿ` finite,
`K(Δ^{1/n}) / K` is a finite Galois extension. (Hard node 4 (a).) -/
-- blueprint: thm:kummer-galois-abelian
theorem isGalois_kummerExtension [IsSepClosed Ω] (Δ : Subgroup Kˣ) (n : ℕ)
    [HasEnoughRootsOfUnity K n] (hn : (n : K) ≠ 0) (hΔ : (powMonoidHom n).range ≤ Δ)
    (hfin : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex) :
    FiniteDimensional K (kummerExtension K Ω Δ n) ∧ IsGalois K (kummerExtension K Ω Δ n) :=
  sorry

/-- `K(Δ^{1/n}) / K` is abelian of exponent dividing `n`. (Hard node 4 (a).) -/
-- blueprint: thm:kummer-galois-abelian
theorem isAbelianGalois_kummerExtension [IsSepClosed Ω] (Δ : Subgroup Kˣ) (n : ℕ)
    [HasEnoughRootsOfUnity K n] (hn : (n : K) ≠ 0) (hΔ : (powMonoidHom n).range ≤ Δ)
    (hfin : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex) :
    IsAbelianGalois K (kummerExtension K Ω Δ n) ∧
      Monoid.exponent Gal(kummerExtension K Ω Δ n/K) ∣ n :=
  sorry

/-- **The Kummer pairing is nondegenerate**: its left kernel is trivial and its right kernel is
`Kˣⁿ`. (Hard node 4 (b), (c).) -/
-- blueprint: thm:kummer-correspondence
theorem kummerPairing_nondegenerate [IsSepClosed Ω] (Δ : Subgroup Kˣ) (n : ℕ)
    [HasEnoughRootsOfUnity K n] (hn : (n : K) ≠ 0) (hΔ : (powMonoidHom n).range ≤ Δ)
    (hfin : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex) :
    (∀ σ, (∀ a, kummerPairing K Ω Δ n σ a = 1) → σ = 1) ∧
      ∀ a : Δ, (∀ σ, kummerPairing K Ω Δ n σ a = 1) ↔ (a : Kˣ) ∈ (powMonoidHom n).range :=
  sorry

/-- `Gal(K(Δ^{1/n})/K) ≅ Hom(Δ/Kˣⁿ, μ_n)`, induced by the Kummer pairing. (Hard node 4.) -/
-- blueprint: thm:kummer-correspondence
def kummerGalEquiv [IsSepClosed Ω] (Δ : Subgroup Kˣ) (n : ℕ) [HasEnoughRootsOfUnity K n]
    (hn : (n : K) ≠ 0) (hΔ : (powMonoidHom n).range ≤ Δ)
    (hfin : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex) :
    Gal(kummerExtension K Ω Δ n/K) ≃*
      (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ →* rootsOfUnity n K) :=
  MulEquiv.ofBijective
    ({ toFun := fun σ => QuotientGroup.lift _ (kummerPairing K Ω Δ n σ) sorry
       map_one' := sorry
       map_mul' := sorry } : Gal(kummerExtension K Ω Δ n/K) →*
        (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ →* rootsOfUnity n K))
    sorry

/-- `[K(Δ^{1/n}) : K] = [Δ : Kˣⁿ]`. (Hard node 4 (d).) -/
-- blueprint: thm:kummer-correspondence
theorem finrank_kummerExtension [IsSepClosed Ω] (Δ : Subgroup Kˣ) (n : ℕ)
    [HasEnoughRootsOfUnity K n] (hn : (n : K) ≠ 0) (hΔ : (powMonoidHom n).range ≤ Δ)
    (hfin : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex) :
    Module.finrank K (kummerExtension K Ω Δ n) =
      ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).index :=
  sorry

/-- Every finite abelian extension `L ⊆ Ω` of `K` of exponent dividing `n` is the Kummer extension
of `Δ = Lˣⁿ ∩ Kˣ`. (Hilbert 90 for the cyclic subextensions.) -/
-- blueprint: thm:kummer-correspondence
theorem exists_kummerExtension_eq [IsSepClosed Ω] (n : ℕ) [HasEnoughRootsOfUnity K n]
    (hn : (n : K) ≠ 0) (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L]
    (hL : Monoid.exponent Gal(L/K) ∣ n) :
    L = kummerExtension K Ω
      ((powMonoidHom n : Lˣ →* Lˣ).range.comap (Units.map (algebraMap K L : K →* L))) n :=
  sorry

end Field
