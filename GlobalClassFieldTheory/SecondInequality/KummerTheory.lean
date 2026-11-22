/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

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
* `Field.kummerExtension_algHom_ext`: algebra maps out of `K(Δ^{1/n})` are determined by their
  values on the `n`-th roots of the elements of `Δ`.
* `Field.kummerPairing_spec_of_forall_exists_pow_eq`, `Field.kummerPairing_spec`,
  `Field.kummerPairing_nondegenerate`.
* `MonoidHom.bijective_of_injective_of_injective_flip`: a nondegenerate pairing of finite groups
  into `μ_n` is perfect (with `CommGroup.card_monoidHom_rootsOfUnity_of_exponent_dvd`:
  `#Hom(G, μ_n) = #G` for `G` finite commutative of exponent dividing `n`).
* `Field.kummerGalEquiv_apply_mk`, `Field.finrank_kummerExtension`.
* `Field.exists_apply_eq_algebraMap_mul`: Hilbert 90 for a character `χ : Gal(L/K) →* Kˣ`, which is
  `σ ↦ σ(β)/β` for some `β ∈ Lˣ`.
* `Field.exists_kummerExtension_eq`: every finite abelian extension `L / K` of exponent dividing
  `n` is `K(Δ^{1/n})` for `Δ = Lˣⁿ ∩ Kˣ`.

## Implementation notes

This file formalises the nodes `def:kummer-pairing`, `thm:kummer-galois-abelian` and
`thm:kummer-correspondence` of blueprint chapter `chap:second-inequality` (hard node 4). The Kummer
pairing is explicit data: `⟨σ, a⟩ = σ(α)/α` for a chosen `n`-th root `α ∈ K(Δ^{1/n})` of each
`a ∈ Δ` (`Field.kummerRootOfUnity`; independent of the choice by
`Field.apply_div_self_eq_of_pow_eq`) when every element of `Δ` has one and `n ≠ 0`, and the trivial
pairing otherwise; `Field.kummerPairing_spec_of_forall_exists_pow_eq` is its defining property,
and `Field.kummerPairing_spec` its form under the node's hypotheses (`Ω` separably closed, `n`
invertible in `K`). The hypotheses of the non-cyclic theory are recorded as explicit binders.
`Field.kummerGalEquiv` is explicit data too, `QuotientGroup.lift` of the pairing; its
bijectivity, and with it `[K(Δ^{1/n}) : K] = [Δ : Kˣⁿ]`, is the counting argument for perfect
pairings into `μ_n` (`MonoidHom.bijective_of_injective_of_injective_flip`), which rests on
Mathlib's duality for finite abelian groups (`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`).
The converse, `Field.exists_kummerExtension_eq`, needs no counting: Hilbert 90 for characters
(`Field.exists_apply_eq_algebraMap_mul`, from Mathlib's cocycle form of Hilbert 90), the
separation of the points of `Gal(L/K)` by characters into `μ_n`
(`CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity`) and the Galois correspondence for `L / K`
show that only the identity of `Gal(L/K)` fixes `K(Δ^{1/n}) ≤ L`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (6.2.2); the
  finite-`Δ` form is its standard finite-level version; (6.2.1) for Hilbert's Satz 90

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

open Polynomial in
/-- For `n` invertible in `K`, `μ_n ⊆ K`, `Ω` separably closed and `Kˣⁿ ≤ Δ` with `Δ/Kˣⁿ` finite,
`K(Δ^{1/n}) / K` is a finite Galois extension. (NSW (6.2.2), finite level; hard node 4 (a).)

It is the splitting field of `∏ (Xⁿ - r)`, `r` running over representatives of `Δ / (Δ ∩ Kˣⁿ)`
(an `n`-th root of `r bⁿ` is `b` times an `n`-th root of `r`), so finite and normal, and it is
generated by roots of the separable polynomials `Xⁿ - a`, `a ∈ Δ`. Neither `μ_n ⊆ K` nor
`Kˣⁿ ≤ Δ` is used (hence the binder name `_hΔ`); both are kept so that the node's statements
share one hypothesis list. -/
-- blueprint: thm:kummer-galois-abelian
theorem isGalois_kummerExtension [IsSepClosed Ω] (Δ : Subgroup Kˣ) (n : ℕ)
    [HasEnoughRootsOfUnity K n] (hn : (n : K) ≠ 0) (_hΔ : (powMonoidHom n).range ≤ Δ)
    (hfin : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex) :
    FiniteDimensional K (kummerExtension K Ω Δ n) ∧ IsGalois K (kummerExtension K Ω Δ n) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ hn (by rw [h, Nat.cast_zero])
  set H := (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ
  have : Fintype (Δ ⧸ H) := Fintype.ofFinite _
  -- `p = ∏ (Xⁿ - r)` over the representatives `r = q.out` of the cosets `q ∈ Δ / (Δ ∩ Kˣⁿ)`
  set p : K[X] := ∏ q : Δ ⧸ H, (X ^ n - C ((q.out : Kˣ) : K)) with hp
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ ↦ X_pow_sub_C_ne_zero hn0 _
  have hroot (α : Ω) :
      α ∈ p.rootSet Ω ↔ ∃ q : Δ ⧸ H, α ^ n = algebraMap K Ω ((q.out : Kˣ) : K) := by
    rw [mem_rootSet, and_iff_right hp0]
    simp [hp, Finset.prod_eq_zero_iff, sub_eq_zero]
  have heq : kummerExtension K Ω Δ n = IntermediateField.adjoin K (p.rootSet Ω) := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_)
      (IntermediateField.adjoin_le_iff.2 fun α hα ↦ ?_)
    · -- `αⁿ = a ∈ Δ` and `q.out = a bⁿ` for the coset `q` of `a`: `α b` is a root of `p`
      rintro α ⟨a, ha, hα⟩
      obtain ⟨⟨h, hh⟩, hq⟩ := QuotientGroup.mk_out_eq_mul H ⟨a, ha⟩
      obtain ⟨b, hb⟩ := Subgroup.mem_subgroupOf.1 hh
      have hb0 : algebraMap K Ω (b : K) ≠ 0 := by simp
      have hmem : α * algebraMap K Ω (b : K) ∈ p.rootSet Ω := (hroot _).2
        ⟨(QuotientGroup.mk ⟨a, ha⟩ : Δ ⧸ H), by
          rw [hq, mul_pow, hα, ← map_pow, ← map_mul, Subgroup.coe_mul, Units.val_mul,
            ← hb, powMonoidHom_apply, Units.val_pow_eq_pow_val]⟩
      have := IntermediateField.div_mem _ (IntermediateField.subset_adjoin K _ hmem)
        (IntermediateField.algebraMap_mem (IntermediateField.adjoin K (p.rootSet Ω)) (b : K))
      rwa [mul_div_cancel_right₀ _ hb0] at this
    · obtain ⟨q, hq⟩ := (hroot α).1 hα
      exact mem_kummerExtension_of_pow_eq (q.out).property hq
  have hsplit : (p.map (algebraMap K Ω)).Splits := by
    rw [hp, Polynomial.map_prod]
    exact Splits.prod fun q _ ↦
      IsSepClosed.splits_codomain _ (separable_X_pow_sub_C _ hn (q.out : Kˣ).ne_zero)
  have hsf : IsSplittingField K (kummerExtension K Ω Δ n) p := by
    rw [heq]
    exact IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have hsep : Algebra.IsSeparable K (kummerExtension K Ω Δ n) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable K Ω).2 fun α ⟨a, _, hα⟩ ↦
      (separable_X_pow_sub_C _ hn a.ne_zero).of_dvd (minpoly.dvd K α (by simp [hα]))
  exact ⟨IsSplittingField.finiteDimensional _ p,
    { to_isSeparable := hsep, to_normal := Normal.of_isSplittingField p }⟩

variable {K Ω} in
/-- Two `K`-algebra homomorphisms out of `K(Δ^{1/n})` that agree on the `n`-th roots of the
elements of `Δ` are equal, since these roots generate `K(Δ^{1/n})`. -/
-- blueprint: thm:kummer-galois-abelian
theorem kummerExtension_algHom_ext {Δ : Subgroup Kˣ} {n : ℕ} {M : Type*} [Semiring M]
    [Algebra K M] ⦃φ₁ φ₂ : kummerExtension K Ω Δ n →ₐ[K] M⦄
    (h : ∀ α : kummerExtension K Ω Δ n, ∀ a ∈ Δ, α ^ n = algebraMap K _ (a : K) → φ₁ α = φ₂ α) :
    φ₁ = φ₂ :=
  IntermediateField.adjoin_algHom_ext K fun _ ⟨a, ha, hx⟩ ↦ h _ a ha (Subtype.ext hx)

/-- `K(Δ^{1/n}) / K` is abelian of exponent dividing `n`. (NSW (6.2.2), finite level; hard node
4 (a).)

Every `σ ∈ Gal(K(Δ^{1/n})/K)` multiplies each generator `α` (`αⁿ ∈ Δ`) by the root of unity
`σ(α)/α ∈ μ_n(K)` (`Field.kummerRootOfUnity`, multiplicative in `σ`), so two automorphisms
commute on the generators and `σⁿ` fixes them; an automorphism is determined by its values on
the generators (`Field.kummerExtension_algHom_ext`). -/
-- blueprint: thm:kummer-galois-abelian
theorem isAbelianGalois_kummerExtension [IsSepClosed Ω] (Δ : Subgroup Kˣ) (n : ℕ)
    [HasEnoughRootsOfUnity K n] (hn : (n : K) ≠ 0) (hΔ : (powMonoidHom n).range ≤ Δ)
    (hfin : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex) :
    IsAbelianGalois K (kummerExtension K Ω Δ n) ∧
      Monoid.exponent Gal(kummerExtension K Ω Δ n/K) ∣ n := by
  have : NeZero n := ⟨fun h ↦ hn (by rw [h, Nat.cast_zero])⟩
  have := (isGalois_kummerExtension K Ω Δ n hn hΔ hfin).2
  -- `σ(α) = ζ_σ α` with `ζ_σ = σ(α)/α ∈ μ_n(K)` for every generator `α`
  have key (σ : Gal(kummerExtension K Ω Δ n/K)) {α : kummerExtension K Ω Δ n} {a : Kˣ}
      (hα : α ^ n = algebraMap K _ (a : K)) :
      σ α = algebraMap K _ ((kummerRootOfUnity σ hα : Kˣ) : K) * α := by
    rw [algebraMap_kummerRootOfUnity,
      div_mul_cancel₀ _ (ne_zero_pow (NeZero.ne n) (hα ▸ (map_ne_zero _).2 a.ne_zero))]
  have : IsMulCommutative Gal(kummerExtension K Ω Δ n/K) := .of_comm fun σ τ ↦
    AlgEquiv.coe_toAlgHom_injective <| kummerExtension_algHom_ext fun α a _ hα ↦ by
      simp only [AlgEquiv.coe_toAlgHom]
      rw [key (σ * τ) hα, key (τ * σ) hα, kummerRootOfUnity_mul_left,
        kummerRootOfUnity_mul_left, mul_comm (kummerRootOfUnity σ hα)]
  refine ⟨{ }, Monoid.exponent_dvd_of_forall_pow_eq_one fun σ ↦
    AlgEquiv.coe_toAlgHom_injective <| kummerExtension_algHom_ext fun α a _ hα ↦ ?_⟩
  -- `σ ↦ ζ_σ` is a homomorphism to `μ_n(K)`, so `ζ_{σⁿ} = ζ_σⁿ = 1`
  let χ : Gal(kummerExtension K Ω Δ n/K) →* rootsOfUnity n K :=
    MonoidHom.mk' (fun σ ↦ kummerRootOfUnity σ hα) fun σ τ ↦ kummerRootOfUnity_mul_left σ τ hα
  have hχ : χ σ ^ n = 1 := Subtype.ext (χ σ).property
  simp only [AlgEquiv.coe_toAlgHom]
  rw [key (σ ^ n) hα, show kummerRootOfUnity (σ ^ n) hα = χ (σ ^ n) from rfl, map_pow, hχ]
  simp

/-- **The Kummer pairing is nondegenerate**: its left kernel is trivial and its right kernel is
`Kˣⁿ`. (NSW (6.2.2), finite level; hard node 4 (b), (c).)

Left kernel: if `⟨σ, a⟩ = 1` for every `a ∈ Δ`, then `σ` fixes every generator `α` (`αⁿ ∈ Δ`) of
`K(Δ^{1/n})` (`Field.kummerPairing_spec`), so `σ = 1` (`Field.kummerExtension_algHom_ext`).
Right kernel: if `⟨σ, a⟩ = 1` for every `σ`, an `n`-th root `α ∈ K(Δ^{1/n})` of `a` is fixed by
`Gal(K(Δ^{1/n})/K)`, hence lies in `K` since `K(Δ^{1/n})/K` is finite Galois
(`Field.isGalois_kummerExtension`), and `a = αⁿ ∈ Kˣⁿ`; conversely, if `a = bⁿ` with `b ∈ Kˣ`, the
`n`-th root `b` of `a` is fixed by every `σ`, so `⟨σ, a⟩ = σ(b)/b = 1`. The hypothesis `Kˣⁿ ≤ Δ` is
not needed (it is only passed on to `Field.isGalois_kummerExtension`, which does not use it); it is
kept so that the node's statements share one hypothesis list. -/
-- blueprint: thm:kummer-correspondence
theorem kummerPairing_nondegenerate [IsSepClosed Ω] (Δ : Subgroup Kˣ) (n : ℕ)
    [HasEnoughRootsOfUnity K n] (hn : (n : K) ≠ 0) (hΔ : (powMonoidHom n).range ≤ Δ)
    (hfin : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex) :
    (∀ σ, (∀ a, kummerPairing K Ω Δ n σ a = 1) → σ = 1) ∧
      ∀ a : Δ, (∀ σ, kummerPairing K Ω Δ n σ a = 1) ↔ (a : Kˣ) ∈ (powMonoidHom n).range := by
  have : NeZero n := ⟨fun h ↦ hn (by rw [h, Nat.cast_zero])⟩
  have : NeZero (n : Ω) := ⟨by rwa [← map_natCast (algebraMap K Ω), map_ne_zero]⟩
  obtain ⟨_, _⟩ := isGalois_kummerExtension K Ω Δ n hn hΔ hfin
  refine ⟨fun σ hσ ↦ ?_, fun a ↦ ⟨fun ha ↦ ?_, ?_⟩⟩
  · -- left kernel: `σ` fixes every generator `α` (`αⁿ ∈ Δ`), as `σ(α) = ⟨σ, αⁿ⟩ α = α`
    refine AlgEquiv.coe_toAlgHom_injective <| kummerExtension_algHom_ext fun α b hb hα ↦ ?_
    simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.one_apply]
    rw [kummerPairing_spec K Ω Δ n hn σ ⟨b, hb⟩ α hα, hσ]
    simp
  · -- right kernel: an `n`-th root `α` of `a` is fixed by `Gal(K(Δ^{1/n})/K)`, so `α ∈ K`
    obtain ⟨α, hα⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K Ω ((a : Kˣ) : K)) n
    obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
      (⟨α, mem_kummerExtension_of_pow_eq a.property hα⟩ : kummerExtension K Ω Δ n)).2 fun σ ↦ by
        rw [kummerPairing_spec K Ω Δ n hn σ a _ (Subtype.ext (by simpa using hα)), ha σ]
        simp
    have hbα : algebraMap K Ω b = α := congrArg Subtype.val hb
    have hbn : b ^ n = ((a : Kˣ) : K) :=
      (algebraMap K Ω).injective <| by rw [map_pow, hbα, hα]
    exact ⟨Units.mk0 b (ne_zero_pow (NeZero.ne n) (hbn ▸ (a : Kˣ).ne_zero)),
      Units.ext (by simp [hbn])⟩
  · -- conversely, if `a = bⁿ` with `b ∈ Kˣ`, then `⟨σ, a⟩ = σ(b)/b = 1`
    rintro ⟨b, hb⟩ σ
    have hbn : algebraMap K (kummerExtension K Ω Δ n) (b : K) ^ n =
        algebraMap K _ ((a : Kˣ) : K) := by
      rw [← map_pow, ← hb, powMonoidHom_apply, Units.val_pow_eq_pow_val]
    have h := kummerPairing_spec K Ω Δ n hn σ a _ hbn
    rw [AlgEquiv.commutes, eq_comm, mul_eq_right₀ ((map_ne_zero _).2 b.ne_zero)] at h
    exact Subtype.ext <| Units.ext <| (algebraMap K (kummerExtension K Ω Δ n)).injective <|
      h.trans (map_one _).symm

/-- A finite commutative group `G` of exponent dividing `n` has exactly `#G` homomorphisms into
the `n`-th roots of unity of a commutative monoid `M` with enough `n`-th roots of unity: every
homomorphism `G →* Mˣ` takes values in `μ_n(M)`, and there are `#G` of those
(`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`). (The counting step in the proof of
NSW (6.2.2), finite level.) -/
-- blueprint: thm:kummer-correspondence
theorem _root_.CommGroup.card_monoidHom_rootsOfUnity_of_exponent_dvd (G M : Type*) [CommGroup G]
    [Finite G] [CommMonoid M] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity M n]
    (hG : Monoid.exponent G ∣ n) :
    Nat.card (G →* rootsOfUnity n M) = Nat.card G := by
  have := HasEnoughRootsOfUnity.of_dvd M hG
  rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G M]
  refine Nat.card_congr (Equiv.ofBijective (fun f ↦ (rootsOfUnity n M).subtype.comp f)
    ⟨fun f g h ↦ MonoidHom.ext fun x ↦ Subtype.ext (DFunLike.congr_fun h x), fun f ↦ ?_⟩)
  refine ⟨f.codRestrict _ fun x ↦ ?_, MonoidHom.ext fun _ ↦ rfl⟩
  rw [mem_rootsOfUnity, ← map_pow, Monoid.exponent_dvd_iff_forall_pow_eq_one.1 hG x, map_one]

/-- **A nondegenerate pairing into `μ_n` is perfect.** Let `B` be a finite commutative group of
exponent dividing `n` and `M` a commutative monoid with enough `n`-th roots of unity. A pairing
`Φ : A →* (B →* μ_n(M))` with trivial left kernel (`Φ` injective) and trivial right kernel
(`Φ.flip` injective) is an isomorphism `A ≅ Hom(B, μ_n(M))`. (The counting step in the proof of
NSW (6.2.2), finite level.)

`Φ` embeds `A` into `Hom(B, μ_n)`, of order `#B`
(`CommGroup.card_monoidHom_rootsOfUnity_of_exponent_dvd`); so `A` is finite, commutative and of
exponent dividing `n`, and `#Hom(A, μ_n) = #A`. Since `Φ.flip` embeds `B` into `Hom(A, μ_n)`,
`#A ≤ #B ≤ #A`, and the injective map `Φ` between finite sets of the same size is bijective. -/
-- blueprint: thm:kummer-correspondence
theorem _root_.MonoidHom.bijective_of_injective_of_injective_flip {A B M : Type*} [Group A]
    [CommGroup B] [Finite B] [CommMonoid M] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity M n]
    (hB : Monoid.exponent B ∣ n) (Φ : A →* B →* rootsOfUnity n M) (h₁ : Function.Injective Φ)
    (h₂ : Function.Injective Φ.flip) :
    Function.Bijective Φ := by
  have hD := CommGroup.card_monoidHom_rootsOfUnity_of_exponent_dvd B M hB
  have : Finite (B →* rootsOfUnity n M) := Nat.finite_of_card_ne_zero (hD ▸ Nat.card_pos.ne')
  have : Finite A := Finite.of_injective Φ h₁
  -- `A ≅ Φ(A) ≤ Hom(B, μ_n)` is commutative of exponent dividing `n`, so `#Hom(A, μ_n) = #A`
  have hR : Monoid.exponent Φ.range ∣ n := Monoid.exponent_dvd_of_forall_pow_eq_one fun χ ↦
    Subtype.ext <| MonoidHom.ext fun b ↦ Subtype.ext <| by
      simpa using (mem_rootsOfUnity _ _).1 ((χ : B →* rootsOfUnity n M) b).property
  have hA : Nat.card (A →* rootsOfUnity n M) = Nat.card A := by
    rw [Nat.card_congr (MonoidHom.ofInjective h₁).monoidHomCongrLeft.toEquiv,
      CommGroup.card_monoidHom_rootsOfUnity_of_exponent_dvd _ M hR,
      Nat.card_congr (MonoidHom.ofInjective h₁).toEquiv]
  have : Finite (A →* rootsOfUnity n M) := Nat.finite_of_card_ne_zero (hA ▸ Nat.card_pos.ne')
  refine (Nat.bijective_iff_injective_and_card Φ).2
    ⟨h₁, le_antisymm (Nat.card_le_card_of_injective Φ h₁) ?_⟩
  rw [hD, ← hA]
  exact Nat.card_le_card_of_injective Φ.flip h₂

/-- If `gⁿ ∈ N` for every `g ∈ G`, then the quotient `G ⧸ N` has exponent dividing `n`. (Used for
`Δ / Kˣⁿ` in NSW (6.2.2), finite level.) -/
-- blueprint: thm:kummer-correspondence
theorem _root_.QuotientGroup.exponent_dvd_of_forall_pow_mem {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] {n : ℕ} (h : ∀ g : G, g ^ n ∈ N) :
    Monoid.exponent (G ⧸ N) ∣ n :=
  Monoid.exponent_dvd_of_forall_pow_eq_one fun q ↦ QuotientGroup.induction_on q fun g ↦ by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact h g

/-- `Kˣⁿ` (inside `Δ`) lies in the right kernel of the Kummer pairing, so the pairing descends to
`Δ / Kˣⁿ`: if `a = bⁿ` with `b ∈ Kˣ`, then `⟨σ, a⟩ = σ(b)/b = 1` (the easy half of the right
kernel in `Field.kummerPairing_nondegenerate`). (NSW (6.2.2), finite level.) -/
-- blueprint: thm:kummer-correspondence
theorem range_powMonoidHom_subgroupOf_le_ker_kummerPairing [IsSepClosed Ω] (Δ : Subgroup Kˣ)
    (n : ℕ) [HasEnoughRootsOfUnity K n] (hn : (n : K) ≠ 0) (hΔ : (powMonoidHom n).range ≤ Δ)
    (hfin : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex)
    (σ : Gal(kummerExtension K Ω Δ n/K)) :
    (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ ≤ (kummerPairing K Ω Δ n σ).ker :=
  fun a ha ↦ ((kummerPairing_nondegenerate K Ω Δ n hn hΔ hfin).2 a).2
    (Subgroup.mem_subgroupOf.1 ha) σ

/-- `Gal(K(Δ^{1/n})/K) ≅ Hom(Δ/Kˣⁿ, μ_n)`, induced by the Kummer pairing. (NSW (6.2.2), finite
level; hard node 4 (d).)

The map sends `σ` to the character `a Kˣⁿ ↦ ⟨σ, a⟩` of `Δ / Kˣⁿ` (`QuotientGroup.lift` of
`Field.kummerPairing σ`, which kills `Kˣⁿ` by
`Field.range_powMonoidHom_subgroupOf_le_ker_kummerPairing`; value lemma
`Field.kummerGalEquiv_apply_mk`). It is bijective because the Kummer pairing is nondegenerate
(`Field.kummerPairing_nondegenerate`: left kernel trivial, right kernel `Kˣⁿ`), `Δ / Kˣⁿ` is
finite of exponent dividing `n`, and a nondegenerate pairing into `μ_n` is perfect
(`MonoidHom.bijective_of_injective_of_injective_flip`). -/
-- blueprint: thm:kummer-correspondence
def kummerGalEquiv [IsSepClosed Ω] (Δ : Subgroup Kˣ) (n : ℕ) [HasEnoughRootsOfUnity K n]
    (hn : (n : K) ≠ 0) (hΔ : (powMonoidHom n).range ≤ Δ)
    (hfin : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex) :
    Gal(kummerExtension K Ω Δ n/K) ≃*
      (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ →* rootsOfUnity n K) :=
  MulEquiv.ofBijective
    ({ toFun := fun σ ↦ QuotientGroup.lift _ (kummerPairing K Ω Δ n σ)
         (range_powMonoidHom_subgroupOf_le_ker_kummerPairing K Ω Δ n hn hΔ hfin σ)
       map_one' := QuotientGroup.monoidHom_ext _ <| MonoidHom.ext fun a ↦ by simp
       map_mul' := fun σ τ ↦ QuotientGroup.monoidHom_ext _ <| MonoidHom.ext fun a ↦ by simp } :
      Gal(kummerExtension K Ω Δ n/K) →*
        (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ →* rootsOfUnity n K))
    (by
      have : NeZero n := ⟨fun h ↦ hn (by rw [h, Nat.cast_zero])⟩
      have := hfin
      refine MonoidHom.bijective_of_injective_of_injective_flip
        (B := Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ)
        (QuotientGroup.exponent_dvd_of_forall_pow_mem _ fun a ↦
          Subgroup.mem_subgroupOf.2 ⟨a, by simp⟩) _ ?_ ?_
      · -- left kernel: `⟨σ, a⟩ = 1` for all `a ∈ Δ` forces `σ = 1`
        refine (injective_iff_map_eq_one _).2 fun σ hσ ↦
          (kummerPairing_nondegenerate K Ω Δ n hn hΔ hfin).1 σ fun a ↦ ?_
        simpa using DFunLike.congr_fun hσ (a : Δ ⧸ _)
      · -- right kernel: `⟨σ, a⟩ = 1` for all `σ` forces `a ∈ Kˣⁿ`
        refine (injective_iff_map_eq_one _).2 fun b hb ↦ ?_
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective b
        refine (QuotientGroup.eq_one_iff a).2 (Subgroup.mem_subgroupOf.2 <|
          ((kummerPairing_nondegenerate K Ω Δ n hn hΔ hfin).2 a).1 fun σ ↦ ?_)
        simpa using DFunLike.congr_fun hb σ)

/-- `Field.kummerGalEquiv` is the Kummer pairing: it sends `σ` to the character
`a Kˣⁿ ↦ ⟨σ, a⟩`. (NSW (6.2.2), finite level.) -/
-- blueprint: thm:kummer-correspondence
@[simp]
theorem kummerGalEquiv_apply_mk [IsSepClosed Ω] (Δ : Subgroup Kˣ) (n : ℕ)
    [HasEnoughRootsOfUnity K n] (hn : (n : K) ≠ 0) (hΔ : (powMonoidHom n).range ≤ Δ)
    (hfin : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex)
    (σ : Gal(kummerExtension K Ω Δ n/K)) (a : Δ) :
    kummerGalEquiv K Ω Δ n hn hΔ hfin σ a = kummerPairing K Ω Δ n σ a :=
  rfl

/-- `[K(Δ^{1/n}) : K] = [Δ : Kˣⁿ]`. (NSW (6.2.2), finite level; hard node 4 (d).)

`K(Δ^{1/n})/K` is finite Galois (`Field.isGalois_kummerExtension`), so its degree is the order of
its Galois group, which is `#Hom(Δ/Kˣⁿ, μ_n)` (`Field.kummerGalEquiv`), and that is `#(Δ/Kˣⁿ)`
since `Δ / Kˣⁿ` has exponent dividing `n`
(`CommGroup.card_monoidHom_rootsOfUnity_of_exponent_dvd`). -/
-- blueprint: thm:kummer-correspondence
theorem finrank_kummerExtension [IsSepClosed Ω] (Δ : Subgroup Kˣ) (n : ℕ)
    [HasEnoughRootsOfUnity K n] (hn : (n : K) ≠ 0) (hΔ : (powMonoidHom n).range ≤ Δ)
    (hfin : ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex) :
    Module.finrank K (kummerExtension K Ω Δ n) =
      ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ).index := by
  have : NeZero n := ⟨fun h ↦ hn (by rw [h, Nat.cast_zero])⟩
  have := hfin
  obtain ⟨_, _⟩ := isGalois_kummerExtension K Ω Δ n hn hΔ hfin
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr (kummerGalEquiv K Ω Δ n hn hΔ hfin).toEquiv,
    Subgroup.index_eq_card]
  exact CommGroup.card_monoidHom_rootsOfUnity_of_exponent_dvd
    (Δ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ) K
    (QuotientGroup.exponent_dvd_of_forall_pow_mem _ fun a ↦ Subgroup.mem_subgroupOf.2 ⟨a, by simp⟩)

variable {K} in
/-- **Hilbert's Satz 90 for a character**: for a finite extension `L / K`, every homomorphism
`χ : Gal(L/K) →* Kˣ` is `σ ↦ σ(β)/β` for some `β ∈ Lˣ`. Viewed in `Lˣ`, `χ` is a 1-cocycle, since
`Gal(L/K)` fixes `K` and `Lˣ` is commutative, hence a coboundary by Noether's form of Hilbert 90
(Mathlib's `groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`). (NSW (6.2.1);
the Hilbert 90 step `H¹(Gal(L/K), μ_n) = Hom(Gal(L/K), μ_n) → H¹(Gal(L/K), Lˣ) = 1` in the proof
of NSW (6.2.2).) -/
-- blueprint: thm:kummer-correspondence
theorem exists_apply_eq_algebraMap_mul {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] (χ : Gal(L/K) →* Kˣ) :
    ∃ β : Lˣ, ∀ σ : Gal(L/K), σ (β : L) = algebraMap K L (χ σ : K) * β := by
  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
    (fun σ ↦ Units.map (algebraMap K L : K →* L) (χ σ)) fun σ τ ↦ Units.ext <| by
      simp [mul_comm]
  refine ⟨β, fun σ ↦ ?_⟩
  rw [← div_mul_cancel₀ (σ (β : L)) β.ne_zero]
  simpa using congrArg (fun u : Lˣ ↦ (u : L) * β) (hβ σ)

/-- **Every finite abelian extension of exponent dividing `n` is a Kummer extension**: a finite
abelian extension `L ⊆ Ω` of `K` of exponent dividing `n` is the Kummer extension `K(Δ^{1/n})` of
`Δ = Lˣⁿ ∩ Kˣ`. (NSW (6.2.2), finite level; hard node 4, the converse.)

`K(Δ^{1/n}) ≤ L`: an `n`-th root `α ∈ Ω` of `a = βⁿ` (`β ∈ Lˣ`) is `ζβ` for some `ζ ∈ μ_n ⊆ K`.
Equality is the Galois correspondence for `L / K` (`IsGalois.fixedField_fixingSubgroup`): let
`σ ∈ Gal(L/K)` fix `K(Δ^{1/n})`. If `σ ≠ 1`, some character `χ : Gal(L/K) →* Kˣ` has
`χ(σ) ≠ 1`, as `Gal(L/K)` is finite abelian of exponent dividing `n` and `K` has enough `n`-th
roots of unity (`CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity`). By Hilbert 90
(`Field.exists_apply_eq_algebraMap_mul`), `χ(τ) = τ(β)/β` for some `β ∈ Lˣ`; then `βⁿ` is fixed by
`Gal(L/K)`, as `χ(τ)ⁿ = χ(τⁿ) = 1`, so `βⁿ ∈ Lˣⁿ ∩ Kˣ = Δ`, hence `β ∈ K(Δ^{1/n})` is fixed by
`σ` and `χ(σ) = σ(β)/β = 1`. This is the surjectivity of
`(Lˣⁿ ∩ Kˣ)/Kˣⁿ → H¹(Gal(L/K), μ_n) = Hom(Gal(L/K), μ_n)` in the blueprint's sketch; the Galois
correspondence replaces the comparison of degrees, so the finiteness of `Δ / Kˣⁿ` is not needed.
Only `n ≠ 0` is used from `hn`, and `[IsSepClosed Ω]` is not used (the statement holds in any
extension `Ω`); both are kept so that the node's statements share one hypothesis list. -/
-- blueprint: thm:kummer-correspondence
theorem exists_kummerExtension_eq [IsSepClosed Ω] (n : ℕ) [HasEnoughRootsOfUnity K n]
    (hn : (n : K) ≠ 0) (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L]
    (hL : Monoid.exponent Gal(L/K) ∣ n) :
    L = kummerExtension K Ω
      ((powMonoidHom n : Lˣ →* Lˣ).range.comap (Units.map (algebraMap K L : K →* L))) n := by
  have : NeZero n := ⟨fun h ↦ hn (by rw [h, Nat.cast_zero])⟩
  set Δ := (powMonoidHom n : Lˣ →* Lˣ).range.comap (Units.map (algebraMap K L : K →* L))
  -- `K(Δ^{1/n}) ≤ L`: an `n`-th root of `a = βⁿ` (`β ∈ Lˣ`) is `ζ β` for some `ζ ∈ μ_n ⊆ K`
  have hle : kummerExtension K Ω Δ n ≤ L := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro α ⟨a, ⟨β, hβ⟩, hα⟩
    have hβ' : ((β : L) : Ω) ^ n = algebraMap K Ω (a : K) := by
      simpa using congrArg (fun u : Lˣ ↦ ((u : L) : Ω)) hβ
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
    obtain ⟨i, -, hi⟩ := (hζ.map_of_injective (algebraMap K Ω).injective).eq_pow_of_pow_eq_one
      (ξ := α / (β : L)) (by rw [div_pow, hα, hβ', div_self ((map_ne_zero _).2 a.ne_zero)])
    rw [← map_pow] at hi
    rw [← div_mul_cancel₀ α (show ((β : L) : Ω) ≠ 0 by simp), ← hi]
    exact L.mul_mem (L.algebraMap_mem _) (β : L).property
  refine le_antisymm (fun x hx ↦ ?_) hle
  -- Galois correspondence in `L / K`: it suffices that only `1` fixes `K(Δ^{1/n})`
  suffices h : ∀ σ ∈ (IntermediateField.restrict hle).fixingSubgroup, σ = 1 by
    have : (⟨x, hx⟩ : L) ∈ IntermediateField.restrict hle := by
      rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.restrict hle),
        IntermediateField.mem_fixedField_iff]
      intro σ hσ
      rw [h σ hσ, AlgEquiv.one_apply]
    exact (IntermediateField.mem_restrict hle _).1 this
  intro σ hσ
  by_contra hne
  -- a character `χ` with `χ(σ) ≠ 1`, and `β ∈ Lˣ` with `τ(β) = χ(τ) β` for all `τ` (Hilbert 90)
  have : HasEnoughRootsOfUnity K (Monoid.exponent Gal(L/K)) := HasEnoughRootsOfUnity.of_dvd K hL
  obtain ⟨χ, hχ⟩ := open scoped IsMulCommutative in
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Gal(L/K) K hne
  obtain ⟨β, hβ⟩ := exists_apply_eq_algebraMap_mul χ
  -- `βⁿ` is fixed by `Gal(L/K)`, as `χ(τ)ⁿ = χ(τⁿ) = 1`, so `βⁿ = a ∈ Lˣⁿ ∩ Kˣ = Δ`
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed ((β : L) ^ n)).2 fun τ ↦ by
    rw [map_pow, hβ, mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow χ,
      Monoid.exponent_dvd_iff_forall_pow_eq_one.1 hL τ, map_one, Units.val_one, map_one, one_mul]
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact pow_ne_zero n β.ne_zero (by rw [← ha, map_zero])
  have haΔ : Units.mk0 a ha0 ∈ Δ :=
    Subgroup.mem_comap.2 (MonoidHom.mem_range.2 ⟨β, Units.ext (by simp [ha])⟩)
  -- so `β ∈ K(Δ^{1/n})` is fixed by `σ`, and `χ(σ) = σ(β)/β = 1`
  have hσβ : σ (β : L) = β := (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ _
    ((IntermediateField.mem_restrict hle _).2 (mem_kummerExtension_of_pow_eq haΔ
      (by rw [← IntermediateField.coe_pow, ← ha]; rfl)))
  rw [hβ, mul_eq_right₀ β.ne_zero] at hσβ
  exact hχ (Units.ext ((algebraMap K L).injective (by simpa using hσβ)))

end Field
