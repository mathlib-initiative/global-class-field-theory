/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.SIdeles
public import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# The absolute value and the degree of idèles

For a global field `K`, the absolute value `|α| = ∏_v |α_v|_v` of an idèle (with the normalised
absolute values) is a continuous homomorphism `J_K → ℝ_{>0}`, trivial on `Kˣ` (the product formula);
`C_K^0` is the subgroup of idèle classes of absolute value `1`. For a function field with constant
field of order `q` the degree is `deg α = ∑_v v(α_v) [κ(v) : κ]` (NSW: `|α| = q^{-deg α}`).

## Main definitions

* `IsGlobalField.FinitePlace.normalizedAbs`, `IsGlobalField.Place.normalizedAbs`: the normalised
  absolute values `|·|_v`; `IsGlobalField.FinitePlace.ord`: the normalised order `v(x) ∈ ℤ`;
  `IsGlobalField.FinitePlace.degree`, `IsGlobalField.constantFieldCard`: `deg v` and `q`.
* `IsGlobalField.IdeleGroup.absValue`: `|·| : J_K →ₜ* ℝ≥0ˣ` (`ℝ_{>0}` as the units of `ℝ≥0`).
* `IsGlobalField.IdeleClassGroup.absValueOne`: `C_K^0 ≤ C_K`.
* `IsGlobalField.IdeleGroup.degree`: `deg : J_K →* Multiplicative ℤ`.

## Main statements

* `IsGlobalField.IdeleGroup.mulSupport_normalizedAbs_subset`: for an `S`-idèle `α` with `S ⊇ S_∞`,
  `|α_v|_v = 1` outside `S`; `IsGlobalField.IdeleGroup.continuous_finprod_normalizedAbs`: the
  continuity of `α ↦ ∏_v |α_v|_v`.
* `IsGlobalField.IdeleGroup.absValue_unitEmbedding`: the product formula.
* `IsGlobalField.IdeleClassGroup.compactSpace_absValueOne`: `C_K^0` is compact.
* `IsGlobalField.IdeleClassGroup.absValueOneProdEquiv`: `C_K ≅ C_K^0 × ℝ_{>0}` for number fields.

## Implementation notes

This file formalises the section "Adèles and idèles" (absolute values) of blueprint chapter
`chap:foundations` (nodes `def:idele-norm`, `thm:product-formula`, `thm:idele-class-one-compact`,
`thm:idele-class-one-split`). The normalised absolute value at a finite place `v` is
`|x|_v = q_v^{-v(x)}` with `q_v = #κ(v)`, realised with `WithZeroMulInt.toNNReal`; at an infinite
place it is the usual absolute value, squared at complex places (`NumberField.InfinitePlace.mult`).
The degree of a place is `[κ(v) : κ] = log_q #κ(v)`, with `κ` the algebraic closure of the prime
field in `K` (`IsGlobalField.constantFieldCard`). The surjectivity of the degree (F. K. Schmidt)
needs the first inequality and lives in `GlobalClassFieldTheory.FunctionField.DegreeSurjective`.
NSW's identity `|α| = q^{-deg α}`, which needs `#κ(v) = q^{deg v}`, is not formalised here.

Every idèle is an `S`-idèle (`IsGlobalField.IdeleGroup.sIdeles`) for a finite `S ⊇ S_∞`, and then
`|α| = ∏_{v ∈ S} |α_v|_v`; this gives the finiteness of the product, its multiplicativity and,
`J_{K,S}` being open, the continuity of `|·|` (each `|·|_v` is continuous on `K_vˣ`: the norm at an
archimedean place, locally constant at a finite place).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1,
  before (8.1.25), and (8.1.26)

## Tags

idèle, absolute value, product formula, degree, norm-one idèles
-/

@[expose] public noncomputable section

open IsDedekindDomain NumberField
open scoped NNReal

namespace IsGlobalField

variable {K : Type*} [Field K]

/-- The order `q` of the constant field of `K`: the cardinality of the algebraic closure of the
prime field in `K` (the field of constants of a function field; `0`, a junk value, for a number
field, whose constant field `K` is infinite). -/
-- blueprint: def:idele-norm
def constantFieldCard (K : Type*) [Field K] : ℕ :=
  Nat.card (integralClosure (⊥ : Subfield K) K)

namespace FinitePlace

variable [IsGlobalField K]

/-- The residue field of a finite place of a global field has nonzero cardinality. -/
-- blueprint: def:idele-norm
theorem natCard_residueField_ne_zero (v : FinitePlace K) :
    (Nat.card (IsLocalRing.ResidueField v.val) : ℝ≥0) ≠ 0 := by
  have := v.finite_residueField
  exact_mod_cast Nat.card_pos.ne'

/-- The normalised absolute value `|x|_v = q_v^{-v(x)}` on the completion at a finite place `v`,
with `q_v = #κ(v)`. -/
-- blueprint: def:idele-norm
def normalizedAbs (v : FinitePlace K) (x : v.completion) : ℝ≥0 :=
  WithZeroMulInt.toNNReal v.natCard_residueField_ne_zero (Valued.v x)

/-- The normalised absolute value at a finite place is multiplicative: `|xy|_v = |x|_v |y|_v`. -/
-- blueprint: def:idele-norm
theorem normalizedAbs_mul (v : FinitePlace K) (x y : v.completion) :
    v.normalizedAbs (x * y) = v.normalizedAbs x * v.normalizedAbs y := by
  simp only [normalizedAbs, map_mul]

/-- `|1|_v = 1` at a finite place. -/
-- blueprint: def:idele-norm
theorem normalizedAbs_one (v : FinitePlace K) : v.normalizedAbs 1 = 1 := by
  simp only [normalizedAbs, map_one]

/-- `|x|_v ≠ 0` for `x ≠ 0` at a finite place. -/
-- blueprint: def:idele-norm
theorem normalizedAbs_ne_zero (v : FinitePlace K) {x : v.completion} (hx : x ≠ 0) :
    v.normalizedAbs x ≠ 0 :=
  WithZeroMulInt.toNNReal_ne_zero _ ((Valued.v.ne_zero_iff).2 hx)

omit [IsGlobalField K] in
/-- A unit `u` of `K_v` with `u, u⁻¹ ∈ 𝒪_v`, i.e. a unit of `𝒪_v`, has valuation `1`
(`HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one`). -/
-- blueprint: def:idele-norm
theorem valued_eq_one_of_mem_integers (v : FinitePlace K) (u : (v.completion)ˣ)
    (hu : (u : v.completion) ∈ v.integers)
    (hu' : ((u⁻¹ : (v.completion)ˣ) : v.completion) ∈ v.integers) :
    Valued.v (u : v.completion) = 1 :=
  HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.1
    (IsUnit.of_mul_eq_one (a := (⟨u, hu⟩ : v.integers)) ⟨_, hu'⟩ (Subtype.ext u.mul_inv))

/-- The normalised absolute value of a unit of `𝒪_v` is `1`. -/
-- blueprint: def:idele-norm
theorem normalizedAbs_eq_one_of_mem_integers (v : FinitePlace K) (u : (v.completion)ˣ)
    (hu : (u : v.completion) ∈ v.integers)
    (hu' : ((u⁻¹ : (v.completion)ˣ) : v.completion) ∈ v.integers) :
    v.normalizedAbs u = 1 := by
  rw [normalizedAbs, v.valued_eq_one_of_mem_integers u hu hu', map_one]

/-- The normalised absolute value at a finite place is continuous on `K_vˣ`: it is locally
constant, the valuation being locally constant away from `0` (`Valued.locally_const`). -/
-- blueprint: def:idele-norm
theorem continuous_normalizedAbs_units (v : FinitePlace K) :
    Continuous fun u : (v.completion)ˣ ↦ v.normalizedAbs u := by
  refine continuous_iff_continuousAt.2 fun u ↦
    ContinuousAt.congr (f := fun _ ↦ v.normalizedAbs u) continuousAt_const ?_
  filter_upwards [Units.continuous_val.continuousAt.preimage_mem_nhds
    (Valued.locally_const ((Valued.v.ne_zero_iff).2 u.ne_zero))] with x hx
  exact congrArg (WithZeroMulInt.toNNReal _) hx.symm

/-- The degree `deg v = [κ(v) : κ] = log_q #κ(v)` of a finite place of a function field, `κ` the
constant field (of order `q = constantFieldCard K`). -/
-- blueprint: def:idele-norm
def degree (v : FinitePlace K) : ℕ :=
  Nat.log (constantFieldCard K) (Nat.card (IsLocalRing.ResidueField v.val))

/-- The normalised order `v(x) ∈ ℤ` of a unit of the completion at a finite place. -/
-- blueprint: def:idele-norm
def ord (v : FinitePlace K) (x : (v.completion)ˣ) : ℤ :=
  -Multiplicative.toAdd (WithZero.unzero ((Valued.v.ne_zero_iff).2 x.ne_zero))

omit [IsGlobalField K] in
/-- `v(x) = -log (Valued.v x)`, with `WithZero.log : ℤᵐ⁰ → ℤ` the inverse of `WithZero.exp` on
nonzero values (the valuation of a uniformiser being `exp (-1)`). -/
-- blueprint: def:idele-norm
theorem ord_eq_neg_log (v : FinitePlace K) (x : (v.completion)ˣ) :
    v.ord x = -WithZero.log (Valued.v (x : v.completion)) := by
  rw [ord, WithZero.toAdd_unzero_eq_log]

omit [IsGlobalField K] in
/-- The order is additive: `v(xy) = v(x) + v(y)`. -/
-- blueprint: def:idele-norm
theorem ord_mul (v : FinitePlace K) (x y : (v.completion)ˣ) :
    v.ord (x * y) = v.ord x + v.ord y := by
  simp only [ord_eq_neg_log, Units.val_mul, map_mul,
    WithZero.log_mul ((Valued.v.ne_zero_iff).2 x.ne_zero) ((Valued.v.ne_zero_iff).2 y.ne_zero),
    neg_add]

omit [IsGlobalField K] in
/-- `v(1) = 0`. -/
-- blueprint: def:idele-norm
theorem ord_one (v : FinitePlace K) : v.ord 1 = 0 := by
  simp only [ord_eq_neg_log, Units.val_one, map_one, WithZero.log_one, neg_zero]

omit [IsGlobalField K] in
/-- The order of a unit of `𝒪_v` is `0`. -/
-- blueprint: def:idele-norm
theorem ord_eq_zero_of_mem_integers (v : FinitePlace K) (u : (v.completion)ˣ)
    (hu : (u : v.completion) ∈ v.integers)
    (hu' : ((u⁻¹ : (v.completion)ˣ) : v.completion) ∈ v.integers) :
    v.ord u = 0 := by
  rw [ord_eq_neg_log, v.valued_eq_one_of_mem_integers u hu hu', WithZero.log_one, neg_zero]

end FinitePlace

namespace Place

variable [IsGlobalField K]

/-- The normalised absolute value `|x|_v` on the completion `K_v`: `q_v^{-v(x)}` at a finite place,
the usual absolute value at a real place and its square at a complex place. -/
-- blueprint: def:idele-norm
def normalizedAbs : (v : Place K) → v.completion → ℝ≥0
  | .inl v => v.normalizedAbs
  | .inr w => fun (x : w.Completion) => ‖x‖₊ ^ w.mult

/-- The normalised absolute value is multiplicative: `|xy|_v = |x|_v |y|_v`. -/
-- blueprint: def:idele-norm
theorem normalizedAbs_mul : ∀ (v : Place K) (x y : v.completion),
    v.normalizedAbs (x * y) = v.normalizedAbs x * v.normalizedAbs y
  | .inl v, x, y => v.normalizedAbs_mul x y
  | .inr w, x, y =>
    (congrArg (· ^ w.mult) (nnNorm_mul (α := w.Completion) x y)).trans (mul_pow _ _ _)

/-- `|1|_v = 1`. -/
-- blueprint: def:idele-norm
theorem normalizedAbs_one : ∀ v : Place K, v.normalizedAbs 1 = 1
  | .inl v => v.normalizedAbs_one
  | .inr w => (congrArg (· ^ w.mult) (nnNorm_one (G := w.Completion))).trans (one_pow _)

/-- `|x|_v ≠ 0` for `x ≠ 0`. -/
-- blueprint: def:idele-norm
theorem normalizedAbs_ne_zero : ∀ (v : Place K) {x : v.completion}, x ≠ 0 → v.normalizedAbs x ≠ 0
  | .inl v, _, hx => v.normalizedAbs_ne_zero hx
  | .inr w, _, hx => pow_ne_zero _ ((nnNorm_ne_zero_iff (E := w.Completion)).2 hx)

/-- The normalised absolute value is continuous on `K_vˣ`. -/
-- blueprint: def:idele-norm
theorem continuous_normalizedAbs_units :
    ∀ v : Place K, Continuous fun u : (v.completion)ˣ ↦ v.normalizedAbs u
  | .inl v => v.continuous_normalizedAbs_units
  | .inr w => (continuous_nnNorm.comp (Units.continuous_val (M := w.Completion))).pow w.mult

end Place

namespace IdeleGroup

variable (K) [IsGlobalField K]

omit [IsGlobalField K] in
/-- The component `J_K → K_vˣ` at a place `v` is continuous: it is induced by the continuous
evaluation `𝔸_K → K_v`. -/
-- blueprint: def:idele-norm
theorem continuous_component (v : Place K) : Continuous (component K v) :=
  Continuous.units_map _ (RestrictedProduct.continuous_eval v)

/-- Every idèle is an `S`-idèle for a finite set `S` of places containing the infinite places: the
places where `α` or `α⁻¹` is not integral are finitely many (restricted product), and so are the
infinite places (`IsGlobalField.finite_infinitePlace`). -/
-- blueprint: def:idele-norm
theorem exists_mem_sIdeles (α : IdeleGroup K) :
    ∃ S : Finset (Place K), infinitePlaces K ⊆ S ∧ α ∈ sIdeles K S := by
  have := finite_infinitePlace K
  have hα : {v : Place K | ¬((α : AdeleRing K) v ∈ v.integers ∧
      ((α⁻¹ : IdeleGroup K) : AdeleRing K) v ∈ v.integers)}.Finite :=
    Filter.eventually_cofinite.1 <|
      (α : AdeleRing K).property.and ((α⁻¹ : IdeleGroup K) : AdeleRing K).property
  have h := hα.union (Set.finite_range (Sum.inr : InfinitePlace K → Place K))
  exact ⟨h.toFinset, fun v hv ↦ h.mem_toFinset.2 (.inr hv),
    mem_sIdeles.2 fun v hv ↦ not_not.1 fun h' ↦ hv (h.mem_toFinset.2 (.inl h'))⟩

variable {K} in
/-- For an `S`-idèle `α` with `S ⊇ S_∞`, `|α_v|_v = 1` outside `S`: `α_v` is a unit of `𝒪_v` at the
finite places `v ∉ S`. -/
-- blueprint: def:idele-norm
theorem mulSupport_normalizedAbs_subset {S : Finset (Place K)} (hS : infinitePlaces K ⊆ S)
    {α : IdeleGroup K} (hα : α ∈ sIdeles K S) :
    Function.mulSupport (fun v : Place K ↦ v.normalizedAbs ((α : AdeleRing K) v)) ⊆ S := by
  intro v hv
  by_contra hvS
  obtain ⟨h1, h2⟩ := mem_sIdeles.1 hα v hvS
  rcases v with v | w
  · exact hv (v.normalizedAbs_eq_one_of_mem_integers (component K (.inl v) α) h1 h2)
  · exact hvS (hS ⟨w, rfl⟩)

variable {K} in
/-- `|α_v|_v = 1` for almost all places `v`. -/
-- blueprint: def:idele-norm
theorem hasFiniteMulSupport_normalizedAbs (α : IdeleGroup K) :
    (fun v : Place K ↦ v.normalizedAbs ((α : AdeleRing K) v)).HasFiniteMulSupport := by
  obtain ⟨S, hS, hα⟩ := exists_mem_sIdeles K α
  exact S.finite_toSet.subset (mulSupport_normalizedAbs_subset hS hα)

variable {K} in
/-- `∏_v |α_v|_v ≠ 0` for an idèle `α`. -/
-- blueprint: def:idele-norm
theorem finprod_normalizedAbs_ne_zero (α : IdeleGroup K) :
    ∏ᶠ v : Place K, v.normalizedAbs ((α : AdeleRing K) v) ≠ 0 :=
  finprod_induction (· ≠ 0) one_ne_zero (fun _ _ ↦ mul_ne_zero)
    fun v ↦ v.normalizedAbs_ne_zero (component K v α).ne_zero

/-- `α ↦ ∏_v |α_v|_v` is continuous on `J_K`: near an `S`-idèle `α₀` with `S ⊇ S_∞` it is the finite
product `∏_{v ∈ S} |α_v|_v` (`mulSupport_normalizedAbs_subset`) on the open subgroup `J_{K,S}`
(`isOpen_sIdeles`), and each factor is continuous. -/
-- blueprint: def:idele-norm
theorem continuous_finprod_normalizedAbs :
    Continuous fun α : IdeleGroup K ↦ ∏ᶠ v : Place K, v.normalizedAbs ((α : AdeleRing K) v) := by
  refine continuous_iff_continuousAt.2 fun α₀ ↦ ?_
  obtain ⟨S, hS, hα₀⟩ := exists_mem_sIdeles K α₀
  have hc : Continuous fun α : IdeleGroup K ↦ ∏ v ∈ S, v.normalizedAbs ((α : AdeleRing K) v) :=
    continuous_finsetProd S fun v _ ↦
      (v.continuous_normalizedAbs_units).comp (continuous_component K v)
  exact (hc.continuousOn.congr fun α hα ↦ finprod_eq_prod_of_mulSupport_subset _
    (mulSupport_normalizedAbs_subset hS hα)).continuousAt ((isOpen_sIdeles K S).mem_nhds hα₀)

/-- The **absolute value** of idèles, `|α| = ∏_v |α_v|_v` (a finite product: `|α_v|_v = 1` for
almost all `v`), as a continuous homomorphism `J_K →ₜ* ℝ≥0ˣ`; the codomain `ℝ_{>0}` is realised as
the unit group of `ℝ≥0` (a topological group, so that `C_K^0` is a kernel). (NSW VIII §1, before
(8.1.25).) -/
-- blueprint: def:idele-norm
def absValue : IdeleGroup K →ₜ* ℝ≥0ˣ where
  toFun α := Units.mk0 (∏ᶠ v : Place K, v.normalizedAbs ((α : AdeleRing K) v))
    (finprod_normalizedAbs_ne_zero α)
  map_one' := Units.ext <| finprod_eq_one_of_forall_eq_one fun v ↦ v.normalizedAbs_one
  map_mul' α β := Units.ext <| by
    simp only [Units.val_mk0, Units.val_mul]
    rw [← finprod_mul_distrib (hasFiniteMulSupport_normalizedAbs α)
      (hasFiniteMulSupport_normalizedAbs β)]
    exact finprod_congr fun v ↦ v.normalizedAbs_mul _ _
  continuous_toFun := Units.continuous_iff.2
    ⟨continuous_finprod_normalizedAbs K, by
      simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
      exact (continuous_finprod_normalizedAbs K).inv₀ finprod_normalizedAbs_ne_zero⟩

/-- The value of the absolute value: `|α| = ∏_v |α_v|_v` in `ℝ≥0`. -/
-- blueprint: def:idele-norm
theorem coe_absValue_apply (α : IdeleGroup K) :
    (absValue K α : ℝ≥0) = ∏ᶠ v : Place K, v.normalizedAbs ((α : AdeleRing K) v) :=
  rfl

variable {K} in
/-- `v(α_v) deg v = 0` for almost all finite places `v`. -/
-- blueprint: def:idele-norm
theorem hasFiniteSupport_ord_mul_degree (α : IdeleGroup K) :
    (fun v : FinitePlace K ↦
      v.ord (component K (Sum.inl v) α) * (v.degree : ℤ)).HasFiniteSupport := by
  obtain ⟨S, -, hα⟩ := exists_mem_sIdeles K α
  refine (S.finite_toSet.preimage Sum.inl_injective.injOn).subset fun v hv ↦ ?_
  by_contra hvS
  obtain ⟨h1, h2⟩ := mem_sIdeles.1 hα (.inl v) hvS
  simp only [Function.mem_support, ne_eq] at hv
  rw [v.ord_eq_zero_of_mem_integers (component K (.inl v) α) h1 h2, zero_mul] at hv
  exact hv rfl

/-- The **degree** of idèles of a function field, `deg α = ∑_v v(α_v) [κ(v) : κ]` over the finite
places (a finite sum, `hasFiniteSupport_ord_mul_degree`). (NSW (8.1.26), where also
`|α| = q^{-deg α}`; that identity, which needs `#κ(v) = q^{deg v}`, is not formalised here.) For a
number field it is a junk value. -/
-- blueprint: def:idele-norm
def degree : IdeleGroup K →* Multiplicative ℤ where
  toFun α := Multiplicative.ofAdd
    (∑ᶠ v : FinitePlace K, v.ord (component K (Sum.inl v) α) * (v.degree : ℤ))
  map_one' := by
    rw [← ofAdd_zero]
    refine congrArg _ (finsum_eq_zero_of_forall_eq_zero fun v ↦ ?_)
    rw [map_one]
    exact (congrArg (· * (v.degree : ℤ)) v.ord_one).trans (zero_mul _)
  map_mul' α β := by
    rw [← ofAdd_add, ← finsum_add_distrib (hasFiniteSupport_ord_mul_degree α)
      (hasFiniteSupport_ord_mul_degree β)]
    refine congrArg _ (finsum_congr fun v ↦ ?_)
    rw [map_mul, ← add_mul]
    exact congrArg (· * (v.degree : ℤ)) (v.ord_mul _ _)

/-- The value of the degree: `deg α = ∑_v v(α_v) deg v`. -/
-- blueprint: def:idele-norm
theorem toAdd_degree_apply (α : IdeleGroup K) :
    Multiplicative.toAdd (degree K α) =
      ∑ᶠ v : FinitePlace K, v.ord (component K (Sum.inl v) α) * (v.degree : ℤ) :=
  rfl

/-- **The product formula**: for a global field `K` and `x ∈ Kˣ`, `|x| = 1`; so `|·|` and `deg`
factor through `C_K` (NSW VIII §1: "which is trivial on `kˣ`"). -/
-- blueprint: thm:product-formula
theorem absValue_unitEmbedding (x : Kˣ) : absValue K (unitEmbedding K x) = 1 :=
  sorry

end IdeleGroup

namespace IdeleClassGroup

variable (K) [IsGlobalField K]

/-- `C_K^0 ≤ C_K`: the image in `C_K` of the kernel of the absolute value, i.e. the idèle classes of
absolute value `1`. (NSW VIII §1, before (8.1.25).) -/
-- blueprint: def:idele-norm
def absValueOne : Subgroup (IdeleClassGroup K) :=
  (IdeleGroup.absValue K).toMonoidHom.ker.map (QuotientGroup.mk' _)

/-- `C_K^0` is compact (Fujisaki). (NSW VIII §1 before (8.1.25), citing other texts; proof not in
NSW.) -/
-- blueprint: thm:idele-class-one-compact
theorem compactSpace_absValueOne : CompactSpace (absValueOne K) :=
  sorry

/-- For a number field, `C_K ≅ C_K^0 × ℝ_{>0}` as topological groups, through a section of the
absolute value at an archimedean place. (NSW VIII §1 (8.1.26); for function fields, `C_K^0` is the
kernel of the degree and the surjectivity of `deg` is
`IsGlobalField.IdeleClassGroup.degree_surjective`.) -/
-- blueprint: thm:idele-class-one-split
def absValueOneProdEquiv [NumberField K] : IdeleClassGroup K ≃ₜ* absValueOne K × ℝ≥0ˣ :=
  sorry

/-- `absValueOneProdEquiv` is the absolute value on the second factor and the identity on
`C_K^0`. -/
-- blueprint: thm:idele-class-one-split
theorem absValueOneProdEquiv_apply [NumberField K] :
    (∀ α : IdeleGroup K,
      (absValueOneProdEquiv K (QuotientGroup.mk α)).2 = IdeleGroup.absValue K α) ∧
      ∀ x : absValueOne K, absValueOneProdEquiv K x = (x, 1) :=
  sorry

end IdeleClassGroup

end IsGlobalField
