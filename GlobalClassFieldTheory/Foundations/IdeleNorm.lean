/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.SIdeles
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Valued.NormedValued

import Mathlib.Algebra.FiniteSupport.Basic

/-!
# The absolute value and the degree of idèles

For a global field `K`, the absolute value `|α| = ∏_v |α_v|_v` of an idèle (with the normalised
absolute values) is a continuous homomorphism `J_K → ℝ_{>0}`, trivial on `Kˣ` (the product formula);
`C_K^0` is the subgroup of idèle classes of absolute value `1`. For a function field with constant
field of order `q` the degree is `deg α = ∑_v v(α_v) [κ(v) : κ]` (NSW: `|α| = q^{-deg α}`).

## Main definitions

* `IsGlobalField.FinitePlace.normalizedAbs`, `IsGlobalField.Place.normalizedAbs`: the normalised
  absolute values `|·|_v` (the latter by cases, with its projections
  `IsGlobalField.Place.normalizedAbs_inl`, `IsGlobalField.Place.normalizedAbs_inr`);
  `IsGlobalField.FinitePlace.ord`: the normalised order `v(x) ∈ ℤ`;
  `IsGlobalField.FinitePlace.degree`, `IsGlobalField.constantFieldCard`: `deg v` and `q`.
* `IsGlobalField.IdeleGroup.absValue`: `|·| : J_K →ₜ* ℝ≥0ˣ` (`ℝ_{>0}` as the units of `ℝ≥0`).
* `IsGlobalField.IdeleClassGroup.absValueOne`: `C_K^0 ≤ C_K`.
* `IsGlobalField.IdeleGroup.degree`: `deg : J_K →* Multiplicative ℤ`.
* `IsGlobalField.IdeleClassGroup.absValue`: `|·| : C_K →ₜ* ℝ≥0ˣ`, induced by the product formula.
* `IsGlobalField.IdeleClassGroup.absValueSection`: the continuous section `ℝ_{>0} → C_K` of `|·|`
  at an infinite place.
* `IsGlobalField.IdeleClassGroup.absValueOneProdEquiv`: `C_K ≅ C_K^0 × ℝ_{>0}` for number fields,
  pinned by `IsGlobalField.IdeleClassGroup.absValueOneProdEquiv_apply`.
* `ContinuousMulEquiv.kerProdOfRightInverse`: a continuous homomorphism of commutative topological
  groups with a continuous homomorphic section splits off its kernel.
* `NumberField.InfinitePlace.Completion.ofReal`: the isometric embedding `ℝ → K_v` at an infinite
  place.

## Main statements

* `IsGlobalField.IdeleGroup.mulSupport_normalizedAbs_subset`: for an `S`-idèle `α` with `S ⊇ S_∞`,
  `|α_v|_v = 1` outside `S`; `IsGlobalField.IdeleGroup.continuous_finprod_normalizedAbs`: the
  continuity of `α ↦ ∏_v |α_v|_v`.
* `IsGlobalField.IdeleGroup.absValue_unitEmbedding`: the product formula, from
  `IsGlobalField.Place.finprod_normalizedAbs_algebraMap` (`∏_v |x|_v = 1` for `x ∈ Kˣ`), proved
  separately for number fields (`NumberField.finprod_normalizedAbs_algebraMap`) and function fields
  (`FunctionField.finprod_normalizedAbs_algebraMap`). On the way, for Dedekind domains with finite
  quotients:
  `IsDedekindDomain.HeightOneSpectrum.finprod_toNNReal_valuation_algebraMap_eq_inv_absNorm`
  (`∏_v |x|_v = #(R ⧸ x)⁻¹` for `x ∈ R`), `Ideal.absNorm_relNorm_of_isSeparable`
  (`#(R ⧸ relNorm I) = #(S ⧸ I)`) and
  `IsDedekindDomain.HeightOneSpectrum.finprod_toNNReal_valuation_eq_finprod_norm`
  (`∏_w |x|_w = ∏_v |N_{L/K} x|_v`); for `𝔽_q(t)`:
  `RatFunc.natCard_residueField_valuationSubring_inftyValuation` (the place `∞` has residue field
  `𝔽_q`) and `RatFunc.finprod_mul_finprod_toNNReal_valuation_eq_one` (the product formula).
* `IsGlobalField.IdeleClassGroup.compactSpace_absValueOne`: `C_K^0` is compact.
* `IsGlobalField.IdeleClassGroup.absValueOne_eq_ker`: `C_K^0` is the kernel of `|·|` on `C_K`;
  `IsGlobalField.IdeleClassGroup.absValue_absValueSection`: the section is a section.
* `IsGlobalField.IdeleGroup.continuous_ofCompletion`,
  `IsGlobalField.IdeleClassGroup.continuous_ofCompletion`: `K_vˣ → J_K → C_K` are continuous,
  from `RestrictedProduct.continuous_mulSingle`; `IsGlobalField.IdeleGroup.absValue_ofCompletion`:
  `|ι_v x| = |x|_v`.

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

The product formula. At the finite place `toFinitePlace v` attached to a height-one prime `v` of a
Dedekind domain `R` with fraction field `K`, `|x|_v = #(R ⧸ v)^{-v(x)}`
(`IsDedekindDomain.HeightOneSpectrum.normalizedAbs_toFinitePlace_algebraMap`). For number fields the
finite places are the height-one primes of `𝓞 K` (`NumberField.finitePlaceEquiv`), and this is
Mathlib's `NumberField.prod_abs_eq_one`. For a global field of characteristic `p` we choose a
separating transcendental `t` (`IsGlobalField.exists_isSeparable_functionField`); the places of `K`
are the height-one primes of the integral closures `B` of `𝔽_p[t]` and `B_∞` of `𝒪_∞`
(`FunctionField.placeEquiv`), and on each of the two the product is the product over the places of
`𝔽_p(t)` below of the norm `N_{K/𝔽_p(t)} x`, by the ideal-norm identity
`#(B ⧸ I) = #(𝔽_p[t] ⧸ relNorm I)` (Mathlib's `Ideal.relNorm_eq_pow_of_isMaximal` and
`Ideal.absNorm_pow_inertiaDeg`; the first needs the separability). The product formula for `𝔽_p(t)`
is explicit: `#(𝔽_p[t] ⧸ f) = p^{deg f}` and `|f|_∞ = p^{deg f}`. Deviation from the blueprint's
first sketch ("zeros minus poles" of `x` over `𝔽_p(x)`): `K / 𝔽_p(x)` can be inseparable, where
Mathlib has neither `∑ e f = n` nor the finiteness of the integral closure; going down along a
fixed separable `K / 𝔽_p(t)` avoids it.

The splitting `C_K ≅ C_K^0 × ℝ_{>0}` (NSW VIII §2, before (8.2.1)). The absolute value descends to
`C_K` (`QuotientGroup.lift`; continuous for the quotient topology), with kernel `C_K^0`
(`QuotientGroup.ker_lift`). At an infinite place `w`, `ℝ_{>0} ⊆ K_wˣ` is embedded through
`NumberField.InfinitePlace.Completion.ofReal`, the inverse of `K_w ≅ ℝ` at a real place and
`ℝ ⊆ ℂ ≅ K_w` at a complex place (an isometry in both cases), and `r ↦ r^{1/m_w}` inverts `|·|` on
it (`m_w = NumberField.InfinitePlace.mult w`, the normalised absolute value being `‖·‖^{m_w}`).
The embedding `K_wˣ → C_K` is continuous because the embedding of a factor into a restricted
product is (`RestrictedProduct.continuous_mulSingle`: it lands in the restricted product along the
principal filter of `{w}ᶜ`, which carries the product topology). Then
`ContinuousMulEquiv.kerProdOfRightInverse` gives the isomorphism `α ↦ (α s(|α|)⁻¹, |α|)`; the
kernel is passed as the subgroup `C_K^0` itself, with its characterisation
`IsGlobalField.IdeleClassGroup.mem_absValueOne_iff`, so that no transport along
`absValueOne_eq_ker` is needed. The isomorphism depends on the choice of the infinite place (NSW:
"for any infinite prime"); `absValueOneProdEquiv` takes `Classical.arbitrary (InfinitePlace K)`.
The topological-group instance on `C_K` is Mathlib's (units of a topological ring, quotient group),
whence the import of `Mathlib.Topology.Algebra.Group.Units`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1,
  before (8.1.25) (the product formula: "which is trivial on `kˣ`"), and (8.1.26); Chapter VIII §2,
  before (8.2.1) (the continuous section of `| | : C_k → ℝ^×_+` and `C_k ≅ C_k^0 × ℝ^×_+`)

## Tags

idèle, absolute value, product formula, degree, norm-one idèles, idèle class group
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

/-- At a finite place, `Place.normalizedAbs` is `FinitePlace.normalizedAbs`. -/
-- blueprint: def:idele-norm
@[simp]
theorem normalizedAbs_inl (v : FinitePlace K) (x : v.completion) :
    Place.normalizedAbs (Sum.inl v) x = v.normalizedAbs x :=
  rfl

/-- At an infinite place `w`, `|x|_w = ‖x‖^{m_w}` (`m_w = 1` real, `2` complex). The element is
taken in `w.Completion`: `Place K` is a `def`, so `Sum.inr w` does not synthesise the
`Place`-indexed instances on `Place.completion (Sum.inr w)`. -/
-- blueprint: def:idele-norm
@[simp]
theorem normalizedAbs_inr (w : InfinitePlace K) (x : w.Completion) :
    Place.normalizedAbs (Sum.inr w) x = ‖x‖₊ ^ w.mult :=
  rfl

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

end IdeleGroup

end IsGlobalField

/-! ### The product formula

The norm form of the product formula over a Dedekind domain (`R` with finite quotients and fraction
field `K`): `∏_v |x|_v = #(R ⧸ x)⁻¹` for `x ∈ R` (as for Mathlib's number-field version), and for a
finite separable extension `S / R` with fraction fields `L / K` the product over the height-one
primes of `S` is the product over those of `R` of the norm,
`∏_w |x|_w = ∏_v |N_{L/K} x|_v` (the absolute norms satisfy `N(I) = N(relNorm I)`). Together with
the product formula for `𝔽_q(t)` (places: the monic irreducibles and `∞`, with residue field `𝔽_q`
at `∞`), this gives the product formula for function fields; for number fields it is Mathlib's
`NumberField.prod_abs_eq_one`. -/

namespace Ideal

variable (R : Type*) {S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S]
  [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S] [Infinite R]
  [Infinite S]

open scoped nonZeroDivisors in
open UniqueFactorizationMonoid in
/-- **The absolute norm of the relative norm.** For a finite extension `S / R` of Dedekind domains
whose fraction fields `L / K` are separable, the absolute norm `#(R ⧸ relNorm I)` of the relative
norm of an ideal `I` of `S` is `#(S ⧸ I)`. (Not in NSW; standard. Mathlib's `Ideal.absNorm_relNorm`
is the case of `ℤ`-free rings.) Both sides are multiplicative, and for a maximal ideal `Q` over
`P = Q ∩ R`, `relNorm Q = P ^ f(Q|P)` (`Ideal.relNorm_eq_pow_of_isMaximal`, which needs the
separability, here transported from `L / K` to the fraction rings) and
`#(S ⧸ Q) = #(R ⧸ P) ^ f(Q|P)` (`Ideal.absNorm_pow_inertiaDeg`). -/
-- blueprint: thm:product-formula
theorem absNorm_relNorm_of_isSeparable (K L : Type*) [Field K] [Field L] [Algebra R K]
    [IsFractionRing R K] [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L] [Algebra.IsSeparable K L] (I : Ideal S) :
    absNorm (relNorm R I) = absNorm I := by
  let := FractionRing.liftAlgebra R (FractionRing S)
  have : Algebra.IsSeparable (FractionRing R) (FractionRing S) := by
    have H : RingHom.comp (algebraMap (FractionRing R) (FractionRing S))
        ↑(FractionRing.algEquiv R K).symm.toRingEquiv =
          RingHom.comp ↑(FractionRing.algEquiv S L).symm.toRingEquiv (algebraMap K L) := by
      apply IsLocalization.ringHom_ext R⁰
      ext
      simp only [RingHom.coe_comp, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv, Function.comp_apply,
        AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
      rw [IsScalarTower.algebraMap_apply R S L, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
    exact Algebra.IsSeparable.of_equiv_equiv _ _ H
  by_cases hI : I = ⊥
  · simp [hI]
  rw [← prod_normalizedFactors_eq_self hI]
  refine Multiset.prod_induction (fun I ↦ absNorm (relNorm R I) = absNorm I) _ ?_ ?_ ?_
  · intro _ _ hx hy
    rw [map_mul, map_mul, map_mul, hx, hy]
  · simp
  · intro Q hQ
    have hQ' : Q ≠ ⊥ := ne_zero_of_mem_normalizedFactors hQ
    rw [Ideal.mem_normalizedFactors_iff hI] at hQ
    have : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ' hQ.1
    rw [relNorm_eq_pow_of_isMaximal Q (under R Q), map_pow, absNorm_pow_inertiaDeg (under R Q) Q]

end Ideal

namespace IsDedekindDomain.HeightOneSpectrum

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] [Ring.HasFiniteQuotients R]

/-- **The product over the finite places of an integer.** For a Dedekind domain `R` with finite
quotients and fraction field `K`, and `x ∈ R`, `x ≠ 0`, the product over the height-one primes `v`
of the normalised absolute values `|x|_v = #(R ⧸ v) ^ (-v(x))` is `#(R ⧸ x)⁻¹`. (Not in NSW;
standard. Mathlib's `NumberField.FinitePlace.prod_eq_inv_abs_norm_int` is the case `R = 𝓞 K`, and
its proof applies verbatim.) The ideal `(x)` is the finite product `∏_v v ^ v(x)`
(`Ideal.finprod_heightOneSpectrum_factorization`), the absolute norm is multiplicative, and
`|x|_v · #(R ⧸ v ^ v(x)) = 1` for each `v` (Mathlib's
`NumberField.HeightOneSpectrum.embedding_mul_absNorm`, stated for any such `R`). -/
-- blueprint: thm:product-formula
theorem finprod_toNNReal_valuation_algebraMap_eq_inv_absNorm {x : R} (hx : x ≠ 0) :
    ∏ᶠ v : HeightOneSpectrum R, WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation K (algebraMap R K x)) =
      (Ideal.absNorm (Ideal.span {x}) : ℝ≥0)⁻¹ := by
  have h_span_nezero : Ideal.span {x} ≠ 0 := by simp [hx]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← Ideal.finprod_heightOneSpectrum_factorization h_span_nezero]
  let t₀ := {v : HeightOneSpectrum R | x ∈ v.asIdeal}
  have h_fin₀ : t₀.Finite := by
    simp only [← Ideal.dvd_span_singleton, Ideal.finite_factors h_span_nezero, t₀]
  have h_fin₁ : (fun v : HeightOneSpectrum R ↦ WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
      (v.valuation K (algebraMap R K x))).HasFiniteMulSupport := by
    refine h_fin₀.subset fun v hv ↦ ?_
    by_contra h
    apply hv
    simp only [valuation_of_algebraMap]
    rw [intValuation_eq_one_iff.2 h, map_one]
  have h_fin₂ : (fun v : HeightOneSpectrum R ↦
      (Ideal.absNorm (v.maxPowDividing (Ideal.span {x})) : ℝ≥0)).HasFiniteMulSupport := by
    refine h_fin₀.subset ?_
    simp only [Function.mulSupport_subset_iff, Set.mem_ofPred_eq, t₀,
      maxPowDividing, ← Ideal.dvd_span_singleton]
    intro v hv
    simp only [map_pow, Nat.cast_pow, ← pow_zero (Ideal.absNorm v.asIdeal : ℝ≥0)] at hv
    refine (Associates.count_ne_zero_iff_dvd h_span_nezero (irreducible v)).1 fun h ↦ hv ?_
    congr
  have h_prod : (Ideal.absNorm (∏ᶠ v : HeightOneSpectrum R, v.maxPowDividing (Ideal.span {x})) :
      ℝ≥0) = ∏ᶠ v : HeightOneSpectrum R,
        (Ideal.absNorm (v.maxPowDividing (Ideal.span {x})) : ℝ≥0) :=
    ((Nat.castRingHom ℝ≥0).toMonoidHom.comp Ideal.absNorm.toMonoidHom).map_finprod_of_preimage_one
      (by simp) _
  rw [h_prod, ← finprod_mul_distrib h_fin₁ h_fin₂]
  refine finprod_eq_one_of_forall_eq_one fun v ↦ ?_
  have h := NumberField.HeightOneSpectrum.embedding_mul_absNorm K v hx
  rw [NumberField.FinitePlace.norm_embedding'] at h
  exact_mod_cast h

/-- For `x ≠ 0` in the fraction field of a Dedekind domain `R` with finite quotients, `|x|_v = 1`
for almost all height-one primes `v`: `|x|_v ≠ 1` means that `x` or `x⁻¹` is not `v`-integral, and
both happen at finitely many `v` only (`HeightOneSpectrum.Support.finite`). (Not in NSW;
standard.) -/
-- blueprint: thm:product-formula
theorem hasFiniteMulSupport_toNNReal_valuation {x : K} (hx : x ≠ 0) :
    (fun v : HeightOneSpectrum R ↦ WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation K x)).HasFiniteMulSupport := by
  refine ((Support.finite R x).union (Support.finite R x⁻¹)).subset fun v hv ↦ ?_
  have h : v.valuation K x ≠ 1 := fun h ↦ hv (by simp only [h, map_one])
  rcases h.lt_or_gt with h | h
  · refine Or.inr ?_
    rw [HeightOneSpectrum.Support, Set.mem_ofPred_eq, map_inv₀]
    exact one_lt_inv_iff₀.2 ⟨(v.valuation K).pos_iff.2 hx, h⟩
  · exact Or.inl h

/-- The product `∏_v |x|_v` over the height-one primes of a Dedekind domain with finite quotients
is multiplicative on `Kˣ`. (Not in NSW; standard.) -/
-- blueprint: thm:product-formula
theorem finprod_toNNReal_valuation_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∏ᶠ v : HeightOneSpectrum R, WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation K (x * y)) =
    (∏ᶠ v : HeightOneSpectrum R, WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation K x)) *
    ∏ᶠ v : HeightOneSpectrum R, WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation K y) := by
  rw [← finprod_mul_distrib (hasFiniteMulSupport_toNNReal_valuation K hx)
    (hasFiniteMulSupport_toNNReal_valuation K hy)]
  exact finprod_congr fun v ↦ by rw [map_mul, map_mul]

end Dedekind

section Norm

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S] [Infinite R] [Infinite S]
  [Ring.HasFiniteQuotients R] [Ring.HasFiniteQuotients S]
  (K L : Type*) [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra S L]
  [IsFractionRing S L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- **The product over the finite places is the product of the norm**, for integers: for a finite
extension `S / R` of Dedekind domains with finite quotients whose fraction fields `L / K` are
separable, and `x ∈ S`, `x ≠ 0`, `∏_w |x|_w = ∏_v |N_{L/K} x|_v`, the products running over the
height-one primes of `S` and of `R`. (Not in NSW; standard.) Both sides are inverse absolute norms
(`finprod_toNNReal_valuation_algebraMap_eq_inv_absNorm`), of `(x)` and of
`(N x) = relNorm (x)` (`Ideal.relNorm_singleton`, `Algebra.algebraMap_intNorm`), and
`#(S ⧸ I) = #(R ⧸ relNorm I)` (`Ideal.absNorm_relNorm_of_isSeparable`). -/
-- blueprint: thm:product-formula
theorem finprod_toNNReal_valuation_algebraMap_eq_finprod_norm {x : S} (hx : x ≠ 0) :
    ∏ᶠ w : HeightOneSpectrum S, WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero w) (w.valuation L (algebraMap S L x)) =
      ∏ᶠ v : HeightOneSpectrum R, WithZeroMulInt.toNNReal
        (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
        (v.valuation K (Algebra.norm K (algebraMap S L x))) := by
  have hN : Algebra.intNorm R S x ≠ 0 := fun h ↦ by
    have h' := Algebra.algebraMap_intNorm (A := R) (K := K) (L := L) x
    rw [h, map_zero, eq_comm, Algebra.norm_eq_zero_iff,
      FaithfulSMul.algebraMap_eq_zero_iff] at h'
    exact hx h'
  rw [finprod_toNNReal_valuation_algebraMap_eq_inv_absNorm L hx,
    ← Algebra.algebraMap_intNorm (A := R),
    finprod_toNNReal_valuation_algebraMap_eq_inv_absNorm K hN, ← Ideal.relNorm_singleton,
    Ideal.absNorm_relNorm_of_isSeparable R K L]

/-- **The product over the finite places is the product of the norm.** For a finite extension
`S / R` of Dedekind domains with finite quotients whose fraction fields `L / K` are separable, and
`x ∈ Lˣ`, `∏_w |x|_w = ∏_v |N_{L/K} x|_v`, the products running over the height-one primes of `S`
and of `R` (with the normalised absolute values `|y|_v = #(R ⧸ v) ^ (-v(y))`). (Not in NSW;
standard.) Write `x = a / b` with `a, b ∈ S`; both sides are multiplicative
(`finprod_toNNReal_valuation_mul`) and agree on `a` and `b`
(`finprod_toNNReal_valuation_algebraMap_eq_finprod_norm`). -/
-- blueprint: thm:product-formula
theorem finprod_toNNReal_valuation_eq_finprod_norm {x : L} (hx : x ≠ 0) :
    ∏ᶠ w : HeightOneSpectrum S, WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero w) (w.valuation L x) =
      ∏ᶠ v : HeightOneSpectrum R, WithZeroMulInt.toNNReal
        (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation K (Algebra.norm K x)) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' : algebraMap S L b ≠ 0 := (FaithfulSMul.algebraMap_eq_zero_iff S L).not.2 hb0
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hx (by rw [map_zero, zero_div])
  have hx' : algebraMap S L a / algebraMap S L b * algebraMap S L b = algebraMap S L a :=
    div_mul_cancel₀ _ hb'
  have hNb : Algebra.norm K (algebraMap S L b) ≠ 0 := Algebra.norm_ne_zero_iff.2 hb'
  have hNx : Algebra.norm K (algebraMap S L a / algebraMap S L b) ≠ 0 :=
    Algebra.norm_ne_zero_iff.2 hx
  have h1 := finprod_toNNReal_valuation_mul (R := S) L hx hb'
  have h2 := finprod_toNNReal_valuation_mul (R := R) K hNx hNb
  rw [hx', finprod_toNNReal_valuation_algebraMap_eq_finprod_norm (R := R) K L ha0,
    finprod_toNNReal_valuation_algebraMap_eq_finprod_norm (R := R) K L hb0] at h1
  rw [← map_mul, hx'] at h2
  refine mul_right_cancel₀ ?_ (h1.symm.trans h2)
  exact finprod_induction (· ≠ 0) one_ne_zero (fun _ _ ↦ mul_ne_zero) fun v ↦
    WithZeroMulInt.toNNReal_ne_zero _ ((v.valuation K).ne_zero_iff.2 hNb)

end Norm

end IsDedekindDomain.HeightOneSpectrum

open scoped Polynomial

/-- For a finite field `𝔽_q` and a nonzero `f ∈ 𝔽_q[t]`, `#(𝔽_q[t] ⧸ f) = q ^ deg f`: the quotient
is `AdjoinRoot f`, with a power basis of size `deg f` over `𝔽_q`. (Not in NSW; standard.) -/
-- blueprint: thm:product-formula
theorem Polynomial.absNorm_span_singleton (Fq : Type*) [Field Fq] [Finite Fq] {f : Fq[X]}
    (hf : f ≠ 0) : Ideal.absNorm (Ideal.span {f}) = Nat.card Fq ^ f.natDegree := by
  have : Module.Finite Fq (AdjoinRoot f) := (AdjoinRoot.powerBasis hf).finite
  rw [Ideal.absNorm_of_ne_bot (by simpa using hf), Submodule.cardQuot_apply]
  exact (Module.natCard_eq_pow_finrank (K := Fq) (V := AdjoinRoot f)).trans
    (by rw [(AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim])

namespace RatFunc

variable (Fq : Type*) [Field Fq] [DecidableEq (RatFunc Fq)]

variable {Fq} in
/-- The residue field of the valuation ring `𝒪_∞` of `𝔽_q(t)` at `∞` is `𝔽_q`: every `g ∈ 𝒪_∞` is
congruent to a constant `c` modulo the maximal ideal. Writing `g = p / q` with `q` monic,
`deg p ≤ deg q`, take for `c` the coefficient of `p` in degree `deg q`; then `p - c q` has degree
`< deg q`, so `v_∞(g - c) < 1`. (Not in NSW; standard.) -/
-- blueprint: thm:product-formula
theorem exists_inftyValuation_sub_C_lt_one {g : RatFunc Fq} (hg : inftyValuation Fq g ≤ 1) :
    ∃ c : Fq, inftyValuation Fq (g - C c) < 1 := by
  by_cases h0 : g = 0
  · exact ⟨0, by simp [h0]⟩
  have hq : g.denom ≠ 0 := g.denom_ne_zero
  have hp : g.num ≠ 0 := num_ne_zero h0
  have hval (p : Fq[X]) (hp : p ≠ 0) : inftyValuation Fq (algebraMap Fq[X] (RatFunc Fq) p) =
      WithZero.exp (p.natDegree : ℤ) := inftyValuation.polynomial Fq hp
  have hdeg : g.num.natDegree ≤ g.denom.natDegree := by
    have hg' := hg
    rw [← num_div_denom g, map_div₀, hval _ hp, hval _ hq, ← WithZero.exp_sub,
      ← WithZero.exp_zero, WithZero.exp_le_exp, sub_nonpos] at hg'
    exact_mod_cast hg'
  refine ⟨g.num.coeff g.denom.natDegree, ?_⟩
  set c := g.num.coeff g.denom.natDegree
  set h := g.num - Polynomial.C c * g.denom with hh_def
  have hh : h.degree < g.denom.natDegree := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [h, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases hm.lt_or_eq with hm | rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hm),
        Polynomial.coeff_eq_zero_of_natDegree_lt hm, mul_zero, sub_zero]
    · rw [g.monic_denom.coeff_natDegree, mul_one, sub_self]
  have hg' : g - C c =
      algebraMap Fq[X] (RatFunc Fq) h / algebraMap Fq[X] (RatFunc Fq) g.denom := by
    have hq' : algebraMap Fq[X] (RatFunc Fq) g.denom ≠ 0 := by
      simpa using hq
    have hgd := num_div_denom g
    rw [div_eq_iff hq'] at hgd
    rw [eq_div_iff hq', hh_def, map_sub, map_mul, algebraMap_C, sub_mul, ← hgd]
  rw [hg']
  by_cases hh0 : h = 0
  · rw [hh0, map_zero, zero_div, map_zero]
    exact WithZero.zero_lt_coe _
  rw [map_div₀, hval _ hh0, hval _ hq, ← WithZero.exp_sub, ← WithZero.exp_zero,
    WithZero.exp_lt_exp, sub_neg, Nat.cast_lt]
  exact (Polynomial.natDegree_lt_iff_degree_lt hh0).2 hh

/-- The valuation of `𝔽_q(t)` at `∞` is surjective onto `ℤᵐ⁰`: `v_∞(t ^ n) = exp n`. (Not in NSW;
standard.) -/
-- blueprint: thm:product-formula
theorem inftyValuation_surjective : Function.Surjective (inftyValuation Fq) := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, map_zero _⟩
  · exact ⟨X ^ WithZero.log x, by rw [inftyValuation.X_zpow, WithZero.exp_log hx]⟩

/-- The residue field of the valuation ring `𝒪_∞` of `𝔽_q(t)` at `∞` has `q` elements: `𝔽_q → κ(∞)`
is injective (a field homomorphism) and surjective (`exists_inftyValuation_sub_C_lt_one`). (NSW
VIII §1, implicit: the place `∞` of `𝔽_q(t)` has degree one.) -/
-- blueprint: thm:product-formula
theorem natCard_residueField_valuationSubring_inftyValuation [Finite Fq] :
    Nat.card (IsLocalRing.ResidueField (inftyValuation Fq).valuationSubring) = Nat.card Fq := by
  have hC (c : Fq) : inftyValuation Fq (algebraMap Fq (RatFunc Fq) c) ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [algebraMap_eq_C, inftyValuation.C Fq hc]
  let ι : Fq →+* (inftyValuation Fq).valuationSubring :=
    (algebraMap Fq (RatFunc Fq)).codRestrict (inftyValuation Fq).valuationSubring hC
  refine (Nat.card_eq_of_bijective ((IsLocalRing.residue _).comp ι)
    ⟨RingHom.injective _, fun y ↦ ?_⟩).symm
  obtain ⟨g, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨c, hc⟩ := exists_inftyValuation_sub_C_lt_one g.property
  refine ⟨c, ?_⟩
  rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff]
  exact (Valuation.map_sub_swap _ _ _).trans_lt hc

/-- The adic valuation of `𝔽_q(t)` at the maximal ideal of the discrete valuation ring `𝒪_∞` is the
valuation at `∞`: the two are equivalent and both surjective onto `ℤᵐ⁰`
(`Valuation.IsEquiv.eq_of_surjective`). (Not in NSW; standard.) -/
-- blueprint: thm:product-formula
theorem valuation_maximalIdeal_valuationSubring_inftyValuation :
    (IsDiscreteValuationRing.maximalIdeal (inftyValuation Fq).valuationSubring).valuation
      (RatFunc Fq) = inftyValuation Fq :=
  ((IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv _).trans
    (Valuation.isEquiv_valuation_valuationSubring _).symm).eq_of_surjective
      (IsDedekindDomain.HeightOneSpectrum.valuation_surjective _ _) (inftyValuation_surjective Fq)

/-- The valuation ring `𝒪_∞` of `𝔽_q(t)` at `∞` has finite quotients: it is a discrete valuation
ring with finite residue field (`natCard_residueField_valuationSubring_inftyValuation`,
`Ring.HasFiniteQuotients.of_isDiscreteValuationRing`). (Not in NSW; standard.) -/
-- blueprint: thm:product-formula
instance instHasFiniteQuotientsValuationSubringInftyValuation [Finite Fq] :
    Ring.HasFiniteQuotients (inftyValuation Fq).valuationSubring :=
  have : Finite (IsLocalRing.ResidueField (inftyValuation Fq).valuationSubring) :=
    Nat.finite_of_card_ne_zero <| by
      rw [natCard_residueField_valuationSubring_inftyValuation]
      exact Nat.card_pos.ne'
  .of_isDiscreteValuationRing _

/-- The normalised absolute value at `∞` of a nonzero polynomial `f ∈ 𝔽_q[t]` is `q ^ deg f`, as the
product over the (unique) height-one prime of `𝒪_∞`, its maximal ideal, with residue field `𝔽_q`
(`natCard_residueField_valuationSubring_inftyValuation`) and valuation `v_∞`
(`valuation_maximalIdeal_valuationSubring_inftyValuation`). (Not in NSW; standard.) -/
-- blueprint: thm:product-formula
theorem finprod_toNNReal_valuation_inftyValuation_algebraMap [Finite Fq] {f : Fq[X]}
    (hf : f ≠ 0) :
    ∏ᶠ w : IsDedekindDomain.HeightOneSpectrum (inftyValuation Fq).valuationSubring,
      WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w)
        (w.valuation (RatFunc Fq) (algebraMap Fq[X] (RatFunc Fq) f)) =
      (Nat.card Fq : ℝ≥0) ^ f.natDegree := by
  have hw (w : IsDedekindDomain.HeightOneSpectrum (inftyValuation Fq).valuationSubring) :
      w = IsDiscreteValuationRing.maximalIdeal (inftyValuation Fq).valuationSubring :=
    IsDedekindDomain.HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal w.isMaximal)
  have habs : Ideal.absNorm (IsDiscreteValuationRing.maximalIdeal
      (inftyValuation Fq).valuationSubring).asIdeal = Nat.card Fq := by
    rw [Ideal.absNorm_of_ne_bot (IsDedekindDomain.HeightOneSpectrum.ne_bot _),
      Submodule.cardQuot_apply, ← natCard_residueField_valuationSubring_inftyValuation Fq]
    rfl
  rw [finprod_eq_single _ (IsDiscreteValuationRing.maximalIdeal _) fun w h ↦ absurd (hw w) h,
    valuation_maximalIdeal_valuationSubring_inftyValuation, inftyValuation_apply,
    inftyValuation.polynomial Fq hf, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero,
    WithZero.log_exp, habs, zpow_natCast]

/-- **The product formula for `𝔽_q(t)`.** For `x ∈ 𝔽_q(t)ˣ`, the product of the normalised absolute
values over the places of `𝔽_q(t)` — the height-one primes of `𝔽_q[t]` and the maximal ideal of
`𝒪_∞` — is `1`. (NSW VIII §1, "trivial on `kˣ`", for `k = 𝔽_q(t)`.) Both products are
multiplicative, and for a nonzero polynomial `f` they are `q ^ (-deg f)`
(`finprod_toNNReal_valuation_algebraMap_eq_inv_absNorm`, `Polynomial.absNorm_span_singleton`) and
`q ^ deg f` (`finprod_toNNReal_valuation_inftyValuation_algebraMap`). -/
-- blueprint: thm:product-formula
theorem finprod_mul_finprod_toNNReal_valuation_eq_one [Finite Fq] {x : RatFunc Fq} (hx : x ≠ 0) :
    (∏ᶠ v : IsDedekindDomain.HeightOneSpectrum Fq[X], WithZeroMulInt.toNNReal
        (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation (RatFunc Fq) x)) *
      ∏ᶠ w : IsDedekindDomain.HeightOneSpectrum (inftyValuation Fq).valuationSubring,
        WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w)
          (w.valuation (RatFunc Fq) x) = 1 := by
  -- the product over all places, multiplicative and `1` on the nonzero polynomials
  let P : RatFunc Fq → ℝ≥0 := fun y ↦
    (∏ᶠ v : IsDedekindDomain.HeightOneSpectrum Fq[X], WithZeroMulInt.toNNReal
        (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation (RatFunc Fq) y)) *
      ∏ᶠ w : IsDedekindDomain.HeightOneSpectrum (inftyValuation Fq).valuationSubring,
        WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w)
          (w.valuation (RatFunc Fq) y)
  have hP {y z : RatFunc Fq} (hy : y ≠ 0) (hz : z ≠ 0) : P (y * z) = P y * P z := by
    simp only [P]
    rw [IsDedekindDomain.HeightOneSpectrum.finprod_toNNReal_valuation_mul (R := Fq[X]) _ hy hz,
      IsDedekindDomain.HeightOneSpectrum.finprod_toNNReal_valuation_mul
        (R := (inftyValuation Fq).valuationSubring) _ hy hz]
    ring
  have hpol {f : Fq[X]} (hf : f ≠ 0) : P (algebraMap Fq[X] (RatFunc Fq) f) = 1 := by
    simp only [P]
    rw [IsDedekindDomain.HeightOneSpectrum.finprod_toNNReal_valuation_algebraMap_eq_inv_absNorm
        (RatFunc Fq) hf, Polynomial.absNorm_span_singleton Fq hf, Nat.cast_pow,
      finprod_toNNReal_valuation_inftyValuation_algebraMap Fq hf]
    exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 Nat.card_pos.ne'))
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Fq[X]) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' : algebraMap Fq[X] (RatFunc Fq) b ≠ 0 :=
    (FaithfulSMul.algebraMap_eq_zero_iff Fq[X] (RatFunc Fq)).not.2 hb0
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hx (by rw [map_zero, zero_div])
  have h := hP hx hb'
  rw [div_mul_cancel₀ _ hb', hpol ha0, hpol hb0, mul_one] at h
  exact h.symm

end RatFunc

/-- The residue field of the localisation `R_v` of a Dedekind domain at a height-one prime `v` has
`#(R ⧸ v)` elements (`IsLocalization.AtPrime.equivQuotMaximalIdeal`). (Not in NSW; standard.) -/
-- blueprint: thm:product-formula
theorem IsDedekindDomain.HeightOneSpectrum.natCard_residueField_valuationSubringAtPrime
    {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (v : IsDedekindDomain.HeightOneSpectrum R) :
    Nat.card (IsLocalRing.ResidueField (v.valuationSubringAtPrime K)) =
      Ideal.absNorm v.asIdeal := by
  have := v.isMaximal
  rw [Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
  exact (Nat.card_congr (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal _).toEquiv).symm

/-- At the finite place `toFinitePlace v` of a global field attached to a height-one prime `v` of a
Dedekind domain `R` with finite quotients and fraction field `K`, the normalised absolute value of
`x ∈ K` is `#(R ⧸ v) ^ (-v(x))`: the residue field of `R_v` is `R ⧸ v`
(`natCard_residueField_valuationSubringAtPrime`) and the valuation of `K_v` restricts to the
`v`-adic valuation (`valuation_toHeightOneSpectrum_toFinitePlace`). (Not in NSW; bookkeeping.) -/
-- blueprint: thm:product-formula
theorem IsDedekindDomain.HeightOneSpectrum.normalizedAbs_toFinitePlace_algebraMap {R : Type*}
    [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [Ring.HasFiniteQuotients R] [IsGlobalField K] (v : IsDedekindDomain.HeightOneSpectrum R)
    (x : K) :
    (v.toFinitePlace K).normalizedAbs (algebraMap K (v.toFinitePlace K).completion x) =
      WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
        (v.valuation K x) := by
  have hval : Valued.v (algebraMap K (v.toFinitePlace K).completion x) = v.valuation K x := by
    rw [← valuation_toHeightOneSpectrum_toFinitePlace K v]
    exact IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ x
  have hcard : (Nat.card (IsLocalRing.ResidueField (v.toFinitePlace K).val) : ℝ≥0) =
      Ideal.absNorm v.asIdeal := by
    rw [coe_toFinitePlace, natCard_residueField_valuationSubringAtPrime]
  rw [IsGlobalField.FinitePlace.normalizedAbs, hval]
  congr 2

/-- A `finprod` over a sum type, with finite multiplicative support, is the product of the
`finprod`s over the two summands (the `finprod` analogue of `Fintype.prod_sum_type`). (Not in NSW;
standard.) -/
-- blueprint: thm:product-formula
theorem finprod_sum_type {α β M : Type*} [CommMonoid M] {f : α ⊕ β → M}
    (hf : f.HasFiniteMulSupport) :
    ∏ᶠ i, f i = (∏ᶠ a, f (Sum.inl a)) * ∏ᶠ b, f (Sum.inr b) := by
  rw [← finprod_mem_univ, ← Set.range_inl_union_range_inr,
    finprod_mem_union' Set.isCompl_range_inl_range_inr.disjoint (hf.subset Set.inter_subset_right)
      (hf.subset Set.inter_subset_right),
    finprod_mem_range Sum.inl_injective, finprod_mem_range Sum.inr_injective]

namespace FunctionField

variable (Fq K : Type*) [Field Fq] [Finite Fq] [DecidableEq (RatFunc Fq)] [Field K]
  [Algebra Fq[X] K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq[X] (RatFunc Fq) K]
  [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K]

omit [Finite Fq] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
  [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K] in
/-- `ringOfIntegersAtInfinity Fq K` is the integral closure of `𝒪_∞` in `K` (by definition). -/
-- blueprint: thm:product-formula
instance ringOfIntegersAtInfinity.instIsIntegralClosure :
    IsIntegralClosure (ringOfIntegersAtInfinity Fq K) (RatFunc.inftyValuation Fq).valuationSubring
      K :=
  inferInstanceAs (IsIntegralClosure (integralClosure _ K) _ K)

omit [Finite Fq] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K] in
/-- For `K / 𝔽_q(t)` finite separable, `ringOfIntegersAtInfinity Fq K` is a finite module over the
noetherian integrally closed `𝒪_∞` (`IsIntegralClosure.finite`). (Not in NSW; standard.) -/
-- blueprint: thm:product-formula
instance ringOfIntegersAtInfinity.instModuleFinite :
    Module.Finite (RatFunc.inftyValuation Fq).valuationSubring (ringOfIntegersAtInfinity Fq K) :=
  IsIntegralClosure.finite _ (RatFunc Fq) K _

omit [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K] in
/-- For `K / 𝔽_q(t)` finite separable with `𝔽_q` finite, `ringOfIntegersAtInfinity Fq K` has finite
quotients: it is finite over `𝒪_∞`, which has finite quotients. (Not in NSW; standard.) -/
-- blueprint: thm:product-formula
instance ringOfIntegersAtInfinity.instHasFiniteQuotients :
    Ring.HasFiniteQuotients (ringOfIntegersAtInfinity Fq K) :=
  .of_module_finite (RatFunc.inftyValuation Fq).valuationSubring _

variable [IsGlobalField K]

include Fq in
omit [DecidableEq (RatFunc Fq)] in
/-- **The product formula for function fields.** For `K / 𝔽_q(t)` finite separable with `𝔽_q`
finite and `x ∈ Kˣ`, `∏_v |x|_v = 1` over all places of `K` (NSW VIII §1). The places of `K` are
the height-one primes of `ringOfIntegers Fq K` and of `ringOfIntegersAtInfinity Fq K`
(`FunctionField.placeEquiv`); on each of the two the product is the product over the places of
`𝔽_q(t)` below of the norm `N_{K/𝔽_q(t)} x`
(`IsDedekindDomain.HeightOneSpectrum.finprod_toNNReal_valuation_eq_finprod_norm`), and the product
formula for `𝔽_q(t)` (`RatFunc.finprod_mul_finprod_toNNReal_valuation_eq_one`) concludes. -/
-- blueprint: thm:product-formula
theorem finprod_normalizedAbs_algebraMap {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : IsGlobalField.Place K, v.normalizedAbs (algebraMap K v.completion x) = 1 := by
  classical
  set A := (RatFunc.inftyValuation Fq).valuationSubring
  -- the rings are infinite, and torsion-free over the base
  have : Infinite (ringOfIntegers Fq K) :=
    Infinite.of_injective _ (ringOfIntegers.algebraMap_injective Fq K)
  have : Infinite A := not_finite_iff_infinite.1 fun _ ↦
    IsDiscreteValuationRing.not_isField A (Finite.isField_of_domain A)
  have hinj : Function.Injective (algebraMap A (ringOfIntegersAtInfinity Fq K)) := by
    refine Function.Injective.of_comp (f := algebraMap (ringOfIntegersAtInfinity Fq K) K) ?_
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq A (RatFunc Fq) K, RingHom.coe_comp]
    exact (algebraMap (RatFunc Fq) K).injective.comp Subtype.val_injective
  have : Infinite (ringOfIntegersAtInfinity Fq K) := Infinite.of_injective _ hinj
  have : Module.IsTorsionFree Fq[X] (ringOfIntegers Fq K) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (ringOfIntegers.algebraMap_injective Fq K)
  have : Module.IsTorsionFree A (ringOfIntegersAtInfinity Fq K) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  -- the product over the places, pulled back along `placeEquiv`
  set φ : IsGlobalField.Place K → ℝ≥0 := fun v ↦ v.normalizedAbs (algebraMap K v.completion x)
  have hφ : φ.HasFiniteMulSupport :=
    IsGlobalField.IdeleGroup.hasFiniteMulSupport_normalizedAbs
      (IsGlobalField.IdeleGroup.unitEmbedding K (Units.mk0 x hx))
  rw [← finprod_comp_equiv (placeEquiv Fq K),
    finprod_sum_type (f := fun i ↦ φ (placeEquiv Fq K i))
      (hφ.comp_of_injective (placeEquiv Fq K).injective)]
  have h1 (v : IsDedekindDomain.HeightOneSpectrum (ringOfIntegers Fq K)) :
      φ (placeEquiv Fq K (Sum.inl v)) = WithZeroMulInt.toNNReal
        (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation K x) :=
    v.normalizedAbs_toFinitePlace_algebraMap x
  have h2 (w : IsDedekindDomain.HeightOneSpectrum (ringOfIntegersAtInfinity Fq K)) :
      φ (placeEquiv Fq K (Sum.inr w)) = WithZeroMulInt.toNNReal
        (NumberField.HeightOneSpectrum.absNorm_ne_zero w) (w.valuation K x) :=
    w.normalizedAbs_toFinitePlace_algebraMap x
  rw [finprod_congr h1, finprod_congr h2,
    IsDedekindDomain.HeightOneSpectrum.finprod_toNNReal_valuation_eq_finprod_norm (R := Fq[X])
      (RatFunc Fq) K hx,
    IsDedekindDomain.HeightOneSpectrum.finprod_toNNReal_valuation_eq_finprod_norm (R := A)
      (RatFunc Fq) K hx]
  exact RatFunc.finprod_mul_finprod_toNNReal_valuation_eq_one Fq (Algebra.norm_ne_zero_iff.2 hx)

end FunctionField

/-- **The product formula for number fields.** For a number field `K` and `x ∈ Kˣ`,
`∏_v |x|_v = 1` over all places of `K`: Mathlib's `NumberField.prod_abs_eq_one`, read through the
bijection `NumberField.finitePlaceEquiv` between the height-one primes of `𝓞 K` and the finite
places, along which the normalised absolute values agree
(`IsDedekindDomain.HeightOneSpectrum.normalizedAbs_toFinitePlace_algebraMap`,
`NumberField.FinitePlace.norm_embedding'`), and through `‖x‖ = w x` at the infinite places
(`AbsoluteValue.Completion.norm_coe`). (NSW VIII §1.) -/
-- blueprint: thm:product-formula
theorem NumberField.finprod_normalizedAbs_algebraMap {K : Type*} [Field K] [NumberField K] {x : K}
    (hx : x ≠ 0) :
    ∏ᶠ v : IsGlobalField.Place K, v.normalizedAbs (algebraMap K v.completion x) = 1 := by
  set φ : IsGlobalField.Place K → ℝ≥0 := fun v ↦ v.normalizedAbs (algebraMap K v.completion x)
  have hφ : φ.HasFiniteMulSupport :=
    IsGlobalField.IdeleGroup.hasFiniteMulSupport_normalizedAbs
      (IsGlobalField.IdeleGroup.unitEmbedding K (Units.mk0 x hx))
  refine (finprod_sum_type (α := IsGlobalField.FinitePlace K) (β := InfinitePlace K) hφ).trans ?_
  rw [← finprod_comp_equiv (finitePlaceEquiv K)]
  have h1 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
      φ (Sum.inl (finitePlaceEquiv K v)) = WithZeroMulInt.toNNReal
        (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation K x) :=
    v.normalizedAbs_toFinitePlace_algebraMap x
  have h2 (w : InfinitePlace K) : (φ (Sum.inr w) : ℝ) = w x ^ w.mult := by
    refine (congrArg NNReal.toReal
      (IsGlobalField.Place.normalizedAbs_inr w (algebraMap K w.Completion x))).trans ?_
    rw [NNReal.coe_pow, coe_nnNorm, AbsoluteValue.Completion.algebraMap_def,
      AbsoluteValue.Completion.norm_coe]
    rfl
  rw [finprod_congr h1]
  have ha : ((∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation K x) : ℝ≥0) : ℝ) =
      ∏ᶠ w : FinitePlace K, w x := by
    refine (NNReal.toRealHom.toMonoidHom.map_finprod_of_injective NNReal.coe_injective _).trans ?_
    rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finprod_congr fun v ↦ ?_
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding']
    rfl
  have hb : ((∏ᶠ w : InfinitePlace K, φ (Sum.inr w) : ℝ≥0) : ℝ) =
      ∏ w : InfinitePlace K, w x ^ w.mult := by
    refine (NNReal.toRealHom.toMonoidHom.map_finprod_of_injective NNReal.coe_injective _).trans ?_
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_congr rfl fun w _ ↦ h2 w
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, NNReal.coe_one, ha, hb, mul_comm]
  exact prod_abs_eq_one hx

namespace IsGlobalField

variable {K : Type*} [Field K]

/-- **The product formula on `K`**: for a global field `K` and `x ∈ Kˣ`, `∏_v |x|_v = 1` over all
places of `K`, with the normalised absolute values (NSW VIII §1). Number fields:
`NumberField.finprod_normalizedAbs_algebraMap` (Mathlib's product formula). Global fields of
characteristic `p`: a separable presentation `K / 𝔽_p(t)` (`exists_isSeparable_functionField`) and
`FunctionField.finprod_normalizedAbs_algebraMap`. -/
-- blueprint: thm:product-formula
theorem Place.finprod_normalizedAbs_algebraMap [IsGlobalField K] {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, v.normalizedAbs (algebraMap K v.completion x) = 1 := by
  obtain _ | ⟨p, _, alg, hfin⟩ := IsGlobalField.out (K := K)
  · exact NumberField.finprod_normalizedAbs_algebraMap hx
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) K).injective p
  clear hfin alg
  obtain ⟨_, _, _⟩ := exists_isSeparable_functionField K p
  let : Algebra (ZMod p)[X] K :=
    ((algebraMap (RatFunc (ZMod p)) K).comp (algebraMap (ZMod p)[X] _)).toAlgebra
  have : IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) K := .of_algebraMap_eq fun _ ↦ rfl
  exact FunctionField.finprod_normalizedAbs_algebraMap (ZMod p) K hx

namespace IdeleGroup

variable (K) [IsGlobalField K]

/-- **The product formula**: for a global field `K` and `x ∈ Kˣ`, `|x| = 1`; so `|·|` and `deg`
factor through `C_K` (NSW VIII §1: "which is trivial on `kˣ`"). It is
`Place.finprod_normalizedAbs_algebraMap`, the absolute value being the product of the normalised
absolute values (`coe_absValue_apply`). -/
-- blueprint: thm:product-formula
theorem absValue_unitEmbedding (x : Kˣ) : absValue K (unitEmbedding K x) = 1 :=
  Units.ext ((coe_absValue_apply K _).trans (Place.finprod_normalizedAbs_algebraMap x.ne_zero))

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

end IdeleClassGroup

end IsGlobalField

/-! ### Splitting off the absolute value

For a number field, `|·| : C_K → ℝ_{>0}` has a continuous section through `ℝ_{>0} ⊆ K_wˣ` at an
infinite place `w`, so `C_K ≅ C_K^0 × ℝ_{>0}` as topological groups (NSW VIII §2, before (8.2.1)).
The general facts used on the way — a continuous homomorphism of commutative topological groups
with a continuous homomorphic section splits off its kernel, the embedding of a factor into a
restricted product is continuous, and `ℝ` embeds isometrically into the completion at an infinite
place — are stated in the namespaces Mathlib would use. -/

/-- **Splitting off a continuous homomorphism with a continuous section.** Let `G` be a commutative
topological group, `f : G →ₜ* H` a continuous homomorphism with a continuous homomorphic right
inverse `s`, and `N` its kernel (any subgroup `N` with `x ∈ N ↔ f x = 1`). Then
`x ↦ (x s(f x)⁻¹, f x)` is an isomorphism of topological groups `G ≃ₜ* N × H`, with inverse
`(n, h) ↦ n s(h)`. (Not in NSW: the multiplicative analogue of Mathlib's
`ContinuousLinearEquiv.equivOfRightInverse`, in the namespace Mathlib would use; NSW VIII §2 applies
it to `|·| : C_k → ℝ_{>0}`.) -/
-- blueprint: thm:idele-class-one-split
def ContinuousMulEquiv.kerProdOfRightInverse {G H : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] (f : G →ₜ* H) (s : H →ₜ* G)
    (hs : Function.RightInverse s f) (N : Subgroup G) (hN : ∀ x, x ∈ N ↔ f x = 1) :
    G ≃ₜ* N × H where
  toFun x := (⟨x * (s (f x))⁻¹, (hN _).2 (by rw [map_mul, map_inv, hs, mul_inv_cancel])⟩, f x)
  invFun p := p.1 * s p.2
  left_inv x := inv_mul_cancel_right x _
  right_inv p := by
    have h : f (p.1 * s p.2) = p.2 := by rw [map_mul, (hN _).1 p.1.property, hs, one_mul]
    exact Prod.ext (Subtype.ext (by simp only [h, mul_inv_cancel_right])) h
  map_mul' x y := by
    refine Prod.ext (Subtype.ext ?_) (map_mul f x y)
    simp only [map_mul, Subgroup.coe_mul, mul_inv, Prod.fst_mul]
    exact mul_mul_mul_comm _ _ _ _
  continuous_toFun :=
    (continuous_id.mul ((map_continuous s).comp (map_continuous f)).inv).subtype_mk _ |>.prodMk
      (map_continuous f)
  continuous_invFun :=
    (continuous_subtypeVal.comp continuous_fst).mul ((map_continuous s).comp continuous_snd)

section kerProdOfRightInverse

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
  [TopologicalSpace H] (f : G →ₜ* H) (s : H →ₜ* G) (hs : Function.RightInverse s f) (N : Subgroup G)
  (hN : ∀ x, x ∈ N ↔ f x = 1)

/-- The first component of `ContinuousMulEquiv.kerProdOfRightInverse`: `x s(f x)⁻¹`. -/
-- blueprint: thm:idele-class-one-split
theorem ContinuousMulEquiv.coe_fst_kerProdOfRightInverse (x : G) :
    ((kerProdOfRightInverse f s hs N hN x).1 : G) = x * (s (f x))⁻¹ :=
  rfl

/-- The second component of `ContinuousMulEquiv.kerProdOfRightInverse` is `f`. -/
-- blueprint: thm:idele-class-one-split
theorem ContinuousMulEquiv.snd_kerProdOfRightInverse (x : G) :
    (kerProdOfRightInverse f s hs N hN x).2 = f x :=
  rfl

/-- The inverse of `ContinuousMulEquiv.kerProdOfRightInverse`: `(n, h) ↦ n s(h)`. -/
-- blueprint: thm:idele-class-one-split
theorem ContinuousMulEquiv.kerProdOfRightInverse_symm_apply (p : N × H) :
    (kerProdOfRightInverse f s hs N hN).symm p = p.1 * s p.2 :=
  rfl

/-- `ContinuousMulEquiv.kerProdOfRightInverse` is `n ↦ (n, 1)` on the kernel. -/
-- blueprint: thm:idele-class-one-split
theorem ContinuousMulEquiv.kerProdOfRightInverse_apply_coe (x : N) :
    kerProdOfRightInverse f s hs N hN x = (x, 1) := by
  have hx : f x = 1 := (hN x).1 x.property
  refine Prod.ext (Subtype.ext ?_) hx
  rw [coe_fst_kerProdOfRightInverse, hx, map_one, inv_one, mul_one]

end kerProdOfRightInverse

/-- **`mulSingle` is continuous.** The embedding `x ↦ (x at i, 1 elsewhere)` of a factor into a
restricted product is continuous: its values are integral outside `i`, so it factors through the
restricted product with respect to the principal filter of the cofinite set `{i}ᶜ`, which carries
the product topology, followed by the continuous inclusion. (Not in NSW; a general fact about
restricted products, in the namespace Mathlib would use.) -/
-- blueprint: thm:idele-class-one-split
theorem RestrictedProduct.continuous_mulSingle {ι : Type*} {R : ι → Type*} {S : ι → Type*}
    [∀ i, SetLike (S i) (R i)] {A : ∀ i, S i} [∀ i, One (R i)] [∀ i, OneMemClass (S i) (R i)]
    [∀ i, TopologicalSpace (R i)] [DecidableEq ι] (i : ι) :
    Continuous (RestrictedProduct.mulSingle A i) := by
  have hT : Filter.cofinite ≤ Filter.principal ({i}ᶜ : Set ι) :=
    Filter.le_principal_iff.2 (Set.finite_singleton i).compl_mem_cofinite
  -- `mulSingle A i` into the restricted product along `𝓟 {i}ᶜ` (product topology)
  have hc : Continuous fun x : R i ↦ RestrictedProduct.mk (A := fun j ↦ (A j : Set (R j)))
      (𝓕 := Filter.principal {i}ᶜ) (Pi.mulSingle i x) (Filter.eventually_principal.2 fun _ hj ↦
        (Pi.mulSingle_eq_of_ne (Set.mem_compl_singleton_iff.1 hj) x).symm ▸ one_mem (A _)) :=
    RestrictedProduct.continuous_rng_of_principal_iff_forall.2 fun j ↦
      (continuous_apply j).comp (_root_.continuous_mulSingle i)
  exact (RestrictedProduct.continuous_inclusion hT).comp hc

namespace NumberField.InfinitePlace.Completion

variable {K : Type*} [Field K] (v : InfinitePlace K)

open scoped Classical in
/-- The embedding `ℝ → K_v` of the real numbers into the completion at an infinite place `v`: the
inverse of `K_v ≅ ℝ` (`ringEquivRealOfIsReal`) at a real place, and `ℝ ⊆ ℂ ≅ K_v`
(`ringEquivComplexOfIsComplex`) at a complex place, where it does not depend on the choice of the
complex embedding, complex conjugation being trivial on `ℝ`. It is an isometry (`norm_ofReal`).
(Not in NSW: NSW VIII §2 uses the subgroup `ℝ_{>0}` of `k_𝔭ˣ` at an infinite prime `𝔭`.) -/
-- blueprint: thm:idele-class-one-split
def ofReal : ℝ →+* v.Completion :=
  if hv : v.IsReal then (ringEquivRealOfIsReal hv).symm.toRingHom
  else (ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.1 hv)).symm.toRingHom.comp
    Complex.ofRealHom

/-- The embedding `ℝ → K_v` at an infinite place preserves the norm: `‖x‖_v = |x|`, since
`K_v ≅ ℝ` (real place) and `K_v ≅ ℂ` (complex place) are isometries
(`isometry_extensionEmbeddingOfIsReal`, `isometry_extensionEmbedding`). -/
-- blueprint: thm:idele-class-one-split
theorem norm_ofReal (x : ℝ) : ‖ofReal v x‖ = ‖x‖ := by
  unfold ofReal
  split_ifs with hv
  · have h := (AddMonoidHomClass.isometry_iff_norm _).1 (isometry_extensionEmbeddingOfIsReal hv)
      ((ringEquivRealOfIsReal hv).symm x)
    rw [← ringEquivRealOfIsReal_apply, RingEquiv.apply_symm_apply] at h
    exact h.symm
  · have hv' := not_isReal_iff_isComplex.1 hv
    have h := (AddMonoidHomClass.isometry_iff_norm _).1 (isometry_extensionEmbedding v)
      ((ringEquivComplexOfIsComplex hv').symm x)
    rw [← ringEquivComplexOfIsComplex_apply hv', RingEquiv.apply_symm_apply] at h
    exact h.symm.trans (Complex.norm_real x)

/-- The embedding `ℝ → K_v` at an infinite place is an isometry. -/
-- blueprint: thm:idele-class-one-split
theorem isometry_ofReal : Isometry (ofReal v) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_ofReal v)

end NumberField.InfinitePlace.Completion

namespace IsGlobalField

variable (K : Type*) [Field K]

/-- The embedding `K_vˣ → J_K`, `x ↦ (x at v, 1 elsewhere)`, is continuous: it is induced by the
continuous embedding `K_v → 𝔸_K` (`RestrictedProduct.continuous_mulSingle`). -/
-- blueprint: thm:idele-class-one-split
theorem IdeleGroup.continuous_ofCompletion (v : Place K) :
    Continuous (IdeleGroup.ofCompletion K v) := by
  classical
  exact Continuous.units_map _ (RestrictedProduct.continuous_mulSingle (R := Place.completion) v)

variable [IsGlobalField K]

/-- The idèle `x` at `v`, `1` elsewhere, has absolute value `|x|_v`: `|ι_v x| = |x|_v`. -/
-- blueprint: thm:idele-class-one-split
theorem IdeleGroup.absValue_ofCompletion (v : Place K) (x : (v.completion)ˣ) :
    (IdeleGroup.absValue K (IdeleGroup.ofCompletion K v x) : ℝ≥0) = v.normalizedAbs x := by
  classical
  rw [IdeleGroup.coe_absValue_apply, finprod_eq_single _ v fun u hu ↦ ?_]
  · exact congrArg v.normalizedAbs
      (Pi.mulSingle_eq_same (M := Place.completion) v (x : v.completion))
  · exact (congrArg u.normalizedAbs (Pi.mulSingle_eq_of_ne (M := Place.completion) hu
      (x : v.completion))).trans u.normalizedAbs_one

/-- At an infinite place `w`, the idèle `x` at `w`, `1` elsewhere, has absolute value
`|x|_w = ‖x‖^{m_w}`. -/
-- blueprint: thm:idele-class-one-split
theorem IdeleGroup.absValue_ofCompletion_inr (w : InfinitePlace K) (x : (w.Completion)ˣ) :
    (IdeleGroup.absValue K (IdeleGroup.ofCompletion K (Sum.inr w) x) : ℝ≥0) =
      ‖(x : w.Completion)‖₊ ^ w.mult :=
  (IdeleGroup.absValue_ofCompletion K (Sum.inr w) x).trans (Place.normalizedAbs_inr w x)

/-- The principal idèles lie in the kernel of the absolute value: the product formula
`IdeleGroup.absValue_unitEmbedding`. -/
-- blueprint: thm:idele-class-one-split
theorem IdeleGroup.principalSubgroup_le_ker_absValue :
    IdeleGroup.principalSubgroup K ≤ (IdeleGroup.absValue K).toMonoidHom.ker := by
  rintro _ ⟨x, rfl⟩
  exact IdeleGroup.absValue_unitEmbedding K x

namespace IdeleClassGroup

/-- The embedding `K_vˣ → C_K` is continuous. -/
-- blueprint: thm:idele-class-one-split
theorem continuous_ofCompletion (v : Place K) : Continuous (ofCompletion K v) :=
  QuotientGroup.continuous_mk.comp (IdeleGroup.continuous_ofCompletion K v)

/-- The **absolute value** on the idèle class group, `|·| : C_K →ₜ* ℝ≥0ˣ`, induced by
`IdeleGroup.absValue`, which is trivial on `Kˣ` by the product formula; it is continuous, `C_K`
carrying the quotient topology. (NSW VIII §1, before (8.1.25): "which is trivial on `kˣ`, and
hence induces a homomorphism `| | : C_k → ℝ^×_+`".) -/
-- blueprint: thm:idele-class-one-split
def absValue : IdeleClassGroup K →ₜ* ℝ≥0ˣ where
  toMonoidHom := QuotientGroup.lift _ (IdeleGroup.absValue K).toMonoidHom
    (IdeleGroup.principalSubgroup_le_ker_absValue K)
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (IdeleGroup.absValue K).continuous

/-- The absolute value of the class of an idèle `α` is `|α|`. -/
-- blueprint: thm:idele-class-one-split
@[simp]
theorem absValue_mk (α : IdeleGroup K) : absValue K α = IdeleGroup.absValue K α :=
  rfl

/-- `C_K^0` is the kernel of the absolute value on `C_K` (NSW VIII §1:
`C_k^0 = {x ∈ C_k | |x| = 1}`). -/
-- blueprint: thm:idele-class-one-split
theorem absValueOne_eq_ker : absValueOne K = (absValue K : IdeleClassGroup K →* ℝ≥0ˣ).ker :=
  (QuotientGroup.ker_lift _ _ (IdeleGroup.principalSubgroup_le_ker_absValue K)).symm

/-- An idèle class lies in `C_K^0` iff its absolute value is `1`. -/
-- blueprint: thm:idele-class-one-split
theorem mem_absValueOne_iff (x : IdeleClassGroup K) : x ∈ absValueOne K ↔ absValue K x = 1 := by
  rw [absValueOne_eq_ker]
  exact MonoidHom.mem_ker

/-- The continuous **section of the absolute value at an infinite place** `w`,
`s : ℝ_{>0} →ₜ* C_K` (NSW VIII §2, before (8.2.1)): the inverse of the restriction of `|·|` to the
subgroup `ℝ_{>0}` of `K_wˣ ⊆ C_K`, i.e. `r ↦ r^{1/m_w} ∈ ℝ_{>0} ⊆ K_wˣ` with `m_w = 1` at a real
and `m_w = 2` at a complex place (`NumberField.InfinitePlace.mult`), the normalised absolute value
`|x|_w = ‖x‖^{m_w}` being squared at a complex place. -/
-- blueprint: thm:idele-class-one-split
def absValueSection (w : InfinitePlace K) : ℝ≥0ˣ →ₜ* IdeleClassGroup K where
  toMonoidHom := MonoidHom.comp (N := (w.Completion)ˣ) (ofCompletion K (Sum.inr w)) <| Units.map
    { toFun r := InfinitePlace.Completion.ofReal w (r ^ (w.mult : ℝ)⁻¹ : ℝ≥0)
      map_one' := by rw [NNReal.one_rpow, NNReal.coe_one, map_one]
      map_mul' a b := by rw [NNReal.mul_rpow, NNReal.coe_mul, map_mul] }
  continuous_toFun := by
    have h : Continuous fun r : ℝ≥0 ↦
        InfinitePlace.Completion.ofReal w (r ^ (w.mult : ℝ)⁻¹ : ℝ≥0) :=
      (InfinitePlace.Completion.isometry_ofReal w).continuous.comp <| NNReal.continuous_coe.comp <|
        NNReal.continuous_rpow_const (inv_nonneg.2 (Nat.cast_nonneg _))
    -- `ofCompletion` at `Sum.inr w`, with its domain written `(w.Completion)ˣ`
    have h' : Continuous fun y : (w.Completion)ˣ ↦ ofCompletion K (Sum.inr w) y :=
      continuous_ofCompletion K (Sum.inr w)
    exact h'.comp (Continuous.units_map _ h)

/-- `s` is a section of the absolute value: `|s(r)| = (r^{1/m_w})^{m_w} = r`. -/
-- blueprint: thm:idele-class-one-split
theorem absValue_absValueSection (w : InfinitePlace K) (r : ℝ≥0ˣ) :
    absValue K (absValueSection K w r) = r := by
  refine Units.ext ((IdeleGroup.absValue_ofCompletion_inr K w _).trans ?_)
  rw [← NNReal.coe_inj, NNReal.coe_pow, coe_nnNorm, Units.coe_map, MonoidHom.coe_mk,
    OneHom.coe_mk, InfinitePlace.Completion.norm_ofReal, Real.norm_of_nonneg (NNReal.coe_nonneg _),
    ← NNReal.coe_pow, NNReal.rpow_inv_natCast_pow _ InfinitePlace.mult_ne_zero]

/-- For a number field, `C_K ≅ C_K^0 × ℝ_{>0}` as topological groups, through a section of the
absolute value at an archimedean place. (NSW VIII §2, before (8.2.1); for function fields, `C_K^0`
is the kernel of the degree, NSW before (8.1.26), and the surjectivity of `deg` is
`IsGlobalField.IdeleClassGroup.degree_surjective`.)

Construction (NSW): with `s = absValueSection K w₀` the section of `|·|` at an infinite place `w₀`,
`α ↦ (α s(|α|)⁻¹, |α|)`, with inverse `(x, r) ↦ x s(r)`
(`ContinuousMulEquiv.kerProdOfRightInverse`). The isomorphism depends on the choice of `w₀`
(NSW: "for any infinite prime"); `w₀` is an arbitrary infinite place, `Classical.arbitrary`, as
Mathlib's `NumberField.Units.dirichletUnitTheorem.w₀`. -/
-- blueprint: thm:idele-class-one-split
def absValueOneProdEquiv [NumberField K] : IdeleClassGroup K ≃ₜ* absValueOne K × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse (absValue K)
    (absValueSection K (Classical.arbitrary (InfinitePlace K)))
    (fun r ↦ absValue_absValueSection K (Classical.arbitrary (InfinitePlace K)) r) (absValueOne K)
    (mem_absValueOne_iff K)

/-- `absValueOneProdEquiv` is the absolute value on the second factor and the identity on
`C_K^0`. -/
-- blueprint: thm:idele-class-one-split
theorem absValueOneProdEquiv_apply [NumberField K] :
    (∀ α : IdeleGroup K,
      (absValueOneProdEquiv K (QuotientGroup.mk α)).2 = IdeleGroup.absValue K α) ∧
      ∀ x : absValueOne K, absValueOneProdEquiv K x = (x, 1) := by
  exact ⟨fun α ↦ ContinuousMulEquiv.snd_kerProdOfRightInverse .., fun x ↦
    ContinuousMulEquiv.kerProdOfRightInverse_apply_coe ..⟩

end IdeleClassGroup

end IsGlobalField
