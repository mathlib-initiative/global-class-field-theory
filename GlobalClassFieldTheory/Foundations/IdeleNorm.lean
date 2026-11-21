/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.AdeleRing
public import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# The absolute value and the degree of idèles

For a global field `K`, the absolute value `|α| = ∏_v |α_v|_v` of an idèle (with the normalised
absolute values) is a continuous homomorphism `J_K → ℝ_{>0}`, trivial on `Kˣ` (the product formula);
`C_K^0` is the subgroup of idèle classes of absolute value `1`. For a function field with constant
field of order `q` the degree `deg α = ∑_v v(α_v) [κ(v) : κ]` satisfies `|α| = q^{-deg α}`.

## Main definitions

* `IsGlobalField.IdeleGroup.absValue`: `|·| : J_K →ₜ* ℝ≥0ˣ` (`ℝ_{>0}` as the units of `ℝ≥0`).
* `IsGlobalField.IdeleClassGroup.absValueOne`: `C_K^0 ≤ C_K`.
* `IsGlobalField.IdeleGroup.degree`: `deg : J_K →* Multiplicative ℤ`.

## Main statements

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
def constantFieldCard (K : Type*) [Field K] : ℕ :=
  Nat.card (integralClosure (⊥ : Subfield K) K)

namespace FinitePlace

variable [IsGlobalField K]

/-- The residue field of a finite place of a global field has nonzero cardinality. -/
theorem natCard_residueField_ne_zero (v : FinitePlace K) :
    (Nat.card (IsLocalRing.ResidueField v.val) : ℝ≥0) ≠ 0 := by
  have := v.finite_residueField
  exact_mod_cast Nat.card_pos.ne'

/-- The normalised absolute value `|x|_v = q_v^{-v(x)}` on the completion at a finite place `v`,
with `q_v = #κ(v)`. -/
def normalizedAbs (v : FinitePlace K) (x : v.completion) : ℝ≥0 :=
  WithZeroMulInt.toNNReal v.natCard_residueField_ne_zero (Valued.v x)

/-- The degree `deg v = [κ(v) : κ] = log_q #κ(v)` of a finite place of a function field, `κ` the
constant field (of order `q = constantFieldCard K`). -/
def degree (v : FinitePlace K) : ℕ :=
  Nat.log (constantFieldCard K) (Nat.card (IsLocalRing.ResidueField v.val))

/-- The normalised order `v(x) ∈ ℤ` of a unit of the completion at a finite place. -/
def ord (v : FinitePlace K) (x : (v.completion)ˣ) : ℤ :=
  -Multiplicative.toAdd (WithZero.unzero ((Valued.v.ne_zero_iff).2 x.ne_zero))

end FinitePlace

namespace Place

variable [IsGlobalField K]

/-- The normalised absolute value `|x|_v` on the completion `K_v`: `q_v^{-v(x)}` at a finite place,
the usual absolute value at a real place and its square at a complex place. -/
def normalizedAbs : (v : Place K) → v.completion → ℝ≥0
  | .inl v => v.normalizedAbs
  | .inr w => fun (x : w.Completion) => ‖x‖₊ ^ w.mult

end Place

namespace IdeleGroup

variable (K) [IsGlobalField K]

/-- The **absolute value** of idèles, `|α| = ∏_v |α_v|_v` (a finite product: `|α_v|_v = 1` for
almost all `v`), as a continuous homomorphism `J_K →ₜ* ℝ≥0ˣ`; the codomain `ℝ_{>0}` is realised as
the unit group of `ℝ≥0` (a topological group, so that `C_K^0` is a kernel). (NSW VIII §1, before
(8.1.25).) -/
-- blueprint: def:idele-norm
def absValue : IdeleGroup K →ₜ* ℝ≥0ˣ where
  toFun α := Units.mk0 (∏ᶠ v : Place K, v.normalizedAbs ((α : AdeleRing K) v)) sorry
  map_one' := sorry
  map_mul' := sorry
  continuous_toFun := sorry

/-- The **degree** of idèles of a function field, `deg α = ∑_v v(α_v) [κ(v) : κ]` over the finite
places (a finite sum), with `|α| = q^{-deg α}`. (NSW (8.1.26).) For a number field it is a junk
value. -/
-- blueprint: def:idele-norm
def degree : IdeleGroup K →* Multiplicative ℤ where
  toFun α := Multiplicative.ofAdd
    (∑ᶠ v : FinitePlace K, v.ord (component K (Sum.inl v) α) * (v.degree : ℤ))
  map_one' := sorry
  map_mul' := sorry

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
