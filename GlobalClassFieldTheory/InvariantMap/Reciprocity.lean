/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.InvariantMap.CyclotomicSplitting
public import GlobalClassFieldTheory.FunctionField.ConstantFieldExtension
public import LocalClassFieldTheory.Reciprocity
public import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# The reciprocity law `∑_v inv_v = 0`

For a finite Galois extension `L / K` of global fields, the composite
`H²(G, Lˣ) → H²(G, J_L) → (1/n)ℤ/ℤ` of the localisation and the idèlic invariant map is zero: the
sum of the local invariants of a global Brauer class vanishes (NSW (8.1.15)). The proof reduces,
through the cup-product formula `χ((α, L/K)) = inv_{L/K}(α ∪ δχ)` for the idèlic norm residue
symbol, to explicit reciprocity laws: for constant-field extensions of function fields (all local
symbols unramified, the product formula), and for `ℚ(ζ_n)/ℚ`, which needs the ramified local symbols
of `ℚ_p(ζ_{p^r})/ℚ_p`.

## Main definitions

* `IsGlobalField.Place.localSymbol`: the local norm residue symbol at a place.
* `IsGlobalField.IdeleGroup.normResidueSymbol`: the idèlic norm residue symbol
  `(α, L/K) = ∏_v (α_v, L_w/K_v)`.

## Main statements

* `IsGlobalField.IdeleGroup.char_normResidueSymbol_eq_inv_cup`: NSW (8.1.11).
* `FunctionField.normResidueSymbol_eq_one_constantFieldExtension`.
* `Padic.normResidueMulEquiv_cyclotomic` (**research level**),
  `Rat.normResidueSymbol_eq_one_cyclotomic`.
* `IsGlobalField.inv_map_units_eq_zero_of_isCyclic` (**research level**),
  `IsGlobalField.inv_map_units_eq_zero`: the reciprocity law.

## Implementation notes

This file formalises the reciprocity-law part of blueprint chapter `chap:invariant-map` (nodes
`def:idele-norm-residue`, `thm:idele-norm-residue-cup`, `thm:reciprocity-constant-field`,
`thm:local-symbol-cyclotomic`, `thm:reciprocity-cyclotomic-rat`, `thm:sum-inv-zero-cyclic`,
`thm:sum-inv-zero`). **Hard node 6, research level** (`rem:lean-conventions`, F): the ramified
cyclotomic local symbols are not in local-cft (which never uses Lubin–Tate); the local statement is
isolated as `Padic.normResidueMulEquiv_cyclotomic`, a dependency-change candidate for local-cft.
Since Mathlib's `ℚ_[p]` carries no `ValuativeRel`, it is stated for the completion of `ℚ` at the
finite place above `p`, with `σ_{u⁻¹}` characterised by its action on `μ_{p^r}`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (7.2.12),
  (8.1.11), (8.1.15)

## Tags

reciprocity law, norm residue symbol, Brauer group, invariant map, cyclotomic
-/

@[expose] public noncomputable section

open CategoryTheory ClassFieldTheory TateCohomology NumberField

namespace IsGlobalField.Place

variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]

/-- The local norm residue symbol at a place `w` of `L` over `w|_K`: local-cft's
`LocalField.normResidueMulEquiv` at finite places and
`NumberField.InfinitePlace.normResidueMulEquiv` at infinite places. -/
def localSymbolComap [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] :
    (w : Place L) →
      ((w.comap K).completion)ˣ →* Group.Abelianization Gal(w.completion/(w.comap K).completion)
  | .inl w =>
    haveI := FinitePlace.isGalois_completion K w
    (LocalField.normResidueMulEquiv (w.comap K).completion w.completion).toMonoidHom.comp
      (QuotientGroup.mk' (Units.map
        (Algebra.norm (w.comap K).completion : w.completion →* (w.comap K).completion)).range)
  | .inr w =>
    letI := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    Group.Abelianization.of.comp
      ((NumberField.InfinitePlace.normResidueMulEquiv (w.comap (algebraMap K L)) w).toMonoidHom.comp
        (QuotientGroup.mk' (Units.map (Algebra.norm (w.comap (algebraMap K L)).Completion :
          w.Completion →* (w.comap (algebraMap K L)).Completion)).range))

variable {K}

/-- The local norm residue symbol `K_vˣ → Gal(L_w/K_v)ᵃᵇ` at a place `w` over `v` (local-cft's
`LocalField.normResidueMulEquiv` at finite places, the archimedean sign map at infinite places),
transported from `localSymbolComap` along `w|_K = v`. -/
def localSymbol [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (v : Place K)
    (w : Place L) [h : w.LiesOver v] :
    (v.completion)ˣ →* Group.Abelianization Gal(w.completion/v.completion) := by
  obtain rfl := h.comap_eq
  exact localSymbolComap K w

end IsGlobalField.Place

namespace IsGlobalField.IdeleGroup

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The **idèlic norm residue symbol** `(α, L/K) = ∏_v (α_v, L_w/K_v) ∈ Gal(L/K)ᵃᵇ` (local symbols
mapped through `Gal(L_w/K_v) ≅ G_w ↪ G`; almost all factors are `1`). (NSW VIII §1 before
(8.1.11).) -/
-- blueprint: def:idele-norm-residue
def normResidueSymbol [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] :
    IdeleGroup K →* Group.Abelianization Gal(L/K) where
  toFun α := ∏ᶠ v : Place K, Group.Abelianization.map (Place.restrictGal v (Place.over L v))
    (Place.localSymbol v (Place.over L v) (IdeleGroup.component K v α))
  map_one' := sorry
  map_mul' := sorry

/-- **The cup-product formula for the idèlic symbol**: for a character `χ ∈ H¹(G, ℚ/ℤ)` and
`α ∈ J_K = H⁰(G, J_L)`, `χ((α, L/K)) = inv_{L/K}(α ∪ δχ)`, where `α ∪ δχ` is the image of
`δχ ∈ H²(G, ℤ)` under `ℤ → J_L`, `m ↦ αᵐ`. (NSW (8.1.11); the local formula is local-cft's
`ClassFieldTheory.hOneQModZIsoHom_finiteRec_H0Iso_inv`.) -/
-- blueprint: thm:idele-norm-residue-cup
theorem char_normResidueSymbol_eq_inv_cup [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (α : IdeleGroup K) (a : Representation.invariants (galRep K L).ρ)
    (ha : (a : ↑(galRep K L)) = Additive.ofMul (IdeleGroup.map K L α))
    (χ : groupCohomology (QZMod (G := Gal(L/K))) 1) :
    (hOneQModZIsoHom Gal(L/K)).hom.hom χ (Additive.ofMul (normResidueSymbol K L α)) =
      (QuotientAddGroup.quotientAddEquivOfEq
          (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))).symm
        (inv K L ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant (galRep K L) a)
          2).hom ((hTwoZIsoHOneQModZ Gal(L/K)).inv.hom χ)) : QModZ) :=
  sorry

end IsGlobalField.IdeleGroup

/-- **Reciprocity for constant-field extensions**: for a global function field `K`, a constant-field
extension `M = K 𝔽_{q^r}` and `a ∈ Kˣ`, `(a, M/K) = 1` (every local symbol is `Frob_v^{v(a)}`, and
`∑_v v(a) deg v = 0`). (NSW (8.1.15) proof, function-field case.) -/
-- blueprint: thm:reciprocity-constant-field
theorem FunctionField.normResidueSymbol_eq_one_constantFieldExtension (K : Type) [Field K]
    [IsGlobalField K] (p : ℕ) [Fact p.Prime] [CharP K p] (r : ℕ) (hr : 0 < r)
    [FiniteDimensional K (FunctionField.constantFieldExtension K r)]
    [IsGalois K (FunctionField.constantFieldExtension K r)] (a : Kˣ) :
    IsGlobalField.IdeleGroup.normResidueSymbol K (FunctionField.constantFieldExtension K r)
      (IsGlobalField.IdeleGroup.unitEmbedding K a) = 1 :=
  sorry

/-- **Ramified cyclotomic local symbols** (**RESEARCH LEVEL**): let `v` be the finite place of `ℚ`
above the prime `p` and `L = ℚ_p(ζ_{p^r})`. The local norm residue isomorphism of `L / ℚ_p` sends a
unit `u ∈ ℤ_pˣ` to `σ_{u⁻¹}` (`σ_{u⁻¹} ζ = ζ^k` on `μ_{p^r}` for `k u ≡ 1 mod p^r`) and `p` to `1`.
(Used in NSW (8.1.15) for `k = ℚ`; NSW defers it to a Lubin–Tate computation which local-cft does
not contain. Dependency-change candidate for local-cft.) -/
-- blueprint: thm:local-symbol-cyclotomic
theorem Padic.normResidueMulEquiv_cyclotomic (p : ℕ) [Fact p.Prime] (r : ℕ)
    (v : IsGlobalField.FinitePlace ℚ) (hv : v.val.valuation (p : ℚ) < 1) (L : Type) [Field L]
    [Algebra v.completion L] [IsCyclotomicExtension {p ^ r} v.completion L]
    [FiniteDimensional v.completion L] [IsGalois v.completion L] :
    (∀ u : (v.completion)ˣ, u ∈ v.integers.toSubring.toSubmonoid.units → ∀ k : ℕ,
      Valued.v ((k : v.completion) * u - 1) ≤ Valued.v ((p : v.completion) ^ r) →
        ∀ σ : Gal(L/v.completion), (∀ ζ : L, ζ ^ (p ^ r) = 1 → σ ζ = ζ ^ k) →
          LocalField.normResidueMulEquiv v.completion L (QuotientGroup.mk u) =
            Group.Abelianization.of σ) ∧
      ∀ π : (v.completion)ˣ, (π : v.completion) = p →
        LocalField.normResidueMulEquiv v.completion L (QuotientGroup.mk π) = 1 :=
  sorry

/-- **Reciprocity for cyclotomic extensions of `ℚ`** (**RESEARCH LEVEL** through
`Padic.normResidueMulEquiv_cyclotomic`): for `n ≥ 1` and `a ∈ ℚˣ`, `(a, ℚ(ζ_n)/ℚ) = 1`. (NSW
(8.1.15) proof, case `k = ℚ`.) -/
-- blueprint: thm:reciprocity-cyclotomic-rat
theorem Rat.normResidueSymbol_eq_one_cyclotomic (n : ℕ) [NeZero n] (L : Type) [Field L]
    [Algebra ℚ L] [IsCyclotomicExtension {n} ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (a : ℚˣ) :
    IsGlobalField.IdeleGroup.normResidueSymbol ℚ L (IsGlobalField.IdeleGroup.unitEmbedding ℚ a) =
      1 :=
  sorry

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- **The reciprocity law for cyclic extensions** (**RESEARCH LEVEL**, hard node 6): for `L / K`
cyclic, `H²(G, Lˣ) → H²(G, J_L) → (1/n)ℤ/ℤ` is zero. Its proof needs the reciprocity law for
`ℚ(ζ_n)/ℚ`, whose ramified local symbols are not available in local-cft; the function-field case
only needs `FunctionField.normResidueSymbol_eq_one_constantFieldExtension`
(`rem:lean-conventions`, F). (NSW (8.1.15), second part.) -/
-- blueprint: thm:sum-inv-zero-cyclic
theorem inv_map_units_eq_zero_of_isCyclic [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    IdeleGroup.inv K L
      (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom x) =
      0 :=
  sorry

/-- **The reciprocity law**: for every finite Galois `L / K`, `∑_v inv_v(x) = 0` for every global
Brauer class `x ∈ H²(G, Lˣ)`. (NSW (8.1.15) proof: "without the assumption of `K|k` being
cyclic".) -/
-- blueprint: thm:sum-inv-zero
theorem inv_map_units_eq_zero [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    IdeleGroup.inv K L
      (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom x) =
      0 :=
  sorry

end IsGlobalField
