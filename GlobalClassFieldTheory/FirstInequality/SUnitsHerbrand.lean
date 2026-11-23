/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.IdeleNorm
public import GlobalClassFieldTheory.Foundations.SUnits
public import GlobalClassFieldTheory.FirstInequality.HerbrandLattice
public import GlobalClassFieldTheory.IdeleCohomology.GaloisAction

import CFT.RepresentationTheory.Homological.TateCohomology.Products
import LocalClassFieldTheory.InvariantMap.Order

/-!
# The Herbrand quotient of the `S`-units

For a cyclic extension `L / K` of global fields and a finite nonempty set `S ⊇ S_∞` of places of
`K`, the `S_L`-units `L_Sˣ` (`S_L` the places over `S`) form a `Gal(L/K)`-module whose logarithmic
embedding `L_Sˣ → ℝ^{S_L}`, `x ↦ (log |x|_w)_w`, is equivariant with kernel the roots of unity and
image a full lattice in the trace-zero hyperplane. Comparing with the permutation lattice gives
`h(G, L_Sˣ) = (∏_{v ∈ S} n_v) / [L : K]`.

## Main definitions

* `IsGlobalField.sUnitsRep`: `L_Sˣ` as `Rep ℤ Gal(L/K)`.
* `IsGlobalField.sUnitsLogEmbedding`: `x ↦ (log |x|_w)_{w ∈ T}`, pinned by
  `IsGlobalField.sUnitsLogEmbedding_apply`.

## Main statements

* `IsGlobalField.smul_mem_sUnits`: `σ ∈ Gal(L/K)` maps the `T`-units into themselves if
  `σ T ⊆ T`; `IsGlobalField.coe_toMul_sUnitsRep_ρ_apply`: `σ` acts on `sUnitsRep` as on `Lˣ`.
* `IsGlobalField.isZLattice_sUnitsLogLattice`: the log embedding has kernel the roots of unity on
  the `T`-units and maps them onto a discrete subgroup spanning the trace-zero hyperplane; on the
  way `IsGlobalField.finite_setOf_mem_sUnits_norm_sUnitsLogEmbedding_le` (only finitely many
  `T`-units have bounded log embedding).
* `IsGlobalField.sUnitsLogEmbedding_smul`: the log embedding is equivariant; on the way
  `IsGlobalField.Place.normalizedAbs_algebraMap_of_smul_eq` (`|σ x|_{σ v} = |x|_v`), from
  `IsGlobalField.FinitePlace.normalizedAbs_algebraMap_of_smul_eq` (finite places; with
  `IsGlobalField.FinitePlace.natCard_residueField_of_smul_eq`: conjugate finite places have residue
  fields of the same cardinality) and, at infinite places,
  `NumberField.InfinitePlace.nnNorm_algebraMap_completion_of_smul_eq` (`‖σ x‖_{σ v} = ‖x‖_v`) and
  `NumberField.InfinitePlace.mult_smul` (`m_{σ w} = m_w`).
* `IsGlobalField.herbrandG_sUnitsRep`: `h(G, L_Sˣ) = (∏_{v ∈ S} n_v) / n`; on the way the two
  `G`-stable full lattices in `ℝ^{S_L}`: `λ(L_Sˣ) + ℤ(1, …, 1)`, with Herbrand quotient
  `h(G, L_Sˣ) · n` (`IsGlobalField.exists_isZLattice_herbrandG_sUnitsRep_mul`), and the permutation
  lattice `ℤ^{S_L} = ⊕_{v ∈ S} Ind_{G_w}^G ℤ`, with Herbrand quotient `∏_{v ∈ S} n_v`
  (`IsGlobalField.exists_isZLattice_herbrandG_eq_prod`, from
  `IsGlobalField.Place.herbrandG_coind_decompositionGroup`: `h(Ind_{G_w}^G ℤ) = n_v`, and
  `IsGlobalField.Place.natCard_decompositionGroup`: `#G_w = [L_w : K_v]` at every place).
* `groupCohomology.herbrandG_pi`, `groupCohomology.herbrandG_quotient_of_finite`,
  `groupCohomology.herbrandG_prod`: Herbrand quotients of finite products, modulo finite
  submodules, and of products of two modules; `Rep.shortExact_subtype_mkQ`:
  `0 → W → A → A ⧸ W → 0` is short exact.

## Implementation notes

This file formalises the nodes `def:s-units-rep`, `thm:s-units-log-lattice` and
`thm:herbrand-s-units` of blueprint chapter `chap:first-inequality` (hard node 3). The
`Gal(L/K)`-module `L_Sˣ` is the subgroup `sUnits L S_L` of `Lˣ` with the restricted action, which
is well defined because `Gal(L/K)` permutes the places over `S` (`Place.comap_smul`). The log
embedding is defined on all of `Lˣ` for a finite set `T` of places of `L` (`T = S_L`), generalising
Mathlib's `NumberField.Units.logEmbedding`; the decompositions `ℝ^{S_L} = H ⊕ ℝ(1, …, 1)` and
`ℝ^{S_L} = ⊕_{v ∈ S} Ind_{G_w}^G ℝ` of the node are linear algebra on the permutation
representation, used in the proof of `herbrandG_sUnitsRep`. Here `n_v = [L_w : K_v]` for the chosen
place `w = IsGlobalField.Place.over L v`.

The lattice statement is proved for number fields and function fields at once, by the argument
for the compactness of `C_K^0` (`IdeleGroup.exists_forall_exists_mem_sUnits_abs_log_le`): a
`T`-unit with bounded log embedding lies in a compact box of adèles, which meets the discrete
`L ⊆ 𝔸_L` in a finite set (`finite_setOf_mem_sUnits_norm_sUnitsLogEmbedding_le`). So the image is
discrete and the kernel is torsion; the image lies in the trace-zero hyperplane by the product
formula, and spans it because it has rank `#T - 1` by the `S`-unit theorem (`rank_sUnits`), and
the real span of a discrete subgroup has dimension its rank. This replaces the blueprint's first
sketch, which treated number fields by Mathlib's argument for `(𝓞 K)ˣ`
(`NumberField.Units.unitLattice`) extended by the valuations at the finite places of `T`, and
function fields by the values in `ℤ log q`.

The equivariance `log |σ x|_w = log |x|_{σ⁻¹ w}` is checked on `L` itself, before completing: at a
finite place the normalised absolute value is `q_v ^ (-v(x))`, and `σ` carries the adic valuation
of `σ v` to that of `v` (`FinitePlace.valuation_apply_of_smul_eq`, from the construction of the
Galois action on `𝔸_L`) and the residue field of `v` isomorphically onto that of `σ v`; at an
infinite place it is `w(x) ^ m_w`, with `(σ w)(σ x) = w(x)` and `m_{σ w} = m_w`. The extensions
`σ_v : L_v → L_{σ v}` of `σ` to the completions (`Place.completionEquivOfSMulEq`) are not needed.
`Place.normalizedAbs_algebraMap_of_smul_eq` is proved by cases on the places, delegating to the
finite and infinite statements, like `Place.normalizedAbs_mul`: `Place L` is a `def`, so the
`rfl` lemmas `Place.normalizedAbs_inl`, `Place.normalizedAbs_inr` do not rewrite after the case
split.

The Herbrand quotient of `L_Sˣ` is computed by comparing two lattices in `ℝ^{S_L}` with CFT_clean's
`groupCohomology.herbrandG_eq_of_isZLattice`, which needs injective embeddings. The lattice
`λ(L_Sˣ) ⊕ ℤ(1, …, 1)` is therefore the quotient of `L_Sˣ × ℤ` (Mathlib's concrete biproduct
`Rep.binaryBicone`) by the finite kernel of `(a, k) ↦ λ(a) + k(1, …, 1)`, which absorbs the roots of
unity; the permutation lattice is the categorical product `∏_{v ∈ S} Coind_{G_{w_v}}^G ℤ`, whose
Herbrand quotient is computed by CFT_clean's `TateCohomology.tateCohomologyPiIso` and Shapiro
(`groupCohomology.herbrandG_coind`), and whose elements are handled through
`CategoryTheory.Limits.Concrete.productEquiv`. The two general lemmas on `Rep` (upstream suggestion
S55) are stated over an arbitrary commutative ring `k`: over `ℤ`, instance synthesis on the carrier
of a subrepresentation finds `AddCommGroup.toIntModule` rather than the representation's own
`Module ℤ` structure, and the two are not definitionally equal for an abstract `Rep ℤ G`. The
`groupCohomology` lemmas are pure Herbrand-quotient algebra (candidates for CFT_clean's
`FiniteCyclic/HerbrandG.lean`, spec brief §4: "`herbrandG` commutes with finite products").

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §3;
  the proof of (8.1.1) is not in NSW; Chapter VIII §1 (implicit: `Gal(L/K)` permutes the places of
  `L` together with their normalised absolute values)

## Tags

`S`-units, logarithmic embedding, lattice, Herbrand quotient
-/

@[expose] public noncomputable section

open CategoryTheory

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

variable {K L} in
open scoped Pointwise in
/-- An automorphism `σ ∈ Gal(L/K)` maps the `T`-units of `L` into themselves for every set `T` of
places of `L` with `σ T ⊆ T`: if `x ∈ Lˣ` is a unit at every finite place outside `T`, then so is
`σ x`. For a finite place `w ∉ T` the place `σ⁻¹ w` is not in `T` either, so `x` and `x⁻¹` lie in
its valuation ring `σ⁻¹(w)`, i.e. `σ x` and `σ x⁻¹` lie in `w`. (NSW VIII §3, implicit:
`𝒪_{K,S}ˣ` is a `G`-module.) -/
-- blueprint: def:s-units-rep
theorem smul_mem_sUnits {T : Set (Place L)} {σ : Gal(L/K)} (hT : ∀ w ∈ T, σ • w ∈ T) {x : Lˣ}
    (hx : x ∈ sUnits L T) : σ • x ∈ sUnits L T := by
  refine mem_sUnits.2 fun w hw ↦ ?_
  let u : Place L := .inl w
  -- `σ⁻¹ w ∉ T`, since `σ (σ⁻¹ w) = w ∉ T`; so `x` is a unit at `σ⁻¹ w`
  have h := mem_sUnits.1 hx ⟨σ⁻¹ • w.val, w.val.isDiscreteValuationRing_pointwise_smul σ⁻¹⟩
    fun hu ↦ hw (smul_inv_smul σ u ▸ hT (σ⁻¹ • u) hu : u ∈ T)
  simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, AlgEquiv.smul_def] at h
  exact h

/-- The `S_L`-units `L_Sˣ` (with `S_L` the places of `L` over a finite set `S` of places of `K`) as
a `Gal(L/K)`-representation: `σ` acts as on `Lˣ`, which preserves `L_Sˣ` because `Gal(L/K)`
permutes the places over `S`, `(σ w)|_K = w|_K` (`smul_mem_sUnits`, `Place.comap_smul`). Pinned by
`coe_toMul_sUnitsRep_ρ_apply` (`rfl`). (NSW VIII §3: `𝒪_{K,S}ˣ`.) -/
-- blueprint: def:s-units-rep
def sUnitsRep [FiniteDimensional K L] (S : Finset (Place K)) : Rep ℤ Gal(L/K) :=
  letI : MulDistribMulAction Gal(L/K) (sUnits L {w : Place L | w.comap K ∈ S}) :=
    { smul := fun σ x ↦ ⟨σ • (x : Lˣ), smul_mem_sUnits (fun w (hw : w.comap K ∈ S) ↦
        ((Place.comap_smul σ w).symm ▸ hw : (σ • w).comap K ∈ S)) x.property⟩
      one_smul := fun x ↦ Subtype.ext (one_smul _ (x : Lˣ))
      mul_smul := fun σ τ x ↦ Subtype.ext (mul_smul σ τ (x : Lˣ))
      smul_mul := fun σ x y ↦ Subtype.ext (smul_mul' σ (x : Lˣ) y)
      smul_one := fun σ ↦ Subtype.ext (smul_one σ) }
  Rep.ofMulDistribMulAction Gal(L/K) (sUnits L {w : Place L | w.comap K ∈ S})

variable {K L} in
/-- `σ ∈ Gal(L/K)` acts on an `S_L`-unit `x` of `sUnitsRep K L S` as on `Lˣ`: `x ↦ σ • x`. -/
-- blueprint: def:s-units-rep
theorem coe_toMul_sUnitsRep_ρ_apply [FiniteDimensional K L] {S : Finset (Place K)}
    (σ : Gal(L/K)) (x : sUnitsRep K L S) :
    ((Additive.toMul ((sUnitsRep K L S).ρ σ x) : sUnits L {w : Place L | w.comap K ∈ S}) : Lˣ) =
      σ • ((Additive.toMul x : sUnits L {w : Place L | w.comap K ∈ S}) : Lˣ) :=
  rfl

/-- The logarithmic embedding `Lˣ → ℝ^T`, `x ↦ (log |x|_w)_{w ∈ T}` with the normalised absolute
values, for a finite set `T` of places of a global field `L`. It is a homomorphism: the normalised
absolute values are multiplicative with `|1|_w = 1` (`Place.normalizedAbs_mul`,
`Place.normalizedAbs_one`) and do not vanish on `Lˣ` (`Place.normalizedAbs_ne_zero`), and `log`
turns products of positive reals into sums. Pinned by `sUnitsLogEmbedding_apply` (`rfl`). (Proof
of NSW (8.1.1), not in NSW; generalises Mathlib's `NumberField.Units.logEmbedding`, and is defined
on all of `Lˣ` rather than on the `T`-units only.) -/
-- blueprint: thm:s-units-log-lattice
def sUnitsLogEmbedding [IsGlobalField L] (T : Finset (Place L)) : Additive Lˣ →+ (T → ℝ) where
  toFun x w :=
    Real.log ((w : Place L).normalizedAbs (algebraMap L (w : Place L).completion (x.toMul : L)))
  map_zero' := by
    funext w
    simp only [toMul_zero, Units.val_one, map_one, Place.normalizedAbs_one, NNReal.coe_one,
      Real.log_one, Pi.zero_apply]
  map_add' x y := by
    funext w
    simp only [toMul_add, Units.val_mul, map_mul, Place.normalizedAbs_mul, NNReal.coe_mul,
      Pi.add_apply]
    exact Real.log_mul
      (NNReal.coe_ne_zero.2 (Place.normalizedAbs_ne_zero _ ((map_ne_zero _).2 x.toMul.ne_zero)))
      (NNReal.coe_ne_zero.2 (Place.normalizedAbs_ne_zero _ ((map_ne_zero _).2 y.toMul.ne_zero)))

variable {L} in
/-- The components of the log embedding: `λ(x)_w = log |x|_w`. -/
-- blueprint: thm:s-units-log-lattice
@[simp]
theorem sUnitsLogEmbedding_apply [IsGlobalField L] (T : Finset (Place L)) (x : Additive Lˣ)
    (w : T) :
    sUnitsLogEmbedding L T x w =
      Real.log ((w : Place L).normalizedAbs
        (algebraMap L (w : Place L).completion (x.toMul : L))) :=
  rfl

variable {L} in
/-- **Bounded `T`-units are finitely many**: for a finite nonempty set `T ⊇ S_∞` of places of a
global field `L` and `r : ℝ`, only finitely many `T`-units `x` have `|log |x|_w| ≤ r` at every
`w ∈ T`. The principal idèle of such an `x` is a `T`-idèle
(`IdeleGroup.unitEmbedding_mem_sIdeles_iff`), so `|x|_w ≤ e^r` on `T` and `|x|_w = 1` outside `T`
(`IdeleGroup.normalizedAbs_le_of_abs_log_le`): `x` lies in a compact set of adèles
(`AdeleRing.isCompact_setOf_forall_normalizedAbs_le`), which contains only finitely many elements of
`L`, as `L` is discrete in `𝔸_L` (`AdeleRing.finite_setOf_algebraMap_mem`). (Proof of NSW (8.1.1),
not in NSW; the analogue of Mathlib's `NumberField.Units.unitLattice_inter_ball_finite`.) -/
-- blueprint: thm:s-units-log-lattice
theorem finite_setOf_mem_sUnits_norm_sUnitsLogEmbedding_le [IsGlobalField L]
    {T : Finset (Place L)} (hT₁ : infinitePlaces L ⊆ T) (hT₂ : T.Nonempty) (r : ℝ) :
    {x : Lˣ | x ∈ sUnits L T ∧ ‖sUnitsLogEmbedding L T (Additive.ofMul x)‖ ≤ r}.Finite := by
  classical
  obtain ⟨w₀, -⟩ := hT₂
  have : Nonempty (Place L) := ⟨w₀⟩
  -- the compact set of adèles with `|a_w|_w ≤ e^r` on `T` and `|a_w|_w ≤ 1` outside `T`
  let c : Place L → ℝ := fun w ↦ if w ∈ T then Real.exp r else 1
  have hW := AdeleRing.isCompact_setOf_forall_normalizedAbs_le c
    (Filter.eventually_cofinite.2 (T.finite_toSet.subset fun w hw ↦ by
      by_contra hwT
      exact hw (ite_eq_right hwT).le))
  refine ((AdeleRing.finite_setOf_algebraMap_mem hW).preimage
    (f := fun x : Lˣ ↦ (x : L)) Units.val_injective.injOn).subset fun x hx ↦ ?_
  exact IdeleGroup.normalizedAbs_le_of_abs_log_le hT₁
    ((IdeleGroup.unitEmbedding_mem_sIdeles_iff L T x).2 hx.1)
    (fun w hw ↦ by
      have h := (norm_le_pi_norm (sUnitsLogEmbedding L T (Additive.ofMul x)) ⟨w, hw⟩).trans hx.2
      rwa [Real.norm_eq_abs] at h)
    (fun w hw ↦ (ite_eq_left hw).ge) (fun w hw ↦ (ite_eq_right hw).ge)

/-- **The `S`-unit lattice**: for a finite nonempty set `T ⊇ S_∞` of places of a global field `L`,
the log embedding has kernel the roots of unity on `L_Tˣ`, and maps `L_Tˣ` onto a discrete subgroup
spanning the trace-zero hyperplane `H = {f : ∑_w f(w) = 0}` (a full lattice in `H`). (Proof of NSW
(8.1.1), not in NSW; generalises Mathlib's `NumberField.Units.logEmbedding`.)

Only finitely many `T`-units `x` have `‖λ(x)‖ ≤ 1`
(`finite_setOf_mem_sUnits_norm_sUnitsLogEmbedding_le`). So the image `Λ = λ(L_Tˣ)` meets the unit
ball in finitely many points and is discrete; and if `λ(x) = 0`, all powers of `x` lie in that
finite set, so `x` has finite order, while conversely `λ` kills the elements of finite order, `ℝ^T`
being torsion-free. The image lies in `H` by the product formula: the principal idèle of `x` is a
`T`-idèle, so `∑_{w ∈ T} log |x|_w = log |x| = 0` (`IdeleGroup.sum_log_normalizedAbs`,
`IdeleGroup.absValue_unitEmbedding`). Finally, `λ` has torsion kernel on `L_Tˣ`, which has rank
`#T - 1` (the `S`-unit theorem, `rank_sUnits`), so `Λ` has rank `#T - 1`, and so has its real span,
`Λ` being discrete (`Real.finrank_eq_int_finrank_of_discrete`): a subspace of the proper subspace
`H` of `ℝ^T` of dimension `#T - 1 ≥ dim H`, hence `H`. -/
-- blueprint: thm:s-units-log-lattice
theorem isZLattice_sUnitsLogLattice [IsGlobalField L] (T : Finset (Place L))
    (hT₁ : infinitePlaces L ⊆ T) (hT₂ : T.Nonempty) :
    (∀ x ∈ sUnits L T, sUnitsLogEmbedding L T (Additive.ofMul x) = 0 ↔ IsOfFinOrder x) ∧
      (((sUnits L T).toAddSubgroup.map (sUnitsLogEmbedding L T) : Set (T → ℝ)) ⊆
        LinearMap.ker (∑ w : T, LinearMap.proj w : (T → ℝ) →ₗ[ℝ] ℝ)) ∧
      DiscreteTopology ((sUnits L T).toAddSubgroup.map (sUnitsLogEmbedding L T)) ∧
      Submodule.span ℝ (((sUnits L T).toAddSubgroup.map (sUnitsLogEmbedding L T) :
          Set (T → ℝ))) =
        LinearMap.ker (∑ w : T, LinearMap.proj w : (T → ℝ) →ₗ[ℝ] ℝ) := by
  classical
  -- the `T`-units `x` with `‖λ x‖ ≤ 1` are finitely many
  have hfin := finite_setOf_mem_sUnits_norm_sUnitsLogEmbedding_le hT₁ hT₂ 1
  set ℓ := sUnitsLogEmbedding L T
  set Λ := (sUnits L T).toAddSubgroup.map ℓ
  obtain ⟨w₀, hw₀⟩ := hT₂
  -- the kernel: the elements of finite order
  have hker (x : Lˣ) (hx : x ∈ sUnits L T) : ℓ (Additive.ofMul x) = 0 ↔ IsOfFinOrder x := by
    refine ⟨fun h ↦ finite_powers.1 (hfin.subset fun y hy ↦ ?_), fun h ↦ ?_⟩
    · -- the powers of `x` lie in the finite set
      obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hy
      refine ⟨pow_mem hx n, ?_⟩
      rw [ofMul_pow, map_nsmul, h, smul_zero, norm_zero]
      exact zero_le_one
    · -- `n • λ(x) = λ(xⁿ) = 0` with `n ≠ 0`
      obtain ⟨n, hn, hxn⟩ := h.exists_pow_eq_one
      have h0 : n • ℓ (Additive.ofMul x) = 0 := by
        rw [← map_nsmul, ← ofMul_pow, hxn, ofMul_one, map_zero]
      rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero, Nat.cast_eq_zero, or_iff_right hn.ne'] at h0
  -- the image lies in the trace-zero hyperplane: the product formula
  have hsub : (Λ : Set (T → ℝ)) ⊆
      LinearMap.ker (∑ w : T, LinearMap.proj w : (T → ℝ) →ₗ[ℝ] ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sum_apply]
    have h := IdeleGroup.sum_log_normalizedAbs hT₁
      ((IdeleGroup.unitEmbedding_mem_sIdeles_iff L T (Additive.toMul x)).2 hx)
    rw [IdeleGroup.absValue_unitEmbedding, Units.val_one, NNReal.coe_one, Real.log_one,
      ← Finset.sum_coe_sort T] at h
    exact h
  -- the image is discrete: it meets the unit ball in finitely many points
  have hdisc : DiscreteTopology Λ := by
    refine discreteTopology_of_isOpen_singleton_zero (isOpen_singleton_of_finite_mem_nhds 0
      (Metric.closedBall_mem_nhds 0 one_pos) ?_)
    refine ((hfin.image fun x ↦ ℓ (Additive.ofMul x)).preimage
      (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
    rintro ⟨y, hy⟩ hy1
    obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.1 hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy1
    exact ⟨Additive.toMul x, ⟨hx, hy1⟩, rfl⟩
  refine ⟨hker, hsub, hdisc, ?_⟩
  -- the image is the range of `φ = λ` on `L_Tˣ`, whose kernel is torsion
  let φ : Additive (sUnits L T) →+ (T → ℝ) := ℓ.comp (MonoidHom.toAdditive (sUnits L T).subtype)
  have hrange : LinearMap.range φ.toIntLinearMap = Λ.toIntSubmodule := by
    ext y
    rw [LinearMap.mem_range, ← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule, SetLike.mem_coe]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, rfl⟩
      exact AddSubgroup.mem_map.2 ⟨Additive.ofMul ((Additive.toMul x : sUnits L T) : Lˣ),
        (Additive.toMul x).property, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.1 hy
      exact ⟨Additive.ofMul ⟨Additive.toMul x, hx⟩, rfl⟩
  have hspan : Submodule.span ℤ (Λ : Set (T → ℝ)) = Λ.toIntSubmodule := by
    rw [← AddSubgroup.coe_toIntSubmodule, Submodule.span_eq]
  have : Module.Finite ℤ (Additive (sUnits L T)) :=
    Module.Finite.iff_addGroup_fg.2 (GroupFG.iff_add_fg.1 (sUnits_fg L T hT₁ ⟨w₀, hw₀⟩))
  have hkerφ : Module.finrank ℤ (LinearMap.ker φ.toIntLinearMap) = 0 := by
    refine Module.finrank_eq_zero_of_rank_eq_zero <| rank_eq_zero_iff.2 fun x ↦ ?_
    obtain ⟨n, hn, hxn⟩ := ((hker _ (Additive.toMul x.val).property).1
      (LinearMap.mem_ker.1 x.property)).exists_pow_eq_one
    have hxn' : (Additive.toMul x.val : sUnits L T) ^ n = 1 := Subtype.ext hxn
    refine ⟨n, by exact_mod_cast hn.ne', Subtype.ext ?_⟩
    rw [Submodule.coe_smul, natCast_zsmul, Submodule.coe_zero, ← ofMul_toMul x.val, ← ofMul_pow,
      hxn', ofMul_one]
  -- `Λ` has rank `#T - 1` (the `S`-unit theorem)
  have hrank : Module.finrank ℤ Λ.toIntSubmodule = T.card - 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker φ.toIntLinearMap
    rw [hkerφ, add_zero, rank_sUnits L T hT₁ ⟨w₀, hw₀⟩, hrange] at h
    exact h
  -- so its real span has dimension `#T - 1`, at least that of the proper subspace `H`
  have hdZ : DiscreteTopology (Submodule.span ℤ (Λ : Set (T → ℝ))) := by
    rw [hspan]
    exact hdisc
  have hdim := Real.finrank_eq_int_finrank_of_discrete hdZ
  rw [Set.finrank, Set.finrank, hspan, hrank] at hdim
  have hH : LinearMap.ker (∑ w : T, LinearMap.proj w : (T → ℝ) →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro h
    have h1 : (Pi.single ⟨w₀, hw₀⟩ 1 : T → ℝ) ∈
        LinearMap.ker (∑ w : T, LinearMap.proj w : (T → ℝ) →ₗ[ℝ] ℝ) := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, LinearMap.sum_apply] at h1
    simp only [LinearMap.proj_apply, Fintype.sum_pi_single'] at h1
    exact one_ne_zero h1
  have hlt := Submodule.finrank_lt hH
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hlt
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 hsub) ?_
  rw [hdim]
  omega

variable {K L} in
open scoped Pointwise in
/-- Finite places of `L` exchanged by `σ ∈ Gal(L/K)` have residue fields of the same cardinality:
`σ` restricts to a ring isomorphism `v ≃+* σ v` of their discrete valuation rings, hence of their
residue fields (`IsLocalRing.ResidueField.mapEquiv`). (NSW VIII §1, implicit: conjugate primes have
the same absolute norm.) -/
-- blueprint: thm:s-units-log-lattice
theorem FinitePlace.natCard_residueField_of_smul_eq {σ : Gal(L/K)} {v w : FinitePlace L}
    (h : σ • v.val = w.val) :
    Nat.card (IsLocalRing.ResidueField w.val) = Nat.card (IsLocalRing.ResidueField v.val) := by
  -- `σ` restricted to `v → w = σ v`, with inverse `σ⁻¹`
  let e : v.val ≃+* w.val :=
    { toFun := fun a ↦ ⟨σ • (a : L), h ▸ ValuationSubring.smul_mem_pointwise_smul σ _ _ a.property⟩
      invFun := fun b ↦ ⟨σ⁻¹ • (b : L),
        ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.1 (h.symm ▸ b.property)⟩
      left_inv := fun a ↦ Subtype.ext (inv_smul_smul σ (a : L))
      right_inv := fun b ↦ Subtype.ext (smul_inv_smul σ (b : L))
      map_mul' := fun a b ↦ Subtype.ext (smul_mul' σ (a : L) b)
      map_add' := fun a b ↦ Subtype.ext (smul_add σ (a : L) b) }
  exact (Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e).toEquiv).symm

variable {K L} in
open scoped Pointwise in
/-- `|σ x|_w = |x|_v` at finite places `w = σ v` of a global field `L`, for `σ ∈ Gal(L/K)` and
`x ∈ L`: the normalised absolute value is `q_v ^ (-v(x))`, `σ` carries the adic valuation of `w` to
that of `v` (`FinitePlace.valuation_apply_of_smul_eq`) and `q_w = q_v`
(`FinitePlace.natCard_residueField_of_smul_eq`). -/
-- blueprint: thm:s-units-log-lattice
theorem FinitePlace.normalizedAbs_algebraMap_of_smul_eq [IsGlobalField L] {σ : Gal(L/K)}
    {v w : FinitePlace L} (h : σ • v.val = w.val) (x : L) :
    w.normalizedAbs (algebraMap L w.completion (σ x)) =
      v.normalizedAbs (algebraMap L v.completion x) := by
  -- the valuations of `L_v`, `L_w` restrict to the adic valuations of `v`, `w` on `L`
  have hv : Valued.v (algebraMap L v.completion x) = v.toHeightOneSpectrum.valuation L x :=
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ x
  have hw : Valued.v (algebraMap L w.completion (σ x)) =
      w.toHeightOneSpectrum.valuation L (σ x) :=
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ (σ x)
  simp only [normalizedAbs, hv, hw, valuation_apply_of_smul_eq h,
    natCard_residueField_of_smul_eq h]

variable {K L} in
/-- The multiplicity `m_w` of an infinite place (`1` if `w` is real, `2` if it is complex) is
`Gal(L/K)`-invariant: `σ w` is real if and only if `w` is (`InfinitePlace.isReal_smul_iff`). -/
-- blueprint: thm:s-units-log-lattice
theorem _root_.NumberField.InfinitePlace.mult_smul (σ : Gal(L/K))
    (w : NumberField.InfinitePlace L) : (σ • w).mult = w.mult := by
  classical
  exact if_congr NumberField.InfinitePlace.isReal_smul_iff rfl rfl

variable {K L} in
/-- `‖σ x‖ = ‖x‖` in the completions at infinite places `w = σ v`, for `σ ∈ Gal(L/K)` and `x ∈ L`:
`‖x‖ = v(x)` in `L_v` (`AbsoluteValue.Completion.norm_algebraMap`) and `w(σ x) = v(x)`
(`InfinitePlace.apply_eq_of_smul_eq`). -/
-- blueprint: thm:s-units-log-lattice
theorem _root_.NumberField.InfinitePlace.nnNorm_algebraMap_completion_of_smul_eq
    {σ : Gal(L/K)} {v w : NumberField.InfinitePlace L} (h : σ • v = w) (x : L) :
    ‖algebraMap L w.Completion (σ x)‖₊ = ‖algebraMap L v.Completion x‖₊ :=
  NNReal.eq <| by
    rw [coe_nnNorm, coe_nnNorm, AbsoluteValue.Completion.norm_algebraMap,
      AbsoluteValue.Completion.norm_algebraMap]
    exact NumberField.InfinitePlace.apply_eq_of_smul_eq h x

variable {K L} in
/-- **`|σ x|_{σ v} = |x|_v`**: if `σ ∈ Gal(L/K)` carries the place `v` of the global field `L` to
`w`, then `|σ x|_w = |x|_v` for `x ∈ L`, with the normalised absolute values:
`FinitePlace.normalizedAbs_algebraMap_of_smul_eq` at finite places; at infinite places
`|x|_v = ‖x‖ ^ m_v` with `‖σ x‖_w = ‖x‖_v`
(`NumberField.InfinitePlace.nnNorm_algebraMap_completion_of_smul_eq`) and `m_w = m_v`
(`NumberField.InfinitePlace.mult_smul`). (NSW VIII §1, implicit: `Gal(L/K)` permutes the places of
`L` together with their normalised absolute values.) -/
-- blueprint: thm:s-units-log-lattice
theorem Place.normalizedAbs_algebraMap_of_smul_eq [IsGlobalField L] (σ : Gal(L/K)) :
    ∀ {v w : Place L}, σ • v = w → ∀ x : L,
      w.normalizedAbs (algebraMap L w.completion (σ x)) =
        v.normalizedAbs (algebraMap L v.completion x)
  | .inl _, .inl _, h, x =>
    FinitePlace.normalizedAbs_algebraMap_of_smul_eq (congrArg Subtype.val (Sum.inl.inj h)) x
  | .inr v, .inr _, h, x => by
    obtain rfl : σ • v = _ := Sum.inr.inj h
    exact congrArg₂ (· ^ ·)
      (NumberField.InfinitePlace.nnNorm_algebraMap_completion_of_smul_eq rfl x)
      (NumberField.InfinitePlace.mult_smul σ v)
  | .inl _, .inr _, h, _ => (Sum.inl_ne_inr h).elim
  | .inr _, .inl _, h, _ => (Sum.inr_ne_inl h).elim

/-- The log embedding is `Gal(L/K)`-equivariant for the permutation action on `ℝ^T`:
`log |σ x|_w = log |x|_{σ⁻¹ w}`, which is `|σ y|_{σ v} = |y|_v`
(`Place.normalizedAbs_algebraMap_of_smul_eq`) for `y = x` and `v = σ⁻¹ w`. (Proof of NSW (8.1.1),
not in NSW.) -/
-- blueprint: thm:s-units-log-lattice
theorem sUnitsLogEmbedding_smul [IsGlobalField L] [FiniteDimensional K L] (T : Finset (Place L))
    (σ : Gal(L/K)) (x : Lˣ) (w : T) (hw : σ⁻¹ • (w : Place L) ∈ T) :
    sUnitsLogEmbedding L T (Additive.ofMul (σ • x)) w =
      sUnitsLogEmbedding L T (Additive.ofMul x) ⟨σ⁻¹ • (w : Place L), hw⟩ :=
  congrArg (fun r : NNReal ↦ Real.log r)
    (Place.normalizedAbs_algebraMap_of_smul_eq σ (smul_inv_smul σ (w : Place L)) (x : L))

/-- The inclusion of a subrepresentation `W` of a `G`-module `A` followed by the projection onto
`A ⧸ W` is zero. (Not in NSW; standard. Upstream suggestion S55.) -/
-- blueprint: thm:herbrand-s-units
theorem _root_.Rep.subtype_comp_mkQ {k G : Type*} [CommRing k] [Monoid G] (A : Rep k G)
    (W : Submodule k A) (hW : ∀ g, W ≤ W.comap (A.ρ g)) : A.subtype W hW ≫ A.mkQ W hW = 0 := by
  ext x
  exact (Submodule.Quotient.mk_eq_zero W).2 x.property

/-- **`0 → W → A → A ⧸ W → 0` is short exact** for a subrepresentation `W` of a `G`-module `A`:
exactness, injectivity and surjectivity are those of the underlying modules (the `Rep` form of
Mathlib's `LinearMap.exact_subtype_mkQ`). (Not in NSW; standard. Upstream suggestion S55.) -/
-- blueprint: thm:herbrand-s-units
theorem _root_.Rep.shortExact_subtype_mkQ {k G : Type*} [CommRing k] [Monoid G] (A : Rep k G)
    (W : Submodule k A) (hW : ∀ g, W ≤ W.comap (A.ρ g)) :
    (ShortComplex.mk _ _ (A.subtype_comp_mkQ W hW)).ShortExact where
  exact := (forget₂ (Rep k G) (ModuleCat k)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 fun y hy ↦
      ⟨⟨y, (Submodule.Quotient.mk_eq_zero W).1 hy⟩, rfl⟩
  mono_f := (Rep.mono_iff_injective _).2 Subtype.val_injective
  epi_g := (Rep.epi_iff_surjective _).2 W.mkQ_surjective

/-- **Herbrand quotients of finite products**: for a finite family `(Aᵢ)` of `G`-modules (`G`
finite abelian) whose Herbrand quotients are defined, `h(G, ∏ᵢ Aᵢ)` is defined and equals
`∏ᵢ h(G, Aᵢ)`: in degrees `0` and `-1`, `Ĥⁿ(G, ∏ᵢ Aᵢ) ≅ ∏ᵢ Ĥⁿ(G, Aᵢ)` (CFT_clean's
`TateCohomology.tateCohomologyPiIso`). (NSW I §7, standard; not stated in NSW.) -/
-- blueprint: thm:herbrand-s-units
theorem _root_.groupCohomology.herbrandG_pi {G : Type} [CommGroup G] [Finite G] {ι : Type}
    [Fintype ι] (A : ι → Rep ℤ G) (hA : ∀ i, groupCohomology.HerbrandGDefined (A i)) :
    groupCohomology.HerbrandGDefined (∏ᶜ A) ∧
      groupCohomology.herbrandG (∏ᶜ A) = ∏ i, groupCohomology.herbrandG (A i) := by
  -- CFT_clean's Tate API binds `Fintype` through `Fintype.ofFinite`
  let : Fintype G := Fintype.ofFinite G
  have e (n : ℤ) : tateCohomology (∏ᶜ A) n ≃ ∀ i, tateCohomology (A i) n :=
    (TateCohomology.tateCohomologyPiIso A n ≪≫ ModuleCat.piIsoPi _).toLinearEquiv.toEquiv
  have := fun i ↦ (hA i).1
  have := fun i ↦ (hA i).2
  refine ⟨⟨Finite.of_equiv _ (e 0).symm, Finite.of_equiv _ (e (-1)).symm⟩, ?_⟩
  simp only [groupCohomology.herbrandG]
  rw [Nat.card_congr (e 0), Nat.card_congr (e (-1)), Nat.card_pi, Nat.card_pi, Nat.cast_prod,
    Nat.cast_prod, Finset.prod_div_distrib]

/-- **Herbrand quotients modulo finite submodules**: if `W` is a finite `G`-submodule of a
`G`-module `A` (`G` finite cyclic) and `h(G, A ⧸ W)` is defined, then `h(G, A)` is defined and
equals `h(G, A ⧸ W)`: `h` is multiplicative on `0 → W → A → A ⧸ W → 0`
(`groupCohomology.herbrandG_mul`, `Rep.shortExact_subtype_mkQ`) and `h(G, W) = 1`
(`groupCohomology.herbrandG_eq_one_of_finite`). (NSW I §7, standard; not stated in NSW.) -/
-- blueprint: thm:herbrand-s-units
theorem _root_.groupCohomology.herbrandG_quotient_of_finite {G : Type} [CommGroup G] [Finite G]
    [IsCyclic G] (A : Rep ℤ G) (W : Submodule ℤ A) (hW : ∀ g, W ≤ W.comap (A.ρ g)) [Finite W]
    (hQ : groupCohomology.HerbrandGDefined (A.quotient W hW)) :
    groupCohomology.HerbrandGDefined A ∧
      groupCohomology.herbrandG A = groupCohomology.herbrandG (A.quotient W hW) := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := G)
  have h := groupCohomology.herbrandG_mul (groupCohomology.chi0 σ hσ) σ hσ
    (groupCohomology.span_chi0 σ hσ) (A.shortExact_subtype_mkQ W hW)
    (Or.inr (Or.inr ⟨groupCohomology.herbrandGDefined_of_finite (A.subrepresentation W hW) σ hσ,
      hQ⟩))
  refine ⟨h.2.1, h.2.2.2.trans ?_⟩
  rw [groupCohomology.herbrandG_eq_one_of_finite (A.subrepresentation W hW) σ hσ, one_mul]

/-- **Herbrand quotients of products of two modules**: for `G`-modules `A`, `B` (`G` finite
cyclic) such that `h(G, B)` and `h(G, A × B)` are defined, `h(G, A)` is defined and
`h(G, A × B) = h(G, A) h(G, B)`: `h` is multiplicative (`groupCohomology.herbrandG_mul`) on the
split short exact sequence `0 → A → A × B → B → 0`. Here `A × B` is Mathlib's concrete biproduct
`(Rep.binaryBicone A B).pt`. (NSW I §7, standard; not stated in NSW.) -/
-- blueprint: thm:herbrand-s-units
theorem _root_.groupCohomology.herbrandG_prod {G : Type} [CommGroup G] [Finite G] [IsCyclic G]
    (A B : Rep ℤ G) (hB : groupCohomology.HerbrandGDefined B)
    (hAB : groupCohomology.HerbrandGDefined (Rep.binaryBicone A B).pt) :
    groupCohomology.HerbrandGDefined A ∧
      groupCohomology.herbrandG (Rep.binaryBicone A B).pt =
        groupCohomology.herbrandG A * groupCohomology.herbrandG B := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := G)
  have hS : (ShortComplex.mk _ _ (Rep.binaryBicone A B).inl_snd).ShortExact :=
    ShortComplex.Splitting.shortExact
      { r := (Rep.binaryBicone A B).fst
        s := (Rep.binaryBicone A B).inr
        f_r := (Rep.binaryBicone A B).inl_fst
        s_g := (Rep.binaryBicone A B).inr_snd
        id := by
          ext1
          unfold Rep.binaryBicone
          simp [Rep.add_hom] }
  have h := groupCohomology.herbrandG_mul (groupCohomology.chi0 σ hσ) σ hσ
    (groupCohomology.span_chi0 σ hσ) hS (Or.inr (Or.inl ⟨hAB, hB⟩))
  exact ⟨h.1, h.2.2.2⟩

variable {K L} in
/-- **The order of the decomposition group, at every place**: for `L / K` finite Galois and a
place `w ∣ v` of `L`, `#G_w = [L_w : K_v]`. Restriction `Gal(L_w/K_v) → Gal(L/K)` is injective
with image `G_w` (`Place.restrictGal_injective`, `Place.range_restrictGal`), and `L_w / K_v` is
Galois (`Place.isGalois_completion`), so `#Gal(L_w/K_v) = [L_w : K_v]`. (NSW VIII §1:
`G_𝔓(K|k) = G(K_𝔓|k_𝔭)`.) -/
-- blueprint: thm:herbrand-s-units
theorem Place.natCard_decompositionGroup [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (v : Place K) (w : Place L) [w.LiesOver v] :
    Nat.card (Place.decompositionGroup K w) = Module.finrank v.completion w.completion := by
  rw [← Place.range_restrictGal v w, ← IsGalois.card_aut_eq_finrank]
  exact (Nat.card_congr (MonoidHom.ofInjective (Place.restrictGal_injective v w)).toEquiv).symm

variable {K L} in
/-- **The Herbrand quotient of `Ind_{G_w}^G ℤ`**: for `L / K` cyclic, a place `v` of `K` and the
chosen `w = Place.over L v ∣ v`, the coinduced module `Coind_{G_w}^G ℤ` has Herbrand quotient
`n_v = [L_w : K_v]`: Shapiro (CFT_clean's `groupCohomology.herbrandG_coind`), `h(G_w, ℤ) = #G_w`
(local-cft's `groupCohomology.herbrandGDefined_trivial_int_and_herbrandG_eq_card`, `G_w` being
cyclic) and `#G_w = n_v` (`Place.natCard_decompositionGroup`). (Proof of NSW (8.1.1), not in
NSW.) -/
-- blueprint: thm:herbrand-s-units
theorem Place.herbrandG_coind_decompositionGroup [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] (v : Place K) :
    letI := IsCyclic.commGroup (α := Gal(L/K))
    groupCohomology.HerbrandGDefined
        (Rep.coind (Place.decompositionGroup K (Place.over L v)).subtype
          (Rep.trivial ℤ (Place.decompositionGroup K (Place.over L v)) ℤ)) ∧
      groupCohomology.herbrandG
          (Rep.coind (Place.decompositionGroup K (Place.over L v)).subtype
            (Rep.trivial ℤ (Place.decompositionGroup K (Place.over L v)) ℤ)) =
        Module.finrank v.completion (Place.over L v).completion := by
  let := IsCyclic.commGroup (α := Gal(L/K))
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Place.decompositionGroup K (Place.over L v))
  obtain ⟨h1, h2⟩ := groupCohomology.herbrandGDefined_trivial_int_and_herbrandG_eq_card σ hσ
  obtain ⟨h3, h4⟩ := groupCohomology.herbrandG_coind _ _ h1
  refine ⟨h3, h4.trans (h2.trans ?_)⟩
  rw [Place.natCard_decompositionGroup v]

variable {K L} in
/-- **The permutation lattice**: let `L / K` be cyclic, `S` a finite set of places of `K` and `T`
the places of `L` over `S`, with `Gal(L/K)` acting on `ℝ^T` by permutation,
`(σ f)(w) = f(σ⁻¹ w)` (`hρ`). The permutation lattice `ℤ^T = ⊕_{v ∈ S} Ind_{G_w}^G ℤ` is a
`G`-stable full lattice in `ℝ^T` with Herbrand quotient `∏_{v ∈ S} n_v`, `n_v = [L_w : K_v]` for
`w = Place.over L v`.

In Lean the lattice is the product `B = ∏_{v ∈ S} Coind_{G_{w_v}}^G ℤ`, with
`h(B) = ∏_{v ∈ S} n_v` (`groupCohomology.herbrandG_pi`, `Place.herbrandG_coind_decompositionGroup`),
embedded in `ℝ^T` by `x ↦ (x_{w|_K}(τ_w⁻¹))_{w ∈ T}`, where `τ_w • w_{w|_K} = w`
(`Place.exists_smul_eq_of_comap_eq`). The elements of `Coind_{G_{w_v}}^G ℤ` are the left
`G_{w_v}`-invariant functions on `G`, so this map is equivariant, injective, and onto `ℤ^T`
(`x_v(σ) = f(σ⁻¹ w_v)` for `f ∈ ℤ^T`); `ℤ^T` is discrete and spans `ℝ^T`. (Proof of NSW
(8.1.1), not in NSW.) -/
-- blueprint: thm:herbrand-s-units
theorem exists_isZLattice_herbrandG_eq_prod [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] (S : Finset (Place K)) {T : Finset (Place L)}
    (hT : ∀ w, w ∈ T ↔ w.comap K ∈ S) (ρ : Representation ℝ Gal(L/K) (T → ℝ))
    (hρ : ∀ (σ : Gal(L/K)) (f : T → ℝ) (w w' : T), σ • (w' : Place L) = w → ρ σ f w = f w') :
    letI := IsCyclic.commGroup (α := Gal(L/K))
    ∃ (B : Rep ℤ Gal(L/K)) (j : B →ₗ[ℤ] (T → ℝ)), Function.Injective j ∧
      (∀ σ x, j (B.ρ σ x) = ρ σ (j x)) ∧ DiscreteTopology (LinearMap.range j) ∧
      Submodule.span ℝ (LinearMap.range j : Set (T → ℝ)) = ⊤ ∧
      groupCohomology.HerbrandGDefined B ∧
      groupCohomology.herbrandG B =
        ∏ v ∈ S, (Module.finrank v.completion (Place.over L v).completion : ℚ) := by
  let := IsCyclic.commGroup (α := Gal(L/K))
  classical
  have hsmul (σ : Gal(L/K)) (w : Place L) (hw : w ∈ T) : σ • w ∈ T :=
    (hT _).2 ((Place.comap_smul σ w).symm ▸ (hT w).1 hw)
  -- for every place `w ∈ T`, an element `τ_w` with `τ_w • w_v = w`, `w_v = over L (w|_K)`
  have hτ (w : Place L) : ∃ τ : Gal(L/K), τ • Place.over L (w.comap K) = w :=
    Place.exists_smul_eq_of_comap_eq _ _ (Place.liesOver_over (L := L) (w.comap K)).comap_eq
  choose τ hτ using hτ
  have hτinv (w : Place L) : (τ w)⁻¹ • w = Place.over L (w.comap K) := by
    rw [inv_smul_eq_iff, hτ]
  -- the lattice `∏_{v ∈ S} Coind_{G_{w_v}}^G ℤ` and its embedding `j`
  let F (v : S) : Rep ℤ Gal(L/K) :=
    Rep.coind (Place.decompositionGroup K (Place.over L v.val)).subtype
      (Rep.trivial ℤ (Place.decompositionGroup K (Place.over L v.val)) ℤ)
  let vw (w : T) : S := ⟨(w : Place L).comap K, (hT _).1 w.property⟩
  let j : (∏ᶜ F : Rep ℤ Gal(L/K)) →ₗ[ℤ] (T → ℝ) := LinearMap.pi fun w ↦
    (Int.castAddHom ℝ).toIntLinearMap ∘ₗ LinearMap.proj (τ w)⁻¹ ∘ₗ Submodule.subtype _ ∘ₗ
      (Limits.Pi.π F (vw w)).hom.toLinearMap
  have hj (x : (∏ᶜ F : Rep ℤ Gal(L/K))) (w : T) :
      j x w = (((Limits.Pi.π F (vw w)).hom x).val (τ w)⁻¹ : ℝ) := rfl
  -- the elements of `F v` are the left `G_{w_v}`-invariant functions on `G`
  have hinv (v : S) (f : F v) {h : Gal(L/K)} (hh : h • Place.over L v.val = Place.over L v.val)
      (σ : Gal(L/K)) : f.val (h * σ) = f.val σ :=
    f.property ⟨h, hh⟩ σ
  -- `j` is equivariant: `x(τ_w⁻¹ σ) = x(τ_{σ⁻¹ w}⁻¹)` as `τ_w⁻¹ σ τ_{σ⁻¹ w} ∈ G_{w_v}`
  have hjsmul (g : Gal(L/K)) (x : (∏ᶜ F : Rep ℤ Gal(L/K))) :
      j ((∏ᶜ F : Rep ℤ Gal(L/K)).ρ g x) = ρ g (j x) := by
    funext w
    rw [hj, hρ g (j x) w ⟨g⁻¹ • (w : Place L), hsmul _ _ w.property⟩ (smul_inv_smul g _), hj,
      Rep.hom_comm_apply]
    have hv : vw ⟨g⁻¹ • (w : Place L), hsmul _ _ w.property⟩ = vw w :=
      Subtype.ext (Place.comap_smul _ _)
    rw [hv]
    congr 1
    set u := g⁻¹ • (w : Place L)
    have hu : τ u • Place.over L ((w : Place L).comap K) = u := by
      have h := hτ u
      rwa [Place.comap_smul] at h
    have hh : ((τ w)⁻¹ * g * τ u) • Place.over L ((w : Place L).comap K) =
        Place.over L ((w : Place L).comap K) := by
      rw [mul_smul, mul_smul, hu, smul_inv_smul, hτinv]
    have h := hinv (vw w) ((Limits.Pi.π F (vw w)).hom x) hh (τ u)⁻¹
    rw [mul_inv_cancel_right] at h
    exact h
  -- the elements of `∏ᶜ F` are the families `(x_v)_{v ∈ S}`
  have : Limits.PreservesLimitsOfShape (Discrete S) (forget (Rep ℤ Gal(L/K))) :=
    inferInstanceAs (Limits.PreservesLimitsOfShape (Discrete S)
      (forget₂ (Rep ℤ Gal(L/K)) (ModuleCat ℤ) ⋙ forget (ModuleCat ℤ)))
  let e := Limits.Concrete.productEquiv F
  have he (x : (∏ᶜ F : Rep ℤ Gal(L/K))) (v : S) : e x v = (Limits.Pi.π F v).hom x :=
    Limits.Concrete.productEquiv_apply_apply F x v
  have hover (v : S) (σ : Gal(L/K)) : σ • Place.over L v.val ∈ T :=
    hsmul _ _ ((hT _).2 (by rw [(Place.liesOver_over (L := L) v.val).comap_eq]; exact v.property))
  have hvw (v : S) (σ : Gal(L/K)) : vw ⟨σ • Place.over L v.val, hover v σ⟩ = v :=
    Subtype.ext ((Place.comap_smul _ _).trans (Place.liesOver_over (L := L) v.val).comap_eq)
  -- `j` is injective: `x_v(σ) = x_v(τ_w⁻¹)` for `w = σ⁻¹ w_v`
  have hjinj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun x hx ↦ e.injective ?_
    funext v
    rw [he, he, map_zero]
    refine Subtype.ext (funext fun σ ↦ ?_)
    set w : T := ⟨σ⁻¹ • Place.over L v.val, hover v σ⁻¹⟩
    have h0 := congrFun hx w
    rw [hj, hvw, Pi.zero_apply, Int.cast_eq_zero] at h0
    have hh : (σ * τ w) • Place.over L v.val = Place.over L v.val := by
      have h := hτ w
      rw [show Place.comap K (w : Place L) = v.val from congrArg Subtype.val (hvw v σ⁻¹)] at h
      rw [mul_smul, h, smul_inv_smul]
    have h := hinv v ((Limits.Pi.π F v).hom x) hh (τ w)⁻¹
    rw [mul_inv_cancel_right] at h
    rw [h, h0]
    rfl
  -- `j` maps onto `ℤ^T`: `f = j x` for `x_v(σ) = f(σ⁻¹ w_v)`
  have hjsurj (f : T → ℤ) : ∃ x, j x = fun w ↦ (f w : ℝ) := by
    let y (v : S) : F v := ⟨fun σ ↦ f ⟨σ⁻¹ • Place.over L v.val, hover v σ⁻¹⟩, fun h σ ↦ by
      have hσ : ((h : Gal(L/K)) * σ)⁻¹ • Place.over L v.val = σ⁻¹ • Place.over L v.val := by
        rw [mul_inv_rev, mul_smul, inv_smul_eq_iff.2 h.property.symm]
      exact congrArg f (Subtype.ext hσ)⟩
    refine ⟨e.symm y, funext fun w ↦ ?_⟩
    rw [hj, ← he, e.apply_symm_apply]
    have hw : (τ w)⁻¹⁻¹ • Place.over L ((w : Place L).comap K) = w := by
      rw [inv_inv, hτ]
    exact congrArg (fun n : ℤ ↦ (n : ℝ)) (congrArg f (Subtype.ext hw))
  -- the image of `j` is discrete (it consists of integral vectors) and spans `ℝ^T`
  have hjdisc : DiscreteTopology (LinearMap.range j) := by
    refine discreteTopology_of_isOpen_singleton_zero ?_
    have h : ({0} : Set (LinearMap.range j)) = Subtype.val ⁻¹' Metric.ball 0 1 := by
      ext ⟨_, x, rfl⟩
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
      refine ⟨fun h ↦ ?_, fun h ↦ Subtype.ext (funext fun w ↦ ?_)⟩
      · rw [show j x = 0 from congrArg Subtype.val h, norm_zero]
        exact one_pos
      have hw := (norm_le_pi_norm (j x) w).trans_lt h
      rw [hj, Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt,
        Int.abs_lt_one_iff] at hw
      refine (hj x w).trans ?_
      rw [hw]
      exact Int.cast_zero
    rw [h]
    exact Metric.isOpen_ball.preimage continuous_subtypeVal
  have hjspan : Submodule.span ℝ (LinearMap.range j : Set (T → ℝ)) = ⊤ := by
    refine eq_top_iff.2 ((Pi.basisFun ℝ T).span_eq.symm.le.trans (Submodule.span_mono ?_))
    rintro _ ⟨w, rfl⟩
    obtain ⟨x, hx⟩ := hjsurj (Pi.single w 1)
    refine ⟨x, hx.trans (funext fun w' ↦ ?_)⟩
    by_cases hw : w' = w
    · subst hw
      simp
    · simp [hw]
  -- `h(∏ᶜ F) = ∏_{v ∈ S} n_v`
  have hF := groupCohomology.herbrandG_pi F fun v ↦
    (Place.herbrandG_coind_decompositionGroup v.val).1
  refine ⟨∏ᶜ F, j, hjinj, hjsmul, hjdisc, hjspan, hF.1, ?_⟩
  rw [hF.2, ← Finset.prod_coe_sort S]
  exact Finset.prod_congr rfl fun v _ ↦ (Place.herbrandG_coind_decompositionGroup v.val).2

variable {K L} in
/-- **The `S`-unit lattice**: let `L / K` be cyclic, `S ⊇ S_∞` a finite nonempty set of places of
`K` and `T` the places of `L` over `S`, with `Gal(L/K)` acting on `ℝ^T` by permutation,
`(σ f)(w) = f(σ⁻¹ w)` (`hρ`). Then `λ(L_Sˣ) + ℤ(1, …, 1)` is a `G`-stable full lattice in `ℝ^T`
(`λ` the log embedding, `sUnitsLogEmbedding`), with Herbrand quotient `h(G, L_Sˣ) · n` if defined.

In Lean the lattice is the image of `φ : L_Sˣ × ℤ → ℝ^T`, `(a, k) ↦ λ(a) + k(1, …, 1)`, which is
equivariant (`sUnitsLogEmbedding_smul`), presented as the quotient `Q` of `L_Sˣ × ℤ` by the kernel
of `φ`. Summing the coordinates, `λ(a) + k(1, …, 1)` has coordinate sum `k #T`, as `λ(a)` lies in
the trace-zero hyperplane `H` (`isZLattice_sUnitsLogLattice`, the product formula). So `ker φ`
consists of the `(a, 0)` with `λ(a) = 0`, finitely many
(`finite_setOf_mem_sUnits_norm_sUnitsLogEmbedding_le`); the image is discrete, since
`‖λ(a) + k(1, …, 1)‖ ≤ 1` forces `|k| ≤ 1` and `‖λ(a)‖ ≤ 2`; and it spans `ℝ^T`, as `λ(L_Sˣ)` spans
`H` and `(1, …, 1) ∉ H`. Finally `h(L_Sˣ × ℤ) = h(Q)`
(`groupCohomology.herbrandG_quotient_of_finite`) and `h(L_Sˣ × ℤ) = h(L_Sˣ) h(ℤ)`
(`groupCohomology.herbrandG_prod`) with `h(G, ℤ) = #G = n` (local-cft's
`groupCohomology.herbrandGDefined_trivial_int_and_herbrandG_eq_card`). (Proof of NSW (8.1.1), not
in NSW.) -/
-- blueprint: thm:herbrand-s-units
theorem exists_isZLattice_herbrandG_sUnitsRep_mul [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : S.Nonempty) {T : Finset (Place L)} (hT : ∀ w, w ∈ T ↔ w.comap K ∈ S)
    (ρ : Representation ℝ Gal(L/K) (T → ℝ))
    (hρ : ∀ (σ : Gal(L/K)) (f : T → ℝ) (w w' : T), σ • (w' : Place L) = w → ρ σ f w = f w') :
    letI := IsCyclic.commGroup (α := Gal(L/K))
    ∃ (Q : Rep ℤ Gal(L/K)) (i : Q →ₗ[ℤ] (T → ℝ)), Function.Injective i ∧
      (∀ σ q, i (Q.ρ σ q) = ρ σ (i q)) ∧ DiscreteTopology (LinearMap.range i) ∧
      Submodule.span ℝ (LinearMap.range i : Set (T → ℝ)) = ⊤ ∧
      (groupCohomology.HerbrandGDefined Q →
        groupCohomology.HerbrandGDefined (sUnitsRep K L S) ∧
          groupCohomology.herbrandG (sUnitsRep K L S) * Module.finrank K L =
            groupCohomology.herbrandG Q) := by
  let := IsCyclic.commGroup (α := Gal(L/K))
  classical
  have hTset : (T : Set (Place L)) = {w | w.comap K ∈ S} := Set.ext hT
  have hT₁ : infinitePlaces L ⊆ T := by
    rintro _ ⟨w, rfl⟩
    exact (hT _).2 (hS₁ ⟨_, rfl⟩)
  obtain ⟨v₀, hv₀⟩ := hS₂
  have hT₂ : T.Nonempty :=
    ⟨Place.over L v₀, (hT _).2 (by rw [(Place.liesOver_over (L := L) v₀).comap_eq]; exact hv₀)⟩
  have hsmul (σ : Gal(L/K)) (w : Place L) (hw : w ∈ T) : σ • w ∈ T :=
    (hT _).2 ((Place.comap_smul σ w).symm ▸ (hT w).1 hw)
  have hρ' (σ : Gal(L/K)) (f : T → ℝ) (w : T) :
      ρ σ f w = f ⟨σ⁻¹ • (w : Place L), hsmul _ _ w.property⟩ :=
    hρ σ f w _ (smul_inv_smul σ _)
  -- the log embedding `ℓ` of the `S_L`-units: equivariant, into the trace-zero hyperplane, with
  -- finitely many points in bounded sets
  set A := sUnitsRep K L S
  let ℓ : Additive (sUnits L {w : Place L | w.comap K ∈ S}) →+ (T → ℝ) :=
    (sUnitsLogEmbedding L T).comp (MonoidHom.toAdditive (sUnits L {w | w.comap K ∈ S}).subtype)
  obtain ⟨-, hsub, -, hspan⟩ := isZLattice_sUnitsLogLattice L T hT₁ hT₂
  have hmemT (x : Lˣ) :
      x ∈ sUnits L (T : Set (Place L)) ↔ x ∈ sUnits L {w | w.comap K ∈ S} := by
    rw [hTset]
  have hℓsum (a : Additive (sUnits L {w : Place L | w.comap K ∈ S})) : ∑ w : T, ℓ a w = 0 := by
    have h := hsub ⟨Additive.ofMul ((Additive.toMul a : sUnits L _) : Lˣ),
      (hmemT _).2 (Additive.toMul a).property, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.coe_proj, Function.eval] at h
    exact h
  have hℓfin (r : ℝ) : {a | ‖ℓ a‖ ≤ r}.Finite := by
    refine ((finite_setOf_mem_sUnits_norm_sUnitsLogEmbedding_le hT₁ hT₂ r).preimage
      (f := fun a : Additive (sUnits L {w : Place L | w.comap K ∈ S}) ↦
        ((Additive.toMul a : sUnits L _) : Lˣ))
      (Subtype.val_injective.comp Additive.toMul.injective).injOn).subset fun a ha ↦ ?_
    exact ⟨(hmemT _).2 (Additive.toMul a).property, ha⟩
  have hℓsmul (σ : Gal(L/K)) (a : A) : ℓ (A.ρ σ a) = ρ σ (ℓ a) := by
    funext w
    rw [hρ']
    exact sUnitsLogEmbedding_smul K L T σ _ w (hsmul _ _ w.property)
  -- `φ : L_Sˣ × ℤ → ℝ^T`, `(a, k) ↦ λ(a) + k(1, …, 1)`
  set B := Rep.trivial ℤ Gal(L/K) ℤ
  set R := (Rep.binaryBicone A B).pt
  let one : T → ℝ := fun _ ↦ 1
  let φ := ℓ.toIntLinearMap ∘ₗ (Rep.binaryBicone A B).fst.hom.toLinearMap +
    (zmultiplesHom (T → ℝ) one).toIntLinearMap ∘ₗ (Rep.binaryBicone A B).snd.hom.toLinearMap
  have hφ (x : R) : φ x = ℓ x.1 + x.2 • one := rfl
  have hφsmul (σ : Gal(L/K)) (x : R) : φ (R.ρ σ x) = ρ σ (φ x) := by
    rw [hφ, hφ, map_add, map_zsmul]
    refine congrArg₂ (· + ·) (hℓsmul σ x.1) (congrArg (x.2 • ·) (funext fun w ↦ ?_))
    rw [hρ']
  -- the coordinate sum of `φ(a, k)` is `k #T`
  have hsumφ (x : R) : ∑ w : T, φ x w = x.2 * T.card := by
    have h1 (w : T) : φ x w = ℓ x.1 w + x.2 := by
      rw [hφ, Pi.add_apply, Pi.smul_apply]
      exact congrArg (ℓ x.1 w + ·) ((zsmul_eq_mul (1 : ℝ) x.2).trans (mul_one _))
    rw [Finset.sum_congr rfl fun w _ ↦ h1 w, Finset.sum_add_distrib, hℓsum x.1, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
  have hcard : (0 : ℝ) < T.card := Nat.cast_pos.2 hT₂.card_pos
  -- `φ` has finite kernel: `λ(a) + k(1, …, 1) = 0` forces `k = 0`, then `λ(a) = 0`
  set W := LinearMap.ker φ
  have hW (σ : Gal(L/K)) : W ≤ W.comap (R.ρ σ) := fun x hx ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker, hφsmul, LinearMap.mem_ker.1 hx, map_zero]
  have hWfin : (W : Set R).Finite := by
    refine ((hℓfin 0).image fun a ↦ (show R from (a, 0))).subset fun x hx ↦ ?_
    have hx0 : φ x = 0 := hx
    have hk : x.2 = 0 := by
      have h := hsumφ x
      rw [hx0] at h
      simpa [hcard.ne'] using h.symm
    have hℓ0 : ℓ x.1 = 0 := by
      rw [hφ, hk, zero_smul, add_zero] at hx0
      exact hx0
    exact ⟨x.1, show ‖ℓ x.1‖ ≤ 0 by rw [hℓ0, norm_zero], Prod.ext rfl hk.symm⟩
  have : Finite W := hWfin.to_subtype
  -- the image of `φ` is discrete: if `‖λ(a) + k(1, …, 1)‖ ≤ 1`, then `|k| ≤ 1` and `‖λ(a)‖ ≤ 2`
  have hdisc : DiscreteTopology (LinearMap.range φ) := by
    refine discreteTopology_of_isOpen_singleton_zero (isOpen_singleton_of_finite_mem_nhds 0
      (Metric.closedBall_mem_nhds 0 one_pos) ?_)
    refine ((((hℓfin 2).prod (Set.finite_Icc (-1 : ℤ) 1)).image
      fun p ↦ φ (show R from p)).preimage (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
    rintro ⟨_, x, rfl⟩ hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    replace hy : ‖φ x‖ ≤ 1 := hy
    have h1 : |(x.2 : ℝ)| * T.card ≤ T.card := by
      calc |(x.2 : ℝ)| * T.card = |∑ w : T, φ x w| := by rw [hsumφ, abs_mul, Nat.abs_cast]
        _ ≤ ∑ w : T, |φ x w| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w : T, (1 : ℝ) := Finset.sum_le_sum fun w _ ↦ by
            rw [← Real.norm_eq_abs]
            exact (norm_le_pi_norm (φ x) w).trans hy
        _ = T.card := by simp
    have hk : |(x.2 : ℝ)| ≤ 1 := (mul_le_iff_le_one_left hcard).1 h1
    have hℓ2 : ‖ℓ x.1‖ ≤ 2 := by
      have h : ℓ x.1 = φ x - x.2 • one := by
        rw [hφ]
        abel
      have h' : ‖x.2 • one‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun w ↦ by
        rw [Pi.smul_apply, Real.norm_eq_abs]
        exact (congrArg abs ((zsmul_eq_mul (1 : ℝ) x.2).trans (mul_one _))).trans_le hk
      rw [h]
      linarith [norm_sub_le (φ x) (x.2 • one)]
    refine ⟨x, ⟨hℓ2, ?_, ?_⟩, rfl⟩
    · exact_mod_cast (abs_le.1 hk).1
    · exact_mod_cast (abs_le.1 hk).2
  -- the image of `φ` spans `ℝ^T`: it contains `λ(L_Tˣ)`, which spans the trace-zero hyperplane
  -- `H`, and `(1, …, 1) ∉ H`
  have hspanφ : Submodule.span ℝ (LinearMap.range φ : Set (T → ℝ)) = ⊤ := by
    have hH : LinearMap.ker (∑ w : T, LinearMap.proj w : (T → ℝ) →ₗ[ℝ] ℝ) ≤
        Submodule.span ℝ (LinearMap.range φ : Set (T → ℝ)) := by
      rw [← hspan]
      refine Submodule.span_mono ?_
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨show R from (Additive.ofMul ⟨Additive.toMul x, (hmemT _).1 hx⟩, 0), ?_⟩
      rw [hφ, zero_smul, add_zero]
      rfl
    have h1 : one ∈ Submodule.span ℝ (LinearMap.range φ : Set (T → ℝ)) :=
      Submodule.subset_span ⟨show R from (0, 1),
        (congrArg (· + (1 : ℤ) • one) ℓ.map_zero).trans ((zero_add _).trans (one_smul ℤ one))⟩
    refine eq_top_iff.2 fun f _ ↦ ?_
    set c : ℝ := (∑ w : T, f w) / T.card
    have hf : f - c • one ∈ LinearMap.ker (∑ w : T, LinearMap.proj w : (T → ℝ) →ₗ[ℝ] ℝ) := by
      simp only [LinearMap.mem_ker, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_proj,
        Function.eval, Pi.sub_apply, Pi.smul_apply, one, smul_eq_mul, mul_one,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, c]
      field_simp
      ring
    simpa using add_mem (hH hf) (Submodule.smul_mem _ c h1)
  -- the quotient `Q = (L_Sˣ × ℤ) ⧸ ker φ` embeds into `ℝ^T` with image the image of `φ`
  set Q := R.quotient W hW
  let φ' := W.liftQ φ le_rfl
  have hφ'inj : Function.Injective φ' :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  have hφ'smul (σ : Gal(L/K)) (q : Q) : φ' (Q.ρ σ q) = ρ σ (φ' q) := by
    induction q using Submodule.Quotient.induction_on with
    | H x => exact hφsmul σ x
  have hrange : LinearMap.range φ' = LinearMap.range φ := Submodule.range_liftQ _ _ _
  refine ⟨Q, φ', hφ'inj, hφ'smul, hrange ▸ hdisc, hrange ▸ hspanφ, fun hQ ↦ ?_⟩
  -- `h(L_Sˣ × ℤ) = h(Q)` (`ker φ` is finite) and `h(L_Sˣ × ℤ) = h(L_Sˣ) h(ℤ)`, `h(G, ℤ) = n`
  obtain ⟨hR, hRQ⟩ := groupCohomology.herbrandG_quotient_of_finite R W hW hQ
  obtain ⟨σ₀, hσ₀⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  obtain ⟨hB, hBn⟩ := groupCohomology.herbrandGDefined_trivial_int_and_herbrandG_eq_card σ₀ hσ₀
  obtain ⟨hA, hAB⟩ := groupCohomology.herbrandG_prod A B hB hR
  refine ⟨hA, ?_⟩
  rw [← IsGalois.card_aut_eq_finrank, ← hBn, ← hAB, hRQ]

/-- **Herbrand quotient of the `S`-units**: for `L / K` cyclic of degree `n` and `S ⊇ S_∞` finite
and nonempty, `h(G, L_Sˣ) = (∏_{v ∈ S} n_v) / n`. (Proof of NSW (8.1.1), not in NSW; hard node 3.)

`Gal(L/K)` permutes the finite set `T = S_L` of places over `S`, hence acts on `ℝ^T`. Up to the
finite group of roots of unity, `L_Sˣ` is a full lattice in the trace-zero hyperplane `H`, so
`λ(L_Sˣ) + ℤ(1, …, 1)` is a full lattice in `ℝ^T = H ⊕ ℝ(1, …, 1)`, with Herbrand quotient
`h(G, L_Sˣ) · n` (`exists_isZLattice_herbrandG_sUnitsRep_mul`); and so is the permutation
lattice `ℤ^T = ⊕_{v ∈ S} Ind_{G_w}^G ℤ`, with Herbrand quotient `∏_{v ∈ S} n_v`
(`exists_isZLattice_herbrandG_eq_prod`). Two `G`-stable full lattices in the same real
representation have the same Herbrand quotient (CFT_clean's
`groupCohomology.herbrandG_eq_of_isZLattice`). -/
-- blueprint: thm:herbrand-s-units
theorem herbrandG_sUnitsRep [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : S.Nonempty) :
    letI := IsCyclic.commGroup (α := Gal(L/K))
    groupCohomology.HerbrandGDefined (sUnitsRep K L S) ∧
      groupCohomology.herbrandG (sUnitsRep K L S) =
        (∏ v ∈ S, (Module.finrank v.completion (Place.over L v).completion : ℚ)) /
          Module.finrank K L := by
  let := IsCyclic.commGroup (α := Gal(L/K))
  -- the finite set `T = S_L` of places of `L` over `S`
  have hTfin : {w : Place L | w.comap K ∈ S}.Finite :=
    (S.finite_toSet.biUnion fun v _ ↦ Place.finite_comap_eq (L := L) v).subset
      fun w hw ↦ Set.mem_biUnion hw rfl
  set T : Finset (Place L) := hTfin.toFinset
  have hT (w : Place L) : w ∈ T ↔ w.comap K ∈ S := hTfin.mem_toFinset
  have hsmul (σ : Gal(L/K)) (w : Place L) (hw : w ∈ T) : σ • w ∈ T :=
    (hT _).2 ((Place.comap_smul σ w).symm ▸ (hT w).1 hw)
  -- `Gal(L/K)` permutes `T`, hence acts on `ℝ^T` by `(σ f)(w) = f(σ⁻¹ w)`
  let ρ : Representation ℝ Gal(L/K) (T → ℝ) :=
    { toFun := fun σ ↦ LinearMap.funLeft ℝ ℝ fun w : T ↦
        ⟨σ⁻¹ • (w : Place L), hsmul _ _ w.property⟩
      map_one' := by
        ext f w
        simp
      map_mul' := fun σ τ ↦ by
        ext f w
        simp [mul_smul] }
  have hρ (σ : Gal(L/K)) (f : T → ℝ) (w w' : T) (h : σ • (w' : Place L) = w) :
      ρ σ f w = f w' :=
    congrArg f (Subtype.ext (inv_smul_eq_iff.2 h.symm))
  -- the two lattices in `ℝ^T` have the same Herbrand quotient
  obtain ⟨Q, i, hi, hiρ, hid, his, hQ⟩ :=
    exists_isZLattice_herbrandG_sUnitsRep_mul S hS₁ hS₂ hT ρ hρ
  obtain ⟨B, j, hj, hjρ, hjd, hjs, -, hB⟩ := exists_isZLattice_herbrandG_eq_prod S hT ρ hρ
  have key := @groupCohomology.herbrandG_eq_of_isZLattice _ _ _ _ (T → ℝ) _ _ _ ρ Q B i j hi hj
    hiρ hjρ hid hjd ⟨his⟩ ⟨hjs⟩
  obtain ⟨hA, hAn⟩ := hQ key.1
  exact ⟨hA, eq_div_of_mul_eq (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
    (hAn.trans (key.2.2.trans hB))⟩

end IsGlobalField
