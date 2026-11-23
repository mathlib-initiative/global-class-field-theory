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
* `IsGlobalField.herbrandG_sUnitsRep`: `h(G, L_Sˣ) = (∏_{v ∈ S} n_v) / n`.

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

/-- **Herbrand quotient of the `S`-units**: for `L / K` cyclic of degree `n` and `S ⊇ S_∞` finite
and nonempty, `h(G, L_Sˣ) = (∏_{v ∈ S} n_v) / n`. (Proof of NSW (8.1.1), not in NSW; hard node 3.)
-/
-- blueprint: thm:herbrand-s-units
theorem herbrandG_sUnitsRep [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : S.Nonempty) :
    letI := IsCyclic.commGroup (α := Gal(L/K))
    groupCohomology.HerbrandGDefined (sUnitsRep K L S) ∧
      groupCohomology.herbrandG (sUnitsRep K L S) =
        (∏ v ∈ S, (Module.finrank v.completion (Place.over L v).completion : ℚ)) /
          Module.finrank K L :=
  sorry

end IsGlobalField
