/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Archimedean.Basic
public import GlobalClassFieldTheory.Galois.DecompositionGroup
public import CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandG
public import LocalClassFieldTheory.Compatibility
public import LocalClassFieldTheory.InvariantMap.Order

/-!
# Archimedean invariant maps and local invariant maps at all places

The archimedean invariant map `inv_∞ : H²(Gal(L_w/K_v), L_wˣ) ≃+ (1/[L_w:K_v])ℤ/ℤ` sends the
fundamental class of `ℂ/ℝ` to `1/2` (`rem:lean-conventions`, item 10); it satisfies the inflation
and restriction identities of local-cft's `LocalField.inv_inf`/`LocalField.inv_res`, `Br(ℝ) ≅ ℤ/2`,
`Br(ℂ) = 0`, `h(Gal(ℂ/ℝ), ℂˣ) = 2` and `[ℝˣ : N ℂˣ] = 2` (NSW (7.2.17)). Together with local-cft's
`LocalField.inv` at the finite places it gives the uniform `IsGlobalField.Place.inv`.

## Main definitions

* `Complex.invReal`, `NumberField.InfinitePlace.inv`: archimedean invariant maps.
* `groupCohomology.galoisUnitsIso`: `Hⁿ(Aut_R(S), Sˣ) ≅ Hⁿ(Aut_{R'}(S'), S'ˣ)` along compatible ring
  isomorphisms `R ≃+* R'`, `S ≃+* S'` (through `AlgEquiv.autCongrOfRingEquiv`).
* `Real.brauerAddEquiv`: `Br(ℝ) ≃+ (1/2)ℤ/ℤ`, through the layer of `ℝˢᵉᵖ ≅ ℂ`
  (`Real.fixedFieldBotAlgEquiv`).
* `OpenNormalSubgroup.instOrderBot`: in a discrete group the trivial subgroup is the least open
  normal subgroup.
* `NumberField.InfinitePlace.normResidueMulEquiv`: the archimedean norm residue isomorphism.
* `IsGlobalField.Place.inv`: the local invariant map at every place.

## Main statements

* `Complex.coe_invReal_of_ne_zero`, `NumberField.InfinitePlace.coe_inv_of_ne_zero`: the invariant
  maps send the fundamental class of `ℂ/ℝ` to `1/2`.
* `Complex.eq_invReal`, `NumberField.InfinitePlace.eq_inv`: they are the unique isomorphisms of
  their type; `NumberField.InfinitePlace.coe_inv_eq_invReal`: `inv` is the transport of `invReal`
  along every identification of `L_w / K_v` with `ℂ / ℝ`.
* `NumberField.InfinitePlace.inv_inf`, `NumberField.InfinitePlace.inv_res`: the archimedean
  inflation and restriction identities, through
  `groupCohomology.galoisUnitsMap_eq_galoisUnitsIso_hom` (change of layer along isomorphisms of
  fields).
* `Real.coe_brauerAddEquiv_of_ne_zero`, `Real.coe_brauerAddEquiv_apply_layer_of_ne_zero`,
  `Real.eq_brauerAddEquiv`: `Br(ℝ) ≃+ (1/2)ℤ/ℤ` sends every nonzero class, also of every layer, to
  `1/2`, and is the unique such isomorphism; `Complex.isZero_tateProfinite_unitsRep_two`:
  `Br(ℂ) = 0`.
* `NumberField.InfinitePlace.herbrandG_units`, `IsGlobalField.Place.herbrandG_units`.
* `Real.index_range_norm_complex`.
* `IsGlobalField.Place.inv_inf`, `IsGlobalField.Place.inv_res`.

## Implementation notes

This file formalises the second half of blueprint chapter `chap:archimedean` (nodes `def:arch-inv`,
`thm:arch-brauer`, `thm:arch-herbrand`, `thm:arch-norm-index`, `def:place-inv`,
`thm:place-inv-inf-res`). All archimedean isomorphisms are between groups of order at most two,
hence unique. The invariant maps are nevertheless constructed explicitly: `Complex.invReal` as
CFT_clean's `H² = Ĥ²` followed by `Ĥ² ≅ ℤ/2` (`Complex.tateCohomologyUnitsEvenAddEquiv`) and
`ℤ/2 ≅ (1/2)ℤ/ℤ`; `NumberField.InfinitePlace.inv` as the zero map of the zero group at places
unramified over `K` and the transport of `Complex.invReal` along `K_v ≅ ℝ`, `L_w ≅ ℂ` at ramified
ones; their uniqueness is then a theorem (`Complex.eq_invReal`, `NumberField.InfinitePlace.eq_inv`).
The inflation and restriction identities go through the value pin `coe_inv_of_ne_zero`, never
through the construction: a nonzero class lives on a layer `ℂ / ℝ`, and the change-of-layer map is
either an isomorphism of layers (`groupCohomology.galoisUnitsMap_eq_galoisUnitsIso_hom`) or lands in
the zero group of the trivial layer `ℂ / ℂ`. `Br(ℝ) = colim_U H²(G_ℝ/U, ((ℝˢᵉᵖ)ˣ)^U)` (CFT_clean's
`ContinuousCohomology.tateProfinite`) is computed on the layer of the trivial subgroup, which is
open and terminal because `ℝˢᵉᵖ / ℝ` is finite (`Real.finiteDimensional_separableClosure`); that
layer is `H²(Gal(ℂ/ℝ), ℂˣ)` along local-cft's `SeparableClosure.quotientCohH2UnitsIso` and
`ℝˢᵉᵖ ≅ ℂ`, where `Complex.invReal` applies. The remaining `sorry` value (`normResidueMulEquiv`) is
pinned by its type. Statements over a place `w` of `L` above a place `v` of `K` use the classes
`NumberField.InfinitePlace.LiesOver` and `IsGlobalField.Place.LiesOver`, so that towers of
completions carry scalar-tower structures.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (7.1.4), (7.2.17),
  (8.1.10)

## Tags

invariant map, Brauer group, archimedean, Herbrand quotient, norm residue symbol
-/

@[expose] public noncomputable section

open CategoryTheory ClassFieldTheory NumberField

namespace ClassFieldTheory

/-- The generator `1/n mod ℤ` of `(1/n)ℤ/ℤ` vanishes for `n ≤ 1` (`1/0 = 0` in `ℚ`). -/
-- blueprint: def:arch-inv
theorem cyclicGen_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) : cyclicGen n = 0 := by
  rw [cyclicGen, qmod, qmodHom, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  interval_cases n
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

/-- The cyclic target `(1/n)ℤ/ℤ` is trivial for `n ≤ 1`. -/
-- blueprint: def:arch-inv
theorem cyclicTarget_eq_bot_of_le_one {n : ℕ} (hn : n ≤ 1) : cyclicTarget n = ⊥ := by
  rw [cyclicTarget, cyclicGen_eq_zero_of_le_one hn, AddSubgroup.zmultiples_zero_eq_bot]

/-- For `n ≤ 2` the cyclic target `(1/n)ℤ/ℤ` has at most one nonzero element, namely `1/2`:
`(1/2)ℤ/ℤ = {0, 1/2}`, and `(1/n)ℤ/ℤ = 0` for `n ≤ 1`. -/
-- blueprint: def:arch-inv
theorem coe_cyclicTarget_eq_qmod_half_of_ne_zero {n : ℕ} (hn : n ≤ 2) {y : cyclicTarget n}
    (hy : y ≠ 0) : (y : QModZ) = qmod (1 / 2) := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 y.property
  obtain hn | rfl := Nat.lt_or_eq_of_le hn
  · rw [cyclicGen_eq_zero_of_le_one (Nat.lt_succ_iff.1 hn), zsmul_zero] at hk
    exact absurd (Subtype.ext hk.symm) hy
  -- `y = k • (1/2)`: zero for `k` even, `1/2` for `k` odd
  rw [cyclicGen, qmod, ← map_zsmul, qmodHom, QuotientAddGroup.mk'_apply] at hk
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · refine absurd (Subtype.ext ?_) hy
    rw [← hk, AddSubgroup.coe_zero, QuotientAddGroup.eq_zero_iff]
    exact ⟨m, by push_cast; ring⟩
  · rw [← hk, qmod, qmodHom, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem]
    exact ⟨m, by push_cast; ring⟩

end ClassFieldTheory

namespace Complex

/-- The invariant map of `ℂ/ℝ`, `H²(Gal(ℂ/ℝ), ℂˣ) ≃+ (1/2)ℤ/ℤ`, sending the fundamental class (the
nonzero class) to `1/2` (`Complex.coe_invReal_of_ne_zero`). (NSW (7.2.17).)

The explicit composite of: CFT_clean's identification `H² = Ĥ²`
(`TateCohomology.isoGroupCohomology`); `Ĥ² ≅ Ĥ⁰ = ℝˣ/N(ℂˣ) ≅ ℤ/2`
(`Complex.tateCohomologyUnitsEvenAddEquiv`, at `k = 1`); and `ℤ/2 ≅ (1/2)ℤ/ℤ`, `1 ↦ 1/2`
(`ClassFieldTheory.cyclicTargetAddEquivZMod`). Both groups having order two, it is the unique such
isomorphism (`Complex.eq_invReal`). -/
-- blueprint: def:arch-inv
def invReal : groupCohomology (Rep.ofAlgebraAutOnUnits ℝ ℂ) 2 ≃+ cyclicTarget 2 :=
  (((TateCohomology.isoGroupCohomology 2).app (Rep.ofAlgebraAutOnUnits ℝ ℂ)).symm ≪≫
    eqToIso (congrArg (tateCohomology (Rep.ofAlgebraAutOnUnits ℝ ℂ)) (mul_one 2).symm)
    ).toLinearEquiv.toAddEquiv.trans
    ((tateCohomologyUnitsEvenAddEquiv 1).trans (cyclicTargetAddEquivZMod two_ne_zero).symm)

/-- `Complex.invReal` sends the fundamental class of `ℂ/ℝ` (the nonzero class of
`H²(Gal(ℂ/ℝ), ℂˣ)`) to `1/2`, the normalisation of `rem:lean-conventions`, item 10.
(NSW (7.2.17).) -/
-- blueprint: def:arch-inv
theorem coe_invReal_of_ne_zero {x : groupCohomology (Rep.ofAlgebraAutOnUnits ℝ ℂ) 2}
    (hx : x ≠ 0) : (invReal x : QModZ) = qmod (1 / 2) :=
  coe_cyclicTarget_eq_qmod_half_of_ne_zero le_rfl (invReal.map_ne_zero_iff.2 hx)

/-- `Complex.invReal` is the only isomorphism `H²(Gal(ℂ/ℝ), ℂˣ) ≃+ (1/2)ℤ/ℤ`: both groups have order
two. -/
-- blueprint: def:arch-inv
theorem eq_invReal (f : groupCohomology (Rep.ofAlgebraAutOnUnits ℝ ℂ) 2 ≃+ cyclicTarget 2) :
    f = invReal := by
  ext x
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
  · rw [coe_invReal_of_ne_zero hx]
    exact coe_cyclicTarget_eq_qmod_half_of_ne_zero le_rfl (f.map_ne_zero_iff.2 hx)

end Complex

namespace AlgEquiv

variable {R S R' S' : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [CommSemiring R']
  [Semiring S'] [Algebra R' S']

/-- Conjugation `σ ↦ f ∘ σ ∘ f⁻¹` by ring isomorphisms `e : R ≃+* R'`, `f : S ≃+* S'` compatible
with the algebra maps (`f (algebraMap R S r) = algebraMap R' S' (e r)`) identifies the
automorphism groups `Aut_R(S) ≃* Aut_{R'}(S')`. -/
-- blueprint: def:arch-inv
def autCongrOfRingEquiv (e : R ≃+* R') (f : S ≃+* S')
    (hf : ∀ r, f (algebraMap R S r) = algebraMap R' S' (e r)) :
    (S ≃ₐ[R] S) ≃* (S' ≃ₐ[R'] S') where
  toFun σ := AlgEquiv.ofRingEquiv (f := (f.symm.trans σ.toRingEquiv).trans f) fun r ↦ by
    have h : f.symm (algebraMap R' S' r) = algebraMap R S (e.symm r) := by
      rw [RingEquiv.symm_apply_eq, hf, RingEquiv.apply_symm_apply]
    simp [h, hf]
  invFun τ := AlgEquiv.ofRingEquiv (f := (f.trans τ.toRingEquiv).trans f.symm) fun r ↦ by
    simp [hf, RingEquiv.symm_apply_eq]
  left_inv σ := AlgEquiv.ext fun x ↦ by simp
  right_inv τ := AlgEquiv.ext fun x ↦ by simp
  map_mul' σ τ := AlgEquiv.ext fun x ↦ by simp

/-- `AlgEquiv.autCongrOfRingEquiv` is conjugation by `f`. -/
-- blueprint: def:arch-inv
@[simp]
theorem autCongrOfRingEquiv_apply (e : R ≃+* R') (f : S ≃+* S')
    (hf : ∀ r, f (algebraMap R S r) = algebraMap R' S' (e r)) (σ : S ≃ₐ[R] S) (x : S') :
    autCongrOfRingEquiv e f hf σ x = f (σ (f.symm x)) :=
  rfl

/-- The inverse of `AlgEquiv.autCongrOfRingEquiv` is conjugation by `f⁻¹`. -/
-- blueprint: def:arch-inv
@[simp]
theorem autCongrOfRingEquiv_symm_apply (e : R ≃+* R') (f : S ≃+* S')
    (hf : ∀ r, f (algebraMap R S r) = algebraMap R' S' (e r)) (τ : S' ≃ₐ[R'] S') (x : S) :
    (autCongrOfRingEquiv e f hf).symm τ x = f.symm (τ (f x)) :=
  rfl

end AlgEquiv

namespace groupCohomology

variable {R S R' S' : Type} [CommRing R] [CommRing S] [Algebra R S] [CommRing R'] [CommRing S']
  [Algebra R' S']

/-- The Galois cohomology of units is invariant under compatible ring isomorphisms:
`e : R ≃+* R'`, `f : S ≃+* S'` with `f ∘ algebraMap R S = algebraMap R' S' ∘ e` induce
`Hⁿ(Aut_R(S), Sˣ) ≅ Hⁿ(Aut_{R'}(S'), S'ˣ)`, along conjugation by `f` on the groups
(`AlgEquiv.autCongrOfRingEquiv`) and `f` on the units (Mathlib's `groupCohomology.mapIso`). -/
-- blueprint: def:arch-inv
def galoisUnitsIso (e : R ≃+* R') (f : S ≃+* S')
    (hf : ∀ r, f (algebraMap R S r) = algebraMap R' S' (e r)) (n : ℕ) :
    groupCohomology (Rep.ofAlgebraAutOnUnits R S) n ≅
      groupCohomology (Rep.ofAlgebraAutOnUnits R' S') n :=
  mapIso (AlgEquiv.autCongrOfRingEquiv e f hf)
    (Units.mapEquiv f.toMulEquiv).toAdditive.toIntLinearEquiv (fun σ ↦ LinearMap.ext fun x ↦
      Additive.toMul.injective <| Units.ext <|
        congrArg (fun y ↦ f (σ y)) (f.symm_apply_apply (Additive.toMul x : Sˣ)).symm) n

/-- The change-of-layer map `Hⁿ(Gal(M/K), Mˣ) → Hⁿ(Gal(N/L), Nˣ)` (local-cft's
`groupCohomology.galoisUnitsMap`: restriction `Gal(N/L) → Gal(M/K)` and `Mˣ ↪ Nˣ`) along
bijective `K → L` and `M → N` is the transport `groupCohomology.galoisUnitsIso` along the ring
isomorphisms `K ≃+* L`, `M ≃+* N` they define; in particular it is an isomorphism. This covers
inflation along an isomorphism `M ≅ N` (`L = K`) and restriction along an isomorphism `K ≅ L`
(`M = N`). (NSW (7.2.17): the archimedean layers.) -/
-- blueprint: thm:arch-brauer
theorem galoisUnitsMap_eq_galoisUnitsIso_hom (K L M N : Type) [Field K] [Field L] [Field M]
    [Field N] [Algebra K L] [Algebra K M] [Algebra K N] [Algebra L N] [Algebra M N]
    [IsScalarTower K L N] [IsScalarTower K M N] [Normal K M]
    (hKL : Function.Bijective (algebraMap K L)) (hMN : Function.Bijective (algebraMap M N))
    (n : ℕ) :
    galoisUnitsMap K L M N n =
      (galoisUnitsIso (RingEquiv.ofBijective (algebraMap K L) hKL)
        (RingEquiv.ofBijective (algebraMap M N) hMN) (fun r ↦ by
          simp only [RingEquiv.ofBijective_apply, ← IsScalarTower.algebraMap_apply]) n).hom := by
  refine map_congr ?_ ?_ n
  · -- `σ|_M = f⁻¹ ∘ σ ∘ f` for the identification `f : M ≃+* N`
    ext σ x
    apply hMN.1
    rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, AlgEquiv.autCongrOfRingEquiv_symm_apply]
    exact (AlgEquiv.restrictNormal_commutes _ M x).trans
      ((RingEquiv.ofBijective (algebraMap M N) hMN).apply_symm_apply _).symm
  · rfl

end groupCohomology

namespace NumberField.InfinitePlace

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- At infinite places `w ∣ v`, `[L_w : K_v] ≤ 2` (Mathlib's `IsUnramified.finrank_eq_one`,
`IsRamified.finrank_eq_two`). -/
-- blueprint: def:arch-inv
theorem finrank_completion_le_two (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    Module.finrank v.Completion w.Completion ≤ 2 := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  rcases w.isUnramified_or_isRamified K with h | h
  · rw [h.finrank_eq_one v]
    exact one_le_two
  · rw [h.finrank_eq_two v]

/-- At an infinite place `w ∣ v` unramified over `K`, `Gal(L_w/K_v)` is trivial:
`[L_w : K_v] = 1`, so `K_v → L_w` is onto. -/
-- blueprint: def:arch-inv
theorem IsUnramified.subsingleton_algEquiv (v : InfinitePlace K) {w : InfinitePlace L}
    [w.LiesOver v] (h : w.IsUnramified K) :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    Subsingleton Gal(w.Completion/v.Completion) := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  have hs := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 (h.finrank_eq_one v)).2
  refine ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hs x
  rw [σ.commutes, τ.commutes]

/-- At an infinite place `w ∣ v` unramified over `K`, `Hⁿ(Gal(L_w/K_v), L_wˣ) = 0` for `n ≥ 1`,
the group `Gal(L_w/K_v)` being trivial. -/
-- blueprint: def:arch-inv
theorem IsUnramified.subsingleton_groupCohomology (v : InfinitePlace K) {w : InfinitePlace L}
    [w.LiesOver v] (h : w.IsUnramified K) (n : ℕ) :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    Subsingleton (groupCohomology (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) (n + 1)) := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  have := h.subsingleton_algEquiv v
  exact ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_succ_of_subsingleton _ n)

/-- At an infinite place `w ∣ v` ramified over `K` (`v` real, `w` complex), the identifications
`K_v ≅ ℝ` and `L_w ≅ ℂ` (the extended embeddings) are compatible with `K_v → L_w`. -/
-- blueprint: def:arch-inv
theorem IsRamified.ringEquivComplexOfIsComplex_algebraMap {v : InfinitePlace K}
    {w : InfinitePlace L} [w.LiesOver v] (h : w.IsRamified K) :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    ∀ r : v.Completion, Completion.ringEquivComplexOfIsComplex h.isComplex
      (algebraMap v.Completion w.Completion r) =
        algebraMap ℝ ℂ (Completion.ringEquivRealOfIsReal (h.liesOver_isReal_under w v) r) := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  intro r
  have := LiesOver.extensionEmbedding_liesOver_of_isReal w (h.liesOver_isReal_under w v)
  rw [Completion.ringEquivComplexOfIsComplex_apply, Completion.ringEquivRealOfIsReal_apply,
    Complex.coe_algebraMap, Completion.extensionEmbeddingOfIsReal_apply]
  exact ComplexEmbedding.LiesOver.over_apply _ _

open scoped Classical in
/-- The archimedean invariant map `H²(Gal(L_w/K_v), L_wˣ) ≃+ (1/[L_w:K_v])ℤ/ℤ` for infinite places
`w ∣ v`: the zero map of the zero group when `w` is unramified over `K` (`[L_w : K_v] = 1`,
`IsUnramified.subsingleton_groupCohomology`, `ClassFieldTheory.cyclicTarget_eq_bot_of_le_one`), and
otherwise (`v` real, `w` complex, `[L_w : K_v] = 2`) the transport of `Complex.invReal` along
`K_v ≅ ℝ`, `L_w ≅ ℂ` (`groupCohomology.galoisUnitsIso`). It sends every nonzero class to `1/2`
(`coe_inv_of_ne_zero`), is the unique such isomorphism (`eq_inv`), and is the transport of
`Complex.invReal` along every identification of `L_w / K_v` with `ℂ / ℝ` (`coe_inv_eq_invReal`).
(NSW (7.2.17); normalisation of `rem:lean-conventions`, item 10.) -/
-- blueprint: def:arch-inv
def inv (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    groupCohomology (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) 2 ≃+
      cyclicTarget (Module.finrank v.Completion w.Completion) :=
  letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  if h : w.IsUnramified K then
    haveI := h.subsingleton_groupCohomology v 1
    haveI : Subsingleton (cyclicTarget (Module.finrank v.Completion w.Completion)) := by
      rw [h.finrank_eq_one v, cyclicTarget_eq_bot_of_le_one le_rfl]
      infer_instance
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_add' := fun _ _ ↦ (add_zero 0).symm }
  else
    ((groupCohomology.galoisUnitsIso
      (Completion.ringEquivRealOfIsReal (IsRamified.liesOver_isReal_under w v h))
      (Completion.ringEquivComplexOfIsComplex (IsRamified.isComplex h))
      (IsRamified.ringEquivComplexOfIsComplex_algebraMap h) 2).toLinearEquiv.toAddEquiv.trans
      Complex.invReal).trans
      (AddEquiv.addSubgroupCongr (congrArg cyclicTarget (IsRamified.finrank_eq_two v h).symm))

/-- The archimedean invariant map sends every nonzero class of `H²(Gal(L_w/K_v), L_wˣ)` to `1/2`
(there is one exactly when `L_w / K_v` is `ℂ / ℝ`). (NSW (7.2.17).) -/
-- blueprint: def:arch-inv
theorem coe_inv_of_ne_zero (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    ∀ {x : groupCohomology (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) 2}, x ≠ 0 →
      (inv v w x : QModZ) = qmod (1 / 2) := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  intro x hx
  exact coe_cyclicTarget_eq_qmod_half_of_ne_zero (finrank_completion_le_two v w)
    ((inv v w).map_ne_zero_iff.2 hx)

/-- `NumberField.InfinitePlace.inv` is the only isomorphism
`H²(Gal(L_w/K_v), L_wˣ) ≃+ (1/[L_w:K_v])ℤ/ℤ`: both groups have order `[L_w : K_v] ≤ 2`. -/
-- blueprint: def:arch-inv
theorem eq_inv (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    ∀ f : groupCohomology (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) 2 ≃+
      cyclicTarget (Module.finrank v.Completion w.Completion), f = inv v w := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  intro f
  ext x
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
  · rw [coe_inv_of_ne_zero v w hx]
    exact coe_cyclicTarget_eq_qmod_half_of_ne_zero (finrank_completion_le_two v w)
      (f.map_ne_zero_iff.2 hx)

/-- `NumberField.InfinitePlace.inv` is the transport of `Complex.invReal` along any identification
`K_v ≅ ℝ`, `L_w ≅ ℂ` compatible with `K_v → L_w`. (NSW (7.2.17).) -/
-- blueprint: def:arch-inv
theorem coe_inv_eq_invReal (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    ∀ (e : v.Completion ≃+* ℝ) (f : w.Completion ≃+* ℂ)
      (hf : ∀ r, f (algebraMap v.Completion w.Completion r) = algebraMap ℝ ℂ (e r))
      (x : groupCohomology (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) 2),
      (inv v w x : QModZ) = Complex.invReal ((groupCohomology.galoisUnitsIso e f hf 2).hom x) := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  intro e f hf x
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, map_zero, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
  · rw [coe_inv_of_ne_zero v w hx, Complex.coe_invReal_of_ne_zero]
    exact (groupCohomology.galoisUnitsIso e f hf 2).toLinearEquiv.map_ne_zero_iff.2 hx

/-- **Inflation** for the archimedean invariant map, the identity of `LocalField.inv_inf`: for
infinite places `w' ∣ w ∣ v` of `K ⊆ L ⊆ L'`, `inv_{L'_{w'}/K_v} ∘ inf = inv_{L_w/K_v}` in `ℚ/ℤ`.
(NSW (7.2.17).)

A nonzero class forces `L_w / K_v = ℂ / ℝ` (`IsUnramified.subsingleton_groupCohomology`); then
`w'` is complex, so `L_w → L'_{w'}` and hence the inflation are isomorphisms
(`groupCohomology.galoisUnitsMap_eq_galoisUnitsIso_hom`), and both sides are `1/2`
(`coe_inv_of_ne_zero`). -/
-- blueprint: thm:arch-brauer
theorem inv_inf {L' : Type} [Field L'] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    (v : InfinitePlace K) (w : InfinitePlace L) (w' : InfinitePlace L') [w.LiesOver v]
    [w'.LiesOver w] [w'.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    letI := AbsoluteValue.Completion.algebraOfLiesOver w.val w'.val
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w'.val
    ∀ [IsScalarTower v.Completion w.Completion w'.Completion] [Normal v.Completion w.Completion]
      (x : groupCohomology (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) 2),
      (inv v w' ((groupCohomology.galoisUnitsMap v.Completion v.Completion w.Completion
          w'.Completion 2).hom x) : QModZ) = inv v w x := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  let := AbsoluteValue.Completion.algebraOfLiesOver w.val w'.val
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w'.val
  intro _ _ x
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, map_zero, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
  -- `x ≠ 0` forces `w` ramified over `K` (`L_w / K_v = ℂ / ℝ`), so `w` and `w'` are complex and
  -- `w'` is unramified over `L`
  have hw : w.IsRamified K := fun h ↦
    hx (@Subsingleton.elim _ (h.subsingleton_groupCohomology v 1) x 0)
  have hw' : w'.IsUnramified L :=
    isUnramified_iff.2 (.inr ((LiesOver.comap_eq w' w).symm ▸ hw.isComplex))
  -- `L_w → L'_{w'}` is bijective, so the inflation is an isomorphism
  rw [coe_inv_of_ne_zero v w hx, groupCohomology.galoisUnitsMap_eq_galoisUnitsIso_hom _ _ _ _
    Function.bijective_id
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 (hw'.finrank_eq_one w))]
  exact coe_inv_of_ne_zero v w'
    ((groupCohomology.galoisUnitsIso _ _ _ 2).toLinearEquiv.map_ne_zero_iff.2 hx)

/-- **Restriction** for the archimedean invariant map, the identity of `LocalField.inv_res`: for
infinite places `w ∣ v' ∣ v` of `K ⊆ K' ⊆ L`,
`inv_{L_w/K'_{v'}} ∘ res = [K'_{v'} : K_v] · inv_{L_w/K_v}` (restriction from `ℝ` to `ℂ` is
multiplication by `2`, i.e. zero). (NSW (7.2.17).)

For a nonzero class (`L_w / K_v = ℂ / ℝ`): if `[K'_{v'} : K_v] = 1` the restriction is an
isomorphism (`groupCohomology.galoisUnitsMap_eq_galoisUnitsIso_hom`) and both sides are `1/2`; if
`[K'_{v'} : K_v] = 2` then `L_w / K'_{v'}` is trivial, the left side is `0`
(`IsUnramified.subsingleton_groupCohomology`) and so is `2 • 1/2`. -/
-- blueprint: thm:arch-brauer
theorem inv_res {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L]
    (v : InfinitePlace K) (v' : InfinitePlace K') (w : InfinitePlace L) [v'.LiesOver v]
    [w.LiesOver v'] [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val v'.val
    letI := AbsoluteValue.Completion.algebraOfLiesOver v'.val w.val
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    ∀ [IsScalarTower v.Completion v'.Completion w.Completion] [Normal v.Completion w.Completion]
      (x : groupCohomology (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) 2),
      (inv v' w ((groupCohomology.galoisUnitsMap v.Completion v'.Completion w.Completion
          w.Completion 2).hom x) : QModZ) =
        Module.finrank v.Completion v'.Completion • (inv v w x : QModZ) := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val v'.val
  let := AbsoluteValue.Completion.algebraOfLiesOver v'.val w.val
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  intro _ _ x
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, map_zero, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, smul_zero]
  rw [coe_inv_of_ne_zero v w hx]
  rcases v'.isUnramified_or_isRamified K with hv' | hv'
  · -- `[K'_{v'} : K_v] = 1`: `K_v → K'_{v'}` is bijective, so the restriction is an isomorphism
    rw [hv'.finrank_eq_one v, one_smul, groupCohomology.galoisUnitsMap_eq_galoisUnitsIso_hom _ _ _ _
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 (hv'.finrank_eq_one v))
      Function.bijective_id]
    exact coe_inv_of_ne_zero v' w
      ((groupCohomology.galoisUnitsIso _ _ _ 2).toLinearEquiv.map_ne_zero_iff.2 hx)
  · -- `[K'_{v'} : K_v] = 2`: `v'` is complex, so `w` is unramified over `K'` and
    -- `H²(Gal(L_w/K'_{v'}), L_wˣ) = 0`, while `2 • 1/2 = 0` in `ℚ/ℤ`
    have hw : w.IsUnramified K' :=
      isUnramified_iff.2 (.inr ((LiesOver.comap_eq w v').symm ▸ hv'.isComplex))
    have := hw.subsingleton_groupCohomology v' 1
    rw [hv'.finrank_eq_two v, Subsingleton.elim ((groupCohomology.galoisUnitsMap v.Completion
      v'.Completion w.Completion w.Completion 2).hom x) 0, map_zero, ZeroMemClass.coe_zero, qmod,
      ← map_nsmul, qmodHom, QuotientAddGroup.mk'_apply, eq_comm, QuotientAddGroup.eq_zero_iff]
    exact ⟨1, by norm_num⟩

/-- **Archimedean Herbrand quotients**: for infinite places `w ∣ v` with `L_w / K_v` cyclic,
`h(Gal(L_w/K_v), L_wˣ) = [L_w : K_v]` (`2` for `ℂ/ℝ`, `1` for the trivial extension). (NSW (7.1.1)
proof, (7.2.17).) -/
-- blueprint: thm:arch-herbrand
theorem herbrandG_units (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    ∀ [FiniteDimensional v.Completion w.Completion] [IsCyclic Gal(w.Completion/v.Completion)],
      letI := IsCyclic.commGroup (α := Gal(w.Completion/v.Completion))
      groupCohomology.herbrandG (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) =
        Module.finrank v.Completion w.Completion :=
  sorry

/-- The archimedean norm residue isomorphism `K_vˣ / N(L_wˣ) ≃* Gal(L_w/K_v)` for infinite places
`w ∣ v` (the sign map at a real place becoming complex); unique, both groups having order at most
two, and characterised as in NSW (7.2.12) by `χ((a, L_w/K_v)) = inv(a ∪ δχ)`. (NSW (7.2.17).) -/
-- blueprint: thm:arch-norm-index
def normResidueMulEquiv (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    (v.Completion)ˣ ⧸
        (Units.map (Algebra.norm v.Completion : w.Completion →* v.Completion)).range ≃*
      Gal(w.Completion/v.Completion) :=
  sorry

end NumberField.InfinitePlace

namespace OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- In a discrete group the trivial subgroup is an open normal subgroup. -/
-- blueprint: thm:arch-brauer
@[to_additive /-- In a discrete additive group the trivial subgroup is an open normal subgroup. -/]
instance instBot : Bot (OpenNormalSubgroup G) where
  bot := { toSubgroup := ⊥, isOpen' := isOpen_discrete _ }

/-- The trivial open normal subgroup of a discrete group is the trivial subgroup. -/
-- blueprint: thm:arch-brauer
@[to_additive (attr := simp)
  /-- The trivial open normal subgroup of a discrete additive group is the trivial subgroup. -/]
theorem coe_bot : ((⊥ : OpenNormalSubgroup G) : Subgroup G) = ⊥ :=
  rfl

/-- In a discrete group the trivial subgroup is the least open normal subgroup; so `op ⊥` is the
terminal index of CFT_clean's finite layer systems over `(OpenNormalSubgroup G)ᵒᵖ`
(`CategoryTheory.Limits.isInitialBot`). -/
-- blueprint: thm:arch-brauer
@[to_additive
  /-- In a discrete additive group the trivial subgroup is the least open normal subgroup. -/]
instance instOrderBot : OrderBot (OpenNormalSubgroup G) where
  bot_le U _ hx := (Subgroup.mem_bot.1 hx) ▸ U.one_mem

end OpenNormalSubgroup

namespace Complex

/-- `ℂ` is an algebraic closure of `ℝ`: it is algebraically closed (`Complex.isAlgClosed`) and
finite over `ℝ`. -/
-- blueprint: thm:arch-brauer
instance isAlgClosure : IsAlgClosure ℝ ℂ :=
  ⟨isAlgClosed, inferInstance⟩

open CategoryTheory.Limits in
/-- `Br(ℂ) = 0`: `Ĥ²(Gal(ℂˢᵉᵖ/ℂ), (ℂˢᵉᵖ)ˣ) = 0`, the group `Gal(ℂˢᵉᵖ/ℂ)` being trivial (`ℂ` is
algebraically closed). (NSW (7.2.17).)

`Gal(ℂˢᵉᵖ/ℂ)` is discrete, so its trivial subgroup is the terminal index of CFT_clean's finite
layer system whose colimit is `Br(ℂ)` (`ContinuousCohomology.tateProfinite_of_pos`), and that layer
is the cohomology of the trivial group. -/
-- blueprint: thm:arch-brauer
theorem isZero_tateProfinite_unitsRep_two :
    IsZero (ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep ℂ) 2) := by
  -- `ℂ → ℂˢᵉᵖ` is onto, so `Gal(ℂˢᵉᵖ/ℂ)` is trivial
  have : Subsingleton Gal(SeparableClosure ℂ/ℂ) := ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ by
    obtain ⟨a, rfl⟩ := IsSepClosed.algebraMap_surjective ℂ (SeparableClosure ℂ) x
    rw [σ.commutes, τ.commutes]⟩
  have : Subsingleton (Gal(SeparableClosure ℂ/ℂ) ⧸
      ((⊥ : OpenNormalSubgroup Gal(SeparableClosure ℂ/ℂ)) : Subgroup Gal(SeparableClosure ℂ/ℂ))) :=
    QuotientGroup.subsingleton_iff.2 (Subsingleton.elim _ _)
  have := isIso_ι_of_isTerminal
    (isInitialBot (α := OpenNormalSubgroup Gal(SeparableClosure ℂ/ℂ))).op
    (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep ℂ) 2)
  rw [ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide)]
  exact IsZero.of_iso (isZero_groupCohomology_succ_of_subsingleton _ 1)
    (asIso (colimit.ι (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep ℂ) 2)
      (Opposite.op ⊥))).symm

end Complex

namespace Real

/-- `ℝˢᵉᵖ / ℝ` is finite (of degree two): `ℝˢᵉᵖ ≅ ℂ`, both being algebraic closures of `ℝ`
(`IsAlgClosure.equiv`). -/
-- blueprint: thm:arch-brauer
instance finiteDimensional_separableClosure : FiniteDimensional ℝ (SeparableClosure ℝ) :=
  (IsAlgClosure.equiv ℝ (SeparableClosure ℝ) ℂ).toLinearEquiv.symm.finiteDimensional

/-- The fixed field of the trivial open normal subgroup of `Gal(ℝˢᵉᵖ/ℝ)` (open, the Krull topology
being discrete as `ℝˢᵉᵖ / ℝ` is finite) is `ℝˢᵉᵖ ≅ ℂ`: `IntermediateField.fixedField_bot`,
`IntermediateField.topEquiv` and `IsAlgClosure.equiv`. -/
-- blueprint: thm:arch-brauer
def fixedFieldBotAlgEquiv :
    IntermediateField.fixedField
        ((⊥ : OpenNormalSubgroup Gal(SeparableClosure ℝ/ℝ)) : Subgroup Gal(SeparableClosure ℝ/ℝ))
      ≃ₐ[ℝ] ℂ :=
  ((IntermediateField.equivOfEq IntermediateField.fixedField_bot).trans
    IntermediateField.topEquiv).trans (IsAlgClosure.equiv ℝ (SeparableClosure ℝ) ℂ)

open CategoryTheory.Limits in
/-- `Br(ℝ) ≅ (1/2)ℤ/ℤ`: `Ĥ²(Gal(ℝˢᵉᵖ/ℝ), (ℝˢᵉᵖ)ˣ) ≃+ cyclicTarget 2` (unique, both groups having
order two). (NSW (7.2.17).)

The explicit composite of: CFT_clean's `Br(ℝ) = colim_U H²(G_ℝ/U, ((ℝˢᵉᵖ)ˣ)^U)`
(`ContinuousCohomology.tateProfinite_of_pos`); the inverse of the coprojection of the layer of the
trivial subgroup, an isomorphism since that layer is terminal (`ℝˢᵉᵖ / ℝ` is finite, so
`Gal(ℝˢᵉᵖ/ℝ)` is discrete); local-cft's layer bridge
`H²(G_ℝ/1, (ℝˢᵉᵖ)ˣ) ≅ H²(Gal(ℝˢᵉᵖ/ℝ), (ℝˢᵉᵖ)ˣ)` (`SeparableClosure.quotientCohH2UnitsIso`); the
transport along `ℝˢᵉᵖ ≅ ℂ` (`groupCohomology.galoisUnitsIso`, `Real.fixedFieldBotAlgEquiv`); and
the invariant map `Complex.invReal` of the layer `ℂ / ℝ`. It sends every nonzero class to `1/2`
(`coe_brauerAddEquiv_of_ne_zero`), also on every layer
(`coe_brauerAddEquiv_apply_layer_of_ne_zero`), and is the unique such isomorphism
(`eq_brauerAddEquiv`). -/
-- blueprint: thm:arch-brauer
def brauerAddEquiv :
    ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep ℝ) 2 ≃+ cyclicTarget 2 :=
  (eqToIso (ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide)) ≪≫
    (@asIso _ _ _ _ (colimit.ι (ContinuousCohomology.finiteLayerSystem
        (SeparableClosure.unitsRep ℝ) 2) (Opposite.op ⊥))
      (isIso_ι_of_isTerminal isInitialBot.op _)).symm ≪≫
    SeparableClosure.quotientCohH2UnitsIso ℝ (⊥ : OpenNormalSubgroup Gal(SeparableClosure ℝ/ℝ)) ≪≫
    groupCohomology.galoisUnitsIso (RingEquiv.refl ℝ) fixedFieldBotAlgEquiv.toRingEquiv
      fixedFieldBotAlgEquiv.commutes 2).toLinearEquiv.toAddEquiv.trans
    Complex.invReal

/-- `Real.brauerAddEquiv` sends every nonzero class of `Br(ℝ)` to `1/2`. (NSW (7.2.17).) -/
-- blueprint: thm:arch-brauer
theorem coe_brauerAddEquiv_of_ne_zero
    {x : ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep ℝ) 2} (hx : x ≠ 0) :
    (brauerAddEquiv x : QModZ) = qmod (1 / 2) :=
  coe_cyclicTarget_eq_qmod_half_of_ne_zero le_rfl (brauerAddEquiv.map_ne_zero_iff.2 hx)

/-- `Real.brauerAddEquiv` is the only isomorphism `Br(ℝ) ≃+ (1/2)ℤ/ℤ`: both groups have order
two. -/
-- blueprint: thm:arch-brauer
theorem eq_brauerAddEquiv
    (f : ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep ℝ) 2 ≃+ cyclicTarget 2) :
    f = brauerAddEquiv := by
  ext x
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
  · rw [coe_brauerAddEquiv_of_ne_zero hx]
    exact coe_cyclicTarget_eq_qmod_half_of_ne_zero le_rfl (f.map_ne_zero_iff.2 hx)

/-- `Gal(ℝˢᵉᵖ/ℝ)` has order two: `[ℝˢᵉᵖ : ℝ] = [ℂ : ℝ] = 2`. -/
-- blueprint: thm:arch-brauer
theorem natCard_algEquivSeparableClosure : Nat.card Gal(SeparableClosure ℝ/ℝ) = 2 := by
  rw [IsGalois.card_aut_eq_finrank,
    (IsAlgClosure.equiv ℝ (SeparableClosure ℝ) ℂ).toLinearEquiv.finrank_eq,
    Complex.finrank_real_complex]

open CategoryTheory.Limits in
/-- On every layer `H²(G_ℝ/U, ((ℝˢᵉᵖ)ˣ)^U)` of the colimit system defining `Br(ℝ)`,
`Real.brauerAddEquiv` sends every nonzero class to `1/2`, i.e. the layers inject into `Br(ℝ)`: the
open normal subgroups of `Gal(ℝˢᵉᵖ/ℝ)` (of order two) are the whole group, whose layer is `0`, and
the trivial subgroup, whose layer is terminal. (NSW (7.2.17).) -/
-- blueprint: thm:arch-brauer
theorem coe_brauerAddEquiv_apply_layer_of_ne_zero
    (U : OpenNormalSubgroup Gal(SeparableClosure ℝ/ℝ))
    {x : groupCohomology (Rep.quotientToInvariants (SeparableClosure.unitsRep ℝ)
      (U : Subgroup Gal(SeparableClosure ℝ/ℝ))) 2} (hx : x ≠ 0) :
    (brauerAddEquiv ((colimit.ι (ContinuousCohomology.finiteLayerSystem
        (SeparableClosure.unitsRep ℝ) 2) (Opposite.op U) ≫
      eqToHom (ContinuousCohomology.tateProfinite_of_pos _ 2 (by decide)).symm).hom x) : QModZ) =
        qmod (1 / 2) := by
  refine coe_brauerAddEquiv_of_ne_zero fun h ↦ hx ?_
  have : Fact (Nat.card Gal(SeparableClosure ℝ/ℝ)).Prime :=
    ⟨natCard_algEquivSeparableClosure ▸ Nat.prime_two⟩
  rcases (U : Subgroup Gal(SeparableClosure ℝ/ℝ)).eq_bot_or_eq_top_of_prime_card with hU | hU
  · -- `U = 1`: the layer is terminal, so its coprojection is an isomorphism
    obtain rfl : U = ⊥ := OpenNormalSubgroup.toSubgroup_injective hU
    have := isIso_ι_of_isTerminal
      (isInitialBot (α := OpenNormalSubgroup Gal(SeparableClosure ℝ/ℝ))).op
      (ContinuousCohomology.finiteLayerSystem (SeparableClosure.unitsRep ℝ) 2)
    exact (injective_iff_map_eq_zero _).1 ((ModuleCat.mono_iff_injective _).1 inferInstance) x h
  · -- `U = G_ℝ`: the layer is the cohomology of the trivial group
    have : Subsingleton (Gal(SeparableClosure ℝ/ℝ) ⧸ (U : Subgroup Gal(SeparableClosure ℝ/ℝ))) :=
      QuotientGroup.subsingleton_iff.2 hU
    exact @Subsingleton.elim _
      (ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_succ_of_subsingleton _ 1)) x 0

/-- `[ℝˣ : N_{ℂ/ℝ}(ℂˣ)] = 2`: the norms from `ℂ` are the positive reals. (NSW (7.2.17).) -/
-- blueprint: thm:arch-norm-index
theorem index_range_norm_complex :
    (Units.map (Algebra.norm ℝ : ℂ →* ℝ)).range.index = 2 :=
  sorry

end Real

namespace IsGlobalField.Place

variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]

/-- The local invariant map at a place `w` over `w|_K`: `LocalField.inv` at finite places and
`NumberField.InfinitePlace.inv` at infinite places. -/
def invComap [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] :
    (w : Place L) →
      groupCohomology (Rep.ofAlgebraAutOnUnits (w.comap K).completion w.completion) 2 ≃+
        cyclicTarget (Module.finrank (w.comap K).completion w.completion)
  | .inl w =>
    haveI := FinitePlace.isGalois_completion K w
    LocalField.inv (w.comap K).completion w.completion
  | .inr w => NumberField.InfinitePlace.inv (w.comap (algebraMap K L)) w

variable {K}

/-- The **local invariant map at a place** `w ∣ v` of a finite Galois extension of global fields,
`inv_v : H²(Gal(L_w/K_v), L_wˣ) ≃+ (1/[L_w:K_v])ℤ/ℤ`: local-cft's `LocalField.inv` at finite places
and `NumberField.InfinitePlace.inv` at infinite places (a case split, transported along
`w|_K = v`). (NSW (8.1.10): `inv_{K_𝔭|k_𝔭}`.) -/
-- blueprint: def:place-inv
def inv [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (v : Place K) (w : Place L)
    [h : w.LiesOver v] :
    groupCohomology (Rep.ofAlgebraAutOnUnits v.completion w.completion) 2 ≃+
      cyclicTarget (Module.finrank v.completion w.completion) := by
  obtain rfl := h.comap_eq
  exact invComap K w

/-- **Inflation** for the local invariant maps at all places, the identity of `LocalField.inv_inf`:
for places `w' ∣ w ∣ v` of `K ⊆ L ⊆ L'`, `inv_{L'_{w'}/K_v} ∘ inf = inv_{L_w/K_v}` in `ℚ/ℤ`.
(NSW (7.1.4), (7.2.17).) -/
-- blueprint: thm:place-inv-inf-res
theorem inv_inf {L' : Type} [Field L'] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K L']
    [IsGalois K L'] [FiniteDimensional L L'] (v : Place K) (w : Place L) (w' : Place L')
    [w.LiesOver v] [w'.LiesOver w] [w'.LiesOver v]
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits v.completion w.completion) 2) :
    (inv v w' ((groupCohomology.galoisUnitsMap v.completion v.completion w.completion
        w'.completion 2).hom x) : QModZ) = inv v w x :=
  sorry

/-- **Restriction** for the local invariant maps at all places, the identity of
`LocalField.inv_res`: for places `w ∣ v' ∣ v` of `K ⊆ K' ⊆ L`,
`inv_{L_w/K'_{v'}} ∘ res = [K'_{v'} : K_v] · inv_{L_w/K_v}`. (NSW (7.1.4), (7.2.17).) -/
-- blueprint: thm:place-inv-inf-res
theorem inv_res {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L]
    [IsGlobalField K] [IsGlobalField K'] [FiniteDimensional K K'] [FiniteDimensional K L]
    [IsGalois K L] [FiniteDimensional K' L] [IsGalois K' L] (v : Place K) (v' : Place K')
    (w : Place L) [v'.LiesOver v] [w.LiesOver v'] [w.LiesOver v]
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits v.completion w.completion) 2) :
    (inv v' w ((groupCohomology.galoisUnitsMap v.completion v'.completion w.completion
        w.completion 2).hom x) : QModZ) =
      Module.finrank v.completion v'.completion • (inv v w x : QModZ) :=
  sorry

/-- **Local Herbrand quotients at all places**: for a place `w ∣ v` of a finite Galois extension of
global fields with `L_w / K_v` cyclic (e.g. `L / K` cyclic), `h(Gal(L_w/K_v), L_wˣ) = [L_w : K_v]`
(`LocalField.herbrandG_units` at finite places, `NumberField.InfinitePlace.herbrandG_units` at
infinite places). (NSW (7.1.1) proof, (7.2.17).) -/
-- blueprint: thm:arch-herbrand
theorem herbrandG_units [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (v : Place K)
    (w : Place L) [w.LiesOver v] [IsCyclic Gal(w.completion/v.completion)] :
    letI := IsCyclic.commGroup (α := Gal(w.completion/v.completion))
    groupCohomology.herbrandG (Rep.ofAlgebraAutOnUnits v.completion w.completion) =
      Module.finrank v.completion w.completion :=
  sorry

end IsGlobalField.Place
