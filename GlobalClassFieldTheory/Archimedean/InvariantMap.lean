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
public import LocalClassFieldTheory.Reciprocity
public import Mathlib.Algebra.Order.Ring.Units
public import Mathlib.RingTheory.Complex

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
* `ClassFieldTheory.unitsNormResidueMulEquiv`: `Fˣ / N_{E/F}(Eˣ) ≃* Gal(E/F)ᵃᵇ` for a finite Galois
  extension `E / F` whose unit group is a class module, from CFT_clean's `finiteRec`.
* `NumberField.InfinitePlace.normResidueMulEquiv`: the archimedean norm residue isomorphism.
* `IsGlobalField.Place.inv`: the local invariant map at every place (`IsGlobalField.Place.invComap`
  over `w|_K`).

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
* `groupCohomology.herbrandG_ofAlgebraAutOnUnits_eq_natCard_groupCohomology_two`:
  `h(Aut(E/F), Eˣ) = #H²(Aut(E/F), Eˣ)` for a finite extension with cyclic automorphism group;
  `NumberField.InfinitePlace.herbrandG_units`, `IsGlobalField.Place.herbrandG_units`:
  `h(Gal(L_w/K_v), L_wˣ) = [L_w : K_v]` at infinite places and at all places.
* `Real.range_norm_complex`, `Real.index_range_norm_complex`: `N_{ℂ/ℝ}(ℂˣ) = ℝ_{>0}`, of index `2`.
* `NumberField.InfinitePlace.char_normResidueMulEquiv_eq_inv_cup`: NSW (7.2.12) at infinite
  places, `χ((a, L_w/K_v)) = inv(a ∪ δχ)`; `NumberField.InfinitePlace.eq_normResidueMulEquiv`:
  uniqueness; `NumberField.InfinitePlace.IsRamified.normResidueMulEquiv_mk_eq_one_iff`: the sign.
* `IsGlobalField.Place.inv_inf`, `IsGlobalField.Place.inv_res`: the inflation and restriction
  identities of `LocalField.inv_inf`/`LocalField.inv_res` at all places; on the way
  `IsGlobalField.Place.inv_comap` (the unfolding of `inv` over `w|_K`) and
  `IsGlobalField.Place.inv_inl` (at finite places `inv` is `LocalField.inv`).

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
`ℝˢᵉᵖ ≅ ℂ`, where `Complex.invReal` applies. The norm residue isomorphism
`NumberField.InfinitePlace.normResidueMulEquiv` is CFT_clean's reciprocity homomorphism `finiteRec`
for the class module `L_wˣ` of `Gal(L_w/K_v)` at the fundamental class `inv⁻¹(1/[L_w:K_v])`
(`inv⁻¹(1/2)` for `ℂ/ℝ`), through the field-generic `ClassFieldTheory.unitsNormResidueMulEquiv`;
`Gal(L_w/K_v)`, of order at most two, is its own abelianization
(`Group.Abelianization.equivOfIsMulCommutative`). The archimedean Herbrand quotient is computed
without a case split: for a finite extension with cyclic automorphism group, periodicity and
Hilbert 90 give `h = #Ĥ⁰ / #Ĥ⁻¹ = #H² / #H¹ = #H²`, and `inv` counts `H²`; at finite places
local-cft's `LocalField.herbrandG_units` applies. No `sorry` remains in this file. Statements
over a place `w` of `L` above a place `v` of `K` use the classes
`NumberField.InfinitePlace.LiesOver` and `IsGlobalField.Place.LiesOver`, so that towers of
completions carry scalar-tower structures. The algebra `K_v → L_w` of places `w ∣ v`
(`IsGlobalField.Place.algebraOfLiesOver`) and `IsGlobalField.Place.inv` are transported from the
canonical `w|_K`-indexed objects along `w|_K = v`; in a tower of three places at most two of these
transports reduce, so `IsGlobalField.Place.inv_inf`/`inv_res` never compare transports. At finite
places `inv` is `LocalField.inv` for the algebras of the places, whatever they are
(`IsGlobalField.Place.inv_inl`, proved by substituting `v := w|_K`), and local-cft's
`LocalField.inv_inf`/`LocalField.inv_res`, which hold for any tower of finite Galois extensions of
a local field, apply verbatim. At infinite places the argument of
`NumberField.InfinitePlace.inv_inf`/`inv_res` is rerun on the algebras of the places: nonzero
classes go to `1/2` (`inv` is an isomorphism onto `(1/[L_w:K_v])ℤ/ℤ` and `[L_w : K_v] ≤ 2`), and
the change-of-layer maps are isomorphisms or land in a zero group by the tower law for the local
degrees.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.7.1), (3.1.3),
  (3.1.6), (6.2.1), (7.1.1), (7.1.4), (7.2.12), (7.2.17), (8.1.10)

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
(`coe_inv_of_ne_zero`). The tower of completions is a hypothesis, so no compatibility of the
algebras `K → L → L'` is assumed. -/
-- blueprint: thm:arch-brauer
theorem inv_inf {L' : Type} [Field L'] [Algebra L L'] [Algebra K L']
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
(`IsUnramified.subsingleton_groupCohomology`) and so is `2 • 1/2`. The tower of completions is a
hypothesis, so no compatibility of the algebras `K → K' → L` is assumed. -/
-- blueprint: thm:arch-brauer
theorem inv_res {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L]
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

/-- **The Herbrand quotient of the units of a cyclic extension is the order of `H²`**: for a finite
extension `E / F` with cyclic automorphism group, `h(Aut(E/F), Eˣ) = #H²(Aut(E/F), Eˣ)`. By the
periodicity of the Tate cohomology of a cyclic group (CFT_clean's
`groupCohomology.tateCohomology_periodic_iso`; NSW (1.7.1)), `Ĥ⁰ ≅ Ĥ² = H²` and
`Ĥ⁻¹ ≅ Ĥ¹ = H¹`, which is trivial by Hilbert's Satz 90 (`groupCohomology.H1ofAutOnUnitsUnique`;
NSW (6.2.1)). `E / F` need not be Galois. (The field-generic step of the Herbrand quotient
computations in the proof of NSW (7.1.1) and in (7.2.17).) -/
-- blueprint: thm:arch-herbrand
theorem _root_.groupCohomology.herbrandG_ofAlgebraAutOnUnits_eq_natCard_groupCohomology_two
    (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsCyclic Gal(E/F)] :
    letI := IsCyclic.commGroup (α := Gal(E/F))
    groupCohomology.herbrandG (Rep.ofAlgebraAutOnUnits F E) =
      Nat.card (groupCohomology (Rep.ofAlgebraAutOnUnits F E) 2) := by
  let := IsCyclic.commGroup (α := Gal(E/F))
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(E/F))
  -- CFT_clean's Tate API binds `Fintype` through `Fintype.ofFinite`
  let : Fintype Gal(E/F) := Fintype.ofFinite _
  set A := Rep.ofAlgebraAutOnUnits F E
  -- periodicity: `Ĥ² ≅ Ĥ⁰` and `Ĥ¹ ≅ Ĥ⁻¹`
  obtain ⟨e2⟩ := groupCohomology.tateCohomology_periodic_iso _ σ hσ
    (groupCohomology.span_chi0 σ hσ) A 0 1
  obtain ⟨e1⟩ := groupCohomology.tateCohomology_periodic_iso _ σ hσ
    (groupCohomology.span_chi0 σ hσ) A (-1) 1
  -- in positive degrees Tate cohomology is group cohomology
  have h0 : Nat.card (tateCohomology A 0) = Nat.card (groupCohomology A 2) :=
    Nat.card_congr
      (e2.symm ≪≫ TateCohomology.tateCohomologyIsoGroupCohomology A 2).toLinearEquiv.toEquiv
  -- Hilbert 90: `Ĥ⁻¹ ≅ Ĥ¹ = H¹ = 0`
  have h1 : Nat.card (tateCohomology A (-1)) = 1 :=
    (Nat.card_congr (e1.symm ≪≫
      TateCohomology.tateCohomologyIsoGroupCohomology A 1).toLinearEquiv.toEquiv).trans
      (Nat.card_unique (α := groupCohomology.H1 A))
  rw [groupCohomology.herbrandG, h0, h1, Nat.cast_one, div_one]

/-- **Archimedean Herbrand quotients**: for infinite places `w ∣ v` with `L_w / K_v` cyclic,
`h(Gal(L_w/K_v), L_wˣ) = [L_w : K_v]` (`2` for `ℂ/ℝ`, `1` for the trivial extension). (NSW (7.1.1)
proof, (7.2.17).)

`h = #H²(Gal(L_w/K_v), L_wˣ)`
(`groupCohomology.herbrandG_ofAlgebraAutOnUnits_eq_natCard_groupCohomology_two`: `Ĥ⁰ ≅ Ĥ² = H²`
and `Ĥ⁻¹ ≅ Ĥ¹ = H¹ = 0`), and the archimedean invariant map
`inv : H² ≃+ (1/[L_w:K_v])ℤ/ℤ ≅ ℤ/[L_w:K_v]` counts `H²`. -/
-- blueprint: thm:arch-herbrand
theorem herbrandG_units (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    ∀ [FiniteDimensional v.Completion w.Completion] [IsCyclic Gal(w.Completion/v.Completion)],
      letI := IsCyclic.commGroup (α := Gal(w.Completion/v.Completion))
      groupCohomology.herbrandG (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) =
        Module.finrank v.Completion w.Completion := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  intro _ _
  rw [groupCohomology.herbrandG_ofAlgebraAutOnUnits_eq_natCard_groupCohomology_two,
    Nat.card_congr ((inv v w).toEquiv.trans
      (cyclicTargetAddEquivZMod Module.finrank_pos.ne').toEquiv), Nat.card_zmod]

end NumberField.InfinitePlace

/-- In a finite group with at most two elements, any two elements different from `1` are equal. -/
-- blueprint: thm:arch-norm-index
theorem eq_of_ne_one_of_natCard_le_two {G : Type*} [Group G] [Finite G] (hG : Nat.card G ≤ 2)
    {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) : x = y := by
  by_contra hxy
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hG
  exact hG.not_gt (Fintype.two_lt_card_iff.2 ⟨1, x, y, hx.symm, hy.symm, hxy⟩)

/-- A finite group with at most two elements is commutative. -/
-- blueprint: thm:arch-norm-index
theorem isMulCommutative_of_natCard_le_two {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G ≤ 2) : IsMulCommutative G :=
  .of_comm fun x y ↦ by
    by_cases hx : x = 1
    · rw [hx, one_mul, mul_one]
    by_cases hy : y = 1
    · rw [hy, one_mul, mul_one]
    rw [eq_of_ne_one_of_natCard_le_two hG hx hy]

/-- The only subgroups of a finite group with at most two elements are `⊥` and `⊤` (the analogue of
Mathlib's `Subgroup.eq_bot_or_eq_top_of_prime_card` that includes the trivial group). -/
-- blueprint: thm:arch-norm-index
theorem Subgroup.eq_bot_or_eq_top_of_natCard_le_two {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G ≤ 2) (H : Subgroup G) : H = ⊥ ∨ H = ⊤ := by
  refine H.bot_or_exists_ne_one.imp_right fun ⟨x, hxH, hx⟩ ↦ (Subgroup.eq_top_iff' H).2 fun y ↦ ?_
  by_cases hy : y = 1
  · exact hy ▸ H.one_mem
  · exact eq_of_ne_one_of_natCard_le_two hG hx hy ▸ hxH

/-- A group whose multiplication is commutative (the mixin `IsMulCommutative`) is its own
abelianization: `Abelianization.of` is an isomorphism, with inverse
`Abelianization.lift (MonoidHom.id H)`. (The `IsMulCommutative` form of Mathlib's
`Group.Abelianization.equivOfComm`, which asks for a bundled `CommGroup`.) -/
-- blueprint: thm:arch-norm-index
def Group.Abelianization.equivOfIsMulCommutative {H : Type*} [Group H] [IsMulCommutative H] :
    H ≃* Abelianization H where
  toFun := Abelianization.of
  invFun := Abelianization.lift (MonoidHom.id H)
  left_inv _ := rfl
  right_inv y := QuotientGroup.induction_on y fun _ ↦ rfl
  map_mul' := map_mul _

namespace TateCohomology

/-- A `G`-module `C` over a finite group whose only subgroups are `⊥` and `⊤` (e.g. a group of
order at most two, `Subgroup.eq_bot_or_eq_top_of_natCard_le_two`) is a class module as soon as
`Ĥ¹(G, C) = 0` and `Ĥ²(G, C)` is cyclic of order `#G`: at `H = ⊤` the two conditions are
transported along CFT_clean's `TateCohomology.tateCohomologyResTopIso`, and the trivial subgroup
has no cohomology in positive degrees. (NSW (3.1.3).) -/
-- blueprint: thm:arch-norm-index
theorem isClassModule_of_forall_eq_bot_or_eq_top {G : Type} [Group G] [Finite G]
    (hG : ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤) (C : Rep ℤ G)
    (h1 : letI := Fintype.ofFinite G; Limits.IsZero (tateCohomology C 1))
    (h2 : letI := Fintype.ofFinite G; Nonempty (tateCohomology C 2 ≃+ ZMod (Nat.card G))) :
    IsClassModule C := by
  intro H
  rcases hG H with rfl | rfl
  · -- the trivial subgroup: `Ĥⁿ = Hⁿ = 0` for `n = 1, 2`
    refine ⟨(isZero_groupCohomology_succ_of_subsingleton _ 0).of_iso
      (tateCohomologyIsoGroupCohomology _ 1), ⟨?_⟩⟩
    have : Subsingleton (tateCohomology (Rep.res (⊥ : Subgroup G).subtype C) 2) :=
      ModuleCat.subsingleton_of_isZero ((isZero_groupCohomology_succ_of_subsingleton _ 1).of_iso
        (tateCohomologyIsoGroupCohomology _ 2))
    have : Unique (tateCohomology (Rep.res (⊥ : Subgroup G).subtype C) 2) := uniqueOfSubsingleton 0
    exact (AddEquiv.ofUnique (N := ZMod 1)).trans
      (ZMod.ringEquivCongr Subgroup.card_bot.symm).toAddEquiv
  · obtain ⟨e⟩ := h2
    exact ⟨h1.of_iso (tateCohomologyResTopIso C 1),
      ⟨((tateCohomologyResTopIso C 2).toLinearEquiv.toAddEquiv.trans e).trans
        (ZMod.ringEquivCongr Subgroup.card_top.symm).toAddEquiv⟩⟩

end TateCohomology

namespace ClassFieldTheory

/-- If `I : H²(G, C) ≃+ (1/n)ℤ/ℤ`, then `I⁻¹(1/n)` (read in `Ĥ²(G, C)`) is a fundamental class, a
generator of `Ĥ²(G, C)` (the argument of local-cft's
`LocalField.isFundamentalClass_fundamentalClass`, for any such `I`). (NSW (3.1.3).) -/
-- blueprint: thm:arch-norm-index
theorem isFundamentalClass_symm_cyclicGen {G : Type} [Group G] [Finite G] (C : Rep ℤ G) {n : ℕ}
    (I : groupCohomology C 2 ≃+ cyclicTarget n) :
    TateCohomology.IsFundamentalClass C
      ((TateCohomology.tateCohomologyIsoGroupCohomology C 2).inv.hom
        (I.symm ⟨cyclicGen n, AddSubgroup.mem_zmultiples _⟩)) := by
  rw [TateCohomology.isFundamentalClass_iff, eq_top_iff]
  intro y _
  set i := TateCohomology.tateCohomologyIsoGroupCohomology C 2
  -- `I (i y) = k • (1/n)`, hence `i y = k • I⁻¹(1/n)`
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (I (i.hom.hom y)).property
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩
  have hx : k • I.symm ⟨cyclicGen n, AddSubgroup.mem_zmultiples _⟩ = i.hom.hom y := by
    rw [← map_zsmul, AddEquiv.symm_apply_eq]
    exact Subtype.ext hk
  rw [← map_zsmul, hx, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]

variable (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]

/-- **The norm residue isomorphism of a class module of units**: for a finite Galois extension
`E / F` such that `Eˣ` is a class module for `Gal(E/F)` (`hC`) and a fundamental class
`u ∈ H²(Gal(E/F), Eˣ)` (`hu`), CFT_clean's reciprocity homomorphism `ClassFieldTheory.finiteRec`
at a cocycle representing `u`, precomposed with `Fˣ → (Eˣ)^{Gal(E/F)} = H⁰(Gal(E/F), Eˣ)`, induces
`Fˣ / N_{E/F}(Eˣ) ≃* Gal(E/F)ᵃᵇ`: its kernel is the norm group (local-cft's
`ClassFieldTheory.finiteRec_ofAlgebraAutOnUnits_H0Iso_inv_eq_zero_iff`) and it is onto because
`finiteRec` is and `(Eˣ)^{Gal(E/F)} = Fˣ`. The map does not depend on the cocycle: it is
characterised by `hOneQModZIsoHom_unitsNormResidueMulEquiv_mk` (NSW (7.2.12)). This is the
field-generic core of local-cft's `LocalField.normResidueMulEquiv`, which is its instance at
`LocalField.fundamentalClass`. (NSW (3.1.6): the reciprocity isomorphism `ρ⁻¹` read on `Fˣ`.) -/
-- blueprint: thm:arch-norm-index
def unitsNormResidueMulEquiv (hC : TateCohomology.IsClassModule (Rep.ofAlgebraAutOnUnits F E))
    (u : groupCohomology (Rep.ofAlgebraAutOnUnits F E) 2)
    (hu : TateCohomology.IsFundamentalClass (Rep.ofAlgebraAutOnUnits F E)
      ((TateCohomology.tateCohomologyIsoGroupCohomology (Rep.ofAlgebraAutOnUnits F E) 2).inv.hom
        u)) :
    Fˣ ⧸ (Units.map (Algebra.norm F : E →* F)).range ≃* Group.Abelianization Gal(E/F) :=
  letI : DecidableEq Gal(E/F) := Classical.decEq _
  -- a cocycle `c` representing `u`
  have hc := (ModuleCat.epi_iff_surjective
    (groupCohomology.H2π (Rep.ofAlgebraAutOnUnits F E))).1 inferInstance u
  have hγ : TateCohomology.IsFundamentalClass (Rep.ofAlgebraAutOnUnits F E)
      (TateCohomology.tateClassOfCocycle (Rep.ofAlgebraAutOnUnits F E) hc.choose) := by
    rw [← hc.choose_spec] at hu
    exact hu
  -- `Fˣ → (Eˣ)^{Gal(E/F)}`, `x ↦ x`
  let ι : Additive Fˣ →+ (Rep.ofAlgebraAutOnUnits F E).ρ.invariants :=
    { toFun := fun x ↦ ⟨Additive.ofMul (Units.map (algebraMap F E : F →* E) x.toMul),
        fun σ ↦ Additive.toMul.injective <| Units.ext <| σ.commutes _⟩
      map_zero' := Subtype.ext <| Additive.toMul.injective <| Units.ext (map_one _)
      map_add' := fun _ _ ↦
        Subtype.ext <| Additive.toMul.injective <| Units.ext (map_mul _ _ _) }
  -- `Fˣ → (Eˣ)^{Gal(E/F)} ≅ H⁰(Gal(E/F), Eˣ) → Gal(E/F)ᵃᵇ`
  let rec_E : Additive Fˣ →+ Additive (Group.Abelianization Gal(E/F)) :=
    ((finiteRec (Rep.ofAlgebraAutOnUnits F E) hc.choose hC hγ).hom.toAddMonoidHom.comp
      (groupCohomology.H0Iso (Rep.ofAlgebraAutOnUnits F E)).inv.hom.toAddMonoidHom).comp ι
  -- the kernel of `rec_E` is exactly the norm group
  have hker (x : Fˣ) : MonoidHom.toAdditive.symm rec_E x = 1 ↔
      x ∈ (Units.map (Algebra.norm F : E →* F)).range :=
    toMul_eq_one.trans (finiteRec_ofAlgebraAutOnUnits_H0Iso_inv_eq_zero_iff F hc.choose hC hγ x
      (ι (Additive.ofMul x)) rfl)
  MulEquiv.ofBijective
    (QuotientGroup.lift _ (MonoidHom.toAdditive.symm rec_E) fun x hx ↦ (hker x).2 hx)
    ⟨(injective_iff_map_eq_one _).2 fun q ↦ QuotientGroup.induction_on q fun x hx ↦
        (QuotientGroup.eq_one_iff x).2 ((hker x).1 hx),
      fun a ↦ by
        obtain ⟨h, hh⟩ := finiteRec_surjective (Rep.ofAlgebraAutOnUnits F E) hc.choose hC hγ
          (Additive.ofMul a)
        generalize hw : (groupCohomology.H0Iso (Rep.ofAlgebraAutOnUnits F E)).hom.hom h = w
        -- `w ∈ (Eˣ)^{Gal(E/F)}` comes from `Fˣ`
        obtain ⟨k, hk⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
          ((Additive.toMul (w.val : Additive Eˣ) : Eˣ) : E)).2 fun σ ↦
            congrArg (fun u : Additive Eˣ ↦ ((Additive.toMul u : Eˣ) : E)) (w.property σ)
        have hk0 : k ≠ 0 := by
          rintro rfl
          rw [map_zero] at hk
          exact (Additive.toMul (w.val : Additive Eˣ)).ne_zero hk.symm
        refine ⟨QuotientGroup.mk (Units.mk0 k hk0), ?_⟩
        have hι : ι (Additive.ofMul (Units.mk0 k hk0)) = w :=
          Subtype.ext <| Additive.toMul.injective <| Units.ext hk
        have hrec : (finiteRec _ _ hC hγ).hom ((groupCohomology.H0Iso _).inv.hom
            (ι (Additive.ofMul (Units.mk0 k hk0)))) = Additive.ofMul a := by
          rw [hι, ← hw, ModuleCat.inv_hom_apply]
          exact hh
        exact congrArg Additive.toMul hrec⟩

/-- **The cup-product formula for `unitsNormResidueMulEquiv`** (NSW (7.2.12)): for `x ∈ Fˣ`, read
as `a ∈ (Eˣ)^{Gal(E/F)}`, and a character `χ ∈ H¹(Gal(E/F), ℚ/ℤ)`,
`χ((x, E/F)) = I(a ∪ δχ)` for every additive `I : H²(Gal(E/F), Eˣ) → ℚ/ℤ` with
`I(u) = 1/[E:F]`, where `a ∪ δχ` is the image of `δχ ∈ H²(Gal(E/F), ℤ)` under `ℤ → Eˣ`, `m ↦ aᵐ`
(local-cft's `ClassFieldTheory.hOneQModZIsoHom_finiteRec_H0Iso_inv`). The right-hand side does not
mention the cocycle chosen in the construction. -/
-- blueprint: thm:arch-norm-index
theorem hOneQModZIsoHom_unitsNormResidueMulEquiv_mk
    (hC : TateCohomology.IsClassModule (Rep.ofAlgebraAutOnUnits F E))
    (u : groupCohomology (Rep.ofAlgebraAutOnUnits F E) 2)
    (hu : TateCohomology.IsFundamentalClass (Rep.ofAlgebraAutOnUnits F E)
      ((TateCohomology.tateCohomologyIsoGroupCohomology (Rep.ofAlgebraAutOnUnits F E) 2).inv.hom
        u))
    (I : groupCohomology (Rep.ofAlgebraAutOnUnits F E) 2 →+ ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})
    (hI : I u = Submodule.Quotient.mk ((1 : ℚ) / Nat.card Gal(E/F))) (x : Fˣ)
    (a : (Rep.ofAlgebraAutOnUnits F E).ρ.invariants)
    (ha : (a : Rep.ofAlgebraAutOnUnits F E) =
      Additive.ofMul (Units.map (algebraMap F E : F →* E) x))
    (χ : groupCohomology (TateCohomology.QZMod (G := Gal(E/F))) 1) :
    (TateCohomology.hOneQModZIsoHom Gal(E/F)).hom.hom χ
        (Additive.ofMul (unitsNormResidueMulEquiv F E hC u hu (QuotientGroup.mk x))) =
      I ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom
        ((TateCohomology.hTwoZIsoHOneQModZ Gal(E/F)).inv.hom χ)) := by
  let : DecidableEq Gal(E/F) := Classical.decEq _
  -- the formula holds at every cocycle representing `u`
  have key (c : groupCohomology.cocycles₂ (Rep.ofAlgebraAutOnUnits F E))
      (hc : (groupCohomology.H2π (Rep.ofAlgebraAutOnUnits F E)).hom c = u)
      (hγ : TateCohomology.IsFundamentalClass (Rep.ofAlgebraAutOnUnits F E)
        (TateCohomology.tateClassOfCocycle (Rep.ofAlgebraAutOnUnits F E) c)) :=
    hOneQModZIsoHom_finiteRec_H0Iso_inv (Rep.ofAlgebraAutOnUnits F E) c hC hγ I (hc ▸ hI) a χ
  obtain ⟨a, ha_mem⟩ := a
  dsimp only at ha
  subst ha
  exact key _ (Exists.choose_spec
    (p := fun c ↦ (groupCohomology.H2π (Rep.ofAlgebraAutOnUnits F E)).hom c = u) _) _

end ClassFieldTheory

namespace Real

/-- `N_{ℂ/ℝ}(ℂˣ) = ℝ_{>0}`: the norm `z z̄ = |z|²` (`Algebra.norm_complex_apply`) of a unit is
positive, and `r = N(√r)` for `r > 0`. (NSW (7.2.17).) -/
-- blueprint: thm:arch-norm-index
theorem range_norm_complex :
    (Units.map (Algebra.norm ℝ : ℂ →* ℝ)).range = Units.posSubgroup ℝ := by
  ext x
  rw [MonoidHom.mem_range, Units.mem_posSubgroup]
  constructor
  · rintro ⟨z, rfl⟩
    rw [Units.coe_map, Algebra.norm_complex_apply]
    exact Complex.normSq_pos.2 z.ne_zero
  · intro hx
    refine ⟨Units.mk0 (Real.sqrt x : ℂ) (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hx).ne'),
      Units.ext ?_⟩
    rw [Units.coe_map, Units.val_mk0, Algebra.norm_complex_apply, Complex.normSq_ofReal,
      Real.mul_self_sqrt hx.le]

end Real

namespace NumberField.InfinitePlace

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- At infinite places `w ∣ v`, `L_w` is finite-dimensional over `K_v` (of dimension `1` or `2`,
Mathlib's `IsUnramified.finrank_eq_one`, `IsRamified.finrank_eq_two`), for any extension `L / K`. -/
-- blueprint: thm:arch-norm-index
theorem finiteDimensional_completion_of_liesOver (v : InfinitePlace K) (w : InfinitePlace L)
    [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    FiniteDimensional v.Completion w.Completion := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  refine .of_finrank_pos ?_
  rcases w.isUnramified_or_isRamified K with h | h
  · rw [h.finrank_eq_one v]
    exact one_pos
  · rw [h.finrank_eq_two v]
    exact two_pos

/-- At infinite places `w ∣ v`, `L_w / K_v` is Galois, for any extension `L / K`: it is trivial if
`w` is unramified over `K`, and `ℂ / ℝ` otherwise, where `Gal(L_w/K_v) ≅ Gal(ℂ/ℝ)`
(`AlgEquiv.autCongrOfRingEquiv`) has order `2 = [L_w : K_v]`. -/
-- blueprint: thm:arch-norm-index
theorem isGalois_completion_of_liesOver (v : InfinitePlace K) (w : InfinitePlace L)
    [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    IsGalois v.Completion w.Completion := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  have := finiteDimensional_completion_of_liesOver v w
  refine IsGalois.of_card_aut_eq_finrank _ _ ?_
  rcases w.isUnramified_or_isRamified K with h | h
  · have := h.subsingleton_algEquiv v
    rw [h.finrank_eq_one v, Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, inferInstance⟩
  · rw [h.finrank_eq_two v, ← Complex.natCard_algEquivReal]
    exact Nat.card_congr (AlgEquiv.autCongrOfRingEquiv _ _
      (IsRamified.ringEquivComplexOfIsComplex_algebraMap h)).toEquiv

/-- At infinite places `w ∣ v`, `#Gal(L_w/K_v) = [L_w : K_v] ≤ 2`. -/
-- blueprint: thm:arch-norm-index
theorem natCard_algEquiv_completion_le_two (v : InfinitePlace K) (w : InfinitePlace L)
    [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    Nat.card Gal(w.Completion/v.Completion) ≤ 2 := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  have := finiteDimensional_completion_of_liesOver v w
  have := isGalois_completion_of_liesOver v w
  rw [IsGalois.card_aut_eq_finrank]
  exact finrank_completion_le_two v w

/-- At infinite places `w ∣ v`, `L_wˣ` is a class module for `Gal(L_w/K_v)`: the only subgroups
are `1` and `Gal(L_w/K_v)` (`#Gal(L_w/K_v) ≤ 2`), `Ĥ¹(Gal(L_w/K_v), L_wˣ) = 0` by Hilbert 90
(`groupCohomology.H1ofAutOnUnitsUnique`), and `Ĥ² = H² ≅ (1/n)ℤ/ℤ ≅ ℤ/n` with
`n = [L_w : K_v] = #Gal(L_w/K_v)` (`NumberField.InfinitePlace.inv`). (NSW (3.1.3), (7.2.17).) -/
-- blueprint: thm:arch-norm-index
theorem isClassModule_units (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    haveI := finiteDimensional_completion_of_liesOver v w
    TateCohomology.IsClassModule (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  have := finiteDimensional_completion_of_liesOver v w
  have := isGalois_completion_of_liesOver v w
  refine TateCohomology.isClassModule_of_forall_eq_bot_or_eq_top
    (Subgroup.eq_bot_or_eq_top_of_natCard_le_two (natCard_algEquiv_completion_le_two v w)) _ ?_ ?_
  · have : Subsingleton (groupCohomology (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) 1) :=
      (groupCohomology.H1ofAutOnUnitsUnique _ _).instSubsingleton
    exact (ModuleCat.isZero_of_subsingleton _).of_iso
      (TateCohomology.tateCohomologyIsoGroupCohomology _ 1)
  · exact ⟨((TateCohomology.tateCohomologyIsoGroupCohomology _ 2).toLinearEquiv.toAddEquiv.trans
      (inv v w)).trans ((cyclicTargetAddEquivZMod Module.finrank_pos.ne').trans
        (ZMod.ringEquivCongr (IsGalois.card_aut_eq_finrank _ _).symm).toAddEquiv)⟩

/-- At an infinite place `w ∣ v` ramified over `K` (`v` real, `w` complex), the norms from `L_w`
are the positive elements of `K_v ≅ ℝ`: along `K_v ≅ ℝ`, `L_w ≅ ℂ` the norm of `L_w / K_v` is the
norm `|z|²` of `ℂ / ℝ` (`Algebra.norm_eq_of_equiv_equiv`, `Real.range_norm_complex`).
(NSW (7.2.17).) -/
-- blueprint: thm:arch-norm-index
theorem IsRamified.mem_range_norm_iff {v : InfinitePlace K} {w : InfinitePlace L} [w.LiesOver v]
    (h : w.IsRamified K) (x : (v.Completion)ˣ) :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    x ∈ (Units.map (Algebra.norm v.Completion : w.Completion →* v.Completion)).range ↔
      0 < Completion.ringEquivRealOfIsReal (h.liesOver_isReal_under w v) x := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  set e := Completion.ringEquivRealOfIsReal (h.liesOver_isReal_under w v)
  set f := Completion.ringEquivComplexOfIsComplex h.isComplex
  -- `N_{L_w/K_v} = N_{ℂ/ℝ}` along `K_v ≅ ℝ`, `L_w ≅ ℂ`
  have hN (y : w.Completion) : e (Algebra.norm v.Completion y) = Algebra.norm ℝ (f y) := by
    rw [Algebra.norm_eq_of_equiv_equiv e f (RingHom.ext fun r ↦
      (h.ringEquivComplexOfIsComplex_algebraMap r).symm) y, RingEquiv.apply_symm_apply]
  constructor
  · rintro ⟨y, rfl⟩
    rw [Units.coe_map, hN, Algebra.norm_complex_apply]
    exact Complex.normSq_pos.2 ((map_ne_zero f).2 y.ne_zero)
  · intro hx
    refine ⟨Units.mk0 (f.symm (Real.sqrt (e x) : ℂ)) ?_, Units.ext (e.injective ?_)⟩
    · rw [ne_eq, map_eq_zero_iff _ f.symm.injective, Complex.ofReal_eq_zero]
      exact (Real.sqrt_pos.2 hx).ne'
    · rw [Units.coe_map, Units.val_mk0, hN, RingEquiv.apply_symm_apply,
        Algebra.norm_complex_apply, Complex.normSq_ofReal, Real.mul_self_sqrt hx.le]

/-- The archimedean norm residue isomorphism `K_vˣ / N(L_wˣ) ≃* Gal(L_w/K_v)` for infinite places
`w ∣ v` (the sign map at a real place becoming complex); unique, both groups having order at most
two, and characterised as in NSW (7.2.12) by `χ((a, L_w/K_v)) = inv(a ∪ δχ)`. (NSW (7.2.17).)

The explicit composite of CFT_clean's reciprocity homomorphism `ClassFieldTheory.finiteRec` for the
class module `L_wˣ` of `Gal(L_w/K_v)` (`isClassModule_units`) at the fundamental class
`inv⁻¹(1/[L_w:K_v])` (`ClassFieldTheory.isFundamentalClass_symm_cyclicGen`; `inv⁻¹(1/2)` for
`ℂ/ℝ`), read on `K_vˣ` (`ClassFieldTheory.unitsNormResidueMulEquiv`), with
`Gal(L_w/K_v)ᵃᵇ ≅ Gal(L_w/K_v)` (`Group.Abelianization.equivOfIsMulCommutative`, a group of order at
most two being commutative). Pins: `char_normResidueMulEquiv_eq_inv_cup` (NSW (7.2.12)),
`IsRamified.normResidueMulEquiv_mk_eq_one_iff` (the sign) and `eq_normResidueMulEquiv`
(uniqueness). -/
-- blueprint: thm:arch-norm-index
def normResidueMulEquiv (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    (v.Completion)ˣ ⧸
        (Units.map (Algebra.norm v.Completion : w.Completion →* v.Completion)).range ≃*
      Gal(w.Completion/v.Completion) :=
  letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  haveI := finiteDimensional_completion_of_liesOver v w
  haveI := isGalois_completion_of_liesOver v w
  haveI := isMulCommutative_of_natCard_le_two (natCard_algEquiv_completion_le_two v w)
  (unitsNormResidueMulEquiv v.Completion w.Completion (isClassModule_units v w)
    ((inv v w).symm ⟨cyclicGen _, AddSubgroup.mem_zmultiples _⟩)
    (isFundamentalClass_symm_cyclicGen _ (inv v w))).trans
    Group.Abelianization.equivOfIsMulCommutative.symm

/-- **The cup-product formula at infinite places** (NSW (7.2.12)): for `x ∈ K_vˣ`, read as
`a ∈ (L_wˣ)^{Gal(L_w/K_v)}`, and a character `χ ∈ H¹(Gal(L_w/K_v), ℚ/ℤ)`,
`χ((x, L_w/K_v)) = inv_v(a ∪ δχ)`, where `a ∪ δχ` is the image of `δχ ∈ H²(Gal(L_w/K_v), ℤ)` under
`ℤ → L_wˣ`, `m ↦ aᵐ` (the archimedean form of local-cft's
`ClassFieldTheory.hOneQModZIsoHom_finiteRec_H0Iso_inv`). (NSW (7.2.12), (7.2.17).) -/
-- blueprint: thm:arch-norm-index
theorem char_normResidueMulEquiv_eq_inv_cup (v : InfinitePlace K) (w : InfinitePlace L)
    [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    ∀ [FiniteDimensional v.Completion w.Completion] (x : (v.Completion)ˣ)
      (a : (Rep.ofAlgebraAutOnUnits v.Completion w.Completion).ρ.invariants),
      (a : Rep.ofAlgebraAutOnUnits v.Completion w.Completion) =
          Additive.ofMul (Units.map (algebraMap v.Completion w.Completion :
            v.Completion →* w.Completion) x) →
      ∀ χ : groupCohomology (TateCohomology.QZMod (G := Gal(w.Completion/v.Completion))) 1,
        (TateCohomology.hOneQModZIsoHom _).hom.hom χ
            (Additive.ofMul (Group.Abelianization.of
              (normResidueMulEquiv v w (QuotientGroup.mk x)))) =
          (QuotientAddGroup.quotientAddEquivOfEq
              (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))).symm
            (inv v w ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom
              ((TateCohomology.hTwoZIsoHOneQModZ _).inv.hom χ)) : QModZ) := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  intro _ x a ha χ
  have := isGalois_completion_of_liesOver v w
  have := isMulCommutative_of_natCard_le_two (natCard_algEquiv_completion_le_two v w)
  -- `inv_v`, read in `ℚ ⧸ span ℤ {1}`
  let E := QuotientAddGroup.quotientAddEquivOfEq
    (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))
  let I : groupCohomology (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) 2 →+
      ℚ ⧸ Submodule.span ℤ {(1 : ℚ)} :=
    E.symm.toAddMonoidHom.comp ((cyclicTarget _).subtype.comp (inv v w).toAddMonoidHom)
  have hIapp (z) : I z = E.symm (inv v w z : QModZ) := rfl
  -- `I` is normalised at the fundamental class: `inv_v(inv_v⁻¹(1/n)) = 1/n`, `n = #Gal(L_w/K_v)`
  have hI : I ((inv v w).symm ⟨cyclicGen _, AddSubgroup.mem_zmultiples _⟩) =
      Submodule.Quotient.mk ((1 : ℚ) / Nat.card Gal(w.Completion/v.Completion)) := by
    rw [hIapp, AddEquiv.apply_symm_apply, IsGalois.card_aut_eq_finrank]
    rfl
  rw [show Group.Abelianization.of (normResidueMulEquiv v w (QuotientGroup.mk x)) =
      unitsNormResidueMulEquiv v.Completion w.Completion (isClassModule_units v w)
        ((inv v w).symm ⟨cyclicGen _, AddSubgroup.mem_zmultiples _⟩)
        (isFundamentalClass_symm_cyclicGen _ (inv v w)) (QuotientGroup.mk x) from
    Group.Abelianization.equivOfIsMulCommutative.apply_symm_apply _]
  exact hOneQModZIsoHom_unitsNormResidueMulEquiv_mk _ _ _ _ _ I hI x a ha χ

/-- **The sign at a real place becoming complex**: for `w ∣ v` ramified over `K`, the norm residue
symbol `(x, L_w/K_v)` is trivial exactly when `x > 0` in `K_v ≅ ℝ`. (NSW (7.2.17).) -/
-- blueprint: thm:arch-norm-index
theorem IsRamified.normResidueMulEquiv_mk_eq_one_iff {v : InfinitePlace K} {w : InfinitePlace L}
    [w.LiesOver v] (h : w.IsRamified K) (x : (v.Completion)ˣ) :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    normResidueMulEquiv v w (QuotientGroup.mk x) = 1 ↔
      0 < Completion.ringEquivRealOfIsReal (h.liesOver_isReal_under w v) x := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  rw [MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff]
  exact h.mem_range_norm_iff x

/-- `NumberField.InfinitePlace.normResidueMulEquiv` is the only isomorphism
`K_vˣ / N(L_wˣ) ≃* Gal(L_w/K_v)`: `Gal(L_w/K_v)` has at most two elements, so an isomorphism onto it
sends every nontrivial class to the unique nontrivial element. -/
-- blueprint: thm:arch-norm-index
theorem eq_normResidueMulEquiv (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v] :
    letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
    ∀ f : (v.Completion)ˣ ⧸
        (Units.map (Algebra.norm v.Completion : w.Completion →* v.Completion)).range ≃*
      Gal(w.Completion/v.Completion), f = normResidueMulEquiv v w := by
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  have := finiteDimensional_completion_of_liesOver v w
  intro f
  refine MulEquiv.ext fun q ↦ ?_
  by_cases hq : q = 1
  · rw [hq, map_one, map_one]
  · exact eq_of_ne_one_of_natCard_le_two (natCard_algEquiv_completion_le_two v w)
      (f.map_ne_one_iff.2 hq) ((normResidueMulEquiv v w).map_ne_one_iff.2 hq)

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

/-- `[ℝˣ : N_{ℂ/ℝ}(ℂˣ)] = 2`: the norms from `ℂ` are the positive reals (`Real.range_norm_complex`),
of index `2` in `ℝˣ` (Mathlib's `Units.index_posSubgroup`). (NSW (7.2.17).) -/
-- blueprint: thm:arch-norm-index
theorem index_range_norm_complex :
    (Units.map (Algebra.norm ℝ : ℂ →* ℝ)).range.index = 2 := by
  rw [range_norm_complex, Units.index_posSubgroup]

end Real

namespace IsGlobalField.Place

variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]

/-- The local invariant map at a place `w` over `w|_K`: `LocalField.inv` at finite places and
`NumberField.InfinitePlace.inv` at infinite places; the canonical (`w|_K`-indexed) form of
`IsGlobalField.Place.inv`. (NSW (8.1.10): `inv_{K_𝔭|k_𝔭}`.) -/
-- blueprint: def:place-inv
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

/-- At the canonical `w|_K`, the transported invariant map `inv` is `invComap` (the unfolding
lemma of the `LiesOver` transport, by `rfl`). -/
-- blueprint: def:place-inv
theorem inv_comap [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (w : Place L) :
    inv (w.comap K) w = invComap K w :=
  rfl

/-- At finite places `w ∣ v`, `inv` is local-cft's `LocalField.inv` for the algebra `K_v → L_w` of
the places (`Place.algebraOfLiesOver`), whatever the proof of `w|_K = v`: after substituting
`v := w|_K` both sides are `invComap`. -/
-- blueprint: thm:place-inv-inf-res
theorem inv_inl [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (v : FinitePlace K)
    (w : FinitePlace L) [LiesOver (.inl w) (.inl v)] :
    letI : Algebra v.completion w.completion := algebraOfLiesOver (.inl v) (.inl w)
    haveI : FiniteDimensional v.completion w.completion :=
      finiteDimensional_completion (.inl v) (.inl w)
    haveI : IsGalois v.completion w.completion := isGalois_completion K (.inl v) (.inl w)
    inv (.inl v) (.inl w) = LocalField.inv v.completion w.completion := by
  obtain ⟨h⟩ := ‹LiesOver (.inl w) (.inl v)›
  cases h
  rfl

/-- At finite places `w ∣ v`, the algebra `K_v → L_w` of the places (`Place.algebraOfLiesOver`) is a
valuative extension (`FinitePlace.instValuativeExtensionCompletion`, after substituting
`v := w|_K`), so `LocalField.*` statements over a tower of completions apply to it. -/
-- blueprint: thm:place-inv-inf-res
theorem valuativeExtension_completion_inl [Algebra.IsAlgebraic K L] (v : FinitePlace K)
    (w : FinitePlace L) [LiesOver (.inl w) (.inl v)] :
    letI : Algebra v.completion w.completion := algebraOfLiesOver (.inl v) (.inl w)
    ValuativeExtension v.completion w.completion := by
  obtain ⟨h⟩ := ‹LiesOver (.inl w) (.inl v)›
  cases h
  exact FinitePlace.instValuativeExtensionCompletion

/-- Restriction maps infinite places to infinite places: if `w ∣ v` and `w` is infinite, so is
`v = w|_K`. -/
-- blueprint: thm:place-inv-inf-res
theorem mem_infinitePlaces_of_liesOver [Algebra.IsAlgebraic K L] (v : Place K) (w : Place L)
    [w.LiesOver v] (hw : w ∈ infinitePlaces L) : v ∈ infinitePlaces K := by
  obtain ⟨rfl⟩ := ‹w.LiesOver v›
  obtain ⟨w, rfl⟩ := hw
  exact ⟨_, rfl⟩

/-- At infinite places `w ∣ v`, `[L_w : K_v] ≤ 2` for the algebra of the places
(`NumberField.InfinitePlace.finrank_completion_le_two`, after substituting `v := w|_K`). -/
-- blueprint: thm:place-inv-inf-res
theorem finrank_completion_le_two_of_mem_infinitePlaces [Algebra.IsAlgebraic K L] (v : Place K)
    (w : Place L) [w.LiesOver v] (hw : w ∈ infinitePlaces L) :
    Module.finrank v.completion w.completion ≤ 2 := by
  obtain ⟨rfl⟩ := ‹w.LiesOver v›
  obtain ⟨w, rfl⟩ := hw
  exact NumberField.InfinitePlace.finrank_completion_le_two _ _

/-- A nonzero class of `H²(Gal(L_w/K_v), L_wˣ)` forces `[L_w : K_v] ≥ 2`: `inv` is an isomorphism
onto `(1/[L_w:K_v])ℤ/ℤ`, which is `0` for `[L_w : K_v] ≤ 1`
(`ClassFieldTheory.cyclicTarget_eq_bot_of_le_one`). -/
-- blueprint: thm:place-inv-inf-res
theorem two_le_finrank_completion_of_ne_zero [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (v : Place K) (w : Place L) [w.LiesOver v]
    {x : groupCohomology (Rep.ofAlgebraAutOnUnits v.completion w.completion) 2} (hx : x ≠ 0) :
    2 ≤ Module.finrank v.completion w.completion := by
  by_contra h
  have : Subsingleton (cyclicTarget (Module.finrank v.completion w.completion)) := by
    rw [cyclicTarget_eq_bot_of_le_one (Nat.le_of_lt_succ (not_le.1 h))]
    infer_instance
  exact hx ((inv v w).injective (Subsingleton.elim _ _))

/-- **Inflation** for the local invariant maps at all places, the identity of `LocalField.inv_inf`:
for places `w' ∣ w ∣ v` of `K ⊆ L ⊆ L'`, `inv_{L'_{w'}/K_v} ∘ inf = inv_{L_w/K_v}` in `ℚ/ℤ`.
(NSW (7.1.4), (7.2.17).)

At finite places `inv` is `LocalField.inv` for the algebras of the places (`inv_inl`), and
local-cft's `LocalField.inv_inf` holds for any tower of finite Galois extensions of the local field
`K_v`, so it applies to `K_v ⊆ L_w ⊆ L'_{w'}` (`Place.isScalarTower_completion`,
`Place.isGalois_completion`). At infinite places the argument of
`NumberField.InfinitePlace.inv_inf` (`thm:arch-brauer`) is run on the algebras of the places
(transports along `w|_K = v`, which cannot all be the canonical ones in a tower of three places):
a nonzero class forces `[L_w : K_v] = 2` (`two_le_finrank_completion_of_ne_zero`), hence
`[L'_{w'} : L_w] = 1`, so the inflation is an isomorphism
(`groupCohomology.galoisUnitsMap_eq_galoisUnitsIso_hom`) and both sides are `1/2`
(`ClassFieldTheory.coe_cyclicTarget_eq_qmod_half_of_ne_zero`, `[L_w : K_v] ≤ 2`). -/
-- blueprint: thm:place-inv-inf-res
theorem inv_inf {L' : Type} [Field L'] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K L']
    [IsGalois K L'] [FiniteDimensional L L'] (v : Place K) (w : Place L) (w' : Place L')
    [w.LiesOver v] [w'.LiesOver w] [w'.LiesOver v]
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits v.completion w.completion) 2) :
    (inv v w' ((groupCohomology.galoisUnitsMap v.completion v.completion w.completion
        w'.completion 2).hom x) : QModZ) = inv v w x := by
  by_cases hw' : w' ∈ infinitePlaces L'
  · -- infinite places: `x ≠ 0` forces `[L_w : K_v] = 2`, hence `[L'_{w'} : L_w] = 1`
    by_cases hx : x = 0
    · rw [hx, map_zero, map_zero, map_zero, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
    have hw := mem_infinitePlaces_of_liesOver w w' hw'
    have h2 := two_le_finrank_completion_of_ne_zero v w hx
    have h1 : Module.finrank w.completion w'.completion = 1 := by
      have hmul := Module.finrank_mul_finrank v.completion w.completion w'.completion
      have hle := finrank_completion_le_two_of_mem_infinitePlaces v w' hw'
      have hpos : 0 < Module.finrank w.completion w'.completion := Module.finrank_pos
      nlinarith
    -- `L_w → L'_{w'}` is bijective, so the inflation is an isomorphism
    rw [coe_cyclicTarget_eq_qmod_half_of_ne_zero
      (finrank_completion_le_two_of_mem_infinitePlaces v w hw) ((inv v w).map_ne_zero_iff.2 hx),
      groupCohomology.galoisUnitsMap_eq_galoisUnitsIso_hom _ _ _ _ Function.bijective_id
        (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h1)]
    exact coe_cyclicTarget_eq_qmod_half_of_ne_zero
      (finrank_completion_le_two_of_mem_infinitePlaces v w' hw')
      ((inv v w').map_ne_zero_iff.2
        ((groupCohomology.galoisUnitsIso _ _ _ 2).toLinearEquiv.map_ne_zero_iff.2 hx))
  · -- finite places: local-cft's `LocalField.inv_inf` for `K_v ⊆ L_w ⊆ L'_{w'}`
    rcases v with v | v <;> rcases w with w | w <;> rcases w' with w' | w'
    · let : Algebra v.completion w.completion := algebraOfLiesOver (.inl v) (.inl w)
      let : Algebra v.completion w'.completion := algebraOfLiesOver (.inl v) (.inl w')
      let : Algebra w.completion w'.completion := algebraOfLiesOver (.inl w) (.inl w')
      have : IsScalarTower v.completion w.completion w'.completion :=
        isScalarTower_completion (.inl v) (.inl w) (.inl w')
      have : FiniteDimensional v.completion w.completion :=
        finiteDimensional_completion (.inl v) (.inl w)
      have : FiniteDimensional v.completion w'.completion :=
        finiteDimensional_completion (.inl v) (.inl w')
      have : IsGalois v.completion w.completion := isGalois_completion K (.inl v) (.inl w)
      have : IsGalois v.completion w'.completion := isGalois_completion K (.inl v) (.inl w')
      rw [inv_inl v w', inv_inl v w]
      -- the local-field instances of `K_v` are synthesized before `x` (over `Place.completion`)
      exact (LocalField.inv_inf v.completion w.completion w'.completion :) x
    -- the other cases contradict `w' ∉ S_∞` or a `LiesOver` between a finite and an infinite place
    all_goals first
      | exact (hw' ⟨_, rfl⟩).elim
      | exact (Sum.inl_ne_inr ‹LiesOver (Sum.inl _) (Sum.inr _)›.comap_eq).elim

/-- **Restriction** for the local invariant maps at all places, the identity of
`LocalField.inv_res`: for places `w ∣ v' ∣ v` of `K ⊆ K' ⊆ L`,
`inv_{L_w/K'_{v'}} ∘ res = [K'_{v'} : K_v] · inv_{L_w/K_v}`. (NSW (7.1.4), (7.2.17).)

At finite places `inv` is `LocalField.inv` for the algebras of the places (`inv_inl`), and
local-cft's `LocalField.inv_res` applies to `K_v ⊆ K'_{v'} ⊆ L_w`: `K'_{v'}` is a local field
(`FinitePlace.instIsNonarchimedeanLocalFieldCompletion`, `K'` being a global field) and a
valuative extension of `K_v` (`valuativeExtension_completion_inl`). At infinite places the argument
of `NumberField.InfinitePlace.inv_res` (`thm:arch-brauer`) is run on the algebras of the places: for
a nonzero class `[L_w : K_v] = 2` (`two_le_finrank_completion_of_ne_zero`); if
`[K'_{v'} : K_v] = 1` the restriction is an isomorphism
(`groupCohomology.galoisUnitsMap_eq_galoisUnitsIso_hom`) and both sides are `1/2`; if
`[K'_{v'} : K_v] = 2` then `[L_w : K'_{v'}] = 1`, the left side lies in `(1/1)ℤ/ℤ = 0` and
`2 • 1/2 = 0`. -/
-- blueprint: thm:place-inv-inf-res
theorem inv_res {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L]
    [IsGlobalField K] [IsGlobalField K'] [FiniteDimensional K K'] [FiniteDimensional K L]
    [IsGalois K L] [FiniteDimensional K' L] [IsGalois K' L] (v : Place K) (v' : Place K')
    (w : Place L) [v'.LiesOver v] [w.LiesOver v'] [w.LiesOver v]
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits v.completion w.completion) 2) :
    (inv v' w ((groupCohomology.galoisUnitsMap v.completion v'.completion w.completion
        w.completion 2).hom x) : QModZ) =
      Module.finrank v.completion v'.completion • (inv v w x : QModZ) := by
  by_cases hw : w ∈ infinitePlaces L
  · -- infinite places: `x ≠ 0` forces `[L_w : K_v] = 2 = [K'_{v'} : K_v] [L_w : K'_{v'}]`
    by_cases hx : x = 0
    · rw [hx, map_zero, map_zero, map_zero, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero,
        smul_zero]
    have h2 := two_le_finrank_completion_of_ne_zero v w hx
    have hle := finrank_completion_le_two_of_mem_infinitePlaces v w hw
    have hmul := Module.finrank_mul_finrank v.completion v'.completion w.completion
    have hpos₁ : 0 < Module.finrank v.completion v'.completion := Module.finrank_pos
    have hpos₂ : 0 < Module.finrank v'.completion w.completion := Module.finrank_pos
    have hle₁ : Module.finrank v.completion v'.completion ≤ 2 :=
      (Nat.le_mul_of_pos_right _ hpos₂).trans (hmul ▸ hle)
    rw [coe_cyclicTarget_eq_qmod_half_of_ne_zero hle ((inv v w).map_ne_zero_iff.2 hx)]
    rcases (by omega : Module.finrank v.completion v'.completion = 1 ∨
      Module.finrank v.completion v'.completion = 2) with h | h
    · -- `K_v → K'_{v'}` is bijective, so the restriction is an isomorphism
      rw [h, one_smul, groupCohomology.galoisUnitsMap_eq_galoisUnitsIso_hom _ _ _ _
        (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h) Function.bijective_id]
      exact coe_cyclicTarget_eq_qmod_half_of_ne_zero
        (finrank_completion_le_two_of_mem_infinitePlaces v' w hw)
        ((inv v' w).map_ne_zero_iff.2
          ((groupCohomology.galoisUnitsIso _ _ _ 2).toLinearEquiv.map_ne_zero_iff.2 hx))
    · -- `[L_w : K'_{v'}] = 1`: `inv` lands in `(1/1)ℤ/ℤ = 0`, while `2 • 1/2 = 0` in `ℚ/ℤ`
      have h' : Module.finrank v'.completion w.completion = 1 := by
        rw [h] at hmul
        omega
      have : Subsingleton (cyclicTarget (Module.finrank v'.completion w.completion)) := by
        rw [cyclicTarget_eq_bot_of_le_one h'.le]
        infer_instance
      rw [h, Subsingleton.elim (inv v' w _) 0, ZeroMemClass.coe_zero, qmod, ← map_nsmul, qmodHom,
        QuotientAddGroup.mk'_apply, eq_comm, QuotientAddGroup.eq_zero_iff]
      exact ⟨1, by norm_num⟩
  · -- finite places: local-cft's `LocalField.inv_res` for `K_v ⊆ K'_{v'} ⊆ L_w`
    rcases v with v | v <;> rcases v' with v' | v' <;> rcases w with w | w
    · let : Algebra v.completion v'.completion := algebraOfLiesOver (.inl v) (.inl v')
      let : Algebra v'.completion w.completion := algebraOfLiesOver (.inl v') (.inl w)
      let : Algebra v.completion w.completion := algebraOfLiesOver (.inl v) (.inl w)
      have : ValuativeExtension v.completion v'.completion :=
        valuativeExtension_completion_inl v v'
      have : FiniteDimensional v.completion v'.completion :=
        finiteDimensional_completion (.inl v) (.inl v')
      have : IsScalarTower v.completion v'.completion w.completion :=
        isScalarTower_completion (.inl v) (.inl v') (.inl w)
      have : FiniteDimensional v.completion w.completion :=
        finiteDimensional_completion (.inl v) (.inl w)
      have : IsGalois v.completion w.completion := isGalois_completion K (.inl v) (.inl w)
      have : FiniteDimensional v'.completion w.completion :=
        finiteDimensional_completion (.inl v') (.inl w)
      have : IsGalois v'.completion w.completion := isGalois_completion K' (.inl v') (.inl w)
      rw [inv_inl v' w, inv_inl v w]
      -- the local-field instances of `K_v` are synthesized before `x` (over `Place.completion`)
      exact (LocalField.inv_res v.completion v'.completion w.completion :) x
    -- the other cases contradict `w ∉ S_∞` or a `LiesOver` between a finite and an infinite place
    all_goals first
      | exact (hw ⟨_, rfl⟩).elim
      | exact (Sum.inl_ne_inr ‹LiesOver (Sum.inl _) (Sum.inr _)›.comap_eq).elim

/-- **Local Herbrand quotients at all places**: for a place `w ∣ v` of a finite Galois extension of
global fields with `L_w / K_v` cyclic (e.g. `L / K` cyclic), `h(Gal(L_w/K_v), L_wˣ) = [L_w : K_v]`
(`LocalField.herbrandG_units` at finite places, `NumberField.InfinitePlace.herbrandG_units` at
infinite places). (NSW (7.1.1) proof, (7.2.17).)

After substituting `v := w|_K`, a case split: at a finite place `L_w / K_v` is an extension of
nonarchimedean local fields (`FinitePlace.instIsNonarchimedeanLocalFieldCompletion`, with `L` a
global field by `IsGlobalField.of_finiteDimensional`, and
`FinitePlace.instValuativeExtensionCompletion`), Galois by `FinitePlace.isGalois_completion`, so
local-cft's `LocalField.herbrandG_units` applies; at an infinite place `L_w / K_v` is finite
(`finiteDimensional_completion_of_liesOver`) and `NumberField.InfinitePlace.herbrandG_units`
applies. -/
-- blueprint: thm:arch-herbrand
theorem herbrandG_units [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (v : Place K)
    (w : Place L) [w.LiesOver v] [IsCyclic Gal(w.completion/v.completion)] :
    letI := IsCyclic.commGroup (α := Gal(w.completion/v.completion))
    groupCohomology.herbrandG (Rep.ofAlgebraAutOnUnits v.completion w.completion) =
      Module.finrank v.completion w.completion := by
  obtain ⟨rfl⟩ := ‹w.LiesOver v›
  rcases w with w | w
  · have := IsGlobalField.of_finiteDimensional K L
    have := FinitePlace.isGalois_completion K w
    have : IsCyclic Gal(w.completion/(w.comap K).completion) := ‹_›
    exact LocalField.herbrandG_units (w.comap K).completion w.completion
  · let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    have := NumberField.InfinitePlace.finiteDimensional_completion_of_liesOver
      (w.comap (algebraMap K L)) w
    have : IsCyclic Gal(w.Completion/(w.comap (algebraMap K L)).Completion) := ‹_›
    exact NumberField.InfinitePlace.herbrandG_units (w.comap (algebraMap K L)) w

end IsGlobalField.Place
