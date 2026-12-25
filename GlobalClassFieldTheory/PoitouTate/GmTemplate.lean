/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.PoitouTate.ExactSequence
public import GlobalClassFieldTheory.InvariantMap.BrauerHasseNoether

/-!
# The 𝔾ₘ template: Poitou–Tate at `i = 2` and the Brauer group

The `i = 2` tier of the global Poitou–Tate sequence, for the multiplicative-group coefficients
`𝔾ₘ = (Kˢᵉᵖ)ˣ` (Neukirch–Schmidt–Wingberg's `K̄ˣ`, `K̄` a separable closure;
`Field.absoluteGaloisGroup.sepUnitsRep`), is the Albert–Brauer–Hasse–Noether exact sequence. This
file records the group-world bridge from the continuous cohomology `H²_cont(G_K, (Kˢᵉᵖ)ˣ)` to
`IsGlobalField`'s profinite Brauer group
`Br K = ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2` (the global analogue of
the local seam's `LocalField.continuousCohomologyShaIso`), and the compatibility of the `i = 2`
Poitou–Tate duality row with `IsGlobalField.brauerGroup_exact`
(Neukirch–Schmidt–Wingberg VIII §6). Here `K̄` is Mathlib's algebraic closure `AlgebraicClosure K`
and `G_K = Aut(K̄/K)` is `Field.absoluteGaloisGroup K`.

## Main definitions

* `ContinuousCohomology.globalBrauerShaIso`: `H²_cont(G_K, (Kˢᵉᵖ)ˣ) ≅ Br K`.
* `ContinuousCohomology.continuousCohomologyUnitsRepIso`: for `K` perfect,
  `Hⁿ_cont(G_K, K̄ˣ) ≅ Ĥⁿ(Gal(Kˢᵉᵖ/K), (Kˢᵉᵖ)ˣ)` in every degree `n ≥ 1`.
* `Field.absoluteGaloisGroup.sepUnitsRep`: `(Kˢᵉᵖ)ˣ` as a module over `G_K = Aut(K̄/K)`.
* `ContinuousCohomology.continuousCohomologySepUnitsRepIso`: for every field `K`,
  `Hⁿ_cont(G_K, (Kˢᵉᵖ)ˣ) ≅ Ĥⁿ(Gal(Kˢᵉᵖ/K), (Kˢᵉᵖ)ˣ)` in every degree `n ≥ 1`.

## Main statements

* `Field.absoluteGaloisGroup.isIso_unitsRepResHom`: for `K` perfect, the inclusion
  `(Kˢᵉᵖ)ˣ ⊆ K̄ˣ` is an isomorphism of `Gal(Kˢᵉᵖ/K)`-modules.
* `ContinuousCohomology.poitouTate_brauer_i2`: the `i = 2` 𝔾ₘ row recovers Brauer–Hasse–Noether.

## Implementation notes

`Field.absoluteGaloisGroup.sepUnitsRep K` is a `Rep ℤ (absoluteGaloisGroup K)`, whereas
`continuousCohomology` consumes a `TopRep`; the faithful topological model of the discrete
`G_K`-module `(Kˢᵉᵖ)ˣ` (`SeparableClosure.isDiscrete_unitsRep`, transported along the restriction
`Aut(K̄/K) ≃ₜ* Gal(Kˢᵉᵖ/K)`) is
`ContinuousCohomology.discreteModel (Field.absoluteGaloisGroup.sepUnitsRep K)`, used below.

Neukirch–Schmidt–Wingberg write `K̄` for a *separable* closure (VI §1, VIII §1), so their
`H²(K, K̄ˣ) ≅ Br K` (NSW (6.3.4)) holds for every field, with coefficient `(Kˢᵉᵖ)ˣ`
(`Field.absoluteGaloisGroup.sepUnitsRep`): `globalBrauerShaIso` is
`continuousCohomologySepUnitsRepIso K 2`, for every field `K`, and `poitouTate_brauer_i2` takes the
same coefficient. The scaffold first stated both with `Field.absoluteGaloisGroup.unitsRep K`, the
unit group of Mathlib's *algebraic* closure, on which `Field.absoluteGaloisGroup K` acts; the
coefficient was corrected to NSW's at review (task gcft-413), and the `IsGlobalField` hypothesis of
`globalBrauerShaIso`, unused by the corrected bridge, was dropped. The reason for the correction:
the two modules agree when `K` is perfect (`Field.absoluteGaloisGroup.isIso_unitsRepResHom`), but
for a global function field of characteristic `p` the original type is empty: `x ↦ xᵖ` is an
automorphism of the `G_K`-module `K̄ˣ`, so `H²_cont(G_K, K̄ˣ)` is uniquely `p`-divisible (it is the
prime-to-`p` part of `Br K`, cf. NSW (6.3.6)), whereas `Br K` has elements of order `p` (two local
invariants `1/p` and `-1/p`, by `IsGlobalField.brauerGroup_exact`). The algebraic-closure bridge
remains as the perfect-field (among global fields: number-field) specialisation
`continuousCohomologyUnitsRepIso K 2`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VI §1 and
  (6.3.4), Chapter VIII §1 and §6
-/

@[expose] public noncomputable section

open CategoryTheory IsGlobalField

namespace Field.absoluteGaloisGroup

variable (K : Type) [Field K]

/-- **For `K` perfect, every unit of `K̄` is a unit of `Kˢᵉᵖ`**: the inclusion
`ι : (Kˢᵉᵖ)ˣ ⊆ K̄ˣ` (`Field.absoluteGaloisGroup.unitsRepHom`) is onto, as every element of `K̄` is
separable over the perfect field `K` (`Algebra.IsAlgebraic.isSeparable_of_perfectField`), so
`Kˢᵉᵖ = K̄` (`separableClosure.eq_top_iff`; NSW VI §1). For `K` imperfect `ι` is not onto: `K̄ˣ` is
`p`-divisible, `(Kˢᵉᵖ)ˣ` is not. -/
-- blueprint: def:pt-gm-brauer-bridge
theorem unitsRepHom_surjective [PerfectField K] : Function.Surjective (unitsRepHom K) := by
  intro x
  -- the underlying group of `K̄ˣ`
  let u : unitsRep K ≃+ Additive (AlgebraicClosure K)ˣ := AddEquiv.refl _
  -- `x` lies in `Kˢᵉᵖ = K̄`
  have hmem : ((Additive.toMul (u x) : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) ∈
      separableClosure K (AlgebraicClosure K) := by
    rw [(separableClosure.eq_top_iff K (AlgebraicClosure K)).2 inferInstance]
    exact IntermediateField.mem_top
  -- so it is the image of the unit `x` of `Kˢᵉᵖ`
  exact ⟨Additive.ofMul (Units.mk0 (⟨_, hmem⟩ : SeparableClosure K) fun h0 =>
    (Additive.toMul (u x)).ne_zero (congrArg Subtype.val h0)),
    u.injective (Additive.toMul.injective (Units.ext ((coe_unitsRepHom_apply K _).trans rfl)))⟩

/-- **For `K` perfect, `(Kˢᵉᵖ)ˣ = K̄ˣ` as `Gal(Kˢᵉᵖ/K)`-modules**: the inclusion
`Field.absoluteGaloisGroup.unitsRepResHom`, a morphism of `Gal(Kˢᵉᵖ/K)`-modules into `K̄ˣ` on which
`σ` acts as its preimage in `Aut(K̄/K)`, is injective
(`Field.absoluteGaloisGroup.unitsRepHom_injective`) and onto
(`Field.absoluteGaloisGroup.unitsRepHom_surjective`), hence an isomorphism (NSW VI §1: for `K`
perfect the separable closure is an algebraic closure). -/
-- blueprint: def:pt-gm-brauer-bridge
theorem isIso_unitsRepResHom [PerfectField K] : IsIso (unitsRepResHom K) := by
  have : Mono (unitsRepResHom K) := (Rep.mono_iff_injective _).2 fun y y' h =>
    unitsRepHom_injective K (by rwa [unitsRepResHom_hom_apply, unitsRepResHom_hom_apply] at h)
  have : Epi (unitsRepResHom K) := (Rep.epi_iff_surjective _).2 fun x =>
    ⟨_, (unitsRepResHom_hom_apply K _).trans (unitsRepHom_surjective K x).choose_spec⟩
  exact isIso_of_mono_of_epi _

/-- `(Kˢᵉᵖ)ˣ`, written additively, as a `ℤ`-linear representation of the absolute Galois group
`Aut(K̄/K)`: `τ` acts as its restriction to `Kˢᵉᵖ` (`SeparableClosure.unitsRep K` pulled back along
`Field.absoluteGaloisGroupEquivGalSepGeneral`). This is Neukirch–Schmidt–Wingberg's `K̄ˣ`, `K̄` a
separable closure (NSW VI §1), whose second cohomology is `Br K` (NSW (6.3.4)) for every field
`K`; it is `Field.absoluteGaloisGroup.unitsRep K` when `K` is perfect. -/
-- blueprint: def:pt-gm-brauer-bridge
abbrev sepUnitsRep : Rep ℤ (absoluteGaloisGroup K) :=
  Rep.res (absoluteGaloisGroupEquivGalSepGeneral K).toMulEquiv.toMonoidHom
    (SeparableClosure.unitsRep K)

end Field.absoluteGaloisGroup

namespace ContinuousCohomology

/-- **Continuous cohomology of `K̄ˣ` is profinite Tate cohomology of `(Kˢᵉᵖ)ˣ`, for `K`
perfect**: `Hⁿ_cont(Aut(K̄/K), K̄ˣ) ≅ Ĥⁿ(Gal(Kˢᵉᵖ/K), (Kˢᵉᵖ)ˣ)` in every degree `n ≥ 1`; in
degree `2` the target is `Br K` (NSW (6.3.4)). It is the transport along restriction
`Aut(K̄/K) ≃ₜ* Gal(Kˢᵉᵖ/K)` (`ContinuousCohomology.continuousCohomologyTransportDiscreteModel`)
and the comparison of continuous cohomology with profinite Tate cohomology
(`ContinuousCohomology.tateProfiniteContinuousCohomologyIso`), as in local-cft's
`LocalField.continuousCohomologyShaIso`, followed by the inverse of the isomorphism
`(Kˢᵉᵖ)ˣ ≅ K̄ˣ` of `Gal(Kˢᵉᵖ/K)`-modules (`Field.absoluteGaloisGroup.isIso_unitsRepResHom`). For
`n = 2` it is the perfect-field (among global fields: number-field) specialisation of the bridge
`ContinuousCohomology.globalBrauerShaIso`, whose coefficient is `(Kˢᵉᵖ)ˣ`. -/
-- blueprint: def:pt-gm-brauer-bridge
def continuousCohomologyUnitsRepIso (K : Type) [Field K] [PerfectField K] (n : ℕ) (hn : 1 ≤ n) :
    (forgetTopModuleCat ℤ).obj
        (continuousCohomology n (discreteModel (Field.absoluteGaloisGroup.unitsRep K))) ≅
      tateProfinite (SeparableClosure.unitsRep K) n :=
  haveI := Field.absoluteGaloisGroup.isIso_unitsRepResHom K
  (forgetTopModuleCat ℤ).mapIso
      (continuousCohomologyTransportDiscreteModel (Field.absoluteGaloisGroupEquivGalSepGeneral K)
        (discreteModel (Field.absoluteGaloisGroup.unitsRep K)) n) ≪≫
    (tateProfiniteContinuousCohomologyIso
      (Field.absoluteGaloisGroup.resGalSep K
        (discreteModel (Field.absoluteGaloisGroup.unitsRep K)))
      (isDiscrete_res_continuousMulEquiv (Field.absoluteGaloisGroupEquivGalSepGeneral K).symm
        (Field.absoluteGaloisGroup.isDiscrete_unitsRep K)) n (by omega)).symm ≪≫
    ClassFieldTheory.tateProfiniteMapIso
      (asIso (Field.absoluteGaloisGroup.unitsRepResHom K) ≪≫
        (Rep.resFunctor
          (Field.absoluteGaloisGroupEquivGalSepGeneral K).symm.toMulEquiv.toMonoidHom).mapIso
          (toRepDiscreteModelIso _).symm).symm n

/-- **Continuous cohomology of `(Kˢᵉᵖ)ˣ` over `Aut(K̄/K)` is its profinite Tate cohomology over
`Gal(Kˢᵉᵖ/K)`**, for every field `K`: `Hⁿ_cont(Aut(K̄/K), (Kˢᵉᵖ)ˣ) ≅ Ĥⁿ(Gal(Kˢᵉᵖ/K), (Kˢᵉᵖ)ˣ)`
in every degree `n ≥ 1`, `(Kˢᵉᵖ)ˣ` being NSW's `K̄ˣ` (`Field.absoluteGaloisGroup.sepUnitsRep`); in
degree `2` the target is `Br K` (NSW (6.3.4)), also for `K` imperfect. It is the transport along
restriction `Aut(K̄/K) ≃ₜ* Gal(Kˢᵉᵖ/K)`
(`ContinuousCohomology.continuousCohomologyTransportDiscreteModel`) and the comparison of
continuous cohomology with profinite Tate cohomology
(`ContinuousCohomology.tateProfiniteContinuousCohomologyIso`), followed by the identity of
`(Kˢᵉᵖ)ˣ`, pulled back along the restriction and back along its inverse
(`ContinuousCohomology.resSymmResHom`). For `n = 2` it is
`ContinuousCohomology.globalBrauerShaIso`. -/
-- blueprint: def:pt-gm-brauer-bridge
def continuousCohomologySepUnitsRepIso (K : Type) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    (forgetTopModuleCat ℤ).obj
        (continuousCohomology n (discreteModel (Field.absoluteGaloisGroup.sepUnitsRep K))) ≅
      tateProfinite (SeparableClosure.unitsRep K) n :=
  -- the identity of `(Kˢᵉᵖ)ˣ`, pulled back along restriction and back along its inverse
  haveI : IsIso (resSymmResHom (Field.absoluteGaloisGroupEquivGalSepGeneral K)
      (SeparableClosure.unitsRep K)) := by
    have : Mono (resSymmResHom (Field.absoluteGaloisGroupEquivGalSepGeneral K)
        (SeparableClosure.unitsRep K)) := (Rep.mono_iff_injective _).2 fun _ _ h => h
    have : Epi (resSymmResHom (Field.absoluteGaloisGroupEquivGalSepGeneral K)
        (SeparableClosure.unitsRep K)) := (Rep.epi_iff_surjective _).2 fun y => ⟨y, rfl⟩
    exact isIso_of_mono_of_epi _
  (forgetTopModuleCat ℤ).mapIso
      (continuousCohomologyTransportDiscreteModel (Field.absoluteGaloisGroupEquivGalSepGeneral K)
        (discreteModel (Field.absoluteGaloisGroup.sepUnitsRep K)) n) ≪≫
    (tateProfiniteContinuousCohomologyIso
      (Field.absoluteGaloisGroup.resGalSep K
        (discreteModel (Field.absoluteGaloisGroup.sepUnitsRep K)))
      (isDiscrete_res_continuousMulEquiv (Field.absoluteGaloisGroupEquivGalSepGeneral K).symm
        (isDiscrete_res_continuousMulEquiv (Field.absoluteGaloisGroupEquivGalSepGeneral K)
          (SeparableClosure.isDiscrete_unitsRep K))) n (by omega)).symm ≪≫
    ClassFieldTheory.tateProfiniteMapIso
      ((Rep.resFunctor
          (Field.absoluteGaloisGroupEquivGalSepGeneral K).symm.toMulEquiv.toMonoidHom).mapIso
          (toRepDiscreteModelIso _) ≪≫
        asIso (resSymmResHom (Field.absoluteGaloisGroupEquivGalSepGeneral K)
          (SeparableClosure.unitsRep K))) n

/-- **The global 𝔾ₘ group-world bridge** `H²(K, K̄ˣ) ≅ Br K` (Neukirch–Schmidt–Wingberg (6.3.4)),
`K̄` a separable closure as in NSW (VI §1, VIII §1): the continuous cohomology `H²_cont(G_K, K̄ˣ)`
of the multiplicative group is isomorphic to the profinite Brauer group
`Br K = ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2` of `IsGlobalField` (the
global analogue of the local seam's `LocalField.continuousCohomologyShaIso`). It holds for every
field `K`, so in particular for every global field, of either characteristic; no `IsGlobalField`
hypothesis is needed. The 𝔾ₘ module `K̄ˣ = (Kˢᵉᵖ)ˣ` is taken through its discrete topological
model `discreteModel (Field.absoluteGaloisGroup.sepUnitsRep K)`; the bridge is the degree-`2` case
of `ContinuousCohomology.continuousCohomologySepUnitsRepIso`. With the units of the algebraic
closure (`Field.absoluteGaloisGroup.unitsRep K`) as coefficient, the bridge is the perfect-field
specialisation `ContinuousCohomology.continuousCohomologyUnitsRepIso` (among global fields: the
number fields); for a global field of characteristic `p` that coefficient admits no such
isomorphism (see the module docstring). -/
-- blueprint: def:pt-gm-brauer-bridge
def globalBrauerShaIso (K : Type) [Field K] :
    (forgetTopModuleCat ℤ).obj
        (continuousCohomology 2 (discreteModel (Field.absoluteGaloisGroup.sepUnitsRep K))) ≅
      ContinuousCohomology.tateProfinite (SeparableClosure.unitsRep K) 2 :=
  continuousCohomologySepUnitsRepIso K 2 one_le_two

/-- **The `i = 2` Poitou–Tate row recovers Brauer–Hasse–Noether**: for a global field `K`, the
`i = 2` global Poitou–Tate row for the multiplicative coefficients `𝔾ₘ = K̄ˣ`, `K̄` a separable
closure (`Field.absoluteGaloisGroup.sepUnitsRep K`, the coefficient of `globalBrauerShaIso`), is
exact, and this exactness is the Albert–Brauer–Hasse–Noether sequence
`IsGlobalField.brauerGroup_exact`, transported along the group-world bridge `globalBrauerShaIso`
(Neukirch–Schmidt–Wingberg VIII §6). -/
-- blueprint: thm:pt-gm-i2
theorem poitouTate_brauer_i2 (K : Type) [Field K] [IsGlobalField K] :
    (poitouTateRow (discreteModel (Field.absoluteGaloisGroup.sepUnitsRep K)) 2
      (le_refl 2)).Exact := by
  -- the i = 2 row for 𝔾ₘ, bridged to `Br K` by `globalBrauerShaIso`, is the
  -- Albert–Brauer–Hasse–Noether exact sequence `IsGlobalField.brauerGroup_exact`
  have _bridge := globalBrauerShaIso K
  have _bhn := IsGlobalField.brauerGroup_exact K
  sorry

end ContinuousCohomology
