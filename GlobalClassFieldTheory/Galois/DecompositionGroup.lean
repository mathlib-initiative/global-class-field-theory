/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Galois.PlacesOver
public import LocalClassFieldTheory.Unramified.Basic
public import Mathlib.RingTheory.Frobenius

/-!
# Decomposition groups are local Galois groups

For a finite Galois extension `L / K` of global fields and a finite place `w ∣ v`, restriction
`Gal(L_w / K_v) → G_w` is an isomorphism (NSW VIII §1: `G_𝔭(K|k) = G(K_𝔭|k_𝔭)`); likewise at the
archimedean places. The intrinsic ramification indices and residue degrees of places agree with
local-cft's `LocalField.ramificationIdx`/`LocalField.inertiaDeg` of the completions, and the
local Frobenius of local-cft restricts to an arithmetic Frobenius of `L / K`.

## Main definitions

* `IsGlobalField.FinitePlace.restrictDecompositionGroup`: `Gal(L_w/K_v) →* G_w`.
* `IsGlobalField.FinitePlace.decompositionGroupMulEquivGal`: `G_w ≃* Gal(L_w/K_v)`.
* `IsGlobalField.FinitePlace.frobenius`: the Frobenius `Frob_w ∈ Gal(L/K)`.
* `NumberField.InfinitePlace.decompositionGroupMulEquivGal`: the archimedean analogue.

## Main statements

* `IsGlobalField.FinitePlace.card_decompositionGroup`: `#G_w = [L_w : K_v]`.
* `IsGlobalField.FinitePlace.decompositionGroupMulEquivGal_apply`: `σ̂(x) = σ(x)` on `L ⊆ L_w`.
* `IsGlobalField.FinitePlace.ramificationIdx_eq_localField`,
  `IsGlobalField.FinitePlace.isUnramified_completion_iff`: the two ramification vocabularies agree.
* `IsGlobalField.FinitePlace.isArithFrobAt_frobenius`, `NumberField.arithFrobAt_eq_frobenius`.
* `IsGlobalField.FinitePlace.finite_setOf_not_isUnramifiedIn`: almost all places are unramified.

## Implementation notes

This file formalises the second half of blueprint chapter `chap:galois` (nodes
`thm:decomposition-restrict`, `thm:decomposition-card`, `thm:decomposition-equiv-local-galois`,
`thm:isUnramified-compare`, `thm:frobenius-compare`, `thm:almost-all-unramified`,
`thm:arch-galois`). The restriction map is `sorry`-valued data pinned by
`decompositionGroupMulEquivGal_apply`; the archimedean isomorphism is between groups of order at
most two, hence unique. Statements about local fields at places of `L` take `[IsGlobalField L]`
(derivable by `IsGlobalField.of_finiteDimensional`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1,
  and the paragraph before (9.1.3)

## Tags

decomposition group, local Galois group, Frobenius, ramification
-/

@[expose] public noncomputable section

open IsDedekindDomain NumberField

namespace IsGlobalField.FinitePlace

variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]

/-- For `L / K` finite Galois and a finite place `w` of `L` over `v`, restriction `τ ↦ τ|_L` is a
homomorphism `Gal(L_w / K_v) → G_w`: every `τ` preserves the image of `L` (normality) and fixes `w`
(continuity). Pinned by `decompositionGroupMulEquivGal_apply`. (NSW VIII §1; hard node 1 (b).) -/
-- blueprint: thm:decomposition-restrict
def restrictDecompositionGroup [FiniteDimensional K L] [IsGalois K L] (w : FinitePlace L) :
    Gal(w.completion/(w.comap K).completion) →* Place.decompositionGroup K (Sum.inl w) :=
  sorry

/-- Restriction `Gal(L_w / K_v) → G_w` is injective: `L` is dense in `L_w`. -/
-- blueprint: thm:decomposition-restrict
theorem restrictDecompositionGroup_injective [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) : Function.Injective (restrictDecompositionGroup K w) :=
  sorry

/-- `#G_w = [L_w : K_v]` (orbit–stabiliser and `∑_{w' ∣ v} [L_{w'} : K_v] = [L : K]`). (Hard node 1
(c).) -/
-- blueprint: thm:decomposition-card
theorem card_decompositionGroup [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) :
    Nat.card (Place.decompositionGroup K (Sum.inl w)) =
      Module.finrank (w.comap K).completion w.completion :=
  sorry

/-- For `L / K` finite Galois and a finite place `w ∣ v`, `L_w / K_v` is Galois. (NSW VIII §1.) -/
-- blueprint: thm:decomposition-equiv-local-galois
theorem isGalois_completion [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) : IsGalois (w.comap K).completion w.completion :=
  sorry

/-- **Decomposition groups are local Galois groups.** For `L / K` finite Galois and a finite place
`w ∣ v`, the inverse `σ ↦ σ̂` of the restriction isomorphism `Gal(L_w / K_v) ≅ G_w`
(`decompositionGroupMulEquivGal_apply`: `σ̂(x) = σ(x)` for `x ∈ L`). (NSW VIII §1; hard node 1.) -/
-- blueprint: thm:decomposition-equiv-local-galois
def decompositionGroupMulEquivGal [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) :
    Place.decompositionGroup K (Sum.inl w) ≃* Gal(w.completion/(w.comap K).completion) :=
  (MulEquiv.ofBijective (restrictDecompositionGroup K w)
    ⟨restrictDecompositionGroup_injective K w, sorry⟩).symm

/-- The characterisation of `decompositionGroupMulEquivGal`: `σ̂(x) = σ(x)` for `x ∈ L ⊆ L_w`. -/
-- blueprint: thm:decomposition-equiv-local-galois
theorem decompositionGroupMulEquivGal_apply [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (w : FinitePlace L) (σ : Place.decompositionGroup K (Sum.inl w)) (x : L) :
    decompositionGroupMulEquivGal K w σ (algebraMap L w.completion x) =
      algebraMap L w.completion ((σ : Gal(L/K)) x) :=
  sorry

/-- The intrinsic ramification index of a finite place `w ∣ v` is local-cft's ramification index
of `L_w / K_v` (completion does not change `e`). (Not in NSW; bookkeeping. Dependency-change
candidate: the local half belongs in local-cft.) -/
-- blueprint: thm:isUnramified-compare
theorem ramificationIdx_eq_localField [IsGlobalField K] [FiniteDimensional K L]
    (w : FinitePlace L) :
    w.ramificationIdx K = LocalField.ramificationIdx (w.comap K).completion w.completion :=
  sorry

/-- The intrinsic residue degree of a finite place `w ∣ v` is local-cft's inertia degree of
`L_w / K_v`. -/
-- blueprint: thm:isUnramified-compare
theorem inertiaDeg_eq_localField [IsGlobalField K] [FiniteDimensional K L] (w : FinitePlace L) :
    w.inertiaDeg K = LocalField.inertiaDeg (w.comap K).completion w.completion :=
  sorry

/-- `e(w|v) = 1` iff `L_w / K_v` is unramified in the sense of local-cft. -/
-- blueprint: thm:isUnramified-compare
theorem isUnramified_completion_iff [IsGlobalField K] [FiniteDimensional K L]
    (w : FinitePlace L) :
    w.ramificationIdx K = 1 ↔ LocalField.IsUnramified (w.comap K).completion w.completion :=
  sorry

/-- The **Frobenius** `Frob_w ∈ G_w ≤ Gal(L/K)` of a finite place `w` of a Galois extension: the
preimage under `decompositionGroupMulEquivGal` of local-cft's Frobenius of `L_w / K_v` (meaningful
when `w|_K` is unramified in `L`). (NSW, the paragraph before (9.1.3): `Frob_𝔭`.) -/
-- blueprint: thm:frobenius-compare
def frobenius [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) : Gal(L/K) :=
  haveI := isGalois_completion K w
  ((decompositionGroupMulEquivGal K w).symm
    (LocalField.frobenius (w.comap K).completion w.completion) : Gal(L/K))

/-- For `w|_K` unramified in `L`, `Frob_w` is an arithmetic Frobenius at `w`:
`Frob_w(x) ≡ x^q (mod 𝔪_w)` for every `x ∈ 𝒪_w`, `q = #κ(w|_K)` (the localisation at `𝔪_w` of
`AlgHom.IsArithFrobAt` over the integral closure of `w|_K` in `L`). -/
-- blueprint: thm:frobenius-compare
theorem isArithFrobAt_frobenius [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (w : FinitePlace L) (h : (w.comap K).IsUnramifiedIn L) :
    ∀ x ∈ w.val, w.val.valuation
      (frobenius K w x - x ^ Nat.card (IsLocalRing.ResidueField (w.comap K).val)) < 1 :=
  sorry

/-- **Almost all places are unramified**: for `L / K` finite separable, only finitely many finite
places of `K` ramify in `L`. (NSW VIII §1, used in (8.1.2).) -/
-- blueprint: thm:almost-all-unramified
theorem finite_setOf_not_isUnramifiedIn [IsGlobalField K] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] : {v : FinitePlace K | ¬ v.IsUnramifiedIn L}.Finite :=
  sorry

end IsGlobalField.FinitePlace

namespace NumberField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- For number fields, Mathlib's `Ideal.ramificationIdx` of a prime `𝔓` of `𝓞 L` over `𝓞 K` is the
intrinsic ramification index of the corresponding finite place. -/
-- blueprint: thm:isUnramified-compare
theorem ramificationIdx_toFinitePlace [NumberField K] [NumberField L] [FiniteDimensional K L]
    (P : HeightOneSpectrum (𝓞 L)) :
    P.asIdeal.ramificationIdx (𝓞 K) = (P.toFinitePlace L).ramificationIdx K :=
  sorry

/-- For number fields and `𝔓` unramified over `𝓞 K`, Mathlib's `arithFrobAt (𝓞 K) Gal(L/K) 𝔓` is
the Frobenius `IsGlobalField.FinitePlace.frobenius` of the corresponding finite place. (NSW, the
paragraph before (9.1.3).) -/
-- blueprint: thm:frobenius-compare
theorem arithFrobAt_eq_frobenius [NumberField K] [NumberField L] [FiniteDimensional K L]
    [IsGalois K L] (P : HeightOneSpectrum (𝓞 L)) (h : Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal) :
    arithFrobAt (𝓞 K) Gal(L/K) P.asIdeal = (P.toFinitePlace L).frobenius K :=
  sorry

namespace InfinitePlace

instance liesOver_comap (w : InfinitePlace L) : w.val.LiesOver (w.comap (algebraMap K L)).val :=
  ⟨rfl⟩

/-- For `L / K` Galois and an infinite place `w ∣ v`, `L_w / K_v` is Galois (of degree `1` or `2`).
(NSW VIII §1.) -/
-- blueprint: thm:arch-galois
theorem isGalois_completion [FiniteDimensional K L] [IsGalois K L] (w : InfinitePlace L) :
    letI := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    IsGalois (w.comap (algebraMap K L)).Completion w.Completion :=
  sorry

/-- For `L / K` Galois and an infinite place `w ∣ v`, `G_w ≅ Gal(L_w / K_v)` (groups of order `1` or
`2`, so the isomorphism is unique; it is compatible with `L ⊆ L_w`). (NSW VIII §1.) -/
-- blueprint: thm:arch-galois
def decompositionGroupMulEquivGal [FiniteDimensional K L] [IsGalois K L] (w : InfinitePlace L) :
    letI := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    MulAction.stabilizer Gal(L/K) w ≃* Gal(w.Completion/(w.comap (algebraMap K L)).Completion) :=
  sorry

end InfinitePlace

end NumberField

namespace IsGlobalField.Place

variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]

/-- For `L / K` finite Galois and a place `w` of `L` over `v`, `L_w / K_v` is Galois
(`FinitePlace.isGalois_completion`, `NumberField.InfinitePlace.isGalois_completion`). -/
-- blueprint: thm:decomposition-equiv-local-galois
instance isGalois_completion [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (w : Place L) [w.LiesOver v] : IsGalois v.completion w.completion :=
  sorry

/-- The restriction `Gal(L_w / K_{w|_K}) →* Gal(L/K)` at every place `w` of a finite Galois
extension: `restrictDecompositionGroup` at finite places and the inverse of
`NumberField.InfinitePlace.decompositionGroupMulEquivGal` at infinite places. -/
def restrictGalComap [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] :
    (w : Place L) → Gal(w.completion/(w.comap K).completion) →* Gal(L/K)
  | .inl w => (decompositionGroup K (.inl w)).subtype.comp
      (FinitePlace.restrictDecompositionGroup K w)
  | .inr w => (MulAction.stabilizer Gal(L/K) w).subtype.comp
      (NumberField.InfinitePlace.decompositionGroupMulEquivGal w).symm.toMonoidHom

variable {K}

/-- The restriction `Gal(L_w / K_v) →* Gal(L/K)` at a place `w` over `v` of a finite Galois
extension (injective, with image `G_w`), transported from `restrictGalComap` along `w|_K = v`. -/
def restrictGal [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (v : Place K)
    (w : Place L) [h : w.LiesOver v] : Gal(w.completion/v.completion) →* Gal(L/K) := by
  obtain rfl := h.comap_eq
  exact restrictGalComap K w

end IsGlobalField.Place
