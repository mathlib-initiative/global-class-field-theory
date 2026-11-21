/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.AdeleRing
public import GlobalClassFieldTheory.Galois.DecompositionGroup
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations
public import LocalClassFieldTheory.Foundations.GaloisUnitsMap

/-!
# The Galois action on adèles, idèles and idèle classes

For a finite extension `L / K` of global fields, `𝔸_K` embeds in `𝔸_L` componentwise, and for
`L / K` Galois the group `Gal(L/K)` acts on `𝔸_L`, `J_L` and `C_L` by permuting the places:
`(σx)_w = σ(x_{σ⁻¹w})`. The idèle group and the idèle class group become representations
`J_L, C_L : Rep ℤ Gal(L/K)`, with `0 → Lˣ → J_L → C_L → 0` short exact, `J_L^G = J_K` and, by
Hilbert 90, `C_L^G = C_K` (NSW VIII §1). The idèlic norm `N_{L/K} : J_L → J_K` is the product of the
local norms.

## Main definitions

* `IsGlobalField.AdeleRing.map`, `IsGlobalField.IdeleGroup.map`: `𝔸_K → 𝔸_L`, `J_K → J_L`.
* `IsGlobalField.AdeleRing.galAction`: `Gal(L/K)` acting on `𝔸_L`.
* `IsGlobalField.IdeleGroup.galRep`, `IsGlobalField.IdeleClassGroup.galRep`: `J_L`, `C_L` as
  `Rep ℤ Gal(L/K)`.
* `IsGlobalField.IdeleClassGroup.shortComplex`: `0 → Lˣ → J_L → C_L → 0`.
* `IsGlobalField.IdeleGroup.galRepInvariantsEquiv`,
  `IsGlobalField.IdeleClassGroup.galRepInvariantsEquiv`: the invariants of `J_L` and `C_L`.
* `IsGlobalField.IdeleClassGroup.map`: the transition map `C_K → C_L`.
* `IsGlobalField.IdeleClassGroup.galoisMap`: its effect on cohomology (inflation, restriction).
* `IsGlobalField.IdeleGroup.norm`, `IsGlobalField.IdeleClassGroup.norm`: idèlic norms.

## Main statements

* `IsGlobalField.AdeleRing.galAction_apply`, `IsGlobalField.AdeleRing.continuous_galAction`,
  `IsGlobalField.IdeleGroup.galAction_principalSubgroup`: the Galois action.
* `IsGlobalField.IdeleClassGroup.shortComplex_shortExact`: `0 → Lˣ → J_L → C_L → 0` is exact.
* `IsGlobalField.IdeleClassGroup.map_injective`, `IsGlobalField.IdeleClassGroup.map_comp`,
  `IsGlobalField.IdeleClassGroup.map_smul`: the transition maps.
* `IsGlobalField.IdeleGroup.norm_unitEmbedding`: the idèlic norm extends the field norm.

## Implementation notes

This file formalises the first part of blueprint chapter `chap:idele-cohomology` (nodes
`def:adele-map`, `def:idele-galois-action`, `thm:idele-galois-action-continuous`,
`thm:idele-invariants`, `def:idele-class-ses`, `thm:idele-class-invariants`,
`def:idele-norm-map`) and the node `def:idele-class-transition` of chapter `chap:formation-module`
(placed here because chapters 2–5 already use the map `C_K → C_L`). The Galois action on `𝔸_L` is
`sorry`-valued data pinned by `IsGlobalField.AdeleRing.galAction_apply` (componentwise, the unique
continuous extension of `σ : L → L` between completions); all other maps are explicit, with
proof obligations left open.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1

## Tags

adèle, idèle, idèle class group, Galois action, invariants, norm
-/

@[expose] public noncomputable section

open CategoryTheory ClassFieldTheory

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The embedding `𝔸_K → 𝔸_L`, `(x_v)_v ↦ (x_{w|_K})_w`, componentwise the embeddings
`K_v → L_w`: an injective continuous ring homomorphism extending `K → L`. (NSW VIII §1: "`I_k`
naturally injects into `I_K`".) -/
-- blueprint: def:adele-map
def AdeleRing.map [FiniteDimensional K L] : AdeleRing K →+* AdeleRing L where
  toFun x := ⟨fun w => algebraMap (w.comap K).completion w.completion (x (w.comap K)), sorry⟩
  map_one' := Subtype.ext <| funext fun w => map_one (algebraMap (w.comap K).completion _)
  map_mul' x y := Subtype.ext <| funext fun w =>
    map_mul (algebraMap (w.comap K).completion w.completion) (x (w.comap K)) (y (w.comap K))
  map_zero' := Subtype.ext <| funext fun w => map_zero (algebraMap (w.comap K).completion _)
  map_add' x y := Subtype.ext <| funext fun w =>
    map_add (algebraMap (w.comap K).completion w.completion) (x (w.comap K)) (y (w.comap K))

/-- The embedding `J_K → J_L` of idèle groups. -/
-- blueprint: def:adele-map
def IdeleGroup.map [FiniteDimensional K L] : IdeleGroup K →* IdeleGroup L :=
  Units.map (AdeleRing.map K L).toMonoidHom

/-- The action of `Gal(L/K)` on `𝔸_L` by ring automorphisms, `(σx)_{σw} = σ_w(x_w)` with
`σ_w : L_w → L_{σw}` the continuous extension of `σ`. Pinned by `AdeleRing.galAction_apply`.
(NSW VIII §1: "the idèle group `I_K` is then a `G`-module".) -/
-- blueprint: def:idele-galois-action
instance AdeleRing.galAction : MulSemiringAction Gal(L/K) (AdeleRing L) :=
  sorry

/-- The componentwise description of the Galois action on `𝔸_L`: `(σx)_w = f(x_{σ⁻¹w})` for the
unique continuous ring homomorphism `f : L_{σ⁻¹w} → L_w` extending `σ : L → L`. -/
-- blueprint: def:idele-galois-action
theorem AdeleRing.galAction_apply (σ : Gal(L/K)) (w : Place L) :
    ∃ f : (σ⁻¹ • w).completion →+* w.completion, Continuous f ∧
      (∀ a : L, f (algebraMap L (σ⁻¹ • w).completion a) = algebraMap L w.completion (σ a)) ∧
      ∀ x : AdeleRing L, (σ • x) w = f (x (σ⁻¹ • w)) :=
  sorry

instance IdeleGroup.instMulDistribMulAction : MulDistribMulAction Gal(L/K) (IdeleGroup L) :=
  Units.mulDistribMulActionRight

/-- The idèle group `J_L` as a `Gal(L/K)`-representation. -/
-- blueprint: def:idele-galois-action
abbrev IdeleGroup.galRep : Rep ℤ Gal(L/K) :=
  Rep.ofMulDistribMulAction Gal(L/K) (IdeleGroup L)

/-- `Gal(L/K)` acts on `C_L`: the action on `J_L` preserves the principal idèles. -/
-- blueprint: def:idele-galois-action
instance IdeleClassGroup.instMulDistribMulAction [IsGlobalField L] :
    MulDistribMulAction Gal(L/K) (IdeleClassGroup L) where
  smul σ := QuotientGroup.map _ _ (MulDistribMulAction.toMonoidHom (IdeleGroup L) σ) sorry
  one_smul := sorry
  mul_smul := sorry
  smul_mul := sorry
  smul_one := sorry

/-- The idèle class group `C_L` as a `Gal(L/K)`-representation. -/
-- blueprint: def:idele-galois-action
abbrev IdeleClassGroup.galRep [IsGlobalField L] : Rep ℤ Gal(L/K) :=
  Rep.ofMulDistribMulAction Gal(L/K) (IdeleClassGroup L)

variable {K L}

/-- Each `σ ∈ Gal(L/K)` acts on `𝔸_L` by a homeomorphism (it permutes the places and is an isometry
`L_w → L_{σw}`). (NSW VIII §1.) -/
-- blueprint: thm:idele-galois-action-continuous
theorem AdeleRing.continuous_galAction (σ : Gal(L/K)) :
    Continuous (fun x : AdeleRing L => σ • x) :=
  sorry

/-- The Galois action preserves the principal idèles: `σ(Lˣ) = Lˣ`. -/
-- blueprint: thm:idele-galois-action-continuous
theorem IdeleGroup.galAction_principalSubgroup [IsGlobalField L] (σ : Gal(L/K)) :
    (IdeleGroup.principalSubgroup L).map (MulDistribMulAction.toMonoidHom (IdeleGroup L) σ) =
      IdeleGroup.principalSubgroup L :=
  sorry

variable (K L)

/-- **Invariant idèles**: `J_L^{Gal(L/K)} = J_K`, the map `J_K → J_L` being an isomorphism onto the
invariants. (NSW VIII §1: "`I_K = I^{G_K}`".) -/
-- blueprint: thm:idele-invariants
def IdeleGroup.galRepInvariantsEquiv [FiniteDimensional K L] [IsGalois K L] :
    classInv (IdeleGroup.galRep K L) ≃+ Additive (IdeleGroup K) :=
  (AddEquiv.ofBijective
    ({ toFun := fun x => ⟨Additive.ofMul (IdeleGroup.map K L x.toMul), sorry⟩
       map_zero' := sorry
       map_add' := sorry } : Additive (IdeleGroup K) →+ classInv (IdeleGroup.galRep K L))
    sorry).symm

/-- The idèle class sequence `0 → Lˣ → J_L → C_L → 0` in `Rep ℤ Gal(L/K)`. (NSW VIII §1.) -/
-- blueprint: def:idele-class-ses
def IdeleClassGroup.shortComplex [IsGlobalField L] : ShortComplex (Rep ℤ Gal(L/K)) where
  X₁ := Rep.ofAlgebraAutOnUnits K L
  X₂ := IdeleGroup.galRep K L
  X₃ := IdeleClassGroup.galRep K L
  f := Rep.ofHom
    { toLinearMap := (IdeleGroup.unitEmbedding L).toAdditive.toIntLinearMap
      isIntertwining' := sorry }
  g := Rep.ofHom
    { toLinearMap := (QuotientGroup.mk' (IdeleGroup.principalSubgroup L)).toAdditive.toIntLinearMap
      isIntertwining' := sorry }
  zero := sorry

/-- The idèle class sequence is short exact. -/
-- blueprint: def:idele-class-ses
theorem IdeleClassGroup.shortComplex_shortExact [IsGlobalField L] :
    (IdeleClassGroup.shortComplex K L).ShortExact :=
  sorry

/-- The transition map `C_K → C_L` induced by `J_K → J_L`. (NSW VIII §1: `C = lim C_K`.) -/
-- blueprint: def:adele-map
def IdeleClassGroup.map [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] :
    IdeleClassGroup K →* IdeleClassGroup L :=
  QuotientGroup.map _ _ (IdeleGroup.map K L) sorry

/-- The transition map `C_K → C_L` is injective (for `L / K` Galois, `C_K = C_L^{Gal(L/K)}`; in
general pass to a Galois closure). -/
-- blueprint: def:idele-class-transition
theorem IdeleClassGroup.map_injective [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] : Function.Injective (IdeleClassGroup.map K L) :=
  sorry

/-- The transition maps are functorial in towers `K ⊆ L ⊆ M`. -/
-- blueprint: def:idele-class-transition
theorem IdeleClassGroup.map_comp {M : Type} [Field M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [IsGlobalField K] [IsGlobalField L] [IsGlobalField M]
    [FiniteDimensional K L] [FiniteDimensional L M] [FiniteDimensional K M] :
    (IdeleClassGroup.map L M).comp (IdeleClassGroup.map K L) = IdeleClassGroup.map K M :=
  sorry

/-- The transition maps are equivariant: for `K ⊆ L ⊆ M` with `L / K` normal and `σ ∈ Gal(M/K)`,
`σ (map x) = map (σ|_L x)`. -/
-- blueprint: def:idele-class-transition
theorem IdeleClassGroup.map_smul {M : Type} [Field M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [IsGlobalField L] [IsGlobalField M] [FiniteDimensional L M]
    [Normal K L] (σ : Gal(M/K)) (x : IdeleClassGroup L) :
    σ • IdeleClassGroup.map L M x = IdeleClassGroup.map L M (AlgEquiv.restrictNormal σ L • x) :=
  sorry

/-- The change-of-layer map `Hⁿ(Gal(M/K), C_M) → Hⁿ(Gal(N/L), C_N)` for compatible towers, induced
by the transition map `C_M → C_N` (the analogue of local-cft's `groupCohomology.galoisUnitsMap`):
inflation for `K = L`, restriction for `M = N`. -/
-- blueprint: def:idele-class-transition
def IdeleClassGroup.galoisMap (K L M N : Type) [Field K] [Field L] [Field M] [Field N]
    [Algebra K L] [Algebra K M] [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N]
    [IsScalarTower K M N] [Normal K M] [IsGlobalField M] [IsGlobalField N] [FiniteDimensional M N]
    (n : ℕ) :
    groupCohomology (IdeleClassGroup.galRep K M) n ⟶
      groupCohomology (IdeleClassGroup.galRep L N) n :=
  groupCohomology.map (groupCohomology.galoisRestrictHom K L M N)
    (Rep.ofHom
      { toLinearMap := (IdeleClassGroup.map M N).toAdditive.toIntLinearMap
        isIntertwining' := sorry }) n

/-- **Invariant idèle classes**: `C_L^{Gal(L/K)} = C_K` via `C_K → C_L` (Hilbert 90 for `Lˣ`). (NSW
VIII §1: "a straightforward application of Hilbert's Satz 90 implies `C_K = C^{G_K}`".) -/
-- blueprint: thm:idele-class-invariants
def IdeleClassGroup.galRepInvariantsEquiv [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] :
    classInv (IdeleClassGroup.galRep K L) ≃+ Additive (IdeleClassGroup K) :=
  (AddEquiv.ofBijective
    ({ toFun := fun x => ⟨Additive.ofMul (IdeleClassGroup.map K L x.toMul), sorry⟩
       map_zero' := sorry
       map_add' := sorry } :
      Additive (IdeleClassGroup K) →+ classInv (IdeleClassGroup.galRep K L))
    sorry).symm

/-- The **idèlic norm** `N_{L/K} : J_L → J_K`, `(Nα)_v = ∏_{w ∣ v} N_{L_w/K_v}(α_w)` (a finite
product). (NSW VIII §1.) -/
-- blueprint: def:idele-norm-map
def IdeleGroup.norm [FiniteDimensional K L] : IdeleGroup L →* IdeleGroup K where
  toFun α :=
    let n : (v : Place K) → (v.completion)ˣ := fun v =>
      ∏ᶠ w : {w : Place L // w.comap K = v},
        haveI : w.val.LiesOver v := ⟨w.property⟩
        Units.map (Algebra.norm v.completion : w.val.completion →* v.completion)
          (IdeleGroup.component L w.val α)
    ⟨⟨fun v => (n v : v.completion), sorry⟩, ⟨fun v => ((n v)⁻¹ : (v.completion)ˣ), sorry⟩,
      sorry, sorry⟩
  map_one' := sorry
  map_mul' := sorry

/-- The idèlic norm extends the field norm: `N_{L/K}(x) = N_{L/K}(x)` for principal idèles. -/
-- blueprint: def:idele-norm-map
theorem IdeleGroup.norm_unitEmbedding [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] (x : Lˣ) :
    IdeleGroup.norm K L (IdeleGroup.unitEmbedding L x) =
      IdeleGroup.unitEmbedding K (Units.map (Algebra.norm K : L →* K) x) :=
  sorry

/-- The norm `N_{L/K} : C_L → C_K` induced by the idèlic norm. -/
-- blueprint: def:idele-norm-map
def IdeleClassGroup.norm [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] :
    IdeleClassGroup L →* IdeleClassGroup K :=
  QuotientGroup.map _ _ (IdeleGroup.norm K L) sorry

end IsGlobalField
