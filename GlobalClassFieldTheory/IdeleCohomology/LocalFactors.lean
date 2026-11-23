/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.IdeleCohomology.GaloisAction
public import LocalClassFieldTheory.UnitsCohomology.Basic

/-!
# Local factors of the idèle group

For a finite Galois extension `L / K` of global fields and a place `v` of `K`, the local factor
`J_L(v) = ∏_{w ∣ v} L_wˣ` and its unit part `U_L(v) = ∏_{w ∣ v} 𝒪_wˣ` are `Gal(L/K)`-submodules of
`J_L`, coinduced from the local Galois modules `L_wˣ` and `𝒪_wˣ` of a chosen `w ∣ v` (NSW VIII §1:
`I_K(𝔭) = Ind_G^{G_𝔭}(K_𝔭ˣ)`); so by Shapiro `Ĥ^q(G, J_L(v)) ≅ Ĥ^q(Gal(L_w/K_v), L_wˣ)`, and
`U_L(v)` is cohomologically trivial when `v` is unramified in `L` (NSW (7.1.2)(i)).

## Main definitions

* `IsGlobalField.IdeleGroup.localFactor`, `IsGlobalField.IdeleGroup.localUnits`: `J_L(v)`, `U_L(v)`
  as subgroups of `J_L`.
* `IsGlobalField.IdeleGroup.localFactor.instMulDistribMulAction`,
  `IsGlobalField.IdeleGroup.localUnits.instMulDistribMulAction`: the restricted `Gal(L/K)`-actions.
* `IsGlobalField.IdeleGroup.localFactorRep`, `IsGlobalField.IdeleGroup.localUnitsRep`: `J_L(v)`,
  `U_L(v)` as `Rep ℤ Gal(L/K)`.
* `IsGlobalField.IdeleGroup.localFactorRepIsoCoind`,
  `IsGlobalField.IdeleGroup.localUnitsRepIsoCoind`: local factors are coinduced.
* `IsGlobalField.IdeleGroup.groupCohomologyLocalFactorIso`,
  `IsGlobalField.IdeleGroup.tateCohomologyLocalFactorIso`: Shapiro for local factors.

## Main statements

* `IsGlobalField.IdeleGroup.mem_localFactor_iff`, `IsGlobalField.IdeleGroup.mem_localUnits_iff`:
  membership in `J_L(v)` and `U_L(v)`, componentwise.
* `IsGlobalField.IdeleGroup.component_smul`: `(σx)_w = σ_{σ⁻¹w}(x_{σ⁻¹w})` for an idèle `x`;
  `IsGlobalField.IdeleGroup.component_smul_mem_units`: `σ` carries units of `𝒪_{σ⁻¹w}` to units
  of `𝒪_w`.
* `IsGlobalField.IdeleGroup.smul_mem_localFactor`, `IsGlobalField.IdeleGroup.smul_mem_localUnits`:
  `J_L(v)` and `U_L(v)` are `Gal(L/K)`-stable; `IsGlobalField.IdeleGroup.localFactor.val_smul`,
  `IsGlobalField.IdeleGroup.localUnits.val_smul`: the restricted actions are the action on `J_L`.
* `IsGlobalField.IdeleGroup.tateTrivial_localUnitsRep_of_isUnramifiedIn`.

## Implementation notes

This file formalises the local-factor part of blueprint chapter `chap:idele-cohomology` (nodes
`def:local-factor-rep`, `thm:local-factor-induced`, `thm:local-factor-shapiro`,
`thm:local-units-unramified-trivial`). The local factors are the subgroups of idèles concentrated
at the places over `v`: `J_L(v)` is cut out by `x_w = 1` for `w ∤ v`, and `U_L(v)` by
additionally `x_w ∈ 𝒪_wˣ` for `w ∣ v`. They are stable under the Galois action on `J_L`
(`IdeleGroup.instMulDistribMulAction`) because `σ` permutes the places of `L` preserving the fibre
over `v` (`Place.comap_smul`) and `(σx)_w = σ_{σ⁻¹w}(x_{σ⁻¹w})` with `σ_{σ⁻¹w}` a ring isomorphism
mapping `𝒪_{σ⁻¹w}` into `𝒪_w` (`Place.completionEquivOfSMulEq_mem_integers`). The restricted
actions are global instances on the two subgroups, pinned by the `rfl` lemmas `localFactor.val_smul`
and `localUnits.val_smul`, so that `localFactorRep` and `localUnitsRep` are plain
`Rep.ofMulDistribMulAction`s with `ρ σ x = ofMul (σ • toMul x)` by `rfl`; like the action on `𝔸_L`,
the construction needs neither that `L / K` is Galois nor that `L` is global, only that `L / K` is
finite (for the restriction of places `w ↦ w|_K`). Deviation from NSW's formulation: the
coinduction is along the injective restriction `Gal(L_w/K_v) → Gal(L/K)`
(`IsGlobalField.Place.restrictGal`, image `G_w`) rather than along `G_w ↪ Gal(L/K)` after
identifying `G_w ≅ Gal(L_w/K_v)`; the two modules are isomorphic.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1
  (before (8.1.2)), (7.1.2)

## Tags

idèle group, local factor, coinduced module, Shapiro's lemma, cohomologically trivial
-/

@[expose] public noncomputable section

open CategoryTheory

namespace IsGlobalField.IdeleGroup

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The idèles concentrated at the places over `v`: `J_L(v) = ∏_{w ∣ v} L_wˣ ≤ J_L`, the idèles
whose component is `1` at every place `w` of `L` not over `v`. -/
-- blueprint: def:local-factor-rep
def localFactor [FiniteDimensional K L] (v : Place K) : Subgroup (IdeleGroup L) :=
  ⨅ (w : Place L) (_ : w.comap K ≠ v), (⊥ : Subgroup (w.completion)ˣ).comap (component L w)

/-- The unit idèles concentrated at the places over `v`: `U_L(v) = ∏_{w ∣ v} 𝒪_wˣ ≤ J_L`, the
idèles of `J_L(v)` whose component at every `w ∣ v` is a unit of `𝒪_w`. -/
-- blueprint: def:local-factor-rep
def localUnits [FiniteDimensional K L] (v : Place K) : Subgroup (IdeleGroup L) :=
  localFactor K L v ⊓
    ⨅ (w : Place L) (_ : w.comap K = v), (w.integers.toSubmonoid.units).comap (component L w)

variable {K L}

/-- An idèle lies in `J_L(v)` iff its component at every place `w` of `L` not over `v` is `1`. -/
-- blueprint: def:local-factor-rep
theorem mem_localFactor_iff [FiniteDimensional K L] {v : Place K} {x : IdeleGroup L} :
    x ∈ localFactor K L v ↔ ∀ w : Place L, w.comap K ≠ v → component L w x = 1 := by
  simp only [localFactor, Subgroup.mem_iInf, Subgroup.mem_comap, Subgroup.mem_bot]

/-- An idèle lies in `U_L(v)` iff it lies in `J_L(v)` and its component at every place `w ∣ v` is a
unit of `𝒪_w`. -/
-- blueprint: def:local-factor-rep
theorem mem_localUnits_iff [FiniteDimensional K L] {v : Place K} {x : IdeleGroup L} :
    x ∈ localUnits K L v ↔ x ∈ localFactor K L v ∧
      ∀ w : Place L, w.comap K = v → component L w x ∈ w.integers.toSubmonoid.units := by
  simp only [localUnits, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap]

/-- The components of `σ • x` for an idèle `x`: `(σx)_w = σ_{σ⁻¹w}(x_{σ⁻¹w})`, where
`σ_{σ⁻¹w} : L_{σ⁻¹w} → L_w` is the continuous extension of `σ` (`AdeleRing.smul_apply`). -/
-- blueprint: def:local-factor-rep
theorem component_smul (σ : Gal(L/K)) (x : IdeleGroup L) (w : Place L) :
    (component L w (σ • x) : w.completion) =
      Place.completionEquivOfSMulEq σ (smul_inv_smul σ w) (component L (σ⁻¹ • w) x) :=
  rfl

/-- If the component of an idèle `x` at `σ⁻¹ w` is a unit of `𝒪_{σ⁻¹w}`, then the component of
`σ • x` at `w` is a unit of `𝒪_w`: `σ_{σ⁻¹w}` maps `𝒪_{σ⁻¹w}` into `𝒪_w`
(`Place.completionEquivOfSMulEq_mem_integers`), and `(σx)⁻¹ = σx⁻¹`. -/
-- blueprint: def:local-factor-rep
theorem component_smul_mem_units (σ : Gal(L/K)) {x : IdeleGroup L} {w : Place L}
    (hx : component L (σ⁻¹ • w) x ∈ (σ⁻¹ • w).integers.toSubmonoid.units) :
    component L w (σ • x) ∈ w.integers.toSubmonoid.units := by
  refine Submonoid.mem_units_of_val_mem_inv_val_mem _ ?_ ?_
  · rw [component_smul]
    exact Place.completionEquivOfSMulEq_mem_integers σ _ (Submonoid.val_mem_of_mem_units _ hx)
  · rw [← map_inv, ← smul_inv', component_smul, map_inv]
    exact Place.completionEquivOfSMulEq_mem_integers σ _
      (Submonoid.inv_val_mem_of_mem_units _ hx)

/-- `Gal(L/K)` preserves `J_L(v)`: `σ` permutes the places of `L`, preserving those over `v`
(`Place.comap_smul`), and `σ_{σ⁻¹w}(1) = 1`. (NSW VIII §1: `I_K(𝔭)` is a `G`-submodule of
`I_K`.) -/
-- blueprint: def:local-factor-rep
theorem smul_mem_localFactor [FiniteDimensional K L] {v : Place K} (σ : Gal(L/K))
    {x : IdeleGroup L} (hx : x ∈ localFactor K L v) : σ • x ∈ localFactor K L v := by
  rw [mem_localFactor_iff] at hx ⊢
  intro w hw
  ext
  rw [component_smul, hx _ (by rwa [Place.comap_smul])]
  simp

/-- `Gal(L/K)` preserves `U_L(v)`: it preserves `J_L(v)` (`smul_mem_localFactor`) and the places
over `v`, and `σ_{σ⁻¹w}` maps `𝒪_{σ⁻¹w}ˣ` into `𝒪_wˣ` (`component_smul_mem_units`). (NSW VIII
§1: `U_K(𝔭)` is a `G`-submodule of `I_K`.) -/
-- blueprint: def:local-factor-rep
theorem smul_mem_localUnits [FiniteDimensional K L] {v : Place K} (σ : Gal(L/K))
    {x : IdeleGroup L} (hx : x ∈ localUnits K L v) : σ • x ∈ localUnits K L v := by
  rw [mem_localUnits_iff] at hx ⊢
  exact ⟨smul_mem_localFactor σ hx.1, fun w hw ↦
    component_smul_mem_units σ (hx.2 _ (by rwa [Place.comap_smul]))⟩

variable (K L)

/-- `Gal(L/K)` acts on `J_L(v)` by restricting its action on `J_L`, which preserves `J_L(v)`
(`smul_mem_localFactor`). Pinned by `localFactor.val_smul` (`rfl`). A global instance: the
subgroup `localFactor K L v` is a named type with no competing action. (NSW VIII §1.) -/
-- blueprint: def:local-factor-rep
instance localFactor.instMulDistribMulAction [FiniteDimensional K L] (v : Place K) :
    MulDistribMulAction Gal(L/K) (localFactor K L v) where
  smul σ x := ⟨σ • (x : IdeleGroup L), smul_mem_localFactor σ x.property⟩
  one_smul x := Subtype.ext (one_smul _ (x : IdeleGroup L))
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ (x : IdeleGroup L))
  smul_mul σ x y := Subtype.ext (smul_mul' σ (x : IdeleGroup L) y)
  smul_one σ := Subtype.ext (smul_one σ)

variable {K L} in
/-- The Galois action on `J_L(v)` is the action on `J_L`: `↑(σ • x) = σ • ↑x`. -/
-- blueprint: def:local-factor-rep
@[simp, norm_cast]
theorem localFactor.val_smul [FiniteDimensional K L] {v : Place K} (σ : Gal(L/K))
    (x : localFactor K L v) :
    ((σ • x : localFactor K L v) : IdeleGroup L) = σ • (x : IdeleGroup L) :=
  rfl

/-- `Gal(L/K)` acts on `U_L(v)` by restricting its action on `J_L`, which preserves `U_L(v)`
(`smul_mem_localUnits`). Pinned by `localUnits.val_smul` (`rfl`). A global instance: the
subgroup `localUnits K L v` is a named type with no competing action. (NSW VIII §1.) -/
-- blueprint: def:local-factor-rep
instance localUnits.instMulDistribMulAction [FiniteDimensional K L] (v : Place K) :
    MulDistribMulAction Gal(L/K) (localUnits K L v) where
  smul σ x := ⟨σ • (x : IdeleGroup L), smul_mem_localUnits σ x.property⟩
  one_smul x := Subtype.ext (one_smul _ (x : IdeleGroup L))
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ (x : IdeleGroup L))
  smul_mul σ x y := Subtype.ext (smul_mul' σ (x : IdeleGroup L) y)
  smul_one σ := Subtype.ext (smul_one σ)

variable {K L} in
/-- The Galois action on `U_L(v)` is the action on `J_L`: `↑(σ • x) = σ • ↑x`. -/
-- blueprint: def:local-factor-rep
@[simp, norm_cast]
theorem localUnits.val_smul [FiniteDimensional K L] {v : Place K} (σ : Gal(L/K))
    (x : localUnits K L v) :
    ((σ • x : localUnits K L v) : IdeleGroup L) = σ • (x : IdeleGroup L) :=
  rfl

/-- The local factor `J_L(v) = ∏_{w ∣ v} L_wˣ` as a `Gal(L/K)`-representation (a submodule of
`J_L`, with the restricted action `localFactor.instMulDistribMulAction`). (NSW VIII §1:
`I_K(𝔭)`.) -/
-- blueprint: def:local-factor-rep
def localFactorRep [FiniteDimensional K L] (v : Place K) : Rep ℤ Gal(L/K) :=
  Rep.ofMulDistribMulAction Gal(L/K) (localFactor K L v)

/-- The local units `U_L(v) = ∏_{w ∣ v} 𝒪_wˣ` as a `Gal(L/K)`-representation (a submodule of `J_L`,
with the restricted action `localUnits.instMulDistribMulAction`; `U_L(v) = J_L(v)` for infinite
`v`). (NSW VIII §1: `U_K(𝔭)`.) -/
-- blueprint: def:local-factor-rep
def localUnitsRep [FiniteDimensional K L] (v : Place K) : Rep ℤ Gal(L/K) :=
  Rep.ofMulDistribMulAction Gal(L/K) (localUnits K L v)

/-- **Local factors are coinduced**: `J_L(v) ≅ Coind (L_wˣ)` for the chosen place `w = over L v`,
coinduced along the restriction `Gal(L_w/K_v) → Gal(L/K)` (orbit–stabiliser
`G / G_w ≅ {w' ∣ v}`). (NSW VIII §1: `I_K(𝔭) = Ind_G^{G_𝔭}(K_𝔭ˣ)`; hard node 2 (a).) -/
-- blueprint: thm:local-factor-induced
def localFactorRepIsoCoind [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) :
    localFactorRep K L v ≅
      Rep.coind (Place.restrictGal v (Place.over L v))
        (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) :=
  sorry

/-- **Local units are coinduced**: for a finite place `w` of `L` over `v = w|_K`,
`U_L(v) ≅ Coind (𝒪_wˣ)` along the restriction `Gal(L_w/K_v) → Gal(L/K)`. -/
-- blueprint: thm:local-factor-induced
def localUnitsRepIsoCoind [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (w : FinitePlace L) :
    localUnitsRep K L (Sum.inl (w.comap K)) ≅
      Rep.coind ((Place.decompositionGroup K (Sum.inl w)).subtype.comp
          (FinitePlace.restrictDecompositionGroup K w))
        (LocalField.integerUnitsRep (w.comap K).completion w.completion) :=
  sorry

/-- **Shapiro for local factors**: `H^q(G, J_L(v)) ≅ H^q(Gal(L_w/K_v), L_wˣ)` for `q ≥ 0` (`w` the
chosen place over `v`). (NSW VIII §1 before (8.1.2).) -/
-- blueprint: thm:local-factor-shapiro
def groupCohomologyLocalFactorIso [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (n : ℕ) :
    groupCohomology (localFactorRep K L v) n ≅
      groupCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n :=
  sorry

/-- **Shapiro for local factors**, Tate cohomology: `Ĥ^q(G, J_L(v)) ≅ Ĥ^q(Gal(L_w/K_v), L_wˣ)` for
`q ∈ ℤ`. -/
-- blueprint: thm:local-factor-shapiro
def tateCohomologyLocalFactorIso [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (n : ℤ) :
    tateCohomology (localFactorRep K L v) n ≅
      tateCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n :=
  sorry

/-- **Unramified local units are cohomologically trivial**: if the finite place `v` is unramified
in `L`, then `U_L(v)` is cohomologically trivial. (NSW VIII §1 before (8.1.2), by (7.1.2)(i).) -/
-- blueprint: thm:local-units-unramified-trivial
theorem tateTrivial_localUnitsRep_of_isUnramifiedIn [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (v : FinitePlace K) (hv : v.IsUnramifiedIn L) :
    groupCohomology.TateTrivial (localUnitsRep K L (Sum.inl v)) :=
  sorry

end IsGlobalField.IdeleGroup
