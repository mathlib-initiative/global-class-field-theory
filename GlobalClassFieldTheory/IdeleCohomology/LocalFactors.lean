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
* `IsGlobalField.IdeleGroup.localFactorToCoind`, `IsGlobalField.IdeleGroup.localUnitsToCoind`: the
  maps `x ↦ (g ↦ (g • x)_w)` from `J_L(v)`, `U_L(v)` to the coinduced modules.
* `IsGlobalField.IdeleGroup.localFactorRepIsoCoind`,
  `IsGlobalField.IdeleGroup.localUnitsRepIsoCoind`: local factors are coinduced.
* `IsGlobalField.FinitePlace.integerUnitOfMemUnits`: a unit of `𝒪_w` as a unit of the integers
  `𝒪[L_w]` of the valuative relation of `L_w`.
* `Rep.coindIsoCoindRange`: coinduction along an injective homomorphism `φ` is coinduction along
  the inclusion of `φ.range`.
* `groupCohomology.coindIsoOfInjective`, `TateCohomology.tateCohomologyCoindIsoOfInjective`:
  Shapiro's lemma, resp. its Tate form, along an injective homomorphism of groups;
  `TateCohomology.tateCohomologyFintypeIso`: `Ĥⁿ` for two `Fintype` instances of the group.
* `IsGlobalField.IdeleGroup.localFactorComponent`: the projection `J_L(v) → L_wˣ` as a map of
  `Gal(L_w/K_v)`-modules.
* `IsGlobalField.IdeleGroup.groupCohomologyLocalFactorIso`,
  `IsGlobalField.IdeleGroup.tateCohomologyLocalFactorIso`: Shapiro for local factors.
* `Rep.resCoindToCoindMackey`, `Rep.coindMackeyToResCoind`: for `φ : G' →* G`, `H ≤ G` and
  `g ∈ G`, the restriction of `Coind_φ B` (restricted to `H`) to the double coset `φ(G') g H`, read
  as the coinduction from `H ∩ g⁻¹ φ(G') g` (`Rep.mackeySubgroup`) to `H`, and the extension by zero
  back.

## Main statements

* `IsGlobalField.IdeleGroup.mem_localFactor_iff`, `IsGlobalField.IdeleGroup.mem_localUnits_iff`:
  membership in `J_L(v)` and `U_L(v)`, componentwise.
* `IsGlobalField.IdeleGroup.component_smul`: `(σx)_w = σ_{σ⁻¹w}(x_{σ⁻¹w})` for an idèle `x`;
  `IsGlobalField.IdeleGroup.component_smul_mem_units`: `σ` carries units of `𝒪_{σ⁻¹w}` to units
  of `𝒪_w`.
* `IsGlobalField.IdeleGroup.smul_mem_localFactor`, `IsGlobalField.IdeleGroup.smul_mem_localUnits`:
  `J_L(v)` and `U_L(v)` are `Gal(L/K)`-stable; `IsGlobalField.IdeleGroup.localFactor.val_smul`,
  `IsGlobalField.IdeleGroup.localUnits.val_smul`: the restricted actions are the action on `J_L`.
* `IsGlobalField.IdeleGroup.component_restrictGal_smul`: `(τ|_L • x)_w = τ(x_w)` for
  `τ ∈ Gal(L_w/K_v)`; on the way `IsGlobalField.Place.completionEquivOfSMulEq_restrictGal_apply`
  (the continuous extension of `τ|_L` is `τ`), `IsGlobalField.Place.restrictGal_commutes`,
  `IsGlobalField.Place.continuous_algEquiv_completion` and
  `IsGlobalField.Place.completionEquivOfSMulEq_apply_eq_of_continuous` (uniqueness of the
  continuous extension).
* `IsGlobalField.IdeleGroup.exists_mem_localFactor_forall_component_smul_eq`,
  `IsGlobalField.IdeleGroup.exists_mem_localUnits_forall_component_smul_eq`,
  `IsGlobalField.IdeleGroup.eq_one_of_forall_component_smul_eq_one`: `x ↦ (g ↦ (g • x)_w)` is a
  bijection from `J_L(v)` (resp. `U_L(v)`) onto the `G_w`-equivariant functions
  `Gal(L/K) → L_wˣ` (resp. with values in `𝒪_wˣ`);
  `IsGlobalField.IdeleGroup.localFactorToCoind_bijective`,
  `IsGlobalField.IdeleGroup.localUnitsToCoind_bijective`.
* `groupCohomology.coindIso_hom_eq_map`, `groupCohomology.coindIsoOfInjective_hom_eq_map`:
  Shapiro's isomorphism is restriction followed by evaluation at `1`;
  `IsGlobalField.IdeleGroup.groupCohomologyLocalFactorIso_hom`: so
  `H^q(G, J_L(v)) ≅ H^q(Gal(L_w/K_v), L_wˣ)` is `c ↦ π_w(res c)`.
* `Rep.sum_resCoindToCoindMackey_comp_coindMackeyToResCoind`: Mackey's decomposition of
  `Coind_φ B` restricted to `H` along the double cosets `φ(G') g H`.
* `groupCohomology.TateTrivial.coind`: coinduction along an injective homomorphism of finite groups
  preserves cohomological triviality.
* `IsGlobalField.IdeleGroup.tateTrivial_localUnitsRep_of_isUnramifiedIn`: `U_L(v)` is
  cohomologically trivial if `v` is unramified in `L`.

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

The coinduction isomorphisms are explicit: `x ↦ (g ↦ (g • x)_w)`, a map of `Gal(L/K)`-modules into
Mathlib's `Rep.coind`, whose carrier is the functions `f : Gal(L/K) → L_wˣ` with
`f(τ|_L g) = τ(f(g))` and on which `h` acts by `(h • f)(g) = f(g h)`. That the values are
equivariant is `component_restrictGal_smul`: for `σ ∈ G_w`, `(σ • y)_w = σ_w(y_w)` with `σ_w` the
continuous extension of `σ` (`Place.completionEquivOfSMulEq`), and the continuous extension of
`τ|_L` is `τ`, every `τ ∈ Gal(L_w/K_v)` being continuous; this is uniqueness of continuous
extensions, `L` being dense in `L_w`. The map is bijective by orbit–stabiliser: every place
`u ∣ v` is `g⁻¹ • w` (`Place.exists_smul_eq_of_comap_eq`), `(g • x)_w = g_u(x_u)`, and a
`G_w`-equivariant `f` is the image of the idèle with components `x_u = (g_u⁻¹)_w(f(g_u))` for chosen
`g_u` (`RestrictedProduct.mkUnit`; there are finitely many `u ∣ v`); the choices are made in the
proof of surjectivity only, the isomorphism being `LinearEquiv.ofBijective` of the explicit map. For
the units, the values are taken in local-cft's `𝒪[L_w]ˣ` (`LocalField.integerUnitsRep`), whose
elements are those of `𝒪_w` (`HeightOneSpectrum.mem_integer_adicCompletion_iff`). At a finite
place given as `Sum.inl w`, instance search does not see through `Place.completion (Sum.inl w)`
(`Place` is a `def`): the unit-valued proofs go through `Units.coeHom w.completion` and
`@Eq (w.completion)ˣ`, i.e. through the instances of `w.completion` itself.

Shapiro's lemma is used in the forms Mathlib (`groupCohomology.coindIso`) and CFT_clean
(`TateCohomology.tateSh`) provide, for coinduction along the inclusion of a subgroup. The
coinduction of `thm:local-factor-induced` is along the injective `Place.restrictGal v w`, with
image `G_w`: `Rep.coindIsoCoindRange` identifies it with the coinduction along `range ≤ Gal(L/K)`
(the identity on functions), and the group is relabelled along `MonoidHom.ofInjective` (Mathlib's
`groupCohomology.mapIso`, resp. CFT_clean's `TateCohomology.tateCohomologyIsoOfCompatiblePair`),
the identity on `L_wˣ`. CFT_clean states its Tate isomorphisms with `Fintype.ofFinite`, the
statements here use Mathlib's instances (`AlgEquiv.fintype`); `tateCohomologyFintypeIso` is the
`eqToIso` between the two, `Fintype` being a subsingleton. The ordinary isomorphism is pinned by
`groupCohomologyLocalFactorIso_hom` (restriction followed by the `w`-component, the description of
Shapiro's isomorphism in NSW (1.6.4)), from CFT_clean's restriction correspondence
`TateCohomology.coindIso_unit_realizes_res` and naturality `TateCohomology.sh_naturality`.

Cohomological triviality of `U_L(v)` for `v` unramified needs it for every subgroup `H` of
`Gal(L/K)`, not only for `Gal(L/K)` itself, where Shapiro's lemma alone would do. It is proved for
any module coinduced along an injective homomorphism `φ : G' →* G` of finite groups from a
cohomologically trivial `B` (`groupCohomology.TateTrivial.coind`), by Mackey's decomposition: the
identity of `Coind_φ B` restricted to `H` is the sum over the double cosets `D = φ(G') g H` of the
restriction `f ↦ (h ↦ f (g h))` to the coinduction from `H ∩ g⁻¹ φ(G') g` to `H` of `B` along
`h ↦ φ⁻¹(g h g⁻¹)` (`Rep.mackeyHom`), followed by the extension by zero (`Rep.coindMackeyExtend`,
which chooses a decomposition `x = φ τ * g * h` of each `x ∈ D`; the value `τ • F h` does not
depend on the choice, `Rep.coindMackey_ρ_val_eq`). Each summand factors through a module whose
cohomology in positive degrees is, by Mathlib's Shapiro isomorphism `groupCohomology.coindIso`,
that of `B` restricted along the injective `Rep.mackeyHom`, which vanishes (local-cft's
`groupCohomology.TateTrivial.isZero_groupCohomology_res`); CFT_clean's criterion
`groupCohomology.tateTrivial_of_groupCohomology_vanishing_intZero` concludes. The local input is
local-cft's `LocalField.IsUnramified.tateTrivial_integerUnits` for `L_w / K_v`, unramified by
`IsGlobalField.FinitePlace.isUnramified_completion_iff`, transported along
`localUnitsRepIsoCoind` (`groupCohomology.TateTrivial.of_iso_res` along the identity).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1
  (before (8.1.2)), (7.1.2), (1.6.4)

## Tags

idèle group, local factor, coinduced module, Shapiro's lemma, Mackey decomposition,
cohomologically trivial
-/

@[expose] public noncomputable section

open CategoryTheory

open scoped ValuativeRel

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

end IsGlobalField.IdeleGroup

/-! ### Local factors are coinduced

The `w`-components of the translates of an idèle `x ∈ J_L(v)`, `g ↦ (g • x)_w`, form a function
`Gal(L/K) → L_wˣ` which is equivariant for the decomposition group `G_w` acting on `L_wˣ` through
`G_w ≅ Gal(L_w/K_v)`: `(σ • y)_w = σ_w(y_w)` for `σ ∈ G_w`, where the continuous extension `σ_w` of
`σ` to `L_w` is the local Galois element restricting to `σ`. Conversely, a `G_w`-equivariant
function is of this form for a unique `x ∈ J_L(v)`: `Gal(L/K)` acts transitively on the places over
`v`, and an equivariant function is determined by its values on one `g` for each place `g⁻¹ • w`. -/

namespace IsGlobalField.Place

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- `σ_u : L_u ≃+* L_w` transported along an equality of places `u = u'`, for the components of a
family `x = (x_u)_u`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:local-factor-induced
theorem completionEquivOfSMulEq_apply_of_eq (x : ∀ u : Place L, u.completion) {σ : Gal(L/K)}
    {u u' w : Place L} (hu : u = u') (h : σ • u = w) (h' : σ • u' = w) :
    completionEquivOfSMulEq σ h (x u) = completionEquivOfSMulEq σ h' (x u') := by
  subst hu
  rfl

/-- **Uniqueness of the continuous extension.** For `σ • u = w`, every continuous map
`f : L_u → L_w` extending `σ : L → L` is `σ_u`: both are continuous and agree on the dense subfield
`L` (`denseRange_algebraMap`). (Not in NSW; standard.) -/
-- blueprint: thm:local-factor-induced
theorem completionEquivOfSMulEq_apply_eq_of_continuous {σ : Gal(L/K)} {u w : Place L}
    (h : σ • u = w) {f : u.completion → w.completion} (hf : Continuous f)
    (hfσ : ∀ a : L, f (algebraMap L u.completion a) = algebraMap L w.completion (σ a))
    (y : u.completion) : completionEquivOfSMulEq σ h y = f y :=
  congrFun ((denseRange_algebraMap u).equalizer (continuous_completionEquivOfSMulEq σ h) hf
    (funext fun a ↦ (completionEquivOfSMulEq_algebraMap σ h a).trans (hfσ a).symm)) y

/-- For `L / K` finite Galois and a place `w ∣ v`, every `τ ∈ Gal(L_w / K_v)` is continuous:
`FinitePlace.continuous_algEquiv_completion` at finite places; at infinite places `τ` is the
continuous extension `σ̂` of some `σ ∈ G_w`
(`NumberField.InfinitePlace.decompositionGroupMulEquivGal` is onto). (Not in NSW; bookkeeping.) -/
-- blueprint: thm:local-factor-induced
theorem continuous_algEquiv_completion [FiniteDimensional K L] [IsGalois K L] (v : Place K)
    (w : Place L) [w.LiesOver v] (τ : Gal(w.completion/v.completion)) : Continuous τ := by
  obtain ⟨rfl⟩ := ‹w.LiesOver v›
  rcases w with w | w
  · exact FinitePlace.continuous_algEquiv_completion τ
  · obtain ⟨σ, rfl⟩ :=
      (NumberField.InfinitePlace.decompositionGroupMulEquivGal (K := K) w).surjective τ
    exact AbsoluteValue.Completion.continuous_congr _
      (NumberField.InfinitePlace.apply_eq_of_mem_stabilizer σ.property)

/-- The characterisation of `restrictGal`: `τ|_L (x) = τ(x)` for `x ∈ L ⊆ L_w`
(`FinitePlace.restrictDecompositionGroup_commutes` at finite places,
`NumberField.InfinitePlace.decompositionGroupMulEquivGal_apply` at infinite places). -/
-- blueprint: thm:local-factor-induced
theorem restrictGal_commutes [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (w : Place L) [w.LiesOver v] (τ : Gal(w.completion/v.completion)) (a : L) :
    algebraMap L w.completion (restrictGal v w τ a) = τ (algebraMap L w.completion a) := by
  obtain ⟨rfl⟩ := ‹w.LiesOver v›
  rcases w with w | w
  · exact FinitePlace.restrictDecompositionGroup_commutes K w τ a
  · obtain ⟨σ, rfl⟩ :=
      (NumberField.InfinitePlace.decompositionGroupMulEquivGal (K := K) w).surjective τ
    have h : restrictGal (comap K (Sum.inr w)) (Sum.inr w)
        (NumberField.InfinitePlace.decompositionGroupMulEquivGal w σ) = σ :=
      congrArg Subtype.val (MulEquiv.symm_apply_apply _ σ)
    rw [h]
    exact (NumberField.InfinitePlace.decompositionGroupMulEquivGal_apply w σ a).symm

/-- The restriction `τ|_L` of `τ ∈ Gal(L_w / K_v)` fixes `w` (`range_restrictGal`). -/
-- blueprint: thm:local-factor-induced
theorem restrictGal_smul [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (v : Place K)
    (w : Place L) [w.LiesOver v] (τ : Gal(w.completion/v.completion)) :
    restrictGal v w τ • w = w :=
  MulAction.mem_stabilizer_iff.1 (range_restrictGal v w ▸ ⟨τ, rfl⟩ :
    restrictGal v w τ ∈ decompositionGroup K w)

/-- Every `σ ∈ G_w` is the restriction of some `τ ∈ Gal(L_w / K_v)` (`range_restrictGal`). -/
-- blueprint: thm:local-factor-induced
theorem exists_restrictGal_eq [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (w : Place L) [w.LiesOver v] {σ : Gal(L/K)} (h : σ • w = w) :
    ∃ τ : Gal(w.completion/v.completion), restrictGal v w τ = σ :=
  (range_restrictGal v w ▸ MulAction.mem_stabilizer_iff.2 h : σ ∈ (restrictGal v w).range)

/-- The continuous extension to `L_w` of the restriction `τ|_L` of `τ ∈ Gal(L_w / K_v)` is `τ`
(`completionEquivOfSMulEq_apply_eq_of_continuous`, `continuous_algEquiv_completion`,
`restrictGal_commutes`). (NSW VIII §1, implicit in `G_𝔓(K|k) = G(K_𝔓|k_𝔭)`.) -/
-- blueprint: thm:local-factor-induced
theorem completionEquivOfSMulEq_restrictGal_apply [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (v : Place K) (w : Place L) [w.LiesOver v] (τ : Gal(w.completion/v.completion))
    (h : restrictGal v w τ • w = w) (y : w.completion) :
    completionEquivOfSMulEq (restrictGal v w τ) h y = τ y :=
  completionEquivOfSMulEq_apply_eq_of_continuous h (continuous_algEquiv_completion v w τ)
    (fun a ↦ (restrictGal_commutes v w τ a).symm) y

end IsGlobalField.Place

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The integers `𝒪[K_v]` of the valuative relation of the completion `K_v` are its valuation ring
`𝒪_v = v.adicCompletionIntegers K` (`ValuativeRel.mem_integer_iff_le_one` for Mathlib's
compatible valuation `Valued.v`). (Not in NSW; bookkeeping.) -/
-- blueprint: thm:local-factor-induced
theorem mem_integer_adicCompletion_iff {v : HeightOneSpectrum R} {x : v.adicCompletion K} :
    x ∈ 𝒪[v.adicCompletion K] ↔ x ∈ v.adicCompletionIntegers K :=
  (ValuativeRel.mem_integer_iff_le_one Valued.v x).trans (mem_adicCompletionIntegers R K v).symm

end IsDedekindDomain.HeightOneSpectrum

namespace IsGlobalField.FinitePlace

variable {L : Type} [Field L]

/-- A unit `a` of `L_w` which is a unit of the valuation ring `𝒪_w`, as a unit of the integers
`𝒪[L_w]` of the valuative relation of `L_w` (`mem_integer_adicCompletion_iff`). -/
-- blueprint: thm:local-factor-induced
def integerUnitOfMemUnits (w : FinitePlace L) {a : (w.completion)ˣ}
    (ha : a ∈ w.integers.toSubmonoid.units) : 𝒪[w.completion]ˣ where
  val := ⟨a, IsDedekindDomain.HeightOneSpectrum.mem_integer_adicCompletion_iff.2
    (Submonoid.val_mem_of_mem_units _ ha)⟩
  inv := ⟨↑a⁻¹, IsDedekindDomain.HeightOneSpectrum.mem_integer_adicCompletion_iff.2
    (Submonoid.inv_val_mem_of_mem_units _ ha)⟩
  val_inv := Subtype.ext a.mul_inv
  inv_val := Subtype.ext a.inv_mul

/-- The unit `integerUnitOfMemUnits w ha` of `𝒪[L_w]` is `a`. -/
-- blueprint: thm:local-factor-induced
@[simp]
theorem coe_integerUnitOfMemUnits (w : FinitePlace L) {a : (w.completion)ˣ}
    (ha : a ∈ w.integers.toSubmonoid.units) :
    ((integerUnitOfMemUnits w ha : 𝒪[w.completion]) : w.completion) = a :=
  rfl

end IsGlobalField.FinitePlace

namespace IsGlobalField.IdeleGroup

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- For `σ` in the decomposition group of `w` (`σ • w = w`), the `w`-component of `σ • x` is
`σ_w(x_w)` (`component_smul` transported along `σ⁻¹ • w = w`). -/
-- blueprint: thm:local-factor-induced
theorem component_smul_of_smul_eq {σ : Gal(L/K)} {w : Place L} (h : σ • w = w)
    (x : IdeleGroup L) :
    (component L w (σ • x) : w.completion) =
      Place.completionEquivOfSMulEq σ h (component L w x) :=
  (component_smul σ x w).trans (Place.completionEquivOfSMulEq_apply_of_eq
    (fun u ↦ (component L u x : u.completion)) (inv_smul_eq_iff.2 h.symm) _ _)

/-- For `σ ∈ G_w` and a continuous `τ : L_w → L_w` extending `σ`, `(σx)_w = τ(x_w)`
(`component_smul_of_smul_eq`, `Place.completionEquivOfSMulEq_apply_eq_of_continuous`). -/
-- blueprint: thm:local-factor-induced
theorem component_smul_eq_of_continuous {σ : Gal(L/K)} {w : Place L} (h : σ • w = w)
    {τ : w.completion → w.completion} (hτ : Continuous τ)
    (hτσ : ∀ a : L, τ (algebraMap L w.completion a) = algebraMap L w.completion (σ a))
    (x : IdeleGroup L) : (component L w (σ • x) : w.completion) = τ (component L w x) :=
  (component_smul_of_smul_eq h x).trans
    (Place.completionEquivOfSMulEq_apply_eq_of_continuous h hτ hτσ _)

/-- For `τ ∈ Gal(L_w / K_v)`, the `w`-component of `τ|_L • x` is `τ(x_w)`. (NSW VIII §1, implicit
in `I_K(𝔭) = Ind_G^{G_𝔭}(K_𝔭ˣ)`.) -/
-- blueprint: thm:local-factor-induced
theorem component_restrictGal_smul [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (w : Place L) [w.LiesOver v] (τ : Gal(w.completion/v.completion))
    (x : IdeleGroup L) : component L w (Place.restrictGal v w τ • x) = τ • component L w x :=
  Units.ext (component_smul_eq_of_continuous (Place.restrictGal_smul v w τ)
    (Place.continuous_algEquiv_completion v w τ)
    (fun a ↦ (Place.restrictGal_commutes v w τ a).symm) x)

/-- An idèle concentrated at the places over `v` with prescribed components there: for every
family `y = (y_u)_u` of units, some `x ∈ J_L(v)` has `x_u = y_u` at every `u ∣ v` (and `x_u = 1`
elsewhere; there are finitely many `u ∣ v`, `Place.finite_comap_eq`). (Not in NSW; bookkeeping.) -/
-- blueprint: thm:local-factor-induced
theorem exists_mem_localFactor_forall_component_eq [FiniteDimensional K L] (v : Place K)
    (y : ∀ u : Place L, (u.completion)ˣ) :
    ∃ x ∈ localFactor K L v, ∀ u : Place L, u.comap K = v → component L u x = y u := by
  classical
  let y' : ∀ u : Place L, (u.completion)ˣ := fun u ↦ if u.comap K = v then y u else 1
  have hy' : ∀ᶠ u in Filter.cofinite, y' u ∈ (Submonoid.ofClass u.integers).units := by
    filter_upwards [(Place.finite_comap_eq (L := L) v).compl_mem_cofinite] with u hu
    have h1 : y' u = 1 := ite_eq_right hu
    rw [h1]
    exact one_mem _
  let x : IdeleGroup L := RestrictedProduct.mkUnit y' hy'
  have hx (u : Place L) : component L u x = y' u := Units.ext rfl
  exact ⟨x, mem_localFactor_iff.2 fun u hu ↦ (hx u).trans (ite_eq_right hu),
    fun u hu ↦ (hx u).trans (ite_eq_left hu)⟩

/-- An idèle `x ∈ J_L(v)` all of whose translates `g • x` have trivial `w`-component, for a place
`w ∣ v`, is trivial: every place `u ∣ v` is `g⁻¹ • w` for some `g`
(`Place.exists_smul_eq_of_comap_eq`), and `(g • x)_w = g_u(x_u)`. -/
-- blueprint: thm:local-factor-induced
theorem eq_one_of_forall_component_smul_eq_one [FiniteDimensional K L] [IsGalois K L]
    {v : Place K} {w : Place L} [w.LiesOver v] {x : IdeleGroup L} (hx : x ∈ localFactor K L v)
    (h : ∀ g : Gal(L/K), component L w (g • x) = 1) : x = 1 := by
  have hc (u : Place L) : component L u x = 1 := by
    by_cases hu : u.comap K = v
    · obtain ⟨σ, rfl⟩ :=
        Place.exists_smul_eq_of_comap_eq w u (‹w.LiesOver v›.comap_eq.trans hu.symm)
      have := congrArg Units.val (h σ⁻¹)
      rw [component_smul, Units.val_one, map_eq_one_iff _ (RingEquiv.injective _), inv_inv]
        at this
      exact Units.ext this
    · exact mem_localFactor_iff.1 hx u hu
  exact Units.ext (Subtype.ext (funext fun u ↦ congrArg Units.val (hc u)))

/-- **Equivariant functions come from `J_L(v)`.** Let `w ∣ v`. A function `f : Gal(L/K) → L_wˣ`
with `f(σg) = σ_w(f(g))` for every `σ ∈ G_w` is `g ↦ (g • x)_w` for some `x ∈ J_L(v)`: choose for
each `u ∣ v` some `g_u` with `g_u⁻¹ • w = u` and put `x_u = (g_u⁻¹)_w(f(g_u))`; then
`(σ • x)_w = (σ g_u⁻¹)_w(f(g_u)) = f(σ)` for `u = σ⁻¹ • w`, as `σ g_u⁻¹ ∈ G_w`. (NSW VIII §1:
`I_K(𝔭) = ∏_{σ ∈ G/G_𝔭} K_{σ𝔓}ˣ`.) -/
-- blueprint: thm:local-factor-induced
theorem exists_mem_localFactor_forall_component_smul_eq [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (w : Place L) [w.LiesOver v] (f : Gal(L/K) → (w.completion)ˣ)
    (hf : ∀ (σ : Gal(L/K)) (h : σ • w = w) (g : Gal(L/K)),
      (f (σ * g) : w.completion) = Place.completionEquivOfSMulEq σ h (f g)) :
    ∃ x ∈ localFactor K L v, ∀ g : Gal(L/K), component L w (g • x) = f g := by
  classical
  -- for each place `u` over `v`, an element `g u` with `(g u)⁻¹ • w = u`
  have hex (u : Place L) : ∃ g : Gal(L/K), u.comap K = v → g⁻¹ • w = u := by
    by_cases hu : u.comap K = v
    · obtain ⟨g, hg⟩ :=
        Place.exists_smul_eq_of_comap_eq w u (‹w.LiesOver v›.comap_eq.trans hu.symm)
      exact ⟨g⁻¹, fun _ ↦ by rwa [inv_inv]⟩
    · exact ⟨1, fun h ↦ (hu h).elim⟩
  choose g hg using hex
  obtain ⟨x, hx, hxc⟩ := exists_mem_localFactor_forall_component_eq v fun u ↦
    if hu : u.comap K = v then
      Units.map (Place.completionEquivOfSMulEq (g u)⁻¹ (hg u hu) : _ →* _) (f (g u))
    else 1
  refine ⟨x, hx, fun σ ↦ Units.ext ?_⟩
  have hu : (σ⁻¹ • w).comap K = v := (Place.comap_smul _ _).trans ‹w.LiesOver v›.comap_eq
  have hσ : (σ * (g (σ⁻¹ • w))⁻¹) • w = w := by rw [mul_smul, hg _ hu, smul_inv_smul]
  rw [component_smul, hxc _ hu, dite_eq_left hu, Units.coe_map, MonoidHom.coe_ofClass,
    ← RingEquiv.trans_apply, Place.completionEquivOfSMulEq_trans, ← hf _ hσ, inv_mul_cancel_right]

/-- The unit version of `exists_mem_localFactor_forall_component_smul_eq`: if moreover `f` takes
values in `𝒪_wˣ`, then `x ∈ U_L(v)`, since `x_u = (g⁻¹ • g • x)_u` with `g • u = w` and `g⁻¹` maps
`𝒪_wˣ` to `𝒪_uˣ` (`component_smul_mem_units`). -/
-- blueprint: thm:local-factor-induced
theorem exists_mem_localUnits_forall_component_smul_eq [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (w : Place L) [w.LiesOver v] (f : Gal(L/K) → (w.completion)ˣ)
    (hf : ∀ (σ : Gal(L/K)) (h : σ • w = w) (g : Gal(L/K)),
      (f (σ * g) : w.completion) = Place.completionEquivOfSMulEq σ h (f g))
    (hfu : ∀ g, f g ∈ w.integers.toSubmonoid.units) :
    ∃ x ∈ localUnits K L v, ∀ g : Gal(L/K), component L w (g • x) = f g := by
  obtain ⟨x, hx, hxf⟩ := exists_mem_localFactor_forall_component_smul_eq v w f hf
  refine ⟨x, mem_localUnits_iff.2 ⟨hx, fun u hu ↦ ?_⟩, hxf⟩
  obtain ⟨σ, rfl⟩ :=
    Place.exists_smul_eq_of_comap_eq w u (‹w.LiesOver v›.comap_eq.trans hu.symm)
  have := component_smul_mem_units σ (x := σ⁻¹ • x) (w := σ • w)
    (by rw [inv_smul_smul, hxf]; exact hfu σ⁻¹)
  rwa [smul_inv_smul] at this

variable (K L)

/-- The map `J_L(v) → Coind(L_wˣ)`, `x ↦ (g ↦ (g • x)_w)`, for a place `w ∣ v`: its values are
`G_w`-equivariant functions for the action of `Gal(L_w / K_v)` through the restriction
`Place.restrictGal v w` (`component_restrictGal_smul`), and it is a bijection
(`localFactorToCoind_bijective`). Pinned by `localFactorToCoind_apply`. (NSW VIII §1:
`I_K(𝔭) = Ind_G^{G_𝔭}(K_𝔭ˣ)`.) -/
-- blueprint: thm:local-factor-induced
def localFactorToCoind [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (v : Place K)
    (w : Place L) [w.LiesOver v] :
    Additive (localFactor K L v) →ₗ[ℤ]
      Representation.coindV (Place.restrictGal v w)
        (Rep.ofAlgebraAutOnUnits v.completion w.completion).ρ :=
  LinearMap.codRestrict _ (AddMonoidHom.toIntLinearMap
    { toFun x g := Additive.ofMul
        (component L w (g • ((Additive.toMul x : localFactor K L v) : IdeleGroup L)))
      map_zero' := funext fun g ↦ congrArg Additive.ofMul
        ((congrArg (component L w) (smul_one g)).trans (map_one _))
      map_add' _ _ := funext fun g ↦ congrArg Additive.ofMul
        ((congrArg (component L w) (smul_mul' g _ _)).trans (map_mul _ _ _)) })
    fun _ τ _ ↦ congrArg Additive.ofMul ((congrArg (component L w) (mul_smul _ _ _)).trans
      (component_restrictGal_smul v w τ _))

/-- `localFactorToCoind` on components: the value at `g` of the image of `x` is `(g • x)_w`. -/
-- blueprint: thm:local-factor-induced
theorem localFactorToCoind_apply [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (w : Place L) [w.LiesOver v] (x : Additive (localFactor K L v)) (g : Gal(L/K)) :
    (localFactorToCoind K L v w x).val g =
      Additive.ofMul
        (component L w (g • ((Additive.toMul x : localFactor K L v) : IdeleGroup L))) :=
  rfl

/-- `localFactorToCoind` is bijective: injective by `eq_one_of_forall_component_smul_eq_one`,
surjective by `exists_mem_localFactor_forall_component_smul_eq`, a `Gal(L_w / K_v)`-equivariant
function being `G_w`-equivariant for the continuous extensions `σ_w = τ` of `σ = τ|_L`
(`Place.completionEquivOfSMulEq_restrictGal_apply`). (NSW VIII §1.) -/
-- blueprint: thm:local-factor-induced
theorem localFactorToCoind_bijective [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (w : Place L) [w.LiesOver v] :
    Function.Bijective (localFactorToCoind K L v w) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun f ↦ ?_⟩
  · have h (g : Gal(L/K)) :
        component L w (g • ((Additive.toMul x : localFactor K L v) : IdeleGroup L)) = 1 :=
      congrArg Additive.toMul (congrFun (congrArg Subtype.val hx) g)
    exact congrArg Additive.ofMul
      (Subtype.ext (eq_one_of_forall_component_smul_eq_one (Additive.toMul x).property h))
  · have hf (σ : Gal(L/K)) (h : σ • w = w) (g : Gal(L/K)) :
        ((Additive.toMul (f.val (σ * g)) : (w.completion)ˣ) : w.completion) =
          Place.completionEquivOfSMulEq σ h (Additive.toMul (f.val g) : (w.completion)ˣ) := by
      obtain ⟨τ, rfl⟩ := Place.exists_restrictGal_eq v w h
      rw [Place.completionEquivOfSMulEq_restrictGal_apply, f.property τ g]
      rfl
    obtain ⟨x, hx, hxf⟩ := exists_mem_localFactor_forall_component_smul_eq v w
      (fun g ↦ Additive.toMul (f.val g)) hf
    exact ⟨Additive.ofMul ⟨x, hx⟩, Subtype.ext (funext fun g ↦ congrArg Additive.ofMul (hxf g))⟩

/-- **Local factors are coinduced**: `J_L(v) ≅ Coind (L_wˣ)` for the chosen place `w = over L v`,
coinduced along the restriction `Gal(L_w/K_v) → Gal(L/K)` (orbit–stabiliser
`G / G_w ≅ {w' ∣ v}`). The isomorphism is `localFactorToCoind`, `x ↦ (g ↦ (g • x)_w)`, which is
`Gal(L/K)`-equivariant: `(h • g • x)_w = ((h g) • x)_w`. Pinned by
`localFactorRepIsoCoind_hom_apply`. (NSW VIII §1: `I_K(𝔭) = Ind_G^{G_𝔭}(K_𝔭ˣ)`; hard node 2 (a).
Deviation: the coinduction is along the injective `Place.restrictGal v w` with image `G_w`, not
along `G_w ↪ Gal(L/K)`.) -/
-- blueprint: thm:local-factor-induced
def localFactorRepIsoCoind [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) :
    localFactorRep K L v ≅
      Rep.coind (Place.restrictGal v (Place.over L v))
        (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) :=
  Rep.mkIso <| .mk (.ofBijective _ (localFactorToCoind_bijective K L v (Place.over L v))) fun g ↦
    LinearMap.ext fun _ ↦ Subtype.ext <| funext fun h ↦
      congrArg Additive.ofMul (congrArg (component L _) (mul_smul h g _).symm)

/-- `localFactorRepIsoCoind` on components: `x ↦ (g ↦ (g • x)_w)` for `w = over L v`. -/
-- blueprint: thm:local-factor-induced
theorem localFactorRepIsoCoind_hom_apply [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (x : localFactorRep K L v) (g : Gal(L/K)) :
    ((localFactorRepIsoCoind K L v).hom.hom x).val g =
      Additive.ofMul (component L (Place.over L v)
        (g • ((Additive.toMul x : localFactor K L v) : IdeleGroup L))) :=
  rfl

/-- The map `U_L(v) → Coind(𝒪_wˣ)`, `x ↦ (g ↦ (g • x)_w)`, for a finite place `w` of `L` over
`v = w|_K`, with values in the units of the integers `𝒪[L_w]` of the valuative relation of `L_w`
(`FinitePlace.integerUnitOfMemUnits`; `g • x ∈ U_L(v)`, `smul_mem_localUnits`); the values are
equivariant for `Gal(L_w / K_v)` acting through `FinitePlace.restrictDecompositionGroup`
(`component_smul_eq_of_continuous`). Pinned by `localUnitsToCoind_apply`. (NSW VIII §1, the
analogue for `U_K(𝔭)` of `I_K(𝔭) = Ind_G^{G_𝔭}(K_𝔭ˣ)`.) -/
-- blueprint: thm:local-factor-induced
def localUnitsToCoind [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) :
    Additive (localUnits K L (Sum.inl (w.comap K))) →ₗ[ℤ]
      Representation.coindV ((Place.decompositionGroup K (Sum.inl w)).subtype.comp
          (FinitePlace.restrictDecompositionGroup K w))
        (LocalField.integerUnitsRep (w.comap K).completion w.completion).ρ :=
  LinearMap.codRestrict _ (AddMonoidHom.toIntLinearMap
    { toFun x g := Additive.ofMul (FinitePlace.integerUnitOfMemUnits w
        ((mem_localUnits_iff.1 (smul_mem_localUnits g (Additive.toMul x).property)).2
          (Sum.inl w) rfl))
      map_zero' := funext fun g ↦ congrArg Additive.ofMul <| Units.ext <| Subtype.ext <|
        (congrArg ((Units.coeHom w.completion).comp (component L (Sum.inl w))) (smul_one g)).trans
          (map_one _)
      map_add' _ _ := funext fun g ↦ congrArg Additive.ofMul <| Units.ext <| Subtype.ext <|
        (congrArg ((Units.coeHom w.completion).comp (component L (Sum.inl w)))
          (smul_mul' g _ _)).trans (map_mul _ _ _) })
    fun x τ g ↦ congrArg Additive.ofMul <| Units.ext <| Subtype.ext <|
      (congrArg ((Units.coeHom w.completion).comp (component L (Sum.inl w)))
        (mul_smul (FinitePlace.restrictDecompositionGroup K w τ : Gal(L/K)) g
          ((Additive.toMul x : localUnits K L _) : IdeleGroup L))).trans
        (component_smul_eq_of_continuous
          (MulAction.mem_stabilizer_iff.1 (FinitePlace.restrictDecompositionGroup K w τ).property)
          (FinitePlace.continuous_algEquiv_completion τ)
          (fun a ↦ (FinitePlace.restrictDecompositionGroup_commutes K w τ a).symm) _)

/-- `localUnitsToCoind` on components: the value at `g` of the image of `x` is `(g • x)_w`, as an
element of `L_w`. -/
-- blueprint: thm:local-factor-induced
theorem localUnitsToCoind_apply [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) (x : Additive (localUnits K L (Sum.inl (w.comap K))))
    (g : Gal(L/K)) :
    ((Additive.toMul ((localUnitsToCoind K L w x).val g) : 𝒪[w.completion]ˣ) : w.completion) =
      Units.coeHom w.completion (component L (Sum.inl w)
        (g • ((Additive.toMul x : localUnits K L _) : IdeleGroup L))) :=
  rfl

/-- `localUnitsToCoind` is bijective: injective by `eq_one_of_forall_component_smul_eq_one`,
surjective by `exists_mem_localUnits_forall_component_smul_eq`, the continuous extension of
`τ|_L` being `τ` (`Place.completionEquivOfSMulEq_apply_eq_of_continuous`,
`FinitePlace.continuous_algEquiv_completion`) and `Gal(L_w / K_v) → G_w` onto
(`FinitePlace.decompositionGroupMulEquivGal`). (NSW VIII §1.) -/
-- blueprint: thm:local-factor-induced
theorem localUnitsToCoind_bijective [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) : Function.Bijective (localUnitsToCoind K L w) := by
  have : Place.LiesOver (Sum.inl w : Place L) (Sum.inl (w.comap K)) := ⟨rfl⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun f ↦ ?_⟩
  · have h (g : Gal(L/K)) : @Eq (w.completion)ˣ
        (component L (Sum.inl w) (g • ((Additive.toMul x : localUnits K L _) : IdeleGroup L))) 1 :=
      Units.ext (α := w.completion)
        (congrArg (fun u : 𝒪[w.completion]ˣ ↦ ((u : 𝒪[w.completion]) : w.completion))
          (congrArg Additive.toMul (congrFun (congrArg Subtype.val hx) g)))
    exact congrArg Additive.ofMul (Subtype.ext (eq_one_of_forall_component_smul_eq_one
      (v := Sum.inl (w.comap K)) (w := Sum.inl w)
      (mem_localUnits_iff.1 (Additive.toMul x).property).1 h))
  · let f' : Gal(L/K) → (w.completion)ˣ := fun g ↦
      Units.map (𝒪[w.completion].subtype : 𝒪[w.completion] →* w.completion)
        (Additive.toMul (f.val g))
    refine (exists_mem_localUnits_forall_component_smul_eq (Sum.inl (w.comap K)) (Sum.inl w) f'
      (fun σ h g ↦ ?_) (fun g ↦ ?_)).elim fun x ⟨hx, hxf⟩ ↦ ⟨Additive.ofMul ⟨x, hx⟩,
        Subtype.ext <| funext fun g ↦ congrArg Additive.ofMul <| Units.ext <| Subtype.ext <|
          congrArg (Units.coeHom w.completion) (hxf g)⟩
    · obtain ⟨τ, rfl⟩ : ∃ τ, (FinitePlace.restrictDecompositionGroup K w τ : Gal(L/K)) = σ :=
        ⟨FinitePlace.decompositionGroupMulEquivGal K w ⟨σ, MulAction.mem_stabilizer_iff.2 h⟩,
          congrArg Subtype.val (MulEquiv.ofBijective_apply_symm_apply _ _)⟩
      exact (congrArg (fun a ↦ ((Additive.toMul a : 𝒪[w.completion]ˣ) : 𝒪[w.completion]) :
          _ → w.completion) (f.property τ g)).trans
        (Place.completionEquivOfSMulEq_apply_eq_of_continuous h
          (FinitePlace.continuous_algEquiv_completion τ)
          (fun a ↦ (FinitePlace.restrictDecompositionGroup_commutes K w τ a).symm) _).symm
    · exact Submonoid.mem_units_of_val_mem_inv_val_mem w.integers.toSubmonoid (x := f' g)
        (IsDedekindDomain.HeightOneSpectrum.mem_integer_adicCompletion_iff.1
          (Additive.toMul (f.val g)).val.property)
        (IsDedekindDomain.HeightOneSpectrum.mem_integer_adicCompletion_iff.1
          (Additive.toMul (f.val g)).inv.property)

/-- **Local units are coinduced**: for a finite place `w` of `L` over `v = w|_K`,
`U_L(v) ≅ Coind (𝒪_wˣ)` along the restriction `Gal(L_w/K_v) → Gal(L/K)`. The isomorphism is
`localUnitsToCoind`, `x ↦ (g ↦ (g • x)_w)`. Pinned by `localUnitsRepIsoCoind_hom_apply`. (NSW
VIII §1 before (8.1.2), the analogue for `U_K(𝔭)` of `I_K(𝔭) = Ind_G^{G_𝔭}(K_𝔭ˣ)`; hard node 2
(a). Deviation: the coinduction is along the
injective `G_w.subtype ∘ FinitePlace.restrictDecompositionGroup` with image `G_w`, and `𝒪_wˣ` is
local-cft's `LocalField.integerUnitsRep`, the units of the integers `𝒪[L_w]` of the valuative
relation, which are those of `𝒪_w`.) -/
-- blueprint: thm:local-factor-induced
def localUnitsRepIsoCoind [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (w : FinitePlace L) :
    localUnitsRep K L (Sum.inl (w.comap K)) ≅
      Rep.coind ((Place.decompositionGroup K (Sum.inl w)).subtype.comp
          (FinitePlace.restrictDecompositionGroup K w))
        (LocalField.integerUnitsRep (w.comap K).completion w.completion) :=
  Rep.mkIso <| .mk (.ofBijective _ (localUnitsToCoind_bijective K L w)) fun g ↦
    LinearMap.ext fun _ ↦ Subtype.ext <| funext fun h ↦ congrArg Additive.ofMul <|
      Units.ext <| Subtype.ext <|
        congrArg ((Units.coeHom w.completion).comp (component L (Sum.inl w))) (mul_smul h g _).symm

/-- `localUnitsRepIsoCoind` on components: `x ↦ (g ↦ (g • x)_w)`, as elements of `L_w`. -/
-- blueprint: thm:local-factor-induced
theorem localUnitsRepIsoCoind_hom_apply [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (w : FinitePlace L) (x : localUnitsRep K L (Sum.inl (w.comap K)))
    (g : Gal(L/K)) :
    ((Additive.toMul (((localUnitsRepIsoCoind K L w).hom.hom x).val g) : 𝒪[w.completion]ˣ) :
        w.completion) =
      Units.coeHom w.completion (component L (Sum.inl w)
        (g • ((Additive.toMul x : localUnits K L _) : IdeleGroup L))) :=
  rfl

end IsGlobalField.IdeleGroup

/-! ### Shapiro's lemma for local factors

`J_L(v)` is coinduced along the injective restriction `Gal(L_w/K_v) → Gal(L/K)`, whose image is
the decomposition group `G_w` (`Place.range_restrictGal`). Shapiro's lemma is Mathlib's
`groupCohomology.coindIso`, resp. CFT_clean's Tate form `TateCohomology.tateSh`, both stated for
coinduction along the inclusion of a subgroup; along an injective homomorphism `φ : S →* G` they
are transported through `Rep.coindIsoCoindRange` (coinduction along `φ` is coinduction along
`φ.range ≤ G`, by the identity on functions) and the relabelling of the group along
`S ≃* φ.range` (`MonoidHom.ofInjective`). -/

section

universe u

namespace Rep

variable {k G S : Type u} [CommRing k] [Group G] [Group S]

/-- Coinduction along an injective group homomorphism `φ : S →* G` is coinduction along the
inclusion of its image `φ.range ≤ G`, the `φ.range`-module being `A` transported along
`S ≃* φ.range` (`MonoidHom.ofInjective`): both are the functions `f : G → A` with
`f(φ(s) g) = s • f(g)`, on which `G` acts by right translation, and the isomorphism is the identity
on functions (`h = φ(s)` with `s = φ⁻¹(h)` for `h ∈ φ.range`). (Not in NSW; bookkeeping.) -/
-- blueprint: thm:local-factor-shapiro
def coindIsoCoindRange (φ : S →* G) (hφ : Function.Injective φ) (A : Rep k S) :
    coind φ A ≅ coind φ.range.subtype (res (MonoidHom.ofInjective hφ).symm.toMonoidHom A) :=
  mkIso <| .mk (LinearEquiv.ofEq _ _ <| Submodule.ext fun f ↦ by
    rw [Representation.mem_coindV, Representation.mem_coindV]
    refine ⟨fun hf h g ↦ ?_, fun hf s g ↦ ?_⟩
    · have hh : (h : G) = φ ((MonoidHom.ofInjective hφ).symm h) := by
        rw [← MonoidHom.ofInjective_apply hφ, MulEquiv.apply_symm_apply]
      exact (congrArg (fun x ↦ f (x * g)) hh).trans (hf _ g)
    · simpa [MonoidHom.ofInjective_apply] using hf (MonoidHom.ofInjective hφ s) g)
    fun _ ↦ LinearMap.ext fun _ ↦ rfl

/-- `coindIsoCoindRange` is the identity on functions. -/
-- blueprint: thm:local-factor-shapiro
theorem coindIsoCoindRange_hom_apply (φ : S →* G) (hφ : Function.Injective φ) (A : Rep k S)
    (f : coind φ A) (g : G) : ((coindIsoCoindRange φ hφ A).hom.hom f).val g = f.val g :=
  rfl

end Rep

namespace groupCohomology

variable {k G S : Type u} [CommRing k] [Group G] [Group S]

/-- **Shapiro's lemma along an injective homomorphism** `φ : S →* G`:
`Hⁿ(G, Coind_φ A) ≅ Hⁿ(S, A)`. Mathlib's `groupCohomology.coindIso` for the subgroup `φ.range`
after `Rep.coindIsoCoindRange`, followed by the relabelling `Hⁿ(φ.range, A) ≅ Hⁿ(S, A)` along
`φ.range ≃* S` (`groupCohomology.mapIso`, the identity on `A`). (NSW (1.6.4).) -/
-- blueprint: thm:local-factor-shapiro
def coindIsoOfInjective (φ : S →* G) (hφ : Function.Injective φ) (A : Rep k S) (n : ℕ) :
    groupCohomology (Rep.coind φ A) n ≅ groupCohomology A n :=
  (functor k G n).mapIso (Rep.coindIsoCoindRange φ hφ A) ≪≫ coindIso _ n ≪≫
    mapIso (MonoidHom.ofInjective hφ).symm (LinearEquiv.refl k A)
      (fun _ ↦ LinearMap.ext fun _ ↦ rfl) n

/-- **Shapiro's isomorphism is restriction followed by evaluation at `1`**: for `H ≤ G` and an
`H`-module `A`, Mathlib's `groupCohomology.coindIso A n : Hⁿ(G, Coind A) ≅ Hⁿ(H, A)` is the map
induced by `H ↪ G` and `π : Res(Coind A) → A`, `f ↦ f(1)` (the counit of `Res ⊣ Coind`), for any
such `π`. From CFT_clean's restriction correspondence `res^G_H = sh ∘ η_*`
(`TateCohomology.coindIso_unit_realizes_res`), the naturality of `sh = coindIso`
(`TateCohomology.sh_naturality`) and the triangle identity `η ≫ Coind(π) = 𝟙`. (NSW (1.6.4):
Shapiro's isomorphism is `res^G_H` followed by `π_*`.) -/
-- blueprint: thm:local-factor-shapiro
theorem coindIso_hom_eq_map {H : Subgroup G} (A : Rep k H) (n : ℕ)
    (π : Rep.res H.subtype (Rep.coind H.subtype A) ⟶ A) (hπ : ∀ f, π.hom f = f.val 1) :
    (coindIso A n).hom = map H.subtype π n := by
  let adj := Rep.resCoindAdjunction.{u} k H.subtype
  -- the unit at `Coind A`, with its type unfolded
  let η : Rep.coind H.subtype A ⟶
      Rep.coind H.subtype (Rep.res H.subtype (Rep.coind H.subtype A)) := adj.unit.app _
  have htri : η ≫ (Rep.coindFunctor k H.subtype).map π = 𝟙 _ := by
    have hπε : π = adj.counit.app A := by
      ext f
      exact hπ f
    rw [hπε]
    exact adj.right_triangle_components A
  calc (coindIso A n).hom
      = (functor k G n).map (η ≫ (Rep.coindFunctor k H.subtype).map π) ≫
          (coindIso A n).hom := by
        rw [htri, CategoryTheory.Functor.map_id, Category.id_comp]
    _ = (functor k G n).map η ≫ (functor k G n).map ((Rep.coindFunctor k H.subtype).map π) ≫
          (TateCohomology.sh H A n).hom := by
        rw [CategoryTheory.Functor.map_comp, Category.assoc]
        rfl
    _ = (functor k G n).map η ≫ (TateCohomology.sh H _ n).hom ≫ (functor k H n).map π := by
        rw [TateCohomology.sh_naturality]
    _ = TateCohomology.res _ H n ≫ (functor k H n).map π := by
        rw [← Category.assoc, ← TateCohomology.coindIso_unit_realizes_res]
        rfl
    _ = map H.subtype π n := by
        rw [TateCohomology.res, functor_map, ← map_comp]
        rfl

/-- **Shapiro along an injective homomorphism is restriction followed by evaluation at `1`**:
`coindIsoOfInjective φ hφ A n` is the map induced by `φ` and `π : Res_φ(Coind_φ A) → A`,
`f ↦ f(1)`, for any such `π` (`coindIso_hom_eq_map`; `Rep.coindIsoCoindRange` and the relabelling
along `φ.range ≃* S` are the identity on coefficients). (NSW (1.6.4).) -/
-- blueprint: thm:local-factor-shapiro
theorem coindIsoOfInjective_hom_eq_map (φ : S →* G) (hφ : Function.Injective φ) (A : Rep k S)
    (n : ℕ) (π : Rep.res φ (Rep.coind φ A) ⟶ A) (hπ : ∀ f, π.hom f = f.val 1) :
    (coindIsoOfInjective φ hφ A n).hom = map φ π n := by
  let A' := Rep.res (MonoidHom.ofInjective hφ).symm.toMonoidHom A
  rw [coindIsoOfInjective, Iso.trans_hom, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    functor_map,
    coindIso_hom_eq_map A' n ((Rep.resCoindAdjunction.{u} k φ.range.subtype).counit.app A')
      fun _ ↦ rfl, mapIso_hom, ← map_comp, ← map_comp]
  refine map_congr (MonoidHom.ext fun _ ↦ MonoidHom.ofInjective_apply hφ) ?_ n
  exact LinearMap.ext fun f ↦ (hπ f).symm

end groupCohomology

namespace TateCohomology

variable {k G S : Type u} [CommRing k] [Group G] [Group S]

/-- `Ĥⁿ(G, M)` does not depend on the `Fintype G` instance (a subsingleton): `eqToIso` between the
Tate cohomology groups for two instances, bridging Mathlib's instance-generic `tateCohomology` and
CFT_clean's statements, which use `Fintype.ofFinite`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:local-factor-shapiro
def tateCohomologyFintypeIso (i₁ i₂ : Fintype G) (M : Rep k G) (n : ℤ) :
    @tateCohomology k G _ _ i₁ M n ≅ @tateCohomology k G _ _ i₂ M n :=
  eqToIso (congrArg (fun i ↦ @tateCohomology k G _ _ i M n) (Subsingleton.elim i₁ i₂))

/-- **Tate–Shapiro along an injective homomorphism** `φ : S →* G` of finite groups:
`Ĥⁿ(G, Coind_φ A) ≅ Ĥⁿ(S, A)` for all `n ∈ ℤ`. CFT_clean's `TateCohomology.tateSh` for the
subgroup `φ.range` after `Rep.coindIsoCoindRange`, followed by the relabelling
`Ĥⁿ(φ.range, A) ≅ Ĥⁿ(S, A)` along `S ≃* φ.range` (CFT_clean's
`TateCohomology.tateCohomologyIsoOfCompatiblePair`, the identity on `A`); `tateCohomologyFintypeIso`
switches between the given `Fintype` instances and the `Fintype.ofFinite` of CFT_clean's statements.
(NSW (1.6.4) and the remark after it: for finite `G`, Shapiro's lemma holds for Tate cohomology.) -/
-- blueprint: thm:local-factor-shapiro
def tateCohomologyCoindIsoOfInjective [Fintype G] [Fintype S] (φ : S →* G)
    (hφ : Function.Injective φ) (A : Rep k S) (n : ℤ) :
    tateCohomology (Rep.coind φ A) n ≅ tateCohomology A n :=
  (tateCohomologyFunctor n).mapIso (Rep.coindIsoCoindRange φ hφ A) ≪≫
    tateCohomologyFintypeIso _ (Fintype.ofFinite G) _ n ≪≫ tateSh φ.range _ n ≪≫
    tateCohomologyIsoOfCompatiblePair (MonoidHom.ofInjective hφ)
      (Rep.mkIso <| .mk (LinearEquiv.refl k A) fun _ ↦ by simp) n ≪≫
    tateCohomologyFintypeIso (Fintype.ofFinite S) _ _ n

end TateCohomology

end

namespace IsGlobalField.IdeleGroup

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The projection `J_L(v) → L_wˣ`, `x ↦ x_w`, onto the component at a place `w ∣ v`, as a map of
`Gal(L_w/K_v)`-modules from `J_L(v)` restricted along `Place.restrictGal v w`:
`(τ|_L • x)_w = τ(x_w)` (`component_restrictGal_smul`). Pinned by `localFactorComponent_hom_apply`.
(NSW VIII §1: the projection `I_K(𝔭) → K_𝔓ˣ`.) -/
-- blueprint: thm:local-factor-shapiro
def localFactorComponent [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (v : Place K)
    (w : Place L) [w.LiesOver v] :
    Rep.res (Place.restrictGal v w) (localFactorRep K L v) ⟶
      Rep.ofAlgebraAutOnUnits v.completion w.completion :=
  Rep.ofHom
    { toLinearMap := ((component L w).comp (localFactor K L v).subtype).toAdditive.toIntLinearMap
      isIntertwining' := fun τ ↦ LinearMap.ext fun _ ↦
        congrArg Additive.ofMul (component_restrictGal_smul v w τ _) }

/-- `localFactorComponent` is `x ↦ x_w`. -/
-- blueprint: thm:local-factor-shapiro
theorem localFactorComponent_hom_apply [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (w : Place L) [w.LiesOver v] (x : localFactorRep K L v) :
    (localFactorComponent K L v w).hom x =
      Additive.ofMul (component L w ((Additive.toMul x : localFactor K L v) : IdeleGroup L)) :=
  rfl

/-- **Shapiro for local factors**: `H^q(G, J_L(v)) ≅ H^q(Gal(L_w/K_v), L_wˣ)` for `q ≥ 0` (`w` the
chosen place over `v`): the coefficient isomorphism `J_L(v) ≅ Coind(L_wˣ)`
(`localFactorRepIsoCoind`) followed by Shapiro's lemma along the injective restriction
`Gal(L_w/K_v) → Gal(L/K)` (`groupCohomology.coindIsoOfInjective`; its image is `G_w`, so this is
Shapiro for `G_w ≤ G` composed with `G_w ≅ Gal(L_w/K_v)`). (NSW VIII §1 before (8.1.2), by
Shapiro's lemma (1.6.4).) -/
-- blueprint: thm:local-factor-shapiro
def groupCohomologyLocalFactorIso [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (n : ℕ) :
    groupCohomology (localFactorRep K L v) n ≅
      groupCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n :=
  (groupCohomology.functor ℤ Gal(L/K) n).mapIso (localFactorRepIsoCoind K L v) ≪≫
    groupCohomology.coindIsoOfInjective _ (Place.restrictGal_injective v (Place.over L v)) _ n

/-- `groupCohomologyLocalFactorIso` is restriction to `Gal(L_w/K_v)` (along `Place.restrictGal`)
followed by the projection onto the `w`-component, `c ↦ π_w(res c)` (`localFactorComponent`):
`groupCohomology.coindIsoOfInjective_hom_eq_map`, the value at `1` of the image
`g ↦ (g • x)_w` of `x` under `localFactorRepIsoCoind` being `x_w`. (NSW VIII §1 before (8.1.2),
with the description of Shapiro's isomorphism in (1.6.4).) -/
-- blueprint: thm:local-factor-shapiro
theorem groupCohomologyLocalFactorIso_hom [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (n : ℕ) :
    (groupCohomologyLocalFactorIso K L v n).hom =
      groupCohomology.map (Place.restrictGal v (Place.over L v))
        (localFactorComponent K L v (Place.over L v)) n := by
  rw [groupCohomologyLocalFactorIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    groupCohomology.functor_map,
    groupCohomology.coindIsoOfInjective_hom_eq_map _ _ _ n
      ((Rep.resCoindAdjunction.{0} ℤ _).counit.app _) fun _ ↦ rfl,
    ← groupCohomology.map_comp]
  refine groupCohomology.map_congr (MonoidHom.id_comp _) ?_ n
  exact LinearMap.ext fun _ ↦ congrArg Additive.ofMul (congrArg (component L _) (one_smul _ _))

/-- **Shapiro for local factors**, Tate cohomology: `Ĥ^q(G, J_L(v)) ≅ Ĥ^q(Gal(L_w/K_v), L_wˣ)` for
`q ∈ ℤ`: the coefficient isomorphism `J_L(v) ≅ Coind(L_wˣ)` (`localFactorRepIsoCoind`) followed by
Tate–Shapiro along the injective restriction `Gal(L_w/K_v) → Gal(L/K)`
(`TateCohomology.tateCohomologyCoindIsoOfInjective`). (NSW VIII §1 before (8.1.2), by the Tate
form of Shapiro's lemma, the remark after (1.6.4).) -/
-- blueprint: thm:local-factor-shapiro
def tateCohomologyLocalFactorIso [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (v : Place K) (n : ℤ) :
    tateCohomology (localFactorRep K L v) n ≅
      tateCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n :=
  (tateCohomologyFunctor n).mapIso (localFactorRepIsoCoind K L v) ≪≫
    TateCohomology.tateCohomologyCoindIsoOfInjective _
      (Place.restrictGal_injective v (Place.over L v)) _ n

end IsGlobalField.IdeleGroup

/-! ### Coinduction preserves cohomological triviality

For an injective homomorphism `φ : G' →* G` of finite groups and a cohomologically trivial
`G'`-module `B`, the coinduced module `Coind_φ B` is cohomologically trivial. Restricted to a
subgroup `H ≤ G`, `Coind_φ B` splits along the double cosets `φ(G') g H` (Mackey): a function
`f ∈ Coind_φ B` is the sum of its restrictions to the double cosets, and the functions supported on
`φ(G') g H` are, through `f ↦ (h ↦ f (g h))`, the coinduction from `H ∩ g⁻¹ φ(G') g` to `H` of `B`
restricted along `h ↦ φ⁻¹(g h g⁻¹)`. By Shapiro's lemma its cohomology is that of `B` restricted to
a subgroup of `G'`, which vanishes in positive degrees. -/

namespace DoubleCoset

/-- A point `x` lies in the double coset `φ(G') q.out H` of the representative of `q` iff `q` is
the double coset of `x`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:local-units-unramified-trivial
theorem exists_eq_mul_out_mul_iff {G G' : Type*} [Group G] [Group G'] {φ : G' →* G}
    {H : Subgroup G} {q : Quotient (φ.range : Set G) H} {x : G} :
    (∃ p : G' × H, x = φ p.1 * q.out * p.2) ↔ mk φ.range H x = q := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨⟨τ, h⟩, rfl⟩
    exact ((eq (H := φ.range) (K := H)).2 ⟨φ τ, ⟨τ, rfl⟩, h, h.property, rfl⟩).symm.trans
      (out_eq' q)
  · obtain ⟨_, ⟨τ, rfl⟩, h, hh, e⟩ := (eq (H := φ.range) (K := H)).1 ((out_eq' q).trans hx.symm)
    exact ⟨(τ, ⟨h, hh⟩), e⟩

end DoubleCoset

namespace Rep

universe u v v' w

variable {k : Type u} {G : Type v} {G' : Type v'} [CommRing k] [Group G] [Group G'] {φ : G' →* G}
  (B : Rep.{w} k G') (H : Subgroup G) (g : G)

variable (φ) in
/-- The subgroup `H ∩ g⁻¹ φ(G') g` of a subgroup `H ≤ G`: the `h ∈ H` with `g h g⁻¹ ∈ φ(G')`.
Pinned by `mem_mackeySubgroup`. (Mackey's decomposition; not in NSW.) -/
-- blueprint: thm:local-units-unramified-trivial
def mackeySubgroup : Subgroup H :=
  φ.range.comap ((MulAut.conj g).toMonoidHom.comp H.subtype)

variable {H g} in
/-- `h ∈ H ∩ g⁻¹ φ(G') g` iff `g h g⁻¹ ∈ φ(G')`. -/
-- blueprint: thm:local-units-unramified-trivial
theorem mem_mackeySubgroup {h : H} : h ∈ mackeySubgroup φ H g ↔ g * h * g⁻¹ ∈ φ.range :=
  Iff.rfl

/-- For `φ` injective, the homomorphism `H ∩ g⁻¹ φ(G') g → G'`, `h ↦ φ⁻¹(g h g⁻¹)`. Pinned by
`apply_mackeyHom`. -/
-- blueprint: thm:local-units-unramified-trivial
def mackeyHom (hφ : Function.Injective φ) : mackeySubgroup φ H g →* G' :=
  (MonoidHom.ofInjective hφ).symm.toMonoidHom.comp
    (((MulAut.conj g).toMonoidHom.comp (H.subtype.comp (mackeySubgroup φ H g).subtype)).codRestrict
      φ.range fun h ↦ h.property)

/-- `φ (mackeyHom h) = g h g⁻¹`. -/
-- blueprint: thm:local-units-unramified-trivial
theorem apply_mackeyHom (hφ : Function.Injective φ) (h : mackeySubgroup φ H g) :
    φ (mackeyHom H g hφ h) = g * h * g⁻¹ :=
  MonoidHom.apply_ofInjective_symm hφ _

/-- `mackeyHom` is injective: `φ (mackeyHom h) = g h g⁻¹` determines `h`. -/
-- blueprint: thm:local-units-unramified-trivial
theorem mackeyHom_injective (hφ : Function.Injective φ) :
    Function.Injective (mackeyHom H g hφ) := fun a b hab ↦ by
  have := congrArg φ hab
  rw [apply_mackeyHom, apply_mackeyHom] at this
  exact Subtype.ext (Subtype.ext (by simpa using this))

/-- Restriction to the double coset `φ(G') g H`, read on `g H`: the map `f ↦ (h ↦ f (g h))` from
`Coind_φ B` restricted to `H`, to the coinduction from `H ∩ g⁻¹ φ(G') g` to `H` of `B` restricted
along `mackeyHom`. Pinned by `resCoindToCoindMackey_apply`. (Mackey's decomposition; not in
NSW.) -/
-- blueprint: thm:local-units-unramified-trivial
def resCoindToCoindMackey (hφ : Function.Injective φ) :
    res H.subtype (coind φ B) ⟶
      coind (mackeySubgroup φ H g).subtype (res (mackeyHom H g hφ) B) :=
  ofHom
    { toLinearMap := LinearMap.codRestrict _
        ((LinearMap.funLeft k B.V fun h : H ↦ g * h).comp (Representation.coindV φ B.ρ).subtype)
        fun f s h ↦ by
          have e : g * ((s : H) * h : H) = φ (mackeyHom H g hφ s) * (g * h) := by
            rw [apply_mackeyHom, Subgroup.coe_mul]
            group
          simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.funLeft_apply,
            Subgroup.coe_subtype, e]
          exact f.property _ _
      isIntertwining' := fun h ↦ LinearMap.ext fun f ↦ Subtype.ext <| funext fun x ↦
        congrArg (fun y ↦ (f : G → B) y) (mul_assoc g x h) }

/-- `resCoindToCoindMackey` on values: `f ↦ (h ↦ f (g h))`. -/
-- blueprint: thm:local-units-unramified-trivial
theorem resCoindToCoindMackey_apply (hφ : Function.Injective φ) (f : res H.subtype (coind φ B))
    (h : H) : ((resCoindToCoindMackey B H g hφ).hom f).val h = f.val (g * h) :=
  rfl

/-- A function `F` in the coinduction from `H ∩ g⁻¹ φ(G') g` to `H` defines a function on the
double coset `φ(G') g H`: if `φ τ * g * h = φ τ' * g * h'`, then `τ • F h = τ' • F h'`. Indeed
`s = h h'⁻¹` lies in `H ∩ g⁻¹ φ(G') g` with `mackeyHom s = τ⁻¹ τ'`, and
`F h = F (s h') = (τ⁻¹ τ') • F h'`. -/
-- blueprint: thm:local-units-unramified-trivial
theorem coindMackey_ρ_val_eq (hφ : Function.Injective φ)
    (F : coind (mackeySubgroup φ H g).subtype (res (mackeyHom H g hφ) B)) {τ τ' : G'} {h h' : H}
    (e : φ τ * g * h = φ τ' * g * h') : B.ρ τ (F.val h) = B.ρ τ' (F.val h') := by
  have hs : g * ((h * h'⁻¹ : H) : G) * g⁻¹ = φ (τ⁻¹ * τ') := by
    rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
    calc g * (↑h * (↑h')⁻¹) * g⁻¹ = (φ τ)⁻¹ * (φ τ * g * h) * (h' : G)⁻¹ * g⁻¹ := by group
      _ = (φ τ)⁻¹ * (φ τ' * g * h') * (h' : G)⁻¹ * g⁻¹ := by rw [e]
      _ = (φ τ)⁻¹ * φ τ' := by group
  let s : mackeySubgroup φ H g := ⟨h * h'⁻¹, ⟨τ⁻¹ * τ', hs.symm⟩⟩
  have hψ : mackeyHom H g hφ s = τ⁻¹ * τ' := hφ (by rw [apply_mackeyHom]; exact hs)
  have hF := F.property s h'
  have hsh : ((mackeySubgroup φ H g).subtype s * h' : H) = h := by simp [s]
  rw [hsh] at hF
  rw [hF, MonoidHom.comp_apply, hψ, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

open Classical in
/-- The extension to `G` of a function `F` in the coinduction from `H ∩ g⁻¹ φ(G') g` to `H`:
`φ τ * g * h ↦ τ • F h` on the double coset `φ(G') g H` (well defined by `coindMackey_ρ_val_eq`)
and `0` elsewhere. Pinned by `coindMackeyExtend_of_eq` and `coindMackeyExtend_of_not`. -/
-- blueprint: thm:local-units-unramified-trivial
def coindMackeyExtend (hφ : Function.Injective φ)
    (F : coind (mackeySubgroup φ H g).subtype (res (mackeyHom H g hφ) B)) (x : G) : B :=
  if hx : ∃ p : G' × H, x = φ p.1 * g * p.2 then B.ρ hx.choose.1 (F.val hx.choose.2) else 0

/-- `coindMackeyExtend F (φ τ * g * h) = τ • F h`. -/
-- blueprint: thm:local-units-unramified-trivial
theorem coindMackeyExtend_of_eq (hφ : Function.Injective φ)
    (F : coind (mackeySubgroup φ H g).subtype (res (mackeyHom H g hφ) B)) {x : G} {τ : G'}
    {h : H} (hx : x = φ τ * g * h) : coindMackeyExtend B H g hφ F x = B.ρ τ (F.val h) := by
  have hx' : ∃ p : G' × H, x = φ p.1 * g * p.2 := ⟨(τ, h), hx⟩
  rw [coindMackeyExtend, dite_eq_left hx']
  exact coindMackey_ρ_val_eq B H g hφ F (hx'.choose_spec.symm.trans hx)

/-- `coindMackeyExtend F` vanishes off the double coset `φ(G') g H`. -/
-- blueprint: thm:local-units-unramified-trivial
theorem coindMackeyExtend_of_not (hφ : Function.Injective φ)
    (F : coind (mackeySubgroup φ H g).subtype (res (mackeyHom H g hφ) B)) {x : G}
    (hx : ¬ ∃ p : G' × H, x = φ p.1 * g * p.2) : coindMackeyExtend B H g hφ F x = 0 :=
  dite_eq_right hx

/-- `coindMackeyExtend F` lies in `Coind_φ B`: `F̃ (φ τ₀ * x) = τ₀ • F̃ x`. -/
-- blueprint: thm:local-units-unramified-trivial
theorem coindMackeyExtend_mul_left (hφ : Function.Injective φ)
    (F : coind (mackeySubgroup φ H g).subtype (res (mackeyHom H g hφ) B)) (τ₀ : G') (x : G) :
    coindMackeyExtend B H g hφ F (φ τ₀ * x) = B.ρ τ₀ (coindMackeyExtend B H g hφ F x) := by
  by_cases hx : ∃ p : G' × H, x = φ p.1 * g * p.2
  · obtain ⟨⟨τ, h⟩, rfl⟩ := hx
    rw [coindMackeyExtend_of_eq B H g hφ F (τ := τ₀ * τ) (h := h) (by rw [map_mul]; group),
      coindMackeyExtend_of_eq B H g hφ F rfl, map_mul, mul_apply_eq_comp]
  · have hx' : ¬ ∃ p : G' × H, φ τ₀ * x = φ p.1 * g * p.2 := fun ⟨⟨τ, h⟩, e⟩ ↦
      hx ⟨(τ₀⁻¹ * τ, h), by
        have e' : x = (φ τ₀)⁻¹ * (φ τ * g * h) := by rw [← e]; group
        rw [e', map_mul, map_inv]
        group⟩
    rw [coindMackeyExtend_of_not B H g hφ F hx, coindMackeyExtend_of_not B H g hφ F hx',
      map_zero]

/-- `coindMackeyExtend` intertwines the actions of `H`: the extension of `h₀ • F` at `x` is the
extension of `F` at `x * h₀`. -/
-- blueprint: thm:local-units-unramified-trivial
theorem coindMackeyExtend_ρ (hφ : Function.Injective φ)
    (F : coind (mackeySubgroup φ H g).subtype (res (mackeyHom H g hφ) B)) (h₀ : H) (x : G) :
    coindMackeyExtend B H g hφ
        ((coind (mackeySubgroup φ H g).subtype (res (mackeyHom H g hφ) B)).ρ h₀ F) x =
      coindMackeyExtend B H g hφ F (x * h₀) := by
  by_cases hx : ∃ p : G' × H, x = φ p.1 * g * p.2
  · obtain ⟨⟨τ, h⟩, rfl⟩ := hx
    rw [coindMackeyExtend_of_eq B H g hφ _ rfl,
      coindMackeyExtend_of_eq B H g hφ F (τ := τ) (h := h * h₀) (by rw [Subgroup.coe_mul]; group)]
    rfl
  · have hx' : ¬ ∃ p : G' × H, x * h₀ = φ p.1 * g * p.2 := fun ⟨⟨τ, h⟩, e⟩ ↦
      hx ⟨(τ, h * h₀⁻¹), by
        have e' : x = φ τ * g * h * (h₀ : G)⁻¹ := by rw [← e]; group
        rw [e', Subgroup.coe_mul, Subgroup.coe_inv]
        group⟩
    rw [coindMackeyExtend_of_not B H g hφ _ hx, coindMackeyExtend_of_not B H g hφ F hx']

/-- Extension by zero from the double coset `φ(G') g H`: the map `F ↦ coindMackeyExtend F` from
the coinduction from `H ∩ g⁻¹ φ(G') g` to `H` of `B` restricted along `mackeyHom`, to `Coind_φ B`
restricted to `H`. Pinned by `coindMackeyToResCoind_apply`. (Mackey's decomposition; not in
NSW.) -/
-- blueprint: thm:local-units-unramified-trivial
def coindMackeyToResCoind (hφ : Function.Injective φ) :
    coind (mackeySubgroup φ H g).subtype (res (mackeyHom H g hφ) B) ⟶
      res H.subtype (coind φ B) :=
  ofHom
    { toFun F := ⟨coindMackeyExtend B H g hφ F, coindMackeyExtend_mul_left B H g hφ F⟩
      map_add' F F' := Subtype.ext <| funext fun x ↦ by
        by_cases hx : ∃ p : G' × H, x = φ p.1 * g * p.2
        · obtain ⟨⟨τ, h⟩, rfl⟩ := hx
          simp only [Submodule.coe_add, Pi.add_apply,
            coindMackeyExtend_of_eq B H g hφ _ rfl, map_add]
        · simp only [Submodule.coe_add, Pi.add_apply,
            coindMackeyExtend_of_not B H g hφ _ hx, add_zero]
      map_smul' c F := Subtype.ext <| funext fun x ↦ by
        by_cases hx : ∃ p : G' × H, x = φ p.1 * g * p.2
        · obtain ⟨⟨τ, h⟩, rfl⟩ := hx
          simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply,
            coindMackeyExtend_of_eq B H g hφ _ rfl, map_smul]
        · simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply,
            coindMackeyExtend_of_not B H g hφ _ hx, smul_zero]
      isIntertwining' := fun h₀ ↦ LinearMap.ext fun F ↦ Subtype.ext <| funext fun x ↦
        coindMackeyExtend_ρ B H g hφ F h₀ x }

/-- `coindMackeyToResCoind` on values: `F ↦ coindMackeyExtend F`. -/
-- blueprint: thm:local-units-unramified-trivial
theorem coindMackeyToResCoind_apply (hφ : Function.Injective φ)
    (F : coind (mackeySubgroup φ H g).subtype (res (mackeyHom H g hφ) B)) :
    ((coindMackeyToResCoind B H g hφ).hom F).val = coindMackeyExtend B H g hφ F :=
  rfl

/-- On the double coset `φ(G') g H`, restricting and then extending by zero is the identity. -/
-- blueprint: thm:local-units-unramified-trivial
theorem coindMackeyToResCoind_resCoindToCoindMackey_of_eq (hφ : Function.Injective φ)
    (f : res H.subtype (coind φ B)) {x : G} {τ : G'} {h : H} (hx : x = φ τ * g * h) :
    ((coindMackeyToResCoind B H g hφ).hom ((resCoindToCoindMackey B H g hφ).hom f)).val x =
      f.val x :=
  (coindMackeyExtend_of_eq B H g hφ _ hx).trans
    ((f.property τ (g * h)).symm.trans (congrArg f.val (hx.trans (mul_assoc _ _ _)).symm))

/-- Off the double coset `φ(G') g H`, restricting and then extending by zero gives `0`. -/
-- blueprint: thm:local-units-unramified-trivial
theorem coindMackeyToResCoind_resCoindToCoindMackey_of_not (hφ : Function.Injective φ)
    (f : res H.subtype (coind φ B)) {x : G} (hx : ¬ ∃ p : G' × H, x = φ p.1 * g * p.2) :
    ((coindMackeyToResCoind B H g hφ).hom ((resCoindToCoindMackey B H g hφ).hom f)).val x = 0 :=
  coindMackeyExtend_of_not B H g hφ _ hx

/-- **Mackey's decomposition**: the identity of `Coind_φ B` restricted to a subgroup `H` is the sum,
over the double cosets `D = φ(G') g_D H`, of the restriction to `D` followed by the extension by
zero (`resCoindToCoindMackey`, `coindMackeyToResCoind` for the representative `g_D = D.out`), as
`G` is the disjoint union of the double cosets (`DoubleCoset.exists_eq_mul_out_mul_iff`). (Not in
NSW; standard.) -/
-- blueprint: thm:local-units-unramified-trivial
theorem sum_resCoindToCoindMackey_comp_coindMackeyToResCoind
    [Fintype (DoubleCoset.Quotient (φ.range : Set G) H)] (hφ : Function.Injective φ) :
    ∑ D : DoubleCoset.Quotient (φ.range : Set G) H,
      resCoindToCoindMackey B H D.out hφ ≫ coindMackeyToResCoind B H D.out hφ = 𝟙 _ := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f ↦
    Subtype.ext (funext fun x ↦ ?_)))
  rw [Rep.sum_hom]
  simp only [Representation.IntertwiningMap.coe_toLinearMap,
    Representation.IntertwiningMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  obtain ⟨⟨τ, h⟩, hx⟩ := (DoubleCoset.exists_eq_mul_out_mul_iff (φ := φ) (H := H) (x := x)).2 rfl
  rw [Finset.sum_eq_single (DoubleCoset.mk φ.range H x)]
  · exact coindMackeyToResCoind_resCoindToCoindMackey_of_eq B H _ hφ f hx
  · exact fun D _ hD ↦ coindMackeyToResCoind_resCoindToCoindMackey_of_not B H _ hφ f
      fun h ↦ hD (DoubleCoset.exists_eq_mul_out_mul_iff.1 h).symm
  · exact fun h ↦ absurd (Finset.mem_univ _) h

end Rep

namespace groupCohomology

open Limits

variable {G G' : Type} [Group G] [Group G'] [Finite G] [Finite G'] {B : Rep ℤ G'}

/-- **Mackey and Shapiro**: if `B` is a cohomologically trivial `G'`-module and `φ : G' →* G` is
injective, then the coinduced module `Coind_φ B`, restricted to any subgroup `H ≤ G`, has no
cohomology in positive degrees. The identity of `Coind_φ B` restricted to `H` is a sum of maps
factoring through the coinductions from `H ∩ g⁻¹ φ(G') g` to `H`
(`Rep.sum_resCoindToCoindMackey_comp_coindMackeyToResCoind`), whose cohomology is, by Shapiro's
lemma (Mathlib's `groupCohomology.coindIso`), that of `B` restricted along the injective
`Rep.mackeyHom`, which vanishes in positive degrees (local-cft's
`TateTrivial.isZero_groupCohomology_res`). (NSW (1.6.4): Shapiro's lemma.) -/
-- blueprint: thm:local-units-unramified-trivial
theorem TateTrivial.isZero_groupCohomology_res_coind (hB : TateTrivial B) {φ : G' →* G}
    (hφ : Function.Injective φ) (H : Subgroup G) (n : ℕ) (hn : 0 < n) :
    IsZero (groupCohomology (Rep.res H.subtype (Rep.coind φ B)) n) := by
  have : Finite (DoubleCoset.Quotient (φ.range : Set G) H) :=
    Finite.of_surjective (DoubleCoset.mk φ.range H) fun D ↦ ⟨D.out, DoubleCoset.out_eq' D⟩
  have : Fintype (DoubleCoset.Quotient (φ.range : Set G) H) := Fintype.ofFinite _
  have h := congrArg (functor ℤ H n).map
    (Rep.sum_resCoindToCoindMackey_comp_coindMackeyToResCoind B H hφ)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_sum] at h
  refine (IsZero.iff_id_eq_zero _).2 (h.symm.trans (Finset.sum_eq_zero fun D _ ↦ ?_))
  have hZ : IsZero ((functor ℤ H n).obj (Rep.coind (Rep.mackeySubgroup φ H D.out).subtype
      (Rep.res (Rep.mackeyHom H D.out hφ) B))) :=
    (hB.isZero_groupCohomology_res _ (Rep.mackeyHom_injective H _ hφ) n hn).of_iso
      (coindIso _ n)
  rw [CategoryTheory.Functor.map_comp, hZ.eq_of_tgt ((functor ℤ H n).map _) 0, zero_comp]

/-- **Coinduction preserves cohomological triviality**: if `B` is a cohomologically trivial
`G'`-module and `φ : G' →* G` is an injective homomorphism of finite groups, then `Coind_φ B` is
cohomologically trivial (`TateTrivial.isZero_groupCohomology_res_coind` for every subgroup and
CFT_clean's criterion `tateTrivial_of_groupCohomology_vanishing_intZero`). (NSW (1.6.4), with
Mackey's decomposition.) -/
-- blueprint: thm:local-units-unramified-trivial
theorem TateTrivial.coind (hB : TateTrivial B) {φ : G' →* G} (hφ : Function.Injective φ) :
    TateTrivial (Rep.coind φ B) :=
  tateTrivial_of_groupCohomology_vanishing_intZero _ fun H n hn ↦
    hB.isZero_groupCohomology_res_coind hφ H n hn

end groupCohomology

namespace IsGlobalField.IdeleGroup

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- **Unramified local units are cohomologically trivial**: if the finite place `v` is unramified
in `L`, then `U_L(v)` is cohomologically trivial. For a place `w ∣ v` of `L`, `U_L(v)` is coinduced
from `𝒪_wˣ` along the injective `Gal(L_w/K_v) → Gal(L/K)` (`localUnitsRepIsoCoind`), `𝒪_wˣ` is
cohomologically trivial for the unramified `L_w / K_v` (local-cft's
`LocalField.IsUnramified.tateTrivial_integerUnits`; `L_w / K_v` is unramified by
`FinitePlace.isUnramified_completion_iff`), and coinduction preserves cohomological triviality
(`groupCohomology.TateTrivial.coind`). (NSW VIII §1 before (8.1.2), by (7.1.2)(i).) -/
-- blueprint: thm:local-units-unramified-trivial
theorem tateTrivial_localUnitsRep_of_isUnramifiedIn [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (v : FinitePlace K) (hv : v.IsUnramifiedIn L) :
    groupCohomology.TateTrivial (localUnitsRep K L (Sum.inl v)) := by
  have := IsGlobalField.of_finiteDimensional K L
  obtain ⟨w, rfl⟩ := FinitePlace.exists_comap_eq (L := L) v
  have hT := LocalField.IsUnramified.tateTrivial_integerUnits _ _
    ((FinitePlace.isUnramified_completion_iff K w).1 (hv w rfl))
  exact (hT.coind (Subtype.val_injective.comp
    (FinitePlace.restrictDecompositionGroup_injective K w))).of_iso_res (MonoidHom.id _)
      Function.injective_id (localUnitsRepIsoCoind K L w)

end IsGlobalField.IdeleGroup
