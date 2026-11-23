/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.IdeleCohomology.LocalFactors
public import GlobalClassFieldTheory.IdeleCohomology.TateCohomology
public import GlobalClassFieldTheory.Archimedean.InvariantMap

/-!
# Cohomology of the idèle group

For a finite Galois extension `L / K` of global fields with group `G`,
`Ĥ^q(G, J_L) ≅ ⊕_v Ĥ^q(Gal(L_w/K_v), L_wˣ)` (NSW (8.1.2)): first for the `S`-idèles `J_{L,S}` with
`S ⊇ S_∞ ∪ Ram(L/K)` (products commute with Tate cohomology, the unramified local units are
cohomologically trivial, Shapiro on the finitely many `v ∈ S`), then for `J_L = ⋃_S J_{L,S}` by the
filtered-colimit lemma. In particular `H¹(G, J_L) = 0`, `H²(G, J_L) = ⊕_v H²(G_w, L_wˣ)` with
explicit local components, and an idèle is a norm iff all its components are local norms.

## Main definitions

* `IsGlobalField.IdeleGroup.sIdelesOver`: `J_{L,S}` as a subgroup of `J_L`;
  `IsGlobalField.IdeleGroup.sIdelesOver.instMulDistribMulAction`: the restricted
  `Gal(L/K)`-action.
* `IsGlobalField.IdeleGroup.sIdelesRep`: `J_{L,S}` as `Rep ℤ Gal(L/K)`.
* `IsGlobalField.IdeleGroup.tateCohomologySIdelesIso`, `IsGlobalField.IdeleGroup.tateCohomologyIso`.
* `IsGlobalField.IdeleGroup.groupCohomologyTwoIso`, `IsGlobalField.IdeleGroup.localComponent`.
* `IsGlobalField.IdeleGroup.galoisMap`, `IsGlobalField.IdeleGroup.cor`: change of layer
  (inflation, restriction) and corestriction on idèle cohomology.

## Main statements

* `IsGlobalField.IdeleGroup.mem_sIdelesOver_iff`: membership in `J_{L,S}`, componentwise;
  `IsGlobalField.IdeleGroup.smul_mem_sIdelesOver`: `J_{L,S}` is `Gal(L/K)`-stable;
  `IsGlobalField.IdeleGroup.sIdelesOver.val_smul`: the restricted action is the action on `J_L`.
* `IsGlobalField.IdeleGroup.isZero_groupCohomology_one`: `H¹(G, J_L) = 0`.
* `IsGlobalField.IdeleGroup.localComponent_inf`, `IsGlobalField.IdeleGroup.localComponent_res`,
  `IsGlobalField.IdeleGroup.localComponent_cor`: NSW (8.1.4).
* `IsGlobalField.IdeleGroup.mem_range_norm_iff_forall`: idèlic norms are local norms.

## Implementation notes

This file formalises the rest of blueprint chapter `chap:idele-cohomology` (nodes
`def:s-idele-rep`, `thm:s-idele-cohomology`, `thm:idele-cohomology`, `thm:idele-h1`,
`thm:idele-h2-local-brauer`, `thm:local-components-inf-res`, `thm:idele-norm-image`). The
`S`-idèles `J_{L,S}` are the subgroup of idèles of `L` which are units at every place `w` with
`w|_K ∉ S`; like the local factors `J_L(v)`, `U_L(v)` (`IdeleGroup.localUnits`), they are stable
under the Galois action because `σ` preserves the fibres of `w ↦ w|_K` (`Place.comap_smul`) and
maps local units to local units (`IdeleGroup.component_smul_mem_units`). The restricted action is a
global instance on the subgroup, pinned by the `rfl` lemma `sIdelesOver.val_smul`, so that
`sIdelesRep` is a plain `Rep.ofMulDistribMulAction`; only `[L : K] < ∞` is needed, neither that
`L / K` is Galois nor that `L` is global. For each place `v` of `K` the local data are taken at
the chosen place `IsGlobalField.Place.over L v`; local components are defined for any `w ∣ v`.
The corestriction formula of NSW (8.1.4)(iii) is stated after the local invariant maps,
`inv_v((cor c)_v) = ∑_{v' ∣ v} inv_{v'}(c_{v'})` (the form in which it is used for (8.1.10)); its
component-level form needs local corestriction and the conjugation isomorphisms between
completions, which are not set up here.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.2)–(8.1.4)

## Tags

idèle group, Tate cohomology, local components, inflation, restriction, corestriction
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ClassFieldTheory

namespace IsGlobalField.IdeleGroup

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The `S`-idèles of `L` for a set `S` of places of `K`: the idèles which are units at every place
`w` of `L` with `w|_K ∉ S`, i.e. `J_{L,S} = ∏_{v ∈ S} J_L(v) × ∏_{v ∉ S} U_L(v) ≤ J_L`. (NSW (8.1.2)
proof: `I_K^S`, for the extension `L` and the places over `S`.) -/
-- blueprint: def:s-idele-rep
def sIdelesOver [FiniteDimensional K L] (S : Finset (Place K)) : Subgroup (IdeleGroup L) :=
  ⨅ (w : Place L) (_ : w.comap K ∉ S), (w.integers.toSubmonoid.units).comap (component L w)

variable {K L}

/-- An idèle lies in `J_{L,S}` iff its component at every place `w` of `L` with `w|_K ∉ S` is a
unit of `𝒪_w`. -/
-- blueprint: def:s-idele-rep
theorem mem_sIdelesOver_iff [FiniteDimensional K L] {S : Finset (Place K)} {x : IdeleGroup L} :
    x ∈ sIdelesOver K L S ↔
      ∀ w : Place L, w.comap K ∉ S → component L w x ∈ w.integers.toSubmonoid.units := by
  simp only [sIdelesOver, Subgroup.mem_iInf, Subgroup.mem_comap]

/-- `Gal(L/K)` preserves `J_{L,S}`: `σ` permutes the places of `L`, preserving those over the
places outside `S` (`Place.comap_smul`), and `σ_{σ⁻¹w}` maps `𝒪_{σ⁻¹w}ˣ` into `𝒪_wˣ`
(`component_smul_mem_units`). (NSW (8.1.2) proof: `I_K^S` is a `G`-submodule of `I_K`.) -/
-- blueprint: def:s-idele-rep
theorem smul_mem_sIdelesOver [FiniteDimensional K L] {S : Finset (Place K)} (σ : Gal(L/K))
    {x : IdeleGroup L} (hx : x ∈ sIdelesOver K L S) : σ • x ∈ sIdelesOver K L S := by
  rw [mem_sIdelesOver_iff] at hx ⊢
  exact fun w hw ↦ component_smul_mem_units σ (hx _ (by rwa [Place.comap_smul]))

variable (K L)

/-- `Gal(L/K)` acts on `J_{L,S}` by restricting its action on `J_L`, which preserves `J_{L,S}`
(`smul_mem_sIdelesOver`). Pinned by `sIdelesOver.val_smul` (`rfl`). A global instance: the
subgroup `sIdelesOver K L S` is a named type with no competing action. (NSW (8.1.2) proof.) -/
-- blueprint: def:s-idele-rep
instance sIdelesOver.instMulDistribMulAction [FiniteDimensional K L] (S : Finset (Place K)) :
    MulDistribMulAction Gal(L/K) (sIdelesOver K L S) where
  smul σ x := ⟨σ • (x : IdeleGroup L), smul_mem_sIdelesOver σ x.property⟩
  one_smul x := Subtype.ext (one_smul _ (x : IdeleGroup L))
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ (x : IdeleGroup L))
  smul_mul σ x y := Subtype.ext (smul_mul' σ (x : IdeleGroup L) y)
  smul_one σ := Subtype.ext (smul_one σ)

variable {K L} in
/-- The Galois action on `J_{L,S}` is the action on `J_L`: `↑(σ • x) = σ • ↑x`. -/
-- blueprint: def:s-idele-rep
@[simp, norm_cast]
theorem sIdelesOver.val_smul [FiniteDimensional K L] {S : Finset (Place K)} (σ : Gal(L/K))
    (x : sIdelesOver K L S) :
    ((σ • x : sIdelesOver K L S) : IdeleGroup L) = σ • (x : IdeleGroup L) :=
  rfl

/-- `J_{L,S} = ∏_{v ∈ S} J_L(v) × ∏_{v ∉ S} U_L(v)` as a `Gal(L/K)`-representation, for a finite set
`S` of places of `K` (a submodule of `J_L`, with the restricted action
`sIdelesOver.instMulDistribMulAction`). (NSW (8.1.2) proof: `I_K^S`.) -/
-- blueprint: def:s-idele-rep
def sIdelesRep [FiniteDimensional K L] (S : Finset (Place K)) : Rep ℤ Gal(L/K) :=
  Rep.ofMulDistribMulAction Gal(L/K) (sIdelesOver K L S)

/-- **Cohomology of `S`-idèles**: if `S ⊇ S_∞` contains the places ramified in `L`, then
`Ĥ^q(G, J_{L,S}) ≅ ⊕_{v ∈ S} Ĥ^q(Gal(L_w/K_v), L_wˣ)` for all `q ∈ ℤ`. (NSW (8.1.2) proof; hard node
2 (b).) -/
-- blueprint: thm:s-idele-cohomology
def tateCohomologySIdelesIso [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S) (n : ℤ) :
    tateCohomology (sIdelesRep K L S) n ≅
      ∏ᶜ fun v : S => tateCohomology
        (Rep.ofAlgebraAutOnUnits (v : Place K).completion (Place.over L (v : Place K)).completion)
        n :=
  sorry

/-- **Cohomology of the idèle group**: `Ĥ^q(G, J_L) ≅ ⊕_v Ĥ^q(Gal(L_w/K_v), L_wˣ)` for all `q ∈ ℤ`,
the sum over all places `v` of `K`. (NSW (8.1.2); hard node 2.) -/
-- blueprint: thm:idele-cohomology
def tateCohomologyIso [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (n : ℤ) :
    tateCohomology (galRep K L) n ≅
      ∐ fun v : Place K =>
        tateCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) n :=
  sorry

/-- `H¹(G, J_L) = 0` (Hilbert 90 for each `L_w / K_v`). (NSW (8.1.3), first half.) -/
-- blueprint: thm:idele-h1
theorem isZero_groupCohomology_one [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] :
    IsZero (groupCohomology (galRep K L) 1) :=
  sorry

/-- `H²(G, J_L) ≅ ⊕_v H²(Gal(L_w/K_v), L_wˣ)`. (NSW (8.1.2), (8.1.4) preamble.) -/
-- blueprint: thm:idele-h2-local-brauer
def groupCohomologyTwoIso [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] :
    groupCohomology (galRep K L) 2 ≅
      ∐ fun v : Place K =>
        groupCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) 2 :=
  sorry

/-- The **local component** `c ↦ c_v = π_w(res^G_{G_w} c) ∈ H²(Gal(L_w/K_v), L_wˣ)` at a place
`w ∣ v`: restriction along `Gal(L_w/K_v) → G` followed by the projection `J_L → L_wˣ`. (NSW (8.1.4)
preamble.) -/
-- blueprint: thm:idele-h2-local-brauer
def localComponent [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (v : Place K)
    (w : Place L) [w.LiesOver v] :
    groupCohomology (galRep K L) 2 ⟶
      groupCohomology (Rep.ofAlgebraAutOnUnits v.completion w.completion) 2 :=
  groupCohomology.map (Place.restrictGal v w)
    (Rep.ofHom
      { toLinearMap := (component L w).toAdditive.toIntLinearMap
        isIntertwining' := sorry }) 2

/-- The isomorphism `H²(G, J_L) ≅ ⊕_v H²(Gal(L_w/K_v), L_wˣ)` is `c ↦ ∑_v ι_v(c_v)` (a finite sum),
with the local components `c_v` at the chosen places `w = over L v`. -/
-- blueprint: thm:idele-h2-local-brauer
theorem groupCohomologyTwoIso_hom_apply [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (c : groupCohomology (galRep K L) 2) :
    (groupCohomologyTwoIso K L).hom.hom c =
      ∑ᶠ v : Place K, (Sigma.ι (fun v : Place K =>
          groupCohomology (Rep.ofAlgebraAutOnUnits v.completion (Place.over L v).completion) 2)
        v).hom ((localComponent K L v (Place.over L v)).hom c) :=
  sorry

/-- The change-of-layer map `Hⁿ(Gal(M/K), J_M) → Hⁿ(Gal(N/L), J_N)` for compatible towers (the
analogue of local-cft's `groupCohomology.galoisUnitsMap`): inflation for `K = L`, restriction for
`M = N`. -/
-- blueprint: thm:local-components-inf-res
def galoisMap (K L M N : Type) [Field K] [Field L] [Field M] [Field N] [Algebra K L]
    [Algebra K M] [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N]
    [IsScalarTower K M N] [Normal K M] [FiniteDimensional M N] (n : ℕ) :
    groupCohomology (galRep K M) n ⟶ groupCohomology (galRep L N) n :=
  groupCohomology.map (groupCohomology.galoisRestrictHom K L M N)
    (Rep.ofHom
      { toLinearMap := (IdeleGroup.map M N).toAdditive.toIntLinearMap
        isIntertwining' := sorry }) n

/-- The corestriction `H²(Gal(L/K'), J_L) → H²(Gal(L/K), J_L)` for `K ⊆ K' ⊆ L`: CFT_clean's
`TateCohomology.cor` for the subgroup `Gal(L/K') ≤ Gal(L/K)`. -/
-- blueprint: thm:local-components-inf-res
def cor (K' : Type) [Field K'] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L]
    [FiniteDimensional K L] :
    groupCohomology (galRep K' L) 2 ⟶ groupCohomology (galRep K L) 2 :=
  let f : Gal(L/K') →* Gal(L/K) := AlgEquiv.restrictScalarsHom K
  let e : Gal(L/K') ≃* f.range := MonoidHom.ofInjective (f := f) sorry
  letI : Fintype (Gal(L/K) ⧸ f.range) := Fintype.ofFinite _
  groupCohomology.map e.symm.toMonoidHom
      (Rep.ofHom { toLinearMap := LinearMap.id, isIntertwining' := sorry }) 2 ≫
    TateCohomology.cor (galRep K L) f.range 2

/-- **Local components and inflation**: for places `w' ∣ w ∣ v` of `K ⊆ L ⊆ L'`,
`(inf c)_v = inf (c_v)`. (NSW (8.1.4)(i).) -/
-- blueprint: thm:local-components-inf-res
theorem localComponent_inf {L' : Type} [Field L'] [Algebra L L'] [Algebra K L']
    [IsScalarTower K L L'] [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional K L'] [IsGalois K L'] [FiniteDimensional L L'] (v : Place K) (w : Place L)
    (w' : Place L') [w.LiesOver v] [w'.LiesOver w] [w'.LiesOver v]
    (c : groupCohomology (galRep K L) 2) :
    localComponent K L' v w' ((galoisMap K K L L' 2).hom c) =
      (groupCohomology.galoisUnitsMap v.completion v.completion w.completion w'.completion 2).hom
        (localComponent K L v w c) :=
  sorry

/-- **Local components and restriction**: for places `w ∣ v' ∣ v` of `K ⊆ K' ⊆ L`,
`(res c)_{v'} = res (c_v)`. (NSW (8.1.4)(ii).) -/
-- blueprint: thm:local-components-inf-res
theorem localComponent_res {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] [IsGlobalField K] [IsGlobalField K'] [FiniteDimensional K K']
    [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K' L] [IsGalois K' L]
    (v : Place K) (v' : Place K') (w : Place L) [v'.LiesOver v] [w.LiesOver v'] [w.LiesOver v]
    (c : groupCohomology (galRep K L) 2) :
    localComponent K' L v' w ((galoisMap K K' L L 2).hom c) =
      (groupCohomology.galoisUnitsMap v.completion v'.completion w.completion w.completion 2).hom
        (localComponent K L v w c) :=
  sorry

/-- **Local components and corestriction**, after the local invariant maps: for `K ⊆ K' ⊆ L` and a
place `w ∣ v`, `inv_v((cor c)_v) = ∑_{v' ∣ v} inv_{v'}(c_{v'})`, the sum over the places `v'` of
`K'` above `v`. (NSW (8.1.4)(iii) combined with `inv ∘ cor = inv` locally, (7.1.4).) -/
-- blueprint: thm:local-components-inf-res
theorem localComponent_cor {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] [IsGlobalField K] [IsGlobalField K'] [FiniteDimensional K K']
    [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K' L] [IsGalois K' L]
    (v : Place K) (w : Place L) [w.LiesOver v] (c : groupCohomology (galRep K' L) 2) :
    (Place.inv v w (localComponent K L v w ((cor K L K').hom c)) : QModZ) =
      ∑ᶠ (v' : Place K') (_ : v'.comap K = v),
        (Place.inv v' (Place.over L v') (localComponent K' L v' (Place.over L v') c) : QModZ) :=
  sorry

/-- **Idèlic norms are local norms**: for `L / K` Galois, `α ∈ J_K` is a norm from `J_L` iff every
component `α_v` is a norm from `L_wˣ` (`J_K / N J_L ≅ ⊕_v K_vˣ / N L_wˣ`). (NSW (8.1.2) in degree
`0`.) -/
-- blueprint: thm:idele-norm-image
theorem mem_range_norm_iff_forall [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (α : IdeleGroup K) :
    α ∈ (IdeleGroup.norm K L).range ↔ ∀ v : Place K, component K v α ∈
      (Units.map (Algebra.norm v.completion : (Place.over L v).completion →* v.completion)).range :=
  sorry

end IsGlobalField.IdeleGroup
