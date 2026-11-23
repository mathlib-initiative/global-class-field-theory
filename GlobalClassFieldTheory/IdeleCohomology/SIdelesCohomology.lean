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
* `IsGlobalField.IdeleGroup.localFactorProj`: the projection `J_L → J_L(v)`, `x ↦ x_v`.
* `IsGlobalField.IdeleGroup.sIdelesLocalFactor`, `IsGlobalField.IdeleGroup.sIdelesLocalFactorRep`:
  `J_{L,S} ∩ J_L(v)` (with `sIdelesLocalFactor.instMulDistribMulAction`), which is `J_L(v)` for
  `v ∈ S` and `U_L(v)` for `v ∉ S`
  (`IsGlobalField.IdeleGroup.sIdelesLocalFactorRepIsoLocalFactorRep`,
  `IsGlobalField.IdeleGroup.sIdelesLocalFactorRepIsoLocalUnitsRep`).
* `IsGlobalField.IdeleGroup.sIdelesProj`, `IsGlobalField.IdeleGroup.sIdelesToLocalFactor`: the
  projections `J_{L,S} → J_{L,S} ∩ J_L(v)` and `J_{L,S} → J_L(v)` as maps of representations.
* `IsGlobalField.IdeleGroup.sIdelesRepToPi`, `IsGlobalField.IdeleGroup.sIdelesRepIsoPi`:
  `J_{L,S} ≅ ∏_v (J_{L,S} ∩ J_L(v))` in `Rep ℤ Gal(L/K)`.
* `CategoryTheory.Limits.Pi.isoSubtypeOfIsZero`: a product of objects which are zero outside `p`
  is the product over `p`.
* `IsGlobalField.IdeleGroup.tateCohomologySIdelesIso`, `IsGlobalField.IdeleGroup.tateCohomologyIso`.
* `IsGlobalField.IdeleGroup.groupCohomologyTwoIso`, `IsGlobalField.IdeleGroup.localComponent`.
* `IsGlobalField.IdeleGroup.galoisMap`, `IsGlobalField.IdeleGroup.cor`: change of layer
  (inflation, restriction) and corestriction on idèle cohomology.

## Main statements

* `IsGlobalField.IdeleGroup.mem_sIdelesOver_iff`: membership in `J_{L,S}`, componentwise;
  `IsGlobalField.IdeleGroup.smul_mem_sIdelesOver`: `J_{L,S}` is `Gal(L/K)`-stable;
  `IsGlobalField.IdeleGroup.sIdelesOver.val_smul`: the restricted action is the action on `J_L`.
* `IsGlobalField.IdeleGroup.sIdelesRepToPi_bijective`: `x ↦ (x_v)_v` is a bijection from `J_{L,S}`
  onto the families of elements of the `J_{L,S} ∩ J_L(v)`
  (`IsGlobalField.IdeleGroup.eq_of_forall_localFactorProj_eq`,
  `IsGlobalField.IdeleGroup.exists_mem_sIdelesOver_forall_localFactorProj_eq`).
* `IsGlobalField.IdeleGroup.isZero_tateCohomology_sIdelesLocalFactorRep`: for
  `S ⊇ S_∞ ∪ Ram(L/K)` the factors `v ∉ S` have no Tate cohomology.
* `IsGlobalField.IdeleGroup.tateCohomologySIdelesIso_hom_comp_π`: the `v`-component of
  `Ĥ^q(G, J_{L,S}) ≅ ∏_{v ∈ S} Ĥ^q(Gal(L_w/K_v), L_wˣ)` is the projection `x ↦ x_v` followed by
  Shapiro; `IsGlobalField.IdeleGroup.tateCohomologyFunctor_map_sIdelesToLocalFactor_eq_zero`: for
  `v ∉ S` the projection induces `0`.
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

`Ĥ^q(G, J_{L,S}) ≅ ∏_{v ∈ S} Ĥ^q(Gal(L_w/K_v), L_wˣ)` (`tateCohomologySIdelesIso`) is a composite
of explicit isomorphisms. First, `J_{L,S}` is the product in `Rep ℤ Gal(L/K)` of the subgroups
`J_{L,S} ∩ J_L(v)` over all places `v` of `K` (`sIdelesRepIsoPi`): the morphism is `Pi.lift` of the
projections `x ↦ x_v` (`localFactorProj`, the idèle with the components of `x` at the places over
`v` and `1` elsewhere: the finite product `∏_{w ∣ v} ι_w(x_w)` of the embeddings `ofCompletion`, so
that it is a monoid homomorphism by construction), and it is an isomorphism because it is bijective
(Mathlib's `ConcreteCategory.isIso_iff_bijective`; its elements are read through
`Concrete.productEquiv`, for which the forgetful functor of `Rep` is written as
`forget₂ (Rep ℤ G) (ModuleCat ℤ) ⋙ forget (ModuleCat ℤ)` to see that it preserves products; the
preimage of a family is glued with `RestrictedProduct.mkUnit`).
Taking one family `J_{L,S} ∩ J_L(v)` indexed by all places, instead of the factors `J_L(v)` for
`v ∈ S` and `U_L(v)` for `v ∉ S`, keeps the gluing argument uniform; the two descriptions of the
factor are equalities of subgroups (`sIdelesLocalFactor_eq_localFactor`,
`sIdelesLocalFactor_eq_localUnits`), turned into isomorphisms of representations by
`MulEquiv.subgroupCongr`. Then CFT_clean's `TateCohomology.tateCohomologyPiIso` commutes Tate
cohomology with the product; the factors `v ∉ S` have no Tate cohomology (`v` is finite and
unramified, `tateTrivial_localUnitsRep_of_isUnramifiedIn`, and CFT_clean's
`TateCohomology.isZero_tateCohomology_of_tateTrivial`, stated with `Fintype.ofFinite`, whence a
`tateCohomologyFintypeIso`) and are dropped by the general `Pi.isoSubtypeOfIsZero`; on the factors
`v ∈ S` Shapiro's lemma is `tateCohomologyLocalFactorIso`. The components of the composite are
pinned by `tateCohomologySIdelesIso_hom_comp_π`, so that consumers never unfold it.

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

/-! ### The `S`-idèles as a product of local factors

`J_{L,S} = ∏_{v ∈ S} J_L(v) × ∏_{v ∉ S} U_L(v)`. An idèle `x` is the product of its projections
`x_v ∈ J_L(v)` (`localFactorProj`: the components of `x` at the places over `v`, `1` elsewhere).
For `x ∈ J_{L,S}` the projection `x_v` lies in `J_{L,S} ∩ J_L(v)` (`sIdelesLocalFactor`), which is
`J_L(v)` for `v ∈ S` and `U_L(v)` for `v ∉ S`; conversely a family of elements of the
`J_{L,S} ∩ J_L(v)` glues to an idèle of `J_{L,S}`, since its components are units at the places
over `v ∉ S`, and there are finitely many places over `S`. So `J_{L,S}` is the product of the
`J_{L,S} ∩ J_L(v)` in `Rep ℤ Gal(L/K)` (`sIdelesRepIsoPi`). -/

variable {K L} in
/-- An idèle is determined by its components. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:s-idele-cohomology
theorem eq_of_forall_component_eq {x y : IdeleGroup L}
    (h : ∀ u : Place L, component L u x = component L u y) : x = y :=
  Units.ext (Subtype.ext (funext fun u ↦ congrArg Units.val (h u)))

/-- The projection `J_L → J_L(v)`, `x ↦ x_v = ∏_{w ∣ v} ι_w(x_w)`, onto the local factor at a
place `v` of `K`: the idèle with component `x_w` at every place `w ∣ v` of `L` and `1` elsewhere
(`component_localFactorProj`), the finite product (`Place.finite_comap_eq`) over the places
`w ∣ v` of the embeddings `ofCompletion` of the components. (NSW (8.1.2) proof: the projection of
`I_K^S = ∏_{𝔭 ∈ S} I_K(𝔭) × ∏_{𝔭 ∉ S} U_K(𝔭)` onto its factors.) -/
-- blueprint: thm:s-idele-cohomology
def localFactorProj [FiniteDimensional K L] (v : Place K) : IdeleGroup L →* IdeleGroup L :=
  ∏ w ∈ (Place.finite_comap_eq (L := L) v).toFinset, (ofCompletion L w).comp (component L w)

variable {K L}

open Classical in
/-- The components of `localFactorProj v x`: `x_w` at the places `w ∣ v`, `1` elsewhere
(`component_ofCompletion_self`, `component_ofCompletion_of_ne`). -/
-- blueprint: thm:s-idele-cohomology
theorem component_localFactorProj [FiniteDimensional K L] (v : Place K) (x : IdeleGroup L)
    (u : Place L) :
    component L u (localFactorProj K L v x) = if u.comap K = v then component L u x else 1 := by
  have hT (w : Place L) : w ∈ (Place.finite_comap_eq (L := L) v).toFinset ↔ w.comap K = v :=
    Set.Finite.mem_toFinset _
  rw [localFactorProj, MonoidHom.finsetProd_apply, map_prod]
  simp only [MonoidHom.comp_apply]
  split_ifs with hu
  · rw [Finset.prod_eq_single u (fun w _ hwu ↦ component_ofCompletion_of_ne (Ne.symm hwu) _)
      fun h ↦ (h ((hT u).2 hu)).elim, component_ofCompletion_self]
  · refine Finset.prod_eq_one fun w hw ↦ component_ofCompletion_of_ne (fun h ↦ hu ?_) _
    rw [h]
    exact (hT w).1 hw

/-- At a place `w ∣ v`, the component of `x_v` is `x_w`. -/
-- blueprint: thm:s-idele-cohomology
theorem component_localFactorProj_of_eq [FiniteDimensional K L] {v : Place K} (x : IdeleGroup L)
    {u : Place L} (hu : u.comap K = v) :
    component L u (localFactorProj K L v x) = component L u x := by
  rw [component_localFactorProj, ite_eq_left hu]

/-- At a place `w ∤ v`, the component of `x_v` is `1`. -/
-- blueprint: thm:s-idele-cohomology
theorem component_localFactorProj_of_ne [FiniteDimensional K L] {v : Place K} (x : IdeleGroup L)
    {u : Place L} (hu : u.comap K ≠ v) :
    component L u (localFactorProj K L v x) = 1 := by
  rw [component_localFactorProj, ite_eq_right hu]

/-- `x_v ∈ J_L(v)`. -/
-- blueprint: thm:s-idele-cohomology
theorem localFactorProj_mem_localFactor [FiniteDimensional K L] (v : Place K) (x : IdeleGroup L) :
    localFactorProj K L v x ∈ localFactor K L v :=
  mem_localFactor_iff.2 fun _ hu ↦ component_localFactorProj_of_ne x hu

/-- `x ∈ J_{L,S} → x_v ∈ J_{L,S}`: the components of `x_v` are those of `x` or `1`. -/
-- blueprint: thm:s-idele-cohomology
theorem localFactorProj_mem_sIdelesOver [FiniteDimensional K L] {S : Finset (Place K)}
    (v : Place K) {x : IdeleGroup L} (hx : x ∈ sIdelesOver K L S) :
    localFactorProj K L v x ∈ sIdelesOver K L S := by
  refine mem_sIdelesOver_iff.2 fun u hu ↦ ?_
  by_cases huv : u.comap K = v
  · rw [component_localFactorProj_of_eq x huv]
    exact mem_sIdelesOver_iff.1 hx u hu
  · rw [component_localFactorProj_of_ne x huv]
    exact one_mem _

/-- The projection `x ↦ x_v` is `Gal(L/K)`-equivariant: `σ` preserves the places over `v`
(`Place.comap_smul`), and `(σx)_w = σ_{σ⁻¹w}(x_{σ⁻¹w})` (`component_smul`). -/
-- blueprint: thm:s-idele-cohomology
theorem localFactorProj_smul [FiniteDimensional K L] (v : Place K) (σ : Gal(L/K))
    (x : IdeleGroup L) : localFactorProj K L v (σ • x) = σ • localFactorProj K L v x := by
  refine eq_of_forall_component_eq fun u ↦ Units.ext ?_
  rw [component_smul]
  by_cases hu : u.comap K = v
  · have hu' : (σ⁻¹ • u).comap K = v := (Place.comap_smul _ _).trans hu
    rw [component_localFactorProj_of_eq _ hu, component_localFactorProj_of_eq _ hu',
      component_smul]
  · have hu' : (σ⁻¹ • u).comap K ≠ v := fun h ↦ hu ((Place.comap_smul _ _).symm.trans h)
    rw [component_localFactorProj_of_ne _ hu, component_localFactorProj_of_ne _ hu',
      Units.val_one, Units.val_one, map_one]

/-- An idèle is determined by its projections to the local factors: its component at `w` is that
of its projection to `J_L(w|_K)`. -/
-- blueprint: thm:s-idele-cohomology
theorem eq_of_forall_localFactorProj_eq [FiniteDimensional K L] {x y : IdeleGroup L}
    (h : ∀ v : Place K, localFactorProj K L v x = localFactorProj K L v y) : x = y := by
  refine eq_of_forall_component_eq fun u ↦ ?_
  have := congrArg (component L u) (h (u.comap K))
  rwa [component_localFactorProj_of_eq _ rfl, component_localFactorProj_of_eq _ rfl] at this

variable (K L)

/-- `J_{L,S} ∩ J_L(v)`, the idèles of `J_{L,S}` concentrated at the places over `v`: `J_L(v)` if
`v ∈ S` (`sIdelesLocalFactor_eq_localFactor`), `U_L(v)` if `v ∉ S`
(`sIdelesLocalFactor_eq_localUnits`). (NSW (8.1.2) proof: the factors of `I_K^S`.) -/
-- blueprint: thm:s-idele-cohomology
def sIdelesLocalFactor [FiniteDimensional K L] (S : Finset (Place K)) (v : Place K) :
    Subgroup (IdeleGroup L) :=
  localFactor K L v ⊓ sIdelesOver K L S

variable {K L}

/-- `Gal(L/K)` preserves `J_{L,S} ∩ J_L(v)` (`smul_mem_localFactor`, `smul_mem_sIdelesOver`). -/
-- blueprint: thm:s-idele-cohomology
theorem smul_mem_sIdelesLocalFactor [FiniteDimensional K L] {S : Finset (Place K)} {v : Place K}
    (σ : Gal(L/K)) {x : IdeleGroup L} (hx : x ∈ sIdelesLocalFactor K L S v) :
    σ • x ∈ sIdelesLocalFactor K L S v :=
  ⟨smul_mem_localFactor σ hx.1, smul_mem_sIdelesOver σ hx.2⟩

variable (K L)

/-- `Gal(L/K)` acts on `J_{L,S} ∩ J_L(v)` by restricting its action on `J_L`
(`smul_mem_sIdelesLocalFactor`). Pinned by `sIdelesLocalFactor.val_smul` (`rfl`). A global
instance: the subgroup `sIdelesLocalFactor K L S v` is a named type with no competing action. -/
-- blueprint: thm:s-idele-cohomology
instance sIdelesLocalFactor.instMulDistribMulAction [FiniteDimensional K L]
    (S : Finset (Place K)) (v : Place K) :
    MulDistribMulAction Gal(L/K) (sIdelesLocalFactor K L S v) where
  smul σ x := ⟨σ • (x : IdeleGroup L), smul_mem_sIdelesLocalFactor σ x.property⟩
  one_smul x := Subtype.ext (one_smul _ (x : IdeleGroup L))
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ (x : IdeleGroup L))
  smul_mul σ x y := Subtype.ext (smul_mul' σ (x : IdeleGroup L) y)
  smul_one σ := Subtype.ext (smul_one σ)

variable {K L} in
/-- The Galois action on `J_{L,S} ∩ J_L(v)` is the action on `J_L`: `↑(σ • x) = σ • ↑x`. -/
-- blueprint: thm:s-idele-cohomology
@[simp, norm_cast]
theorem sIdelesLocalFactor.val_smul [FiniteDimensional K L] {S : Finset (Place K)} {v : Place K}
    (σ : Gal(L/K)) (x : sIdelesLocalFactor K L S v) :
    ((σ • x : sIdelesLocalFactor K L S v) : IdeleGroup L) = σ • (x : IdeleGroup L) :=
  rfl

/-- `J_{L,S} ∩ J_L(v)` as a `Gal(L/K)`-representation. -/
-- blueprint: thm:s-idele-cohomology
def sIdelesLocalFactorRep [FiniteDimensional K L] (S : Finset (Place K)) (v : Place K) :
    Rep ℤ Gal(L/K) :=
  Rep.ofMulDistribMulAction Gal(L/K) (sIdelesLocalFactor K L S v)

variable {K L} in
/-- For `v ∈ S`, `J_{L,S} ∩ J_L(v) = J_L(v)`: the elements of `J_L(v)` are `1` at the places not
over `v`, in particular at those not over `S`. -/
-- blueprint: thm:s-idele-cohomology
theorem sIdelesLocalFactor_eq_localFactor [FiniteDimensional K L] {S : Finset (Place K)}
    {v : Place K} (hv : v ∈ S) : sIdelesLocalFactor K L S v = localFactor K L v :=
  inf_eq_left.2 fun x hx ↦ mem_sIdelesOver_iff.2 fun u hu ↦ by
    rw [mem_localFactor_iff.1 hx u fun h ↦ hu (h ▸ hv)]
    exact one_mem _

variable {K L} in
/-- For `v ∉ S`, `J_{L,S} ∩ J_L(v) = U_L(v)`: at the places over `v` both ask for units of the
integers, elsewhere both ask for `1`. -/
-- blueprint: thm:s-idele-cohomology
theorem sIdelesLocalFactor_eq_localUnits [FiniteDimensional K L] {S : Finset (Place K)}
    {v : Place K} (hv : v ∉ S) : sIdelesLocalFactor K L S v = localUnits K L v := by
  ext x
  rw [sIdelesLocalFactor, Subgroup.mem_inf, mem_localUnits_iff, mem_sIdelesOver_iff]
  refine and_congr_right fun hx ↦ ⟨fun h u hu ↦ h u (hu ▸ hv), fun h u hu ↦ ?_⟩
  by_cases huv : u.comap K = v
  · exact h u huv
  · rw [mem_localFactor_iff.1 hx u huv]
    exact one_mem _

/-- The projection `J_{L,S} → J_{L,S} ∩ J_L(v)`, `x ↦ x_v`, as a map of `Gal(L/K)`-modules
(`localFactorProj_smul`). Pinned by `sIdelesProj_hom_apply`. -/
-- blueprint: thm:s-idele-cohomology
def sIdelesProj [FiniteDimensional K L] (S : Finset (Place K)) (v : Place K) :
    sIdelesRep K L S ⟶ sIdelesLocalFactorRep K L S v :=
  Rep.ofHom
    { toLinearMap := (((localFactorProj K L v).comp (sIdelesOver K L S).subtype).codRestrict _
        fun x ↦ Subgroup.mem_inf.2 ⟨localFactorProj_mem_localFactor v _,
          localFactorProj_mem_sIdelesOver v x.property⟩).toAdditive.toIntLinearMap
      isIntertwining' := fun σ ↦ LinearMap.ext fun _ ↦ congrArg Additive.ofMul <|
        Subtype.ext (localFactorProj_smul v σ _) }

/-- `sIdelesProj` is `x ↦ x_v`. -/
-- blueprint: thm:s-idele-cohomology
theorem sIdelesProj_hom_apply [FiniteDimensional K L] (S : Finset (Place K)) (v : Place K)
    (x : sIdelesRep K L S) :
    ((Additive.toMul ((sIdelesProj K L S v).hom x) : sIdelesLocalFactor K L S v) : IdeleGroup L) =
      localFactorProj K L v ((Additive.toMul x : sIdelesOver K L S) : IdeleGroup L) :=
  rfl

variable {K L} in
/-- A family `y_v ∈ J_{L,S} ∩ J_L(v)` is the family of projections of one idèle `x ∈ J_{L,S}`:
`x_w = (y_{w|_K})_w`, a unit idèle because `(y_v)_w ∈ 𝒪_wˣ` for `v ∉ S` and there are finitely many
places over `S` (`Place.finite_comap_eq`). (NSW (8.1.2) proof: `I_K^S` is the product of its
factors.) -/
-- blueprint: thm:s-idele-cohomology
theorem exists_mem_sIdelesOver_forall_localFactorProj_eq [FiniteDimensional K L]
    {S : Finset (Place K)} (y : ∀ v : Place K, sIdelesLocalFactor K L S v) :
    ∃ x ∈ sIdelesOver K L S, ∀ v, localFactorProj K L v x = y v := by
  -- the places over `S` are finitely many
  have hfin : {u : Place L | u.comap K ∈ S}.Finite :=
    S.finite_toSet.preimage' fun v _ ↦ Place.finite_comap_eq (L := L) v
  let z : ∀ u : Place L, (u.completion)ˣ := fun u ↦ component L u (y (u.comap K))
  have hz (u : Place L) (hu : u.comap K ∉ S) : z u ∈ u.integers.toSubmonoid.units :=
    mem_sIdelesOver_iff.1 (Subgroup.mem_inf.1 (y (u.comap K)).property).2 u hu
  let x : IdeleGroup L := RestrictedProduct.mkUnit z <| by
    filter_upwards [hfin.compl_mem_cofinite] with u hu
    exact hz u hu
  have hx (u : Place L) : component L u x = z u := Units.ext rfl
  refine ⟨x, mem_sIdelesOver_iff.2 fun u hu ↦ (hx u).symm ▸ hz u hu, fun v ↦ ?_⟩
  refine eq_of_forall_component_eq fun u ↦ ?_
  by_cases huv : u.comap K = v
  · subst huv
    rw [component_localFactorProj_of_eq _ rfl, hx]
  · rw [component_localFactorProj_of_ne _ huv,
      mem_localFactor_iff.1 (Subgroup.mem_inf.1 (y v).property).1 u huv]

/-- The map `J_{L,S} → ∏_v (J_{L,S} ∩ J_L(v))` into the product in `Rep ℤ Gal(L/K)`, with
components the projections `x ↦ x_v` (`sIdelesProj`). -/
-- blueprint: thm:s-idele-cohomology
def sIdelesRepToPi [FiniteDimensional K L] (S : Finset (Place K)) :
    sIdelesRep K L S ⟶ ∏ᶜ sIdelesLocalFactorRep K L S :=
  Pi.lift (sIdelesProj K L S)

/-- `J_{L,S} → ∏_v (J_{L,S} ∩ J_L(v))` is bijective: read through the elements of the product
(Mathlib's `Concrete.productEquiv`; the forgetful functor of `Rep` preserves products, being
`forget₂ (Rep ℤ G) (ModuleCat ℤ) ⋙ forget (ModuleCat ℤ)`), it is `x ↦ (x_v)_v`, injective by
`eq_of_forall_localFactorProj_eq` and surjective by
`exists_mem_sIdelesOver_forall_localFactorProj_eq`. -/
-- blueprint: thm:s-idele-cohomology
theorem sIdelesRepToPi_bijective [FiniteDimensional K L] (S : Finset (Place K)) :
    Function.Bijective (sIdelesRepToPi K L S).hom := by
  have : PreservesLimit (Discrete.functor (sIdelesLocalFactorRep K L S))
      (forget (Rep ℤ Gal(L/K))) :=
    preservesLimit_of_natIso _ (eqToIso (HasForget₂.forget_comp (D := ModuleCat ℤ)))
  rw [← (Concrete.productEquiv (sIdelesLocalFactorRep K L S)).comp_bijective]
  have h : ⇑(Concrete.productEquiv (sIdelesLocalFactorRep K L S)) ∘ ⇑(sIdelesRepToPi K L S).hom =
      fun x v ↦ (sIdelesProj K L S v).hom x := by
    funext x v
    rw [Function.comp_apply, Concrete.productEquiv_apply_apply, sIdelesRepToPi]
    exact Pi.lift_comp_π_apply _ v x
  rw [h]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · refine congrArg Additive.ofMul
      (Subtype.ext (eq_of_forall_localFactorProj_eq (K := K) fun v ↦ ?_))
    exact congrArg (fun z ↦ ((Additive.toMul z : sIdelesLocalFactor K L S v) : IdeleGroup L))
      (congrFun hxy v)
  · obtain ⟨x, hx, hxy⟩ := exists_mem_sIdelesOver_forall_localFactorProj_eq
      (fun v ↦ Additive.toMul (y v))
    exact ⟨Additive.ofMul ⟨x, hx⟩, funext fun v ↦ congrArg Additive.ofMul (Subtype.ext (hxy v))⟩

/-- **`J_{L,S}` is the product of its local factors**: `J_{L,S} ≅ ∏_v (J_{L,S} ∩ J_L(v))` in
`Rep ℤ Gal(L/K)`, the factors being `J_L(v)` for `v ∈ S` and `U_L(v)` for `v ∉ S`. The isomorphism
is the explicit `sIdelesRepToPi`, `x ↦ (x_v)_v`, an isomorphism because it is bijective
(`sIdelesRepToPi_bijective`; the forgetful functor of `Rep` reflects isomorphisms). (NSW (8.1.2)
proof: `I_K^S = ∏_{𝔭 ∈ S} I_K(𝔭) × ∏_{𝔭 ∉ S} U_K(𝔭)`.) -/
-- blueprint: thm:s-idele-cohomology
def sIdelesRepIsoPi [FiniteDimensional K L] (S : Finset (Place K)) :
    sIdelesRep K L S ≅ ∏ᶜ sIdelesLocalFactorRep K L S :=
  haveI : IsIso (sIdelesRepToPi K L S) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (sIdelesRepToPi_bijective K L S)
  asIso (sIdelesRepToPi K L S)

/-- For `v ∈ S`, `J_{L,S} ∩ J_L(v) ≅ J_L(v)` as representations: the identity on elements
(`sIdelesLocalFactor_eq_localFactor`). -/
-- blueprint: thm:s-idele-cohomology
def sIdelesLocalFactorRepIsoLocalFactorRep [FiniteDimensional K L] {S : Finset (Place K)}
    {v : Place K} (hv : v ∈ S) : sIdelesLocalFactorRep K L S v ≅ localFactorRep K L v :=
  Rep.mkIso <| .mk (MulEquiv.subgroupCongr
    (sIdelesLocalFactor_eq_localFactor hv)).toAdditive.toIntLinearEquiv fun _ ↦ rfl

/-- For `v ∉ S`, `J_{L,S} ∩ J_L(v) ≅ U_L(v)` as representations: the identity on elements
(`sIdelesLocalFactor_eq_localUnits`). -/
-- blueprint: thm:s-idele-cohomology
def sIdelesLocalFactorRepIsoLocalUnitsRep [FiniteDimensional K L] {S : Finset (Place K)}
    {v : Place K} (hv : v ∉ S) : sIdelesLocalFactorRep K L S v ≅ localUnitsRep K L v :=
  Rep.mkIso <| .mk (MulEquiv.subgroupCongr
    (sIdelesLocalFactor_eq_localUnits hv)).toAdditive.toIntLinearEquiv fun _ ↦ rfl

/-- **The factors outside `S` are cohomologically trivial**: for `v ∉ S ⊇ S_∞ ∪ Ram(L/K)`,
`Ĥⁿ(G, J_{L,S} ∩ J_L(v)) = Ĥⁿ(G, U_L(v)) = 0`: `v` is finite and unramified in `L`, so `U_L(v)` is
cohomologically trivial (`tateTrivial_localUnitsRep_of_isUnramifiedIn`), in particular for `G`
itself (CFT_clean's `TateCohomology.isZero_tateCohomology_of_tateTrivial`). (NSW VIII §1 before
(8.1.2), by (7.1.2)(i).) -/
-- blueprint: thm:s-idele-cohomology
theorem isZero_tateCohomology_sIdelesLocalFactorRep [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] {S : Finset (Place K)} (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S) {v : Place K}
    (hv : v ∉ S) (n : ℤ) : IsZero (tateCohomology (sIdelesLocalFactorRep K L S v) n) := by
  rcases v with v | v
  · have hT := tateTrivial_localUnitsRep_of_isUnramifiedIn K L v (not_not.1 (mt (hS₂ v) hv))
    exact ((TateCohomology.isZero_tateCohomology_of_tateTrivial hT n).of_iso
      (TateCohomology.tateCohomologyFintypeIso _ _ _ n)).of_iso
        ((tateCohomologyFunctor n).mapIso (sIdelesLocalFactorRepIsoLocalUnitsRep K L hv))
  · exact (hv (hS₁ ⟨v, rfl⟩)).elim

open Classical in
/-- **A product of objects that are zero outside `p` is the product over `p`**:
`∏ᶜ X ≅ ∏ᶜ_{i : {i // p i}} X i` when `X i` is a zero object for every `i` with `¬ p i`. The
morphism is the restriction to the factors in `p`, its inverse is `Pi.π` on the factors in `p` and
the unique morphism to the zero object elsewhere. (Not in NSW; category theory, used to drop the
cohomologically trivial factors of `J_{L,S}`.) -/
-- blueprint: thm:s-idele-cohomology
def _root_.CategoryTheory.Limits.Pi.isoSubtypeOfIsZero {C : Type*} [Category C] {ι : Type*}
    (X : ι → C) (p : ι → Prop) (h : ∀ i, ¬ p i → IsZero (X i)) [HasProduct X]
    [HasProduct fun i : Subtype p ↦ X i] :
    ∏ᶜ X ≅ ∏ᶜ fun i : Subtype p ↦ X i where
  hom := Pi.lift fun i ↦ Pi.π X i
  inv := Pi.lift fun i ↦ if hi : p i then Pi.π (fun j : Subtype p ↦ X j) ⟨i, hi⟩
    else (h i hi).from_ _
  hom_inv_id := Pi.hom_ext _ _ fun i ↦ by
    by_cases hi : p i
    · simp [hi]
    · exact (h i hi).eq_of_tgt _ _
  inv_hom_id := Pi.hom_ext _ _ fun i ↦ by simp [i.property]

/-- The components of `Pi.isoSubtypeOfIsZero` are the projections. -/
-- blueprint: thm:s-idele-cohomology
@[reassoc (attr := simp)]
theorem _root_.CategoryTheory.Limits.Pi.isoSubtypeOfIsZero_hom_comp_π {C : Type*} [Category C]
    {ι : Type*} (X : ι → C) (p : ι → Prop) (h : ∀ i, ¬ p i → IsZero (X i)) [HasProduct X]
    [HasProduct fun i : Subtype p ↦ X i] (i : Subtype p) :
    (Pi.isoSubtypeOfIsZero X p h).hom ≫ Pi.π _ i = Pi.π X i :=
  Pi.lift_comp_π _ i

/-- **Cohomology of `S`-idèles**: if `S ⊇ S_∞` contains the places ramified in `L`, then
`Ĥ^q(G, J_{L,S}) ≅ ⊕_{v ∈ S} Ĥ^q(Gal(L_w/K_v), L_wˣ)` for all `q ∈ ℤ`. (NSW (8.1.2) proof; hard node
2 (b).) The composite of `J_{L,S} ≅ ∏_v (J_{L,S} ∩ J_L(v))` (`sIdelesRepIsoPi`), CFT_clean's
`TateCohomology.tateCohomologyPiIso` (Tate cohomology of a finite group commutes with products), the
omission of the factors `v ∉ S`, whose cohomology vanishes
(`isZero_tateCohomology_sIdelesLocalFactorRep`, `Pi.isoSubtypeOfIsZero`), and, for `v ∈ S`,
`J_{L,S} ∩ J_L(v) = J_L(v)` followed by Shapiro (`tateCohomologyLocalFactorIso`). Pinned by
`tateCohomologySIdelesIso_hom_comp_π`. Deviation: NSW's direct sum over the finite set `S` is the
product `∏ᶜ`. -/
-- blueprint: thm:s-idele-cohomology
def tateCohomologySIdelesIso [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S) (n : ℤ) :
    tateCohomology (sIdelesRep K L S) n ≅
      ∏ᶜ fun v : S => tateCohomology
        (Rep.ofAlgebraAutOnUnits (v : Place K).completion (Place.over L (v : Place K)).completion)
        n :=
  (tateCohomologyFunctor n).mapIso (sIdelesRepIsoPi K L S) ≪≫
    TateCohomology.tateCohomologyPiIso (sIdelesLocalFactorRep K L S) n ≪≫
    Pi.isoSubtypeOfIsZero _ (· ∈ S)
      (fun _ hv ↦ isZero_tateCohomology_sIdelesLocalFactorRep K L hS₁ hS₂ hv n) ≪≫
    Pi.mapIso fun v : S ↦
      (tateCohomologyFunctor n).mapIso (sIdelesLocalFactorRepIsoLocalFactorRep K L v.property) ≪≫
        tateCohomologyLocalFactorIso K L v n

/-- The projection `J_{L,S} → J_L(v)`, `x ↦ x_v`, as a map of `Gal(L/K)`-modules
(`localFactorProj_smul`). Pinned by `sIdelesToLocalFactor_hom_apply`. -/
-- blueprint: thm:s-idele-cohomology
def sIdelesToLocalFactor [FiniteDimensional K L] (S : Finset (Place K)) (v : Place K) :
    sIdelesRep K L S ⟶ localFactorRep K L v :=
  Rep.ofHom
    { toLinearMap := (((localFactorProj K L v).comp (sIdelesOver K L S).subtype).codRestrict _
        fun _ ↦ localFactorProj_mem_localFactor v _).toAdditive.toIntLinearMap
      isIntertwining' := fun σ ↦ LinearMap.ext fun _ ↦ congrArg Additive.ofMul <|
        Subtype.ext (localFactorProj_smul v σ _) }

/-- `sIdelesToLocalFactor` is `x ↦ x_v`. -/
-- blueprint: thm:s-idele-cohomology
theorem sIdelesToLocalFactor_hom_apply [FiniteDimensional K L] (S : Finset (Place K))
    (v : Place K) (x : sIdelesRep K L S) :
    ((Additive.toMul ((sIdelesToLocalFactor K L S v).hom x) : localFactor K L v) : IdeleGroup L) =
      localFactorProj K L v ((Additive.toMul x : sIdelesOver K L S) : IdeleGroup L) :=
  rfl

/-- **The components of `tateCohomologySIdelesIso`**: the `v`-component, `v ∈ S`, is the map
`Ĥⁿ(G, J_{L,S}) → Ĥⁿ(G, J_L(v))` induced by the projection `x ↦ x_v` followed by Shapiro's
isomorphism `Ĥⁿ(G, J_L(v)) ≅ Ĥⁿ(Gal(L_w/K_v), L_wˣ)` (`tateCohomologyLocalFactorIso`). (NSW (8.1.2)
proof.) -/
-- blueprint: thm:s-idele-cohomology
theorem tateCohomologySIdelesIso_hom_comp_π [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S) (n : ℤ) (v : S) :
    (tateCohomologySIdelesIso K L S hS₁ hS₂ n).hom ≫ Pi.π _ v =
      (tateCohomologyFunctor n).map (sIdelesToLocalFactor K L S v) ≫
        (tateCohomologyLocalFactorIso K L v n).hom := by
  rw [show sIdelesToLocalFactor K L S v =
      sIdelesProj K L S v ≫ (sIdelesLocalFactorRepIsoLocalFactorRep K L v.property).hom from rfl]
  simp only [tateCohomologySIdelesIso, Iso.trans_hom, Category.assoc, Functor.mapIso_hom,
    Pi.mapIso_hom_π, Pi.isoSubtypeOfIsZero_hom_comp_π_assoc,
    TateCohomology.tateCohomologyPiIso_hom_comp_π_assoc, sIdelesRepIsoPi, asIso_hom,
    sIdelesRepToPi, Functor.map_comp]
  rw [← Functor.map_comp_assoc, Pi.lift_comp_π]

/-- **The places outside `S` contribute nothing**: for `v ∉ S ⊇ S_∞ ∪ Ram(L/K)`, the projection
`J_{L,S} → J_L(v)` induces `0` on Tate cohomology: it factors through `J_{L,S} ∩ J_L(v) = U_L(v)`,
whose Tate cohomology vanishes (`isZero_tateCohomology_sIdelesLocalFactorRep`). (NSW (8.1.2)
proof.) -/
-- blueprint: thm:s-idele-cohomology
theorem tateCohomologyFunctor_map_sIdelesToLocalFactor_eq_zero [IsGlobalField K]
    [FiniteDimensional K L] [IsGalois K L] {S : Finset (Place K)} (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S) {v : Place K}
    (hv : v ∉ S) (n : ℤ) : (tateCohomologyFunctor n).map (sIdelesToLocalFactor K L S v) = 0 := by
  let ι : sIdelesLocalFactorRep K L S v ⟶ localFactorRep K L v :=
    Rep.ofHom
      { toLinearMap := (Subgroup.inclusion inf_le_left).toAdditive.toIntLinearMap
        isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  rw [show sIdelesToLocalFactor K L S v = sIdelesProj K L S v ≫ ι from rfl, Functor.map_comp,
    (isZero_tateCohomology_sIdelesLocalFactorRep K L hS₁ hS₂ hv n).eq_zero_of_tgt
      ((tateCohomologyFunctor n).map (sIdelesProj K L S v)), zero_comp]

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
