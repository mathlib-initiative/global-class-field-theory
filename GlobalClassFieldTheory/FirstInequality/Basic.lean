/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.FirstInequality.SUnitsHerbrand
public import GlobalClassFieldTheory.IdeleCohomology.SIdelesCohomology

/-!
# The first inequality

For a cyclic extension `L / K` of global fields of degree `n` with group `G`, the Herbrand quotient
of the idèle class group is `h(G, C_L) = n`: it is computed on the short exact sequence
`0 → L_Sˣ → J_{L,S} → C_L → 0` for `S` large, with `h(J_{L,S}) = ∏_{v ∈ S} n_v` (local Herbrand
quotients) and `h(L_Sˣ) = (∏_{v ∈ S} n_v) / n` (the `S`-unit lattice). Hence
`n ∣ #Ĥ⁰(G, C_L) = [C_K : N_{L/K} C_L]`: the first inequality, one half of NSW's class field axiom
(8.1.1).

## Main definitions

* `IsGlobalField.IdeleClassGroup.sUnitsShortComplex`: `0 → L_Sˣ → J_{L,S} → C_L → 0`.

## Main statements

* `IsGlobalField.IdeleGroup.herbrandG_sIdelesRep`: `h(G, J_{L,S}) = ∏_{v ∈ S} n_v`.
* `IsGlobalField.IdeleClassGroup.sUnitsShortComplex_shortExact`: the `S`-unit sequence is short
  exact if `J_L = Lˣ J_{L,S}`, which holds for `S` large
  (`IsGlobalField.IdeleGroup.exists_finset_mul_sIdelesOver_eq_top`); on the way
  `IsGlobalField.IdeleGroup.unitEmbedding_mem_sIdelesOver_iff`: `L_Sˣ = Lˣ ∩ J_{L,S}`.
* `IsGlobalField.IdeleClassGroup.herbrandG_eq_finrank`: `h(G, C_L) = n`.
* `IsGlobalField.IdeleClassGroup.finrank_dvd_natCard_tateCohomology_zero`,
  `IsGlobalField.IdeleClassGroup.finrank_le_index_norm`: the first inequality.
* `IsGlobalField.IdeleClassGroup.range_norm_ne_top_of_isCyclic`.

## Implementation notes

This file formalises the remaining nodes of blueprint chapter `chap:first-inequality`
(`thm:herbrand-s-ideles`, `thm:idele-class-S-ses`, `thm:herbrand-idele-class`,
`thm:first-inequality`, `thm:first-inequality-corollaries`). Herbrand quotients use CFT_clean's
`groupCohomology.herbrandG` with `letI := IsCyclic.commGroup` (`rem:lean-conventions`, item 12).
Here `n_v = [L_w : K_v]` for the chosen place `w = IsGlobalField.Place.over L v`.

The `S`-unit sequence is the idèle class sequence `IdeleClassGroup.shortComplex` cut down to the
`S`-idèles: its maps are the diagonal embedding `L_Sˣ → J_{L,S}` and the restriction of the
quotient map `J_L → C_L`, and it is short exact as soon as `J_L = Lˣ J_{L,S}`, the hypothesis of
`IdeleClassGroup.sUnitsShortComplex_shortExact`; this holds for all `S` containing a finite `S₀`
(`IdeleGroup.exists_finset_mul_sIdelesOver_eq_top`, from
`IdeleGroup.exists_finset_mul_sIdeles_eq_top` for `L`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.1); the proof
  is not in NSW

## Tags

first inequality, Herbrand quotient, idèle class group, class field axiom
-/

@[expose] public noncomputable section

open CategoryTheory

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- **Herbrand quotient of the `S`-idèles**: for `L / K` cyclic and `S ⊇ S_∞` finite containing the
places ramified in `L`, `h(G, J_{L,S}) = ∏_{v ∈ S} n_v`. (Proof of NSW (8.1.1), not in NSW.) -/
-- blueprint: thm:herbrand-s-ideles
theorem IdeleGroup.herbrandG_sIdelesRep [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic Gal(L/K)] (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S) :
    letI := IsCyclic.commGroup (α := Gal(L/K))
    groupCohomology.HerbrandGDefined (IdeleGroup.sIdelesRep K L S) ∧
      groupCohomology.herbrandG (IdeleGroup.sIdelesRep K L S) =
        ∏ v ∈ S, (Module.finrank v.completion (Place.over L v).completion : ℚ) :=
  sorry

variable {K L} in
/-- An element `x ∈ Lˣ` is an `S_L`-unit iff its principal idèle is an `S`-idèle of `L`:
`L_Sˣ = Lˣ ∩ J_{L,S}`, where `S_L` is the set of places of `L` over the finite set `S` of places of
`K`. (NSW VIII §3: `𝒪_{K,S}ˣ`, here for `L` and the places over `S`; proof of NSW (8.1.1), not in
NSW.) Both sides are conditions at the places `w` of `L` with `w|_K ∉ S`
(`IdeleGroup.mem_sIdelesOver_iff`, `mem_sUnits`). At a finite place `w` the components of the
principal idèle of `x` and of its inverse are `x, x⁻¹ ∈ L ⊆ L_w`, which lie in `𝒪_w` iff they lie
in the valuation subring `w` (`FinitePlace.algebraMap_mem_integers_iff`); at an infinite place
`𝒪_w = L_w`, so there is no condition. The analogue of `IdeleGroup.unitEmbedding_mem_sIdeles_iff`
for the places over `S`. -/
-- blueprint: thm:idele-class-S-ses
theorem IdeleGroup.unitEmbedding_mem_sIdelesOver_iff [IsGlobalField L] [FiniteDimensional K L]
    {S : Finset (Place K)} {x : Lˣ} :
    IdeleGroup.unitEmbedding L x ∈ IdeleGroup.sIdelesOver K L S ↔
      x ∈ sUnits L {w : Place L | w.comap K ∈ S} := by
  simp only [IdeleGroup.mem_sIdelesOver_iff, mem_sUnits, Submonoid.mem_units_iff]
  refine ⟨fun h v hv ↦ ?_, ?_⟩
  · -- a finite place `v` of `L` not over `S`: the components of the principal idèle of `x` and of
    -- its inverse lie in `𝒪_v`
    exact ⟨(v.algebraMap_mem_integers_iff _).1 (h (.inl v) hv).1,
      (v.algebraMap_mem_integers_iff _).1 (h (.inl v) hv).2⟩
  · rintro h (v | w) hv
    · exact ⟨(v.algebraMap_mem_integers_iff _).2 (h v hv).1,
        (v.algebraMap_mem_integers_iff _).2 (h v hv).2⟩
    · -- an infinite place `w`: `𝒪_w = L_w` (`Place.integers (.inr w) = ⊤`), no condition
      exact ⟨trivial, trivial⟩

/-- The `S`-unit sequence `0 → L_Sˣ → J_{L,S} → C_L → 0` in `Rep ℤ Gal(L/K)`. (Proof of NSW (8.1.1),
not in NSW.)

The first map is the diagonal embedding of the `S_L`-units into the `S`-idèles of `L`
(`IdeleGroup.unitEmbedding_mem_sIdelesOver_iff`), equivariant because `σ` acts on `L_Sˣ` as on `Lˣ`
(`coe_toMul_sUnitsRep_ρ_apply`) and the Galois action on `J_L` extends that on `Lˣ`
(`IdeleGroup.smul_unitEmbedding`); the second is the restriction to `J_{L,S}` of the quotient map
`J_L → C_L`, equivariant by construction of the actions (`sIdelesOver.val_smul` and
`IdeleClassGroup.smul_mk` are `rfl`); their composite is trivial because a principal idèle has
trivial class. -/
-- blueprint: thm:idele-class-S-ses
def IdeleClassGroup.sUnitsShortComplex [IsGlobalField L] [FiniteDimensional K L]
    (S : Finset (Place K)) : ShortComplex (Rep ℤ Gal(L/K)) where
  X₁ := sUnitsRep K L S
  X₂ := IdeleGroup.sIdelesRep K L S
  X₃ := IdeleClassGroup.galRep K L
  f := Rep.ofHom
    { toLinearMap := (MonoidHom.codRestrict ((IdeleGroup.unitEmbedding L).comp
          (sUnits L {w : Place L | w.comap K ∈ S}).subtype)
        (IdeleGroup.sIdelesOver K L S) fun x ↦
          IdeleGroup.unitEmbedding_mem_sIdelesOver_iff.2 x.property).toAdditive.toIntLinearMap
      isIntertwining' := fun σ ↦ LinearMap.ext fun x ↦ congrArg Additive.ofMul <| Subtype.ext <|
        (congrArg (IdeleGroup.unitEmbedding L) (coe_toMul_sUnitsRep_ρ_apply σ x)).trans
          (IdeleGroup.smul_unitEmbedding σ _).symm }
  g := Rep.ofHom
    { toLinearMap := ((QuotientGroup.mk' (IdeleGroup.principalSubgroup L)).comp
        (IdeleGroup.sIdelesOver K L S).subtype).toAdditive.toIntLinearMap
      isIntertwining' := fun _ ↦ rfl }
  zero := by
    ext x
    exact (QuotientGroup.eq_one_iff _).2 ⟨_, rfl⟩

/-- If `S` is large enough that `J_L = Lˣ J_{L,S}`, the `S`-unit sequence is short exact
(`J_{L,S} ∩ Lˣ = L_Sˣ`). (Proof of NSW (8.1.1), not in NSW.)

Exactness at `J_{L,S}`: an `S`-idèle with trivial class is the principal idèle of some `x ∈ Lˣ`,
which is then an `S_L`-unit (`IdeleGroup.unitEmbedding_mem_sIdelesOver_iff`). The first map is
injective because `Lˣ → J_L` is (`IdeleGroup.unitEmbedding_injective`). The second is onto because
every idèle is `y z` with `y ∈ Lˣ` and `z ∈ J_{L,S}` (`Subgroup.mem_sup`), so that its class is that
of `z`. -/
-- blueprint: thm:idele-class-S-ses
theorem IdeleClassGroup.sUnitsShortComplex_shortExact [IsGlobalField L] [FiniteDimensional K L]
    (S : Finset (Place K))
    (hS : IdeleGroup.principalSubgroup L ⊔ IdeleGroup.sIdelesOver K L S = ⊤) :
    (IdeleClassGroup.sUnitsShortComplex K L S).ShortExact where
  exact := by
    apply (forget₂ (Rep ℤ Gal(L/K)) (ModuleCat ℤ)).reflects_exact_of_faithful
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    -- an `S`-idèle `x` with trivial class is the principal idèle of some `u ∈ Lˣ`
    have hx' : ((Additive.toMul x : IdeleGroup.sIdelesOver K L S) : IdeleGroup L) ∈
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup L)).ker := hx
    rw [QuotientGroup.ker_mk'] at hx'
    obtain ⟨u, hu⟩ := hx'
    -- and `u` is an `S_L`-unit, as its principal idèle `x` is an `S`-idèle
    have hu' : u ∈ sUnits L {w : Place L | w.comap K ∈ S} :=
      IdeleGroup.unitEmbedding_mem_sIdelesOver_iff.1 (hu ▸ (Additive.toMul x).property)
    exact ⟨Additive.ofMul ⟨u, hu'⟩, congrArg Additive.ofMul (Subtype.ext hu)⟩
  mono_f := (Rep.mono_iff_injective _).2 fun a b h ↦ by
    have h' : IdeleGroup.unitEmbedding L ((Additive.toMul a : sUnits L _) : Lˣ) =
        IdeleGroup.unitEmbedding L ((Additive.toMul b : sUnits L _) : Lˣ) :=
      congrArg (fun z ↦ ((Additive.toMul z : IdeleGroup.sIdelesOver K L S) : IdeleGroup L)) h
    exact Additive.toMul.injective (Subtype.ext (IdeleGroup.unitEmbedding_injective L h'))
  epi_g := (Rep.epi_iff_surjective _).2 fun y ↦ by
    -- `y` is the class of an idèle `a b` with `a ∈ Lˣ` and `b ∈ J_{L,S}`, i.e. the class of `b`
    obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective (Additive.toMul y)
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.1 (hS ▸ Subgroup.mem_top z)
    refine ⟨Additive.ofMul ⟨b, hb⟩, Additive.toMul.injective (Eq.trans ?_ hz)⟩
    have hab : (a * b)⁻¹ * b ∈ IdeleGroup.principalSubgroup L := by simpa [mul_assoc] using ha
    exact (QuotientGroup.eq.2 hab).symm

/-- For `S` large, `J_L = Lˣ J_{L,S}`: there is a finite set `S₀` of places of `K` such that
`J_L = Lˣ J_{L,S}` for every finite `S ⊇ S₀`, so that the `S`-unit sequence is short exact for these
`S` (`IdeleClassGroup.sUnitsShortComplex_shortExact`). (NSW VIII §3: "`Cl_S` is finite", for `L` and
the places over `S`; proof of NSW (8.1.1), not in NSW.) By
`IdeleGroup.exists_finset_mul_sIdeles_eq_top` for `L` there is a finite set `T₀` of places of `L`
with `J_L = Lˣ J_{L,T₀}`; take for `S₀` the restrictions to `K` of the places in `T₀`. For
`S ⊇ S₀`, a place of `L` not over `S` is not in `T₀`, so `J_{L,T₀} ≤ J_{L,S}`. -/
-- blueprint: thm:idele-class-S-ses
theorem IdeleGroup.exists_finset_mul_sIdelesOver_eq_top [IsGlobalField L] [FiniteDimensional K L] :
    ∃ S₀ : Finset (Place K), ∀ S : Finset (Place K), S₀ ⊆ S →
      IdeleGroup.principalSubgroup L ⊔ IdeleGroup.sIdelesOver K L S = ⊤ := by
  classical
  obtain ⟨T₀, -, -, hT₀⟩ := IdeleGroup.exists_finset_mul_sIdeles_eq_top L
  refine ⟨T₀.image (Place.comap K), fun S hS ↦ eq_top_iff.2 ?_⟩
  rw [← hT₀ T₀ subset_rfl]
  -- `J_{L,T₀} ≤ J_{L,S}`: a place `w` of `L` with `w|_K ∉ S` is not in `T₀`
  exact sup_le_sup_left (fun x hx ↦ IdeleGroup.mem_sIdelesOver_iff.2 fun w hw ↦
    (Submonoid.mem_units_iff _ _).2
      (IdeleGroup.mem_sIdeles.1 hx w fun h ↦ hw (hS (Finset.mem_image_of_mem _ h)))) _

/-- **Herbrand quotient of the idèle class group**: for `L / K` cyclic of degree `n`,
`h(G, C_L) = n`. (Proof of NSW (8.1.1), not in NSW.) -/
-- blueprint: thm:herbrand-idele-class
theorem IdeleClassGroup.herbrandG_eq_finrank [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    letI := IsCyclic.commGroup (α := Gal(L/K))
    groupCohomology.HerbrandGDefined (IdeleClassGroup.galRep K L) ∧
      groupCohomology.herbrandG (IdeleClassGroup.galRep K L) = Module.finrank K L :=
  sorry

/-- **The first inequality**: for `L / K` cyclic of degree `n`, `n ∣ #Ĥ⁰(G, C_L)`. (NSW (8.1.1),
`i = 0`, one inequality; proof not in NSW.) -/
-- blueprint: thm:first-inequality
theorem IdeleClassGroup.finrank_dvd_natCard_tateCohomology_zero [IsGlobalField K]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    Module.finrank K L ∣ Nat.card (tateCohomology (IdeleClassGroup.galRep K L) 0) :=
  sorry

/-- **The first inequality**, norm-index form: for `L / K` cyclic of degree `n`,
`[C_K : N_{L/K} C_L] ≥ n` (as `Ĥ⁰(G, C_L) = C_K / N_{L/K} C_L`). -/
-- blueprint: thm:first-inequality
theorem IdeleClassGroup.finrank_le_index_norm [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    Module.finrank K L ≤ (IdeleClassGroup.norm K L).range.index :=
  sorry

/-- For `L ≠ K` cyclic over `K`, `N_{L/K} C_L ≠ C_K`. (Used in NSW (8.1.15).) -/
-- blueprint: thm:first-inequality-corollaries
theorem IdeleClassGroup.range_norm_ne_top_of_isCyclic [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] (h : Module.finrank K L ≠ 1) :
    (IdeleClassGroup.norm K L).range ≠ ⊤ :=
  sorry

end IsGlobalField
