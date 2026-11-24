/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.FirstInequality.SUnitsHerbrand
public import GlobalClassFieldTheory.IdeleCohomology.BaseChange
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

* `IsGlobalField.IdeleGroup.herbrandG_sIdelesRep`: `h(G, J_{L,S}) = ∏_{v ∈ S} n_v`; on the way, for
  CFT_clean's Herbrand quotients, `groupCohomology.herbrandG_ne_zero_iff`: `h(G, A) ≠ 0` iff
  `h(G, A)` is defined, and `groupCohomology.herbrandG_eq_natCard_div_natCard`: `h(G, A)` computed
  with any `Fintype G` instance.
* `IsGlobalField.IdeleClassGroup.sUnitsShortComplex_shortExact`: the `S`-unit sequence is short
  exact if `J_L = Lˣ J_{L,S}`, which holds for `S` large
  (`IsGlobalField.IdeleGroup.exists_finset_mul_sIdelesOver_eq_top`); on the way
  `IsGlobalField.IdeleGroup.unitEmbedding_mem_sIdelesOver_iff`: `L_Sˣ = Lˣ ∩ J_{L,S}`.
* `IsGlobalField.IdeleClassGroup.herbrandG_eq_finrank`: `h(G, C_L) = n`.
* `IsGlobalField.IdeleClassGroup.finrank_dvd_natCard_tateCohomology_zero`,
  `IsGlobalField.IdeleClassGroup.finrank_le_index_norm`: the first inequality; on the way
  `IsGlobalField.IdeleClassGroup.natCard_tateCohomology_zero`: `#Ĥ⁰(G, C_L) = [C_K : N_{L/K} C_L]`
  for `L / K` finite Galois, and `IsGlobalField.IdeleClassGroup.map_norm_eq_prod_automorphisms`:
  `N_{L/K}` followed by `C_K → C_L` is the norm `x ↦ ∏_σ σ x` of the `G`-module `C_L`.
* `IsGlobalField.IdeleClassGroup.range_norm_ne_top_of_isCyclic`: `N_{L/K} C_L ≠ C_K` for `L / K`
  cyclic with `L ≠ K`.

## Implementation notes

This file formalises the remaining nodes of blueprint chapter `chap:first-inequality`
(`thm:herbrand-s-ideles`, `thm:idele-class-S-ses`, `thm:herbrand-idele-class`,
`thm:first-inequality`, `thm:first-inequality-corollaries`). Herbrand quotients use CFT_clean's
`groupCohomology.herbrandG` with `letI := IsCyclic.commGroup` (`rem:lean-conventions`, item 12).
Here `n_v = [L_w : K_v]` for the chosen place `w = IsGlobalField.Place.over L v`.

The Herbrand quotient of the `S`-idèles is read off the cohomology of the `S`-idèles
(`IdeleGroup.tateCohomologySIdelesIso`, `Ĥⁿ(G, J_{L,S}) ≅ ∏_{v ∈ S} Ĥⁿ(Gal(L_w/K_v), L_wˣ)`) in
degrees `0` and `-1`, through the orders of the Tate cohomology groups: the local groups
`Gal(L_w/K_v)` differ from place to place, so the product formula for Herbrand quotients of a family
of `G`-modules (`groupCohomology.herbrandG_pi`) does not apply, and the orders are multiplied
instead (`Nat.card_pi`; in `ℚ` the quotient of two products is the product of the quotients,
whatever the values). The local Herbrand quotients are the local degrees at every place
(`Place.herbrandG_units`), whose product is nonzero, which certifies that `h(G, J_{L,S})` is
defined (`groupCohomology.herbrandG_ne_zero_iff`). The cohomology of the `S`-idèles is stated with
Mathlib's `Fintype` instances on the Galois groups and `groupCohomology.herbrandG` with
`Fintype.ofFinite`; `groupCohomology.herbrandG_eq_natCard_div_natCard` bridges the two. The two
`groupCohomology` lemmas are Herbrand-quotient bookkeeping, candidates for CFT_clean's
`FiniteCyclic/HerbrandG.lean`.

The `S`-unit sequence is the idèle class sequence `IdeleClassGroup.shortComplex` cut down to the
`S`-idèles: its maps are the diagonal embedding `L_Sˣ → J_{L,S}` and the restriction of the
quotient map `J_L → C_L`, and it is short exact as soon as `J_L = Lˣ J_{L,S}`, the hypothesis of
`IdeleClassGroup.sUnitsShortComplex_shortExact`; this holds for all `S` containing a finite `S₀`
(`IdeleGroup.exists_finset_mul_sIdelesOver_eq_top`, from
`IdeleGroup.exists_finset_mul_sIdeles_eq_top` for `L`).

The Herbrand quotient of `C_L` is computed on the `S`-unit sequence for one explicit finite `S`:
a place of `K` (to make `S` nonempty, as the `S`-unit lattice needs), a set `S₀` with
`J_L = Lˣ J_{L,S}` for `S ⊇ S₀`, the archimedean places and the places ramified in `L` (the
hypotheses of the two Herbrand quotients). The Herbrand quotients of `L_Sˣ` and `J_{L,S}` are
defined, so CFT_clean's `groupCohomology.herbrandG_mul` (two of three) makes `h(G, C_L)` defined and
multiplicative, and `h(G, C_L) = n` is cancellation in `ℚ` by the nonzero `∏_{v ∈ S} n_v`.

The first inequality is read off `#Ĥ⁰(G, C_L) / #Ĥ⁻¹(G, C_L) = h(G, C_L) = n`
(`groupCohomology.herbrandG_eq_natCard_div_natCard`): the quotient is nonzero, so are both orders,
and `#Ĥ⁰(G, C_L) = n · #Ĥ⁻¹(G, C_L)`. For the norm-index form, `#Ĥ⁰(G, C_L)` is identified
with `[C_K : N_{L/K} C_L]` for every finite Galois `L / K`
(`IdeleClassGroup.natCard_tateCohomology_zero`) through CFT_clean's `Ĥ⁰(G, A) ≅ A^G / N_G A`
(`TateCohomology.tateCohomologyIsoNormQuotient`, `TateCohomology.cokernelTateToNorm0`) and the
isomorphism `C_L^G ≅ C_K` (`IdeleClassGroup.galRepInvariantsEquiv`), which carries `N_G C_L` onto
`N_{L/K} C_L` because `N_G = ∏_σ σ` is `N_{L/K}` followed by `C_K → C_L`
(`IdeleClassGroup.map_norm_eq_prod_automorphisms`, the case `K' = L` of the corestriction formula
`IdeleClassGroup.norm_map_eq_prod_smul` of `GlobalClassFieldTheory.IdeleCohomology.BaseChange`).
The Tate cohomology groups of the statements use Mathlib's `Fintype` instance on `Gal(L/K)`,
CFT_clean's Tate API `Fintype.ofFinite`; the two are equal (`Fintype` is a subsingleton), which
`groupCohomology.herbrandG_eq_natCard_div_natCard` and a rewrite by `Subsingleton.elim` bridge.
The corollary `IdeleClassGroup.range_norm_ne_top_of_isCyclic` is the norm-index form read at
index `1` (`Subgroup.index_eq_one`): `C_K` itself has index `1 < [L : K]` for `L ≠ K`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.1); the proof
  is not in NSW; Chapter I §2 (`Ĥ⁰(G, A) = A^G / N_G A`) and Chapter VIII §1 (`C_L^G = C_K`)

## Tags

first inequality, Herbrand quotient, idèle class group, class field axiom
-/

@[expose] public noncomputable section

open CategoryTheory

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- **A Herbrand quotient is nonzero iff it is defined**: `h(G, A) = #Ĥ⁰(G, A) / #Ĥ⁻¹(G, A)` is
`0` as soon as one of the two Tate cohomology groups is infinite (`Nat.card` of an infinite type is
`0`, and `x / 0 = 0` in `ℚ`), while a finite Tate cohomology group has positive order, as it is
nonempty. So the value `h(G, A) ≠ 0` certifies that `h(G, A)` is defined. (Not in NSW; bookkeeping
for CFT_clean's `groupCohomology.herbrandG`.) -/
-- blueprint: thm:herbrand-s-ideles
theorem _root_.groupCohomology.herbrandG_ne_zero_iff {G : Type} [CommGroup G] [Finite G]
    (A : Rep ℤ G) : groupCohomology.herbrandG A ≠ 0 ↔ groupCohomology.HerbrandGDefined A := by
  rw [groupCohomology.herbrandG, div_ne_zero_iff, Nat.cast_ne_zero, Nat.cast_ne_zero,
    Nat.card_ne_zero, Nat.card_ne_zero]
  exact ⟨fun h ↦ ⟨h.1.2, h.2.2⟩, fun h ↦ ⟨⟨⟨0⟩, h.1⟩, ⟨⟨0⟩, h.2⟩⟩⟩

/-- **The Herbrand quotient computed with any `Fintype` instance**:
`h(G, A) = #Ĥ⁰(G, A) / #Ĥ⁻¹(G, A)` for the Tate cohomology groups of the given `Fintype G`
instance. CFT_clean's `groupCohomology.herbrandG` binds `Fintype` through `Fintype.ofFinite`, and
`Fintype G` is a subsingleton. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:herbrand-s-ideles
theorem _root_.groupCohomology.herbrandG_eq_natCard_div_natCard {G : Type} [CommGroup G]
    [Fintype G] (A : Rep ℤ G) : groupCohomology.herbrandG A =
      (Nat.card (tateCohomology A 0) : ℚ) / Nat.card (tateCohomology A (-1)) := by
  rw [groupCohomology.herbrandG, Subsingleton.elim (Fintype.ofFinite G) ‹_›]

/-- **Herbrand quotient of the `S`-idèles**: for `L / K` cyclic and `S ⊇ S_∞` finite containing the
places ramified in `L`, `h(G, J_{L,S}) = ∏_{v ∈ S} n_v`. (Proof of NSW (8.1.1), not in NSW.)

By the cohomology of the `S`-idèles in degrees `0` and `-1` (`tateCohomologySIdelesIso`),
`Ĥⁿ(G, J_{L,S}) ≅ ∏_{v ∈ S} Ĥⁿ(Gal(L_w/K_v), L_wˣ)`, so the orders of the Tate cohomology groups of
`J_{L,S}` are the products of the local orders, and
`h(G, J_{L,S}) = ∏_{v ∈ S} h(Gal(L_w/K_v), L_wˣ)` (the quotient of the products is the product of
the quotients). Each local group `Gal(L_w/K_v)` is cyclic, as restriction embeds it in `G`
(`Place.restrictGal_injective`), and `h(Gal(L_w/K_v), L_wˣ) = n_v` at every place
(`Place.herbrandG_units`). The product of the `n_v` is nonzero, so `h(G, J_{L,S})` is defined
(`groupCohomology.herbrandG_ne_zero_iff`). -/
-- blueprint: thm:herbrand-s-ideles
theorem IdeleGroup.herbrandG_sIdelesRep [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic Gal(L/K)] (S : Finset (Place K)) (hS₁ : infinitePlaces K ⊆ S)
    (hS₂ : ∀ v : FinitePlace K, ¬ v.IsUnramifiedIn L → Sum.inl v ∈ S) :
    letI := IsCyclic.commGroup (α := Gal(L/K))
    groupCohomology.HerbrandGDefined (IdeleGroup.sIdelesRep K L S) ∧
      groupCohomology.herbrandG (IdeleGroup.sIdelesRep K L S) =
        ∏ v ∈ S, (Module.finrank v.completion (Place.over L v).completion : ℚ) := by
  let := IsCyclic.commGroup (α := Gal(L/K))
  -- `Gal(L_w/K_v)` is cyclic: restriction embeds it in the cyclic group `Gal(L/K)`
  have hcyc (v : Place K) : IsCyclic Gal((Place.over L v).completion/v.completion) :=
    isCyclic_of_injective _ (Place.restrictGal_injective v (Place.over L v))
  -- `#Ĥⁿ(G, J_{L,S}) = #∏_{v ∈ S} Ĥⁿ(Gal(L_w/K_v), L_wˣ)` (`tateCohomologySIdelesIso`)
  have hcard (n : ℤ) := Nat.card_congr (IdeleGroup.tateCohomologySIdelesIso K L S hS₁ hS₂ n ≪≫
    ModuleCat.piIsoPi _).toLinearEquiv.toEquiv
  have h : groupCohomology.herbrandG (IdeleGroup.sIdelesRep K L S) =
      ∏ v ∈ S, (Module.finrank v.completion (Place.over L v).completion : ℚ) := by
    rw [groupCohomology.herbrandG_eq_natCard_div_natCard, hcard 0, hcard (-1), Nat.card_pi,
      Nat.card_pi, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib,
      ← Finset.prod_coe_sort S]
    -- the factor at `v ∈ S` is `h(Gal(L_w/K_v), L_wˣ) = n_v`
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    let := IsCyclic.commGroup
      (α := Gal((Place.over L (v : Place K)).completion/(v : Place K).completion))
    exact (groupCohomology.herbrandG_eq_natCard_div_natCard _).symm.trans
      (Place.herbrandG_units (v : Place K) (Place.over L (v : Place K)))
  -- `∏_{v ∈ S} n_v ≠ 0`, so `h(G, J_{L,S})` is defined
  refine ⟨(groupCohomology.herbrandG_ne_zero_iff _).1 ?_, h⟩
  rw [h]
  exact Finset.prod_ne_zero_iff.2 fun v _ ↦ Nat.cast_ne_zero.2 Module.finrank_pos.ne'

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
`h(G, C_L) = n` (in particular `h(G, C_L)` is defined). (Proof of NSW (8.1.1), not in NSW.)

Take a finite set `S` of places of `K` containing a place `v₀` (a global field has one,
`Place.instNonempty`), a finite set `S₀` with `J_L = Lˣ J_{L,S}` for all `S ⊇ S₀`
(`IdeleGroup.exists_finset_mul_sIdelesOver_eq_top`), the archimedean places (finitely many,
`finite_infinitePlace`) and the places ramified in `L` (finitely many,
`FinitePlace.finite_setOf_not_isUnramifiedIn`). Then `0 → L_Sˣ → J_{L,S} → C_L → 0` is short
exact (`IdeleClassGroup.sUnitsShortComplex_shortExact`), `h(G, J_{L,S}) = ∏_{v ∈ S} n_v`
(`IdeleGroup.herbrandG_sIdelesRep`) and `h(G, L_Sˣ) = (∏_{v ∈ S} n_v) / n`
(`herbrandG_sUnitsRep`), both defined. So `h(G, C_L)` is defined and
`∏_{v ∈ S} n_v = (∏_{v ∈ S} n_v) / n · h(G, C_L)` (CFT_clean's `groupCohomology.herbrandG_mul`),
whence `h(G, C_L) = n`, as `∏_{v ∈ S} n_v ≠ 0`. -/
-- blueprint: thm:herbrand-idele-class
theorem IdeleClassGroup.herbrandG_eq_finrank [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    letI := IsCyclic.commGroup (α := Gal(L/K))
    groupCohomology.HerbrandGDefined (IdeleClassGroup.galRep K L) ∧
      groupCohomology.herbrandG (IdeleClassGroup.galRep K L) = Module.finrank K L := by
  let := IsCyclic.commGroup (α := Gal(L/K))
  -- `S = {v₀} ∪ S₀ ∪ S_∞ ∪ Ram(L/K)`: `S ≠ ∅`, `J_L = Lˣ J_{L,S}`, and `S` contains the
  -- archimedean and the ramified places
  obtain ⟨v₀⟩ := Place.instNonempty K
  obtain ⟨S₀, hS₀⟩ := IdeleGroup.exists_finset_mul_sIdelesOver_eq_top K L
  have := finite_infinitePlace K
  have hSfin : ({v₀} ∪ ↑S₀ ∪ infinitePlaces K ∪
      Sum.inl '' {v : FinitePlace K | ¬ v.IsUnramifiedIn L} : Set (Place K)).Finite :=
    (((Set.finite_singleton v₀).union S₀.finite_toSet).union (Set.finite_range _)).union
      ((FinitePlace.finite_setOf_not_isUnramifiedIn K).image _)
  set S := hSfin.toFinset
  have hS₀S : S₀ ⊆ S := fun v hv ↦ hSfin.mem_toFinset.2
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ hv)))
  have hS₁ : infinitePlaces K ⊆ S := fun v hv ↦ hSfin.mem_toFinset.2
    (Set.mem_union_left _ (Set.mem_union_right _ hv))
  have hS₂ (v : FinitePlace K) (hv : ¬ v.IsUnramifiedIn L) : Sum.inl v ∈ S :=
    hSfin.mem_toFinset.2 (Set.mem_union_right _ (Set.mem_image_of_mem _ hv))
  have hS₃ : S.Nonempty := ⟨v₀, hSfin.mem_toFinset.2
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ rfl)))⟩
  -- `h(G, J_{L,S}) = ∏_{v ∈ S} n_v` and `h(G, L_Sˣ) = (∏_{v ∈ S} n_v) / n`, both defined
  obtain ⟨hJ, hJS⟩ := IdeleGroup.herbrandG_sIdelesRep K L S hS₁ hS₂
  obtain ⟨hU, hUS⟩ := herbrandG_sUnitsRep K L S hS₁ hS₃
  -- `h` is multiplicative on the short exact sequence `0 → L_Sˣ → J_{L,S} → C_L → 0`
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  obtain ⟨-, -, hC, hmul⟩ := groupCohomology.herbrandG_mul (groupCohomology.chi0 σ hσ) σ hσ
    (groupCohomology.span_chi0 σ hσ)
    (IdeleClassGroup.sUnitsShortComplex_shortExact K L S (hS₀ S hS₀S)) (Or.inl ⟨hU, hJ⟩)
  refine ⟨hC, ?_⟩
  have hmul' : groupCohomology.herbrandG (IdeleGroup.sIdelesRep K L S) =
      groupCohomology.herbrandG (sUnitsRep K L S) *
        groupCohomology.herbrandG (IdeleClassGroup.galRep K L) := hmul
  -- `∏_{v ∈ S} n_v = (∏_{v ∈ S} n_v) / n · h(G, C_L)` with `∏_{v ∈ S} n_v ≠ 0` and `n ≠ 0`
  have hP : ∏ v ∈ S, (Module.finrank v.completion (Place.over L v).completion : ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ ↦ Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [hJS, hUS, div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]
    at hmul'
  exact (mul_left_cancel₀ hP hmul').symm

/-- **The first inequality**: for `L / K` cyclic of degree `n`, `n ∣ #Ĥ⁰(G, C_L)`. (NSW (8.1.1),
`i = 0`, one inequality; proof not in NSW.)

By `IdeleClassGroup.herbrandG_eq_finrank`, `#Ĥ⁰(G, C_L) / #Ĥ⁻¹(G, C_L) = h(G, C_L) = n` in `ℚ`
(`groupCohomology.herbrandG_eq_natCard_div_natCard`). This quotient is nonzero, so its denominator
`#Ĥ⁻¹(G, C_L)` is nonzero, and `#Ĥ⁰(G, C_L) = n · #Ĥ⁻¹(G, C_L)`. -/
-- blueprint: thm:first-inequality
theorem IdeleClassGroup.finrank_dvd_natCard_tateCohomology_zero [IsGlobalField K]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    Module.finrank K L ∣ Nat.card (tateCohomology (IdeleClassGroup.galRep K L) 0) := by
  let := IsCyclic.commGroup (α := Gal(L/K))
  -- `#Ĥ⁰(G, C_L) / #Ĥ⁻¹(G, C_L) = h(G, C_L) = n`
  have h : (Nat.card (tateCohomology (IdeleClassGroup.galRep K L) 0) : ℚ) /
      Nat.card (tateCohomology (IdeleClassGroup.galRep K L) (-1)) = Module.finrank K L :=
    (groupCohomology.herbrandG_eq_natCard_div_natCard _).symm.trans
      (IdeleClassGroup.herbrandG_eq_finrank K L).2
  -- `n ≠ 0`, so `#Ĥ⁻¹(G, C_L) ≠ 0`
  have h1 := (div_ne_zero_iff.1 (h.trans_ne (Nat.cast_ne_zero.2 Module.finrank_pos.ne'))).2
  rw [div_eq_iff h1] at h
  exact ⟨Nat.card (tateCohomology (IdeleClassGroup.galRep K L) (-1)), by exact_mod_cast h⟩

/-- **The norm is the product of the automorphisms on idèle classes**: for `L / K` finite Galois,
`N_{L/K} : C_L → C_K` followed by the transition map `C_K → C_L` is `x ↦ ∏_{σ ∈ Gal(L/K)} σ x`,
the norm `N_G` of the `Gal(L/K)`-module `C_L`. (NSW VIII §1; the idèle-class analogue of Mathlib's
`Algebra.norm_eq_prod_automorphisms`.)

This is the corestriction formula `IdeleClassGroup.norm_map_eq_prod_smul` for `K' = L`: the group
`Gal(L/L)` is trivial, so the whole of `Gal(L/K)` is a left transversal of its image
(`Subgroup.isComplement_univ_left`), and the transition map `C_L → C_L` is the identity, as it is
idempotent (`IdeleClassGroup.map_comp`) and injective (`IdeleClassGroup.map_injective`). -/
-- blueprint: thm:first-inequality
theorem IdeleClassGroup.map_norm_eq_prod_automorphisms [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [Fintype Gal(L/K)] (x : IdeleClassGroup L) :
    IdeleClassGroup.map K L (IdeleClassGroup.norm K L x) = ∏ σ : Gal(L/K), σ • x := by
  -- `Gal(L/K)` is a left transversal of the trivial subgroup `Gal(L/L)`
  have hT : Subgroup.IsComplement ((Finset.univ : Finset Gal(L/K)) : Set Gal(L/K))
      (AlgEquiv.restrictScalarsHom K : Gal(L/L) →* Gal(L/K)).range := by
    rw [Finset.coe_univ, Subgroup.isComplement_univ_left]
    exact ⟨1, Set.ext fun σ ↦ ⟨fun ⟨τ, hτ⟩ ↦ by
      rw [Set.mem_singleton_iff, ← hτ, Subsingleton.elim τ 1, map_one], fun h ↦ ⟨1, by
        rw [Set.mem_singleton_iff] at h; rw [h, map_one]⟩⟩⟩
  rw [IdeleClassGroup.norm_map_eq_prod_smul K L L Finset.univ hT x]
  -- the transition map `C_L → C_L` is the identity
  refine Finset.prod_congr rfl fun σ _ ↦ congrArg (σ • ·) ?_
  exact IdeleClassGroup.map_injective L L
    (DFunLike.congr_fun (IdeleClassGroup.map_comp L L) x)

/-- **The order of `Ĥ⁰` of the idèle class group is the norm index**: for `L / K` finite Galois
with group `G`, `#Ĥ⁰(G, C_L) = [C_K : N_{L/K} C_L]`, as
`Ĥ⁰(G, C_L) = C_L^G / N_G C_L = C_K / N_{L/K} C_L`. (NSW I §2: `Ĥ⁰(G, A) = A^G / N_G A`;
NSW VIII §1: `C_L^G = C_K`.)

CFT_clean's identification `Ĥ⁰(G, A) ≅ A^G / N_G A` (`TateCohomology.tateCohomologyIsoNormQuotient`
and `TateCohomology.cokernelTateToNorm0`: the cokernel of the norm `A_G → A^G`) reduces the claim to
the index of the norms in the invariants. The isomorphism `C_L^G ≅ C_K`
(`IdeleClassGroup.galRepInvariantsEquiv`, inverse to the transition map `C_K → C_L`) carries
`N_G C_L` onto `N_{L/K} C_L`, because `N_G x = ∏_σ σ x` is the image of `N_{L/K} x` in `C_L`
(`IdeleClassGroup.map_norm_eq_prod_automorphisms`), and an isomorphism preserves indices
(`AddSubgroup.index_map_equiv`). -/
-- blueprint: thm:first-inequality
theorem IdeleClassGroup.natCard_tateCohomology_zero [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] :
    Nat.card (tateCohomology (IdeleClassGroup.galRep K L) 0) =
      (IdeleClassGroup.norm K L).range.index := by
  -- CFT_clean's Tate API binds `Fintype` through `Fintype.ofFinite`
  let : Fintype Gal(L/K) := Fintype.ofFinite _
  -- the norm `N_G = ∑_σ σ` of `C_L` is `N_{L/K}` followed by `C_K → C_L`
  have hN (a : Additive (IdeleClassGroup L)) : (IdeleClassGroup.galRep K L).ρ.norm a =
      Additive.ofMul (IdeleClassGroup.map K L (IdeleClassGroup.norm K L (Additive.toMul a))) := by
    apply Additive.toMul.injective
    rw [IdeleClassGroup.map_norm_eq_prod_automorphisms]
    exact Representation.norm_ofMulDistribMulAction_eq a
  -- so `C_L^G ≅ C_K` maps the norm `N_G a ∈ C_L^G` to `N_{L/K} a`
  have he (a : Additive (IdeleClassGroup L)) : IdeleClassGroup.galRepInvariantsEquiv K L
      ((TateCohomology.normCoinvariantsToInvariants (IdeleClassGroup.galRep K L)).hom
        (((Rep.coinvariantsMk ℤ Gal(L/K)).app (IdeleClassGroup.galRep K L)).hom a)) =
      Additive.ofMul (IdeleClassGroup.norm K L (Additive.toMul a)) := by
    rw [← AddEquiv.eq_symm_apply]
    exact Subtype.ext ((TateCohomology.normCoinvariantsToInvariants_coinvariantsMk
      (IdeleClassGroup.galRep K L) a).trans (hN a))
  have hmk := (ModuleCat.epi_iff_surjective
    ((Rep.coinvariantsMk ℤ Gal(L/K)).app (IdeleClassGroup.galRep K L))).1 inferInstance
  -- hence `C_L^G ≅ C_K` maps `N_G C_L` onto `N_{L/K} C_L`
  have hmap : (LinearMap.range (TateCohomology.normCoinvariantsToInvariants
      (IdeleClassGroup.galRep K L)).hom).toAddSubgroup.map
        (IdeleClassGroup.galRepInvariantsEquiv K L : _ →+ _) =
      Subgroup.toAddSubgroup (IdeleClassGroup.norm K L).range := by
    ext y
    rw [AddSubgroup.mem_map, Additive.mem_toAddSubgroup, MonoidHom.mem_range]
    constructor
    · rintro ⟨z, ⟨c, rfl⟩, rfl⟩
      obtain ⟨a, rfl⟩ := hmk c
      exact ⟨Additive.toMul a, (congrArg Additive.toMul (he a)).symm⟩
    · rintro ⟨c, hc⟩
      exact ⟨_, ⟨_, rfl⟩, (he (Additive.ofMul c)).trans (congrArg Additive.ofMul hc)⟩
  -- `Ĥ⁰(G, C_L) ≅ C_L^G / N_G C_L` (CFT_clean), and `[C_L^G : N_G C_L] = [C_K : N_{L/K} C_L]`
  rw [Subsingleton.elim (AlgEquiv.fintype K L) (Fintype.ofFinite _),
    Nat.card_congr (TateCohomology.tateCohomologyIsoNormQuotient _ ≪≫
      TateCohomology.cokernelTateToNorm0 _ ≪≫
      ModuleCat.cokernelIsoRangeQuotient _).toLinearEquiv.toEquiv,
    ← Subgroup.index_toAddSubgroup, ← hmap, AddSubgroup.index_map_equiv]
  rfl

/-- **The first inequality**, norm-index form: for `L / K` cyclic of degree `n`,
`[C_K : N_{L/K} C_L] ≥ n` (as `Ĥ⁰(G, C_L) = C_K / N_{L/K} C_L`).

`[C_K : N_{L/K} C_L] = #Ĥ⁰(G, C_L)` (`IdeleClassGroup.natCard_tateCohomology_zero`), which `n`
divides (`IdeleClassGroup.finrank_dvd_natCard_tateCohomology_zero`) and which is nonzero, as
`#Ĥ⁰(G, C_L) / #Ĥ⁻¹(G, C_L) = h(G, C_L) = n ≠ 0` (`IdeleClassGroup.herbrandG_eq_finrank`). -/
-- blueprint: thm:first-inequality
theorem IdeleClassGroup.finrank_le_index_norm [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    Module.finrank K L ≤ (IdeleClassGroup.norm K L).range.index := by
  let := IsCyclic.commGroup (α := Gal(L/K))
  -- `#Ĥ⁰(G, C_L) / #Ĥ⁻¹(G, C_L) = h(G, C_L) = n ≠ 0`, so `#Ĥ⁰(G, C_L) ≠ 0`
  have h : (Nat.card (tateCohomology (IdeleClassGroup.galRep K L) 0) : ℚ) /
      Nat.card (tateCohomology (IdeleClassGroup.galRep K L) (-1)) ≠ 0 :=
    ((groupCohomology.herbrandG_eq_natCard_div_natCard _).symm.trans
      (IdeleClassGroup.herbrandG_eq_finrank K L).2).trans_ne
        (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
  rw [← IdeleClassGroup.natCard_tateCohomology_zero]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 (div_ne_zero_iff.1 h).1))
    (IdeleClassGroup.finrank_dvd_natCard_tateCohomology_zero K L)

/-- For `L ≠ K` cyclic over `K`, `N_{L/K} C_L ≠ C_K`. (Used in NSW (8.1.15), whose proof needs
only the first inequality.)

If `N_{L/K} C_L = C_K`, its index is `1` (`Subgroup.index_eq_one`), and the first inequality
`[C_K : N_{L/K} C_L] ≥ [L : K]` (`IdeleClassGroup.finrank_le_index_norm`) gives `[L : K] ≤ 1`; as
`[L : K] ≥ 1` (`Module.finrank_pos`), `[L : K] = 1`, i.e. `L = K`. -/
-- blueprint: thm:first-inequality-corollaries
theorem IdeleClassGroup.range_norm_ne_top_of_isCyclic [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] (h : Module.finrank K L ≠ 1) :
    (IdeleClassGroup.norm K L).range ≠ ⊤ :=
  -- `N_{L/K} C_L = C_K` would give `1 ≤ [L : K] ≤ [C_K : N_{L/K} C_L] = 1`
  fun htop ↦ h (le_antisymm ((IdeleClassGroup.finrank_le_index_norm K L).trans_eq
    (Subgroup.index_eq_one.2 htop)) Module.finrank_pos)

end IsGlobalField
