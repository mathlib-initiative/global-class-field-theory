/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.SecondInequality.Basic

/-!
# `H¹(G, C_L) = 0`

For a finite Galois extension `L / K` of global fields, `H¹(Gal(L/K), C_L) = 0` (NSW (8.1.12)): the
cyclic case is the class field axiom; for `p`-groups induct through a cyclic subextension of degree
`p` with inflation–restriction and `C_L^N = C_{L^N}`; in general restriction to the Sylow subgroups
is injective. The identification of the invariants `C_L^N` with the idèle class group of the fixed
field, equivariantly, is the bridge needed for the cyclic layers of
`groupCohomology.natCard_H2_dvd_of_cyclic_layers`.

## Main definitions

* `IsGlobalField.IdeleClassGroup.quotientToInvariantsIso`: `(C_L|_H)^N ≅ C_{L^N}` over
  `H/N ≅ Gal(L^N/L^H)`.
* `IsGlobalField.IdeleClassGroup.fixedFieldToInvariants`: the transition map `C_{L^N} → C_L` into
  the `N`-invariants, the inverse of `quotientToInvariantsIso`.

## Main statements

* `IsGlobalField.IdeleClassGroup.fixedFieldToInvariants_bijective`: `C_{L^N} = C_L^N`.
* `IsGlobalField.IdeleClassGroup.quotientToInvariantsIso_inv_hom_apply`,
  `IsGlobalField.IdeleClassGroup.map_quotientToInvariantsIso_hom_apply`: the bridge is the inverse
  of the transition map.
* `groupCohomology.isZero_H1_of_cyclic_layers` (with its `p`-group case
  `groupCohomology.isZero_H1_of_isPGroup_of_cyclic_layers`): `H¹(G, A) = 0` for a finite group `G`
  if `H¹(H/N, A^N) = 0` for all subgroups `N ⊴ H ≤ G` with `H/N` cyclic.
* `IsGalois.exists_mulEquiv_quotient_subgroupOf`: for subgroups `N ⊴ H ≤ Gal(L/K)`, `L^N / L^H` is
  Galois, with group `H/N` by restriction.
* `IsGlobalField.IdeleClassGroup.isZero_groupCohomology_one_quotientToInvariants_of_isCyclic`: the
  cyclic layers `H¹(H/N, C_L^N)` vanish.
* `IsGlobalField.IdeleClassGroup.isZero_groupCohomology_one`: `H¹(G, C_L) = 0`.

## Implementation notes

This file formalises the nodes `thm:idele-class-quotient-invariants` and
`thm:h1-idele-class-trivial` of blueprint chapter `chap:h1-h2`. The bridge is stated for any group
isomorphism `e : H/N ≃* Gal(L^N/L^H)` compatible with restriction (there is exactly one), with the
algebra `L^H → L^N` given by the inclusion of fixed fields (as local-cft's
`SeparableClosure.fixedFieldAlgebra`); it is the analogue of local-cft's
`LocalField.natCard_H2_quotientToInvariants_units_of_isCyclic` (`rem:lean-conventions`, D).

The bridge is built explicitly, by the pattern "forward map as data, bijectivity as `Prop`s,
`LinearEquiv.ofBijective`": its inverse is the transition map `C_{L^N} → C_L`
(`IdeleClassGroup.fixedFieldToInvariants`, a `LinearMap.codRestrict` of `IdeleClassGroup.map`),
which lands in the `N`-invariants and is a bijection onto them by `thm:idele-class-invariants` for
`L / L^N` (`IdeleClassGroup.map_injective_of_isGalois`,
`IdeleClassGroup.exists_map_eq_of_forall_smul_eq`), once the action of `Gal(L/L^N)` on `C_L` is
identified with that of `N = Gal(L/L^N) ≤ Gal(L/K)` (`IdeleClassGroup.restrictScalars_smul` of
`thm:idele-class-base-change`, and Mathlib's Galois correspondence
`IntermediateField.fixingSubgroup_fixedField`). Its `H/N`-equivariance is the equivariance of the
transition maps along compatible automorphisms, `IsGlobalField.IdeleClassGroup.smul_map_eq_map_smul`
of `def:idele-class-transition` (in `GlobalClassFieldTheory.IdeleCohomology.GaloisAction`, with the
adèle and idèle forms and the two place-level lemmas behind them, all first proved in this file for
this node), of which that node's `IsGlobalField.IdeleClassGroup.map_smul` is the case `τ = σ|_F`.

The vanishing of `H¹` is proved in two steps. The abstract step,
`groupCohomology.isZero_H1_of_cyclic_layers`, is the degree-`1` analogue of local-cft's
`groupCohomology.natCard_H2_dvd_of_cyclic_layers`, with the same hypothesis on the cyclic layers:
`H¹` vanishes on the `p`-subgroups by induction on the order, through a normal subgroup of index
`p` and Mathlib's inflation–restriction sequence (`groupCohomology.H1InfRes_exact`), and on `G` by
CFT_clean's Sylow criterion `TateCohomology.isZero_tateCohomology_of_sylow_vanish` in degree `1`,
with `Ĥ¹ = H¹` (Mathlib's `TateCohomology.isoGroupCohomology`). The arithmetic step identifies a
cyclic layer `H¹(H/N, C_L^N)` with `H¹(Gal(L^N/L^H), C_{L^N})` along the bridge and the
restriction isomorphism `H/N ≃* Gal(L^N/L^H)` (`IsGalois.exists_mulEquiv_quotient_subgroupOf`, the
relative form of Mathlib's `IsGalois.normalAutEquivQuotient`), and the latter group vanishes by the
class field axiom (`IdeleClassGroup.isZero_groupCohomology_one_of_isCyclic`). This is the
blueprint's route, except that the induction runs over the subgroups of the one group `Gal(L/K)`
(a `p`-subgroup `P` and a normal subgroup of index `p` of it) rather than over subextensions with
a changing base field: the bridge for arbitrary `N ⊴ H ≤ Gal(L/K)` makes the change of base
unnecessary.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1,
  (8.1.12); Chapter I §6, (1.6.7) (inflation–restriction), (1.6.10) (restriction to a Sylow
  subgroup)

## Tags

idèle class group, first cohomology, inflation–restriction, Sylow subgroups, invariants,
transition map
-/

@[expose] public noncomputable section

open CategoryTheory

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The transition map `C_{L^N} → C_L` (`IdeleClassGroup.map`), as a map into the `N`-invariants of
the `H`-module `C_L`, the carrier of
`(Rep.res H.subtype (IdeleClassGroup.galRep K L)).quotientToInvariants (N.subgroupOf H)`: the
elements of `N` fix `L^N` pointwise, so they fix the image of `C_{L^N}`
(`IdeleClassGroup.smul_map_eq_map_smul` with `τ = 1`). Pinned by `fixedFieldToInvariants_apply`
(`rfl`); bijective for `N ≤ H` (`fixedFieldToInvariants_bijective`). (NSW VIII §1:
`C_K ⊆ C^{G_K}`.) -/
-- blueprint: thm:idele-class-quotient-invariants
def IdeleClassGroup.fixedFieldToInvariants [IsGlobalField L] [FiniteDimensional K L]
    (H N : Subgroup Gal(L/K)) [IsGlobalField (IntermediateField.fixedField N)] :
    Additive (IdeleClassGroup (IntermediateField.fixedField N)) →ₗ[ℤ]
      Representation.invariants ((Rep.res H.subtype (IdeleClassGroup.galRep K L)).ρ.comp
        (N.subgroupOf H).subtype) :=
  LinearMap.codRestrict _
    (IdeleClassGroup.map (IntermediateField.fixedField N) L).toAdditive.toIntLinearMap
    fun y g => congrArg Additive.ofMul <|
      (IdeleClassGroup.smul_map_eq_map_smul (τ := (1 : Gal(IntermediateField.fixedField N /
        IntermediateField.fixedField N))) (fun x => (IntermediateField.mem_fixedField_iff N _).1
          x.property _ (Subgroup.mem_subgroupOf.1 g.property)) y.toMul).trans
        (congrArg _ (one_smul _ _))

/-- `IdeleClassGroup.fixedFieldToInvariants` is the transition map `C_{L^N} → C_L`. -/
-- blueprint: thm:idele-class-quotient-invariants
theorem IdeleClassGroup.fixedFieldToInvariants_apply [IsGlobalField L] [FiniteDimensional K L]
    (H N : Subgroup Gal(L/K)) [IsGlobalField (IntermediateField.fixedField N)]
    (y : Additive (IdeleClassGroup (IntermediateField.fixedField N))) :
    (IdeleClassGroup.fixedFieldToInvariants K L H N y).val =
      Additive.ofMul (IdeleClassGroup.map (IntermediateField.fixedField N) L y.toMul) :=
  rfl

/-- For `N ≤ H`, the transition map `C_{L^N} → C_L` is a bijection onto the `N`-invariants:
Theorem `thm:idele-class-invariants` for the Galois extension `L / L^N`. It is injective
(`IdeleClassGroup.map_injective_of_isGalois`); an `N`-invariant class `c` is
`Gal(L/L^N)`-invariant, because `τ ∈ Gal(L/L^N)` acts on `C_L` as its image in `Gal(L/K)`
(`IdeleClassGroup.restrictScalars_smul`), which fixes `L^N`, hence lies in `Gal(L/L^N) = N`
(Galois correspondence, Mathlib's `IntermediateField.fixingSubgroup_fixedField`) and in `H`; so `c`
comes from `C_{L^N}` (`IdeleClassGroup.exists_map_eq_of_forall_smul_eq`). (NSW VIII §1:
`C_K = C^{G_K}`.) -/
-- blueprint: thm:idele-class-quotient-invariants
theorem IdeleClassGroup.fixedFieldToInvariants_bijective [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (H N : Subgroup Gal(L/K)) (hNH : N ≤ H)
    [IsGlobalField (IntermediateField.fixedField N)] :
    Function.Bijective (IdeleClassGroup.fixedFieldToInvariants K L H N) := by
  refine ⟨fun y₁ y₂ h => Additive.toMul.injective <|
    IdeleClassGroup.map_injective_of_isGalois (IntermediateField.fixedField N) L
      (congrArg (fun z => Additive.toMul z.val) h), fun x => ?_⟩
  obtain ⟨y, hy⟩ := IdeleClassGroup.exists_map_eq_of_forall_smul_eq
    (K := IntermediateField.fixedField N) (c := Additive.toMul x.val) fun τ => by
      have hτ : AlgEquiv.restrictScalars K τ ∈ N :=
        (IntermediateField.fixingSubgroup_fixedField N).le
          ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => τ.commutes ⟨z, hz⟩)
      rw [← IdeleClassGroup.restrictScalars_smul K τ]
      exact congrArg Additive.toMul (x.property ⟨⟨_, hNH hτ⟩, Subgroup.mem_subgroupOf.2 hτ⟩)
  exact ⟨Additive.ofMul y, Subtype.ext (congrArg Additive.ofMul hy)⟩

/-- **Invariants of idèle classes under a normal subgroup**: for subgroups `N ⊴ H ≤ Gal(L/K)` with
fixed fields `L^N ⊇ L^H`, the `H/N`-module `(C_L|_H)^N` is the idèle class group `C_{L^N}` as a
`Gal(L^N/L^H)`-module, restricted along the restriction isomorphism `e : H/N ≃* Gal(L^N/L^H)`.
(NSW VIII §1: `C_K = C^{G_K}`; the bridge of `rem:lean-conventions`, D.)

Construction: the inverse of the isomorphism is the transition map `C_{L^N} → C_L` onto the
`N`-invariants (`IdeleClassGroup.fixedFieldToInvariants`, bijective by
`IdeleClassGroup.fixedFieldToInvariants_bijective`; pinned by
`quotientToInvariantsIso_inv_hom_apply`, `rfl`), and it is `H/N`-equivariant because for
`σ ∈ H` the automorphisms `σ` of `L` and `e(σ N)` of `L^N` are compatible (the hypothesis on `e`),
so `σ (map x) = map (e(σ N) x)` (`IdeleClassGroup.smul_map_eq_map_smul`). -/
-- blueprint: thm:idele-class-quotient-invariants
def IdeleClassGroup.quotientToInvariantsIso [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (H N : Subgroup Gal(L/K)) (hNH : N ≤ H) [(N.subgroupOf H).Normal]
    [IsGlobalField (IntermediateField.fixedField N)] :
    letI := (IntermediateField.inclusion
      (IntermediateField.fixedField_antitone hNH)).toRingHom.toAlgebra
    ∀ (e : (H ⧸ N.subgroupOf H) ≃*
        Gal(IntermediateField.fixedField N/IntermediateField.fixedField H)),
      (∀ (σ : H) (x : IntermediateField.fixedField N),
        ((e (QuotientGroup.mk σ) x : IntermediateField.fixedField N) : L) = (σ : Gal(L/K)) x) →
      ((Rep.res H.subtype (IdeleClassGroup.galRep K L)).quotientToInvariants (N.subgroupOf H) ≅
        Rep.res e.toMonoidHom (IdeleClassGroup.galRep (IntermediateField.fixedField H)
          (IntermediateField.fixedField N))) :=
  letI := (IntermediateField.inclusion
    (IntermediateField.fixedField_antitone hNH)).toRingHom.toAlgebra
  fun e he => Iso.symm <| Rep.mkIso <| .mk
    (LinearEquiv.ofBijective (IdeleClassGroup.fixedFieldToInvariants K L H N)
      (IdeleClassGroup.fixedFieldToInvariants_bijective K L H N hNH)) fun q => by
    induction q using QuotientGroup.induction_on with
    | H σ =>
      refine LinearMap.ext fun y => Subtype.ext ?_
      exact congrArg Additive.ofMul
        (IdeleClassGroup.smul_map_eq_map_smul (fun x => (he σ x).symm) y.toMul).symm

/-- The inverse of `IdeleClassGroup.quotientToInvariantsIso` is the transition map
`C_{L^N} → C_L` (`IdeleClassGroup.map`), onto the `N`-invariants. -/
-- blueprint: thm:idele-class-quotient-invariants
theorem IdeleClassGroup.quotientToInvariantsIso_inv_hom_apply [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] (H N : Subgroup Gal(L/K)) (hNH : N ≤ H)
    [(N.subgroupOf H).Normal] [IsGlobalField (IntermediateField.fixedField N)] :
    letI := (IntermediateField.inclusion
      (IntermediateField.fixedField_antitone hNH)).toRingHom.toAlgebra
    ∀ (e : (H ⧸ N.subgroupOf H) ≃*
        Gal(IntermediateField.fixedField N/IntermediateField.fixedField H))
      (he : ∀ (σ : H) (x : IntermediateField.fixedField N),
        ((e (QuotientGroup.mk σ) x : IntermediateField.fixedField N) : L) = (σ : Gal(L/K)) x)
      (y : Additive (IdeleClassGroup (IntermediateField.fixedField N))),
      ((IdeleClassGroup.quotientToInvariantsIso K L H N hNH e he).inv.hom y).val =
        Additive.ofMul (IdeleClassGroup.map (IntermediateField.fixedField N) L y.toMul) :=
  fun _ _ _ => rfl

/-- `IdeleClassGroup.quotientToInvariantsIso` sends an `N`-invariant idèle class `x` of `L` to the
idèle class of `L^N` whose image under the transition map `C_{L^N} → C_L` is `x`. -/
-- blueprint: thm:idele-class-quotient-invariants
theorem IdeleClassGroup.map_quotientToInvariantsIso_hom_apply [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] (H N : Subgroup Gal(L/K)) (hNH : N ≤ H)
    [(N.subgroupOf H).Normal] [IsGlobalField (IntermediateField.fixedField N)] :
    letI := (IntermediateField.inclusion
      (IntermediateField.fixedField_antitone hNH)).toRingHom.toAlgebra
    ∀ (e : (H ⧸ N.subgroupOf H) ≃*
        Gal(IntermediateField.fixedField N/IntermediateField.fixedField H))
      (he : ∀ (σ : H) (x : IntermediateField.fixedField N),
        ((e (QuotientGroup.mk σ) x : IntermediateField.fixedField N) : L) = (σ : Gal(L/K)) x)
      (x : (Rep.res H.subtype (IdeleClassGroup.galRep K L)).quotientToInvariants
        (N.subgroupOf H)),
      Additive.ofMul (IdeleClassGroup.map (IntermediateField.fixedField N) L
        ((IdeleClassGroup.quotientToInvariantsIso K L H N hNH e he).hom.hom x).toMul) = x.val :=
  fun e he x =>
    (IdeleClassGroup.quotientToInvariantsIso_inv_hom_apply K L H N hNH e he _).symm.trans
      (congrArg Subtype.val (Rep.inv_hom_apply _ _ _ x))

end IsGlobalField

namespace groupCohomology

universe u

/-- **`H¹` of a `p`-group from the cyclic layers**: let `A` be a representation of a finite group
`G` such that `H¹(H/N, A^N) = 0` for all subgroups `N ⊴ H ≤ G` with `H/N` cyclic. Then
`H¹(P, A) = 0` for every `p`-subgroup `P ≤ G`.

Induction on `|P|`. For `P ≠ 1` let `N ⊴ P` be a subgroup of index `p` (a subgroup of order
`|P| / p` of the `p`-group `P` is normal: its normaliser has order divisible by `|P|`,
`Sylow.prime_pow_dvd_card_normalizer`). Then `H¹(N, A) = 0` by induction, and
`H¹(P/N, A^N) = 0` by hypothesis, `P/N` being cyclic of order `p`; so `H¹(P, A) = 0` by the
inflation–restriction sequence `0 → H¹(P/N, A^N) → H¹(P, A) → H¹(N, A)` (Mathlib's
`groupCohomology.H1InfRes_exact`; NSW (1.6.7)). (The `p`-group step of the reduction of NSW
(8.1.12) to the cyclic case; the degree-`1` analogue of the `p`-group step of local-cft's
`groupCohomology.natCard_H2_dvd_of_cyclic_layers`.) -/
-- blueprint: thm:h1-idele-class-trivial
theorem isZero_H1_of_isPGroup_of_cyclic_layers {k G : Type u} [CommRing k] [Group G] [Finite G]
    (A : Rep k G)
    (h : ∀ (H N : Subgroup G) (_ : N ≤ H) [(N.subgroupOf H).Normal],
      IsCyclic (H ⧸ N.subgroupOf H) →
        Limits.IsZero (groupCohomology
          (Rep.quotientToInvariants (Rep.res H.subtype A) (N.subgroupOf H)) 1))
    (p : ℕ) [hp : Fact p.Prime] (P : Subgroup G) (hP : IsPGroup p P) :
    Limits.IsZero (groupCohomology (Rep.res P.subtype A) 1) := by
  induction hm : Nat.card P using Nat.strong_induction_on generalizing P with
  | _ m ih =>
  subst hm
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
  rcases n with _ | n
  · have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp (by simpa using hn)).1
    exact isZero_groupCohomology_succ_of_subsingleton (Rep.res P.subtype A) 0
  -- a normal subgroup `N₀` of index `p` of `P`
  obtain ⟨N₀, hN₀card⟩ := Sylow.exists_subgroup_card_pow_prime (G := P) p (n := n)
    (by rw [hn]; exact pow_dvd_pow p n.le_succ)
  have hnorm : Subgroup.normalizer (N₀ : Set P) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    refine Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _) ?_
    rw [hn]
    exact Sylow.prime_pow_dvd_card_normalizer (by rw [hn]) hN₀card
  have : N₀.Normal := Subgroup.normalizer_eq_top_iff.mp hnorm
  have hN₀ : N₀.index = p := by
    have := Subgroup.card_mul_index N₀
    rw [hN₀card, hn, pow_succ] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos n) this
  obtain ⟨N, hNP, rfl⟩ : ∃ N : Subgroup G, N ≤ P ∧ N.subgroupOf P = N₀ :=
    ⟨N₀.map P.subtype, Subgroup.map_subtype_le N₀,
      Subgroup.comap_map_eq_self_of_injective P.subtype_injective N₀⟩
  have hcardN : Nat.card N * p = Nat.card P := by
    rw [← hN₀, ← Subgroup.card_mul_index (N.subgroupOf P),
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNP).toEquiv]
  have hlt : Nat.card N < Nat.card P := by
    rw [← hcardN]
    exact lt_mul_of_one_lt_right Nat.card_pos hp.out.one_lt
  -- `H¹(N, A) = 0` by induction; `H¹(P/N, A^N) = 0`, `P/N` being cyclic of order `p`
  have hN := ih (Nat.card N) hlt N (IsPGroup.to_le hP hNP) rfl
  have hcyc : IsCyclic (P ⧸ N.subgroupOf P) :=
    isCyclic_of_prime_card (p := p) (by rw [← Subgroup.index_eq_card, hN₀])
  -- inflation–restriction: `0 → H¹(P/N, A^N) → H¹(P, A) → H¹(N, A)` is exact, `N` seen in `P`
  refine (H1InfRes_exact (Rep.res P.subtype A) (N.subgroupOf P)).isZero_X₂
    ((h P N hNP hcyc).eq_of_src _ _) ((hN.of_iso ?_).eq_of_tgt _ _)
  exact mapIso (Subgroup.subgroupOfEquivOfLe hNP) (LinearEquiv.refl k _) (fun _ => rfl) 1

/-- **`H¹ = 0` from the cyclic layers**: let `A` be a representation of a finite group `G` such
that `H¹(H/N, A^N) = 0` for all subgroups `N ⊴ H ≤ G` with `H/N` cyclic. Then `H¹(G, A) = 0`.

By CFT_clean's Sylow criterion `TateCohomology.isZero_tateCohomology_of_sylow_vanish` in degree `1`
(restriction to a Sylow `p`-subgroup `G_p` is injective on the `p`-primary part, as
`cor ∘ res = [G : G_p]` is prime to `p`; NSW (1.6.10)) and `Ĥ¹ = H¹` (Mathlib's
`TateCohomology.isoGroupCohomology`), it suffices that `H¹(G_p, A) = 0` for the Sylow subgroups,
which are `p`-groups (`groupCohomology.isZero_H1_of_isPGroup_of_cyclic_layers`). (The reduction
of NSW (8.1.12) to the cyclic case; the degree-`1` analogue of local-cft's
`groupCohomology.natCard_H2_dvd_of_cyclic_layers`.) -/
-- blueprint: thm:h1-idele-class-trivial
theorem isZero_H1_of_cyclic_layers {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
    (h : ∀ (H N : Subgroup G) (_ : N ≤ H) [(N.subgroupOf H).Normal],
      IsCyclic (H ⧸ N.subgroupOf H) →
        Limits.IsZero (groupCohomology
          (Rep.quotientToInvariants (Rep.res H.subtype A) (N.subgroupOf H)) 1)) :
    Limits.IsZero (groupCohomology A 1) := by
  -- CFT_clean's Tate API binds `Fintype` through `Fintype.ofFinite`
  let : Fintype G := Fintype.ofFinite G
  refine Limits.IsZero.of_iso ?_ ((TateCohomology.isoGroupCohomology 1).app A).symm
  refine TateCohomology.isZero_tateCohomology_of_sylow_vanish A 1 fun p hp P _ => ?_
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype (P : Subgroup G) := Fintype.ofFinite _
  exact (isZero_H1_of_isPGroup_of_cyclic_layers A h p P P.isPGroup).of_iso
    ((TateCohomology.isoGroupCohomology 1).app _)

end groupCohomology

/-- **The Galois group of `L^N / L^H`**: for `L / K` finite Galois and subgroups `N ≤ H` of
`Gal(L/K)` with `N` normal in `H`, the extension `L^N / L^H` of fixed fields (the algebra
`L^H → L^N` being the inclusion) is Galois, and restriction `σ ↦ σ|_{L^N}` is an isomorphism
`H/N ≃* Gal(L^N/L^H)`. The relative form of Mathlib's `IsGalois.normalAutEquivQuotient` (the case
`H = ⊤`), to which it reduces along `H ≃* Gal(L/L^H)` (`IntermediateField.subgroupEquivAlgEquiv`):
the image `N'` of `N` is normal in `Gal(L/L^H)`, and its fixed field in `L / L^H` is `L^N`, by an
`L^H`-algebra isomorphism which is the identity on elements of `L`. Stated as an existence, the
form in which `IsGlobalField.IdeleClassGroup.quotientToInvariantsIso` takes the isomorphism.
(Not in NSW; the Galois correspondence.) -/
-- blueprint: thm:h1-idele-class-trivial
theorem IsGalois.exists_mulEquiv_quotient_subgroupOf {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (H N : Subgroup Gal(L/K)) (hNH : N ≤ H)
    [(N.subgroupOf H).Normal] :
    letI := (IntermediateField.inclusion
      (IntermediateField.fixedField_antitone hNH)).toRingHom.toAlgebra
    IsGalois (IntermediateField.fixedField H) (IntermediateField.fixedField N) ∧
      ∃ e : H ⧸ N.subgroupOf H ≃*
          Gal(IntermediateField.fixedField N/IntermediateField.fixedField H),
        ∀ (σ : H) (x : IntermediateField.fixedField N),
          ((e (QuotientGroup.mk σ) x : IntermediateField.fixedField N) : L) = (σ : Gal(L/K)) x := by
  let := (IntermediateField.inclusion
    (IntermediateField.fixedField_antitone hNH)).toRingHom.toAlgebra
  -- `H ≃* Gal(L/L^H)` carries `N` to a normal subgroup `N'` of `Gal(L/L^H)`
  let eH := IntermediateField.subgroupEquivAlgEquiv H
  let N' := (N.subgroupOf H).map eH.toMonoidHom
  have : N'.Normal := Subgroup.Normal.map inferInstance _ eH.surjective
  -- the fixed field of `N'` in `L / L^H` is `L^N`
  have hmem (x : L) :
      x ∈ IntermediateField.fixedField N' ↔ x ∈ IntermediateField.fixedField N := by
    simp only [IntermediateField.mem_fixedField_iff]
    constructor
    · intro hx n hn
      exact hx (eH ⟨n, hNH hn⟩) (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hn))
    · rintro hx _ ⟨m, hm, rfl⟩
      exact hx m.val (Subgroup.mem_subgroupOf.1 hm)
  let φ : IntermediateField.fixedField N' ≃ₐ[IntermediateField.fixedField H]
      IntermediateField.fixedField N :=
    { toFun := fun x => ⟨x.val, (hmem x.val).1 x.property⟩
      invFun := fun x => ⟨x.val, (hmem x.val).2 x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- `H/N ≃* Gal(L/L^H)/N' ≃* Gal(L^{N'}/L^H) ≃* Gal(L^N/L^H)`, restriction at each step
  exact ⟨IsGalois.of_algEquiv φ, (QuotientGroup.congr (N.subgroupOf H) N' eH rfl).trans
    ((IsGalois.normalAutEquivQuotient N').trans φ.autCongr), fun σ x =>
      AlgEquiv.restrictNormalHom_apply (IntermediateField.fixedField N') (eH σ) (φ.symm x)⟩

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- **The cyclic layers of `C_L`**: for subgroups `N ≤ H` of `Gal(L/K)` with `N` normal in `H` and
`H/N` cyclic, `H¹(H/N, C_L^N) = 0`. Along the bridge `C_L^N ≅ C_{L^N}`
(`IdeleClassGroup.quotientToInvariantsIso`, for the restriction isomorphism
`H/N ≃* Gal(L^N/L^H)` of `IsGalois.exists_mulEquiv_quotient_subgroupOf`), this is the class field
axiom `H¹(Gal(L^N/L^H), C_{L^N}) = 0` for the cyclic extension `L^N / L^H`
(`IdeleClassGroup.isZero_groupCohomology_one_of_isCyclic`), the fixed fields being global fields
(`IsGlobalField.of_finiteDimensional`). (The cyclic case of NSW (8.1.12), for `L^N / L^H`; NSW
VIII §1: `C_K = C^{G_K}`.) -/
-- blueprint: thm:h1-idele-class-trivial
theorem IdeleClassGroup.isZero_groupCohomology_one_quotientToInvariants_of_isCyclic
    [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L]
    (H N : Subgroup Gal(L/K)) (hNH : N ≤ H) [(N.subgroupOf H).Normal]
    (hcyc : IsCyclic (H ⧸ N.subgroupOf H)) :
    Limits.IsZero (groupCohomology
      (Rep.quotientToInvariants (Rep.res H.subtype (IdeleClassGroup.galRep K L))
        (N.subgroupOf H)) 1) := by
  let := (IntermediateField.inclusion
    (IntermediateField.fixedField_antitone hNH)).toRingHom.toAlgebra
  have := IsGlobalField.of_finiteDimensional K (IntermediateField.fixedField H)
  have := IsGlobalField.of_finiteDimensional K (IntermediateField.fixedField N)
  have : IsScalarTower (IntermediateField.fixedField H) (IntermediateField.fixedField N) L :=
    .of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (IntermediateField.fixedField H) (IntermediateField.fixedField N) :=
    FiniteDimensional.left _ _ L
  -- `L^N / L^H` is cyclic, with group `H/N`
  obtain ⟨_, e, he⟩ := IsGalois.exists_mulEquiv_quotient_subgroupOf H N hNH
  have : IsCyclic Gal(IntermediateField.fixedField N/IntermediateField.fixedField H) :=
    e.isCyclic.1 hcyc
  -- `H¹(H/N, C_L^N) ≅ H¹(H/N, C_{L^N}) ≅ H¹(Gal(L^N/L^H), C_{L^N}) = 0`
  exact (IdeleClassGroup.isZero_groupCohomology_one_of_isCyclic _ _).of_iso
    ((groupCohomology.functor ℤ _ 1).mapIso
        (IdeleClassGroup.quotientToInvariantsIso K L H N hNH e he) ≪≫
      groupCohomology.mapIso e (LinearEquiv.refl ℤ _) (fun _ => rfl) 1)

/-- **`H¹` of the idèle class group vanishes**: `H¹(Gal(L/K), C_L) = 0` for every finite Galois
`L / K`. (NSW (8.1.12).)

The cyclic layers `H¹(H/N, C_L^N)` vanish by the class field axiom for `L^N / L^H`
(`IdeleClassGroup.isZero_groupCohomology_one_quotientToInvariants_of_isCyclic`), hence `H¹`
vanishes on the `p`-subgroups of `Gal(L/K)` by inflation–restriction and on `Gal(L/K)` by
restriction to its Sylow subgroups (`groupCohomology.isZero_H1_of_cyclic_layers`). -/
-- blueprint: thm:h1-idele-class-trivial
theorem IdeleClassGroup.isZero_groupCohomology_one [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] :
    Limits.IsZero (groupCohomology (IdeleClassGroup.galRep K L) 1) :=
  groupCohomology.isZero_H1_of_cyclic_layers _ fun H N hNH _ hcyc =>
    IdeleClassGroup.isZero_groupCohomology_one_quotientToInvariants_of_isCyclic K L H N hNH hcyc

end IsGlobalField
