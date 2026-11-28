/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.IdealTheoretic.ArtinMapIdeals
public import GlobalClassFieldTheory.Reciprocity.Existence

/-!
# The Hilbert class field

The Hilbert class field `H_K ⊆ Kˢᵉᵖ` of a number field `K` is the abelian extension with norm group
`C_K^{(1)}` (the congruence subgroup of the trivial modulus): `Gal(H_K/K) ≅ Cl(𝓞 K)`,
`[H_K : K] = h_K`, and a prime splits completely in `H_K` iff it is principal.

## Main definitions

* `NumberField.Modulus.one`: the trivial modulus.
* `NumberField.hilbertClassField`: `H_K`.
* `NumberField.rayClassGroupOneEquivClassGroup`: `Cl_{(1)} ≃* Cl(𝓞 K)`.
* `NumberField.galHilbertClassFieldEquivClassGroup`: `Gal(H_K/K) ≃* Cl(𝓞 K)`, the inverse of the
  Artin map on ideals for the trivial modulus.

## Main statements

* `NumberField.range_norm_hilbertClassField`: `N_{H_K/K} C_{H_K} = C_K^{(1)}`.
* `NumberField.galHilbertClassFieldEquivClassGroup_frobenius`: `Frob_𝔭 ↦ [𝔭]`.
* `NumberField.finrank_hilbertClassField`: `[H_K : K] = h_K`.
* `NumberField.splitsCompletely_hilbertClassField_iff_isPrincipal`: a prime splits completely in
  `H_K` iff it is principal. On the way: `IsGlobalField.FinitePlace.orderOf_frobenius` (`Frob_w`
  has order `f(w|v)` at an unramified place).
* `NumberField.le_hilbertClassField_iff`: `H_K` is the maximal abelian extension of `K` unramified
  at all places.

## Implementation notes

This file formalises the nodes `def:hilbert-class-field` and `thm:hilbert-class-field` of blueprint
chapter `chap:ideal-theoretic` (not in NSW). `H_K` is the field given by the existence theorem
(`IsGlobalField.IdeleClassGroup.exists_range_norm_eq`) for `C_K^{(1)}`, unique by the existence
theorem's bijectivity; `C_K^{(1)}` is open of finite index (`C_K / C_K^{(1)} ≅ Cl_{(1)}` is finite).

For the trivial modulus every fractional ideal is prime to `𝔪_f = 𝓞 K` and `K_{(1),1} = Kˣ`
(`Modulus.idealsCoprime_one`, `Modulus.raySubgroup_one`), so `Cl_{(1)} → Cl(𝓞 K)` is an
isomorphism (`rayClassGroupOneEquivClassGroup`). The conductor of `H_K` divides `(1)`, its norm
group being `C_K^{(1)}` (`conductor_hilbertClassField_dvd_one`), so the Artin map on ideals
`Cl_{(1)} → Gal(H_K/K)ᵃᵇ` (`artinMapIdeal`) is defined; it is onto (`artinMapIdeal_surjective`)
and one-to-one, the projection `C_K / C_K^{(1)} → C_K / N_{H_K/K} C_{H_K}` through which it
factors being an isomorphism (`artinMapIdeal_hilbertClassField_bijective`).
`galHilbertClassFieldEquivClassGroup` is explicitly `Gal(H_K/K) ≅ Gal(H_K/K)ᵃᵇ` (`Gal(H_K/K)` is
abelian, `Group.Abelianization.equivOfIsMulCommutative`), followed by the inverse of this
bijection and by `Cl_{(1)} ≅ Cl(𝓞 K)`; no choice is made beyond Mathlib's inverse of a bijection
(`MulEquiv.ofBijective`), and the pin `galHilbertClassFieldEquivClassGroup_frobenius` is read off
the construction and `artinMapIdeal_prime_eq_frobenius`. Every prime is unramified in `H_K`
(`Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm`); at a place `w ∣ 𝔭`, `Frob_w` has
order `f(w|𝔭)` (`IsGlobalField.FinitePlace.orderOf_frobenius`), so `𝔭` splits completely iff
`Frob_w = 1` iff `[𝔭] = 1`. `[H_K : K] = #Gal(H_K/K) = h_K`. Finally, a finite abelian
`L ⊆ Kˢᵉᵖ` lies in `H_K` iff `C_K^{(1)} ≤ N_{L/K} C_L` (the existence theorem reverses
inclusions), iff `𝔣(L/K)` divides the trivial modulus, iff `L / K` is unramified at all places
(the conductor detects ramification, `dvd_conductor_iff_isRamified`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., VIII §1, (8.1.23),
  (8.1.24), (8.3.13), (8.3.14)

## Tags

Hilbert class field, class group, unramified extension, principal ideal
-/

@[expose] public noncomputable section

open NumberField IsDedekindDomain

namespace NumberField

variable (K : Type) [Field K] [NumberField K]

/-- The trivial modulus `(𝓞 K, ∅)`: `𝔪_f = 𝓞 K` and no real place, so that `C_K^{(1)}` is the
image of `∏_{v ∤ ∞} 𝒪_vˣ × ∏_{v ∣ ∞} K_vˣ`. (Not in NSW; cf. the subgroup `U_k` of the proof of
NSW (8.3.14).) -/
-- blueprint: def:hilbert-class-field
def Modulus.one : Modulus K where
  finite := ⊤
  finite_ne_bot := top_ne_bot
  infinite := ∅

variable {K} in
/-- Congruence subgroups have finite index: `C_K / C_K^𝔪 ≅ Cl_𝔪`
(`Modulus.quotientCongruenceSubgroupEquivRayClassGroup`) is finite (`RayClassGroup.finite`).
(Not in NSW; bookkeeping.) -/
-- blueprint: def:hilbert-class-field
theorem Modulus.finiteIndex_congruenceSubgroup (𝔪 : Modulus K) :
    𝔪.congruenceSubgroup.FiniteIndex :=
  haveI := RayClassGroup.finite 𝔪
  haveI : Finite (IsGlobalField.IdeleClassGroup K ⧸ 𝔪.congruenceSubgroup) :=
    Finite.of_equiv _ 𝔪.quotientCongruenceSubgroupEquivRayClassGroup.symm.toEquiv
  Subgroup.finiteIndex_of_finite_quotient

/-- The **Hilbert class field** `H_K ⊆ Kˢᵉᵖ`: the abelian extension with norm group `C_K^{(1)}`
(given by the existence theorem). -/
-- blueprint: def:hilbert-class-field
def hilbertClassField : IntermediateField K (SeparableClosure K) :=
  (IsGlobalField.IdeleClassGroup.exists_range_norm_eq K (Modulus.one K).congruenceSubgroup
    (Modulus.isOpen_congruenceSubgroup _) (Modulus.finiteIndex_congruenceSubgroup _)).choose

instance : FiniteDimensional K (hilbertClassField K) :=
  (IsGlobalField.IdeleClassGroup.exists_range_norm_eq K (Modulus.one K).congruenceSubgroup
    (Modulus.isOpen_congruenceSubgroup _) (Modulus.finiteIndex_congruenceSubgroup _)).choose_spec.1

instance : IsAbelianGalois K (hilbertClassField K) :=
  (IsGlobalField.IdeleClassGroup.exists_range_norm_eq K (Modulus.one K).congruenceSubgroup
    (Modulus.isOpen_congruenceSubgroup _)
    (Modulus.finiteIndex_congruenceSubgroup _)).choose_spec.2.1

/-- The norm group of `H_K` is `C_K^{(1)}`: the defining property of `H_K`
(`IsGlobalField.IdeleClassGroup.exists_range_norm_eq`, the existence theorem, NSW (8.1.24)). -/
-- blueprint: def:hilbert-class-field
theorem range_norm_hilbertClassField :
    haveI := IsGlobalField.of_finiteDimensional K (hilbertClassField K)
    (IsGlobalField.IdeleClassGroup.norm K (hilbertClassField K)).range =
      (Modulus.one K).congruenceSubgroup :=
  (IsGlobalField.IdeleClassGroup.exists_range_norm_eq K (Modulus.one K).congruenceSubgroup
    (Modulus.isOpen_congruenceSubgroup _)
    (Modulus.finiteIndex_congruenceSubgroup _)).choose_spec.2.2

/-- `H_K` is a number field, being finite over `K` (`NumberField.of_module_finite`). -/
instance : NumberField (hilbertClassField K) :=
  NumberField.of_module_finite K _

omit [NumberField K] in
variable {K} in
/-- No prime of `𝓞 K` divides the finite part `𝓞 K` of the trivial modulus (a prime is proper).
(Not in NSW; bookkeeping.) -/
-- blueprint: thm:hilbert-class-field
theorem Modulus.not_dvd_one_finite (P : HeightOneSpectrum (𝓞 K)) :
    ¬ P.asIdeal ∣ (Modulus.one K).finite :=
  fun h ↦ P.isPrime.ne_top (top_unique (Ideal.le_of_dvd h))

/-- Every invertible fractional ideal is prime to the trivial modulus: `I^{(1)}` is the group of
all invertible fractional ideals (no prime divides `𝓞 K`, `Modulus.not_dvd_one_finite`). (Not in
NSW; bookkeeping.) -/
-- blueprint: thm:hilbert-class-field
theorem Modulus.idealsCoprime_one : (Modulus.one K).idealsCoprime = ⊤ :=
  eq_top_iff.2 fun _ _ v hv ↦ absurd hv (Modulus.not_dvd_one_finite v)

/-- `K_{(1),1} = Kˣ`: every `a ∈ Kˣ` is a quotient `b / c` of elements of `𝓞 K`
(`IsFractionRing.div_surjective`), and the conditions `(c) + 𝓞 K = 𝓞 K`, `b - c ∈ 𝓞 K` hold
trivially; there is no sign condition. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:hilbert-class-field
theorem Modulus.raySubgroup_one : (Modulus.one K).raySubgroup = ⊤ := by
  refine eq_top_iff.2 fun a _ ↦ ?_
  obtain ⟨b, c, -, h⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
  exact ⟨⟨b, c, Ideal.isCoprime_iff_sup_eq.2 (sup_top_eq _), Submodule.mem_top, h.symm⟩,
    fun v hv ↦ absurd hv (Finset.notMem_empty v)⟩

/-- For the trivial modulus, the natural map `Cl_𝔪 → Cl(𝓞 K)` (`RayClassGroup.toClassGroup`) is
bijective. It is onto (`RayClassGroup.toClassGroup_surjective`), and one-to-one: a fractional ideal
with trivial ideal class is principal, `(a)` with `a ∈ Kˣ`, and `Kˣ = K_{(1),1}`
(`Modulus.raySubgroup_one`), so its ray class is trivial. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:hilbert-class-field
theorem RayClassGroup.toClassGroup_one_bijective :
    Function.Bijective (RayClassGroup.toClassGroup (Modulus.one K)) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx ↦ ?_, RayClassGroup.toClassGroup_surjective _⟩
  obtain ⟨I, rfl⟩ := RayClassGroup.mk_surjective _ x
  rw [RayClassGroup.toClassGroup_mk, ClassGroup.mk_eq_one_iff] at hx
  obtain ⟨a, ha⟩ := hx.principal
  rw [RayClassGroup.mk_eq_one_iff, Modulus.raySubgroup_one, ← MonoidHom.range_eq_map,
    mem_principal_ideals_iff]
  exact ⟨a, by rw [← FractionalIdeal.coeToSubmodule_inj, ha,
    FractionalIdeal.coeToSubmodule_spanSingleton]⟩

/-- `Cl_{(1)} ≃* Cl(𝓞 K)`: for the trivial modulus, the natural map `Cl_𝔪 → Cl(𝓞 K)` is an
isomorphism (`RayClassGroup.toClassGroup_one_bijective`). (Not in NSW; bookkeeping.) -/
-- blueprint: thm:hilbert-class-field
def rayClassGroupOneEquivClassGroup : RayClassGroup (Modulus.one K) ≃* ClassGroup (𝓞 K) :=
  MulEquiv.ofBijective (RayClassGroup.toClassGroup (Modulus.one K))
    (RayClassGroup.toClassGroup_one_bijective K)

/-- The conductor of `H_K` divides the trivial modulus: `C_K^{(1)} = N_{H_K/K} C_{H_K}`
(`range_norm_hilbertClassField`), and `𝔣(H_K/K)` divides every modulus `𝔪` with
`C_K^𝔪 ≤ N_{H_K/K} C_{H_K}` (`congruenceSubgroup_conductor_le_range_norm`). (Not in NSW;
standard.) -/
-- blueprint: thm:hilbert-class-field
theorem conductor_hilbertClassField_dvd_one :
    (conductor K (hilbertClassField K)).finite ∣ (Modulus.one K).finite ∧
      (conductor K (hilbertClassField K)).infinite ⊆ (Modulus.one K).infinite :=
  (congruenceSubgroup_conductor_le_range_norm K (hilbertClassField K)).2 _
    (range_norm_hilbertClassField K).ge

/-- For the trivial modulus, the **Artin map on ideals of `H_K` is bijective**: `artinMapIdeal` is
the composite of the isomorphisms `Cl_{(1)} ≅ C_K / C_K^{(1)}` and
`C_K / N_{H_K/K} C_{H_K} ≅ Gal(H_K/K)ᵃᵇ` (finite reciprocity, NSW (8.1.23)) with the projection
`C_K / C_K^{(1)} → C_K / N_{H_K/K} C_{H_K}`, which is onto (`artinMapIdeal_surjective`) and
one-to-one since `N_{H_K/K} C_{H_K} = C_K^{(1)}` (`range_norm_hilbertClassField`). (Not in NSW;
standard.) -/
-- blueprint: thm:hilbert-class-field
theorem artinMapIdeal_hilbertClassField_bijective :
    Function.Bijective (artinMapIdeal (Modulus.one K) (hilbertClassField K)
      (conductor_hilbertClassField_dvd_one K)) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx ↦ ?_, artinMapIdeal_surjective _ _ _⟩
  obtain ⟨y, rfl⟩ := (Modulus.one K).quotientCongruenceSubgroupEquivRayClassGroup.surjective x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  rw [artinMapIdeal, MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, MulEquiv.map_eq_one_iff,
    QuotientGroup.map_mk, MonoidHom.id_apply, QuotientGroup.eq_one_iff] at hx
  rw [MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff]
  exact (range_norm_hilbertClassField K).le hx

/-- `Gal(H_K/K) ≅ Cl(𝓞 K)` (through the Artin map on ideals): the inverse of the Artin map on ideals
for the trivial modulus, `Frob_𝔭 ↦ [𝔭]` (`galHilbertClassFieldEquivClassGroup_frobenius`).
Explicitly, `Gal(H_K/K) ≅ Gal(H_K/K)ᵃᵇ` (`Gal(H_K/K)` is abelian,
`Group.Abelianization.equivOfIsMulCommutative`), followed by the inverse of the bijection
`artinMapIdeal : Cl_{(1)} → Gal(H_K/K)ᵃᵇ` (`artinMapIdeal_hilbertClassField_bijective`) and by
`Cl_{(1)} ≅ Cl(𝓞 K)` (`rayClassGroupOneEquivClassGroup`). (Derived from NSW (8.1.23) and
(8.3.14); the ideal-theoretic statement is not in NSW.) -/
-- blueprint: thm:hilbert-class-field
def galHilbertClassFieldEquivClassGroup : Gal(hilbertClassField K/K) ≃* ClassGroup (𝓞 K) :=
  Group.Abelianization.equivOfIsMulCommutative.trans <|
    (MulEquiv.ofBijective (artinMapIdeal (Modulus.one K) (hilbertClassField K)
      (conductor_hilbertClassField_dvd_one K))
        (artinMapIdeal_hilbertClassField_bijective K)).symm.trans
      (rayClassGroupOneEquivClassGroup K)

/-- `galHilbertClassFieldEquivClassGroup` is the inverse of the Artin map: it sends the Frobenius
`Frob_w` of a place `w` of `H_K` over a prime `𝔭` of `𝓞 K` (unramified, `H_K / K` being unramified)
to the ideal class of `𝔭`.

`𝔭` is prime to the trivial modulus, and the Artin map on ideals sends its ray class to `Frob_w`
(`artinMapIdeal_prime_eq_frobenius`), so the inverse bijection sends `Frob_w` back to the ray class
of `𝔭`, whose ideal class is `[𝔭]` (Mathlib's `ClassGroup.mk_mk0`). (NSW (8.1.23), (8.3.14) and
VIII §3: the reciprocity map sends a prime to its Frobenius.) -/
-- blueprint: thm:hilbert-class-field
theorem galHilbertClassFieldEquivClassGroup_frobenius (P : HeightOneSpectrum (𝓞 K))
    (w : IsGlobalField.FinitePlace (hilbertClassField K)) (hw : w.comap K = P.toFinitePlace K) :
    haveI := IsGlobalField.of_finiteDimensional K (hilbertClassField K)
    galHilbertClassFieldEquivClassGroup K (w.frobenius K) =
      ClassGroup.mk0 ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩ := by
  have := IsGlobalField.of_finiteDimensional K (hilbertClassField K)
  -- `P`, as a fractional ideal prime to the trivial modulus
  let I : (Modulus.one K).idealsCoprime :=
    ⟨FractionalIdeal.mk0 K ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩,
      Modulus.idealsCoprime_one K ▸ Subgroup.mem_top _⟩
  -- the Artin map on ideals sends its ray class to `Frob_w`, so the inverse sends `Frob_w` back
  have h : (MulEquiv.ofBijective (artinMapIdeal (Modulus.one K) (hilbertClassField K)
      (conductor_hilbertClassField_dvd_one K)) (artinMapIdeal_hilbertClassField_bijective K)).symm
        (Group.Abelianization.of (w.frobenius K)) = RayClassGroup.mk (Modulus.one K) I :=
    (MulEquiv.symm_apply_eq _).2 (artinMapIdeal_prime_eq_frobenius (Modulus.one K)
      (hilbertClassField K) (conductor_hilbertClassField_dvd_one K) P
      (Modulus.not_dvd_one_finite P) I (FractionalIdeal.coe_mk0 K _) w hw).symm
  -- by construction, `galHilbertClassFieldEquivClassGroup` is the inverse of the Artin map on
  -- ideals, followed by `Cl_{(1)} ≅ Cl(𝓞 K)`
  have h' : galHilbertClassFieldEquivClassGroup K (w.frobenius K) =
      rayClassGroupOneEquivClassGroup K ((MulEquiv.ofBijective (artinMapIdeal (Modulus.one K)
        (hilbertClassField K) (conductor_hilbertClassField_dvd_one K))
          (artinMapIdeal_hilbertClassField_bijective K)).symm
            (Group.Abelianization.of (w.frobenius K))) :=
    rfl
  rw [h', h, rayClassGroupOneEquivClassGroup, MulEquiv.ofBijective_apply,
    RayClassGroup.toClassGroup_mk]
  exact ClassGroup.mk_mk0 K _

/-- `[H_K : K] = h_K`: `[H_K : K] = #Gal(H_K/K)` (`H_K / K` is Galois,
`IsGalois.card_aut_eq_finrank`) and `Gal(H_K/K) ≅ Cl(𝓞 K)`
(`galHilbertClassFieldEquivClassGroup`). (Not in NSW; standard.) -/
-- blueprint: thm:hilbert-class-field
theorem finrank_hilbertClassField :
    Module.finrank K (hilbertClassField K) = NumberField.classNumber K := by
  rw [← IsGalois.card_aut_eq_finrank,
    Nat.card_congr (galHilbertClassFieldEquivClassGroup K).toEquiv, NumberField.classNumber,
    Nat.card_eq_fintype_card]

omit [NumberField K] in
/-- **The order of a Frobenius**: at a finite place `w` of a finite Galois extension `L / K` of
global fields with `e(w|v) = 1`, `Frob_w` has order `f(w|v)`. Through `G_w ≅ Gal(L_w/K_v)`
(`decompositionGroupMulEquivGal`), `Frob_w` is the Frobenius of the unramified extension
`L_w / K_v` (`isUnramified_completion_iff`), of order `[L_w : K_v]` (local-cft's
`LocalField.IsUnramified.orderOf_frobenius`), and `[L_w : K_v] = e f = f`
(`ramificationIdx_mul_inertiaDeg`). (NSW VIII §1, recalled from algebraic number theory: at an
unramified `𝔓`, `G_𝔓 = G(K_𝔓|k_𝔭)` is cyclic of order `f_𝔓`, generated by `Frob_𝔓`.) -/
-- blueprint: thm:hilbert-class-field
theorem _root_.IsGlobalField.FinitePlace.orderOf_frobenius [IsGlobalField K] {L : Type} [Field L]
    [Algebra K L] [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L]
    (w : IsGlobalField.FinitePlace L) (hw : w.ramificationIdx K = 1) :
    orderOf (w.frobenius K) = w.inertiaDeg K := by
  have := IsGlobalField.FinitePlace.isGalois_completion K w
  rw [IsGlobalField.FinitePlace.frobenius, Subgroup.orderOf_coe, MulEquiv.orderOf_eq,
    LocalField.IsUnramified.orderOf_frobenius _ _
      ((IsGlobalField.FinitePlace.isUnramified_completion_iff K w).1 hw),
    ← IsGlobalField.FinitePlace.ramificationIdx_mul_inertiaDeg, hw, one_mul]

/-- A prime `𝔭` of `𝓞 K` splits completely in `H_K` iff it is principal.

`𝔭` is unramified in `H_K`, whose norm group `C_K^{(1)}` is the congruence subgroup of a modulus
prime to `𝔭` (`Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm`). At a place `w ∣ 𝔭`,
`Frob_w` has order `f(w|𝔭)` (`IsGlobalField.FinitePlace.orderOf_frobenius`) and goes to `[𝔭]`
(`galHilbertClassFieldEquivClassGroup_frobenius`), so `f(w|𝔭) = 1` iff `Frob_w = 1` iff `[𝔭] = 1`
iff `𝔭` is principal; and there is a place `w ∣ 𝔭` (`IsGlobalField.FinitePlace.exists_comap_eq`).
(NSW VIII §3: a prime splits completely in an abelian extension iff its Frobenius is trivial;
standard.) -/
-- blueprint: thm:hilbert-class-field
theorem splitsCompletely_hilbertClassField_iff_isPrincipal (P : HeightOneSpectrum (𝓞 K)) :
    (∀ w : IsGlobalField.FinitePlace (hilbertClassField K), w.comap K = P.toFinitePlace K →
      w.ramificationIdx K = 1 ∧ w.inertiaDeg K = 1) ↔ Submodule.IsPrincipal P.asIdeal := by
  have := IsGlobalField.of_finiteDimensional K (hilbertClassField K)
  -- `P` is unramified in `H_K`, whose norm group is `C_K^{(1)}`
  have hunr : (P.toFinitePlace K).IsUnramifiedIn (hilbertClassField K) :=
    Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm _
      (range_norm_hilbertClassField K).ge (Modulus.not_dvd_one_finite P)
  -- at `w ∣ P`: `f(w|P) = 1` iff `Frob_w = 1` iff `[P] = 1` iff `P` is principal
  have key (w : IsGlobalField.FinitePlace (hilbertClassField K))
      (hw : w.comap K = P.toFinitePlace K) :
      w.inertiaDeg K = 1 ↔ Submodule.IsPrincipal P.asIdeal := by
    rw [← IsGlobalField.FinitePlace.orderOf_frobenius K w (hunr w hw), orderOf_eq_one_iff,
      ← (galHilbertClassFieldEquivClassGroup K).map_eq_one_iff,
      galHilbertClassFieldEquivClassGroup_frobenius K P w hw, ClassGroup.mk0_eq_one_iff]
  refine ⟨fun h ↦ ?_, fun h w hw ↦ ⟨hunr w hw, (key w hw).2 h⟩⟩
  -- there is a place `w ∣ P` of `H_K`
  obtain ⟨w, hw⟩ := IsGlobalField.FinitePlace.exists_comap_eq (L := hilbertClassField K)
    (P.toFinitePlace K)
  exact (key w hw).1 (h w hw).2

/-- **`H_K` is the maximal abelian extension of `K` unramified at all places**: a finite abelian
extension `L ⊆ Kˢᵉᵖ` of `K` lies in `H_K` iff every prime of `𝓞 K` is unramified in `L` and no real
place of `K` becomes complex in `L` (in particular, `H_K / K` is unramified at all places).

The existence theorem reverses inclusions
(`IsGlobalField.IdeleClassGroup.range_norm_le_range_norm_iff`), so `L ⊆ H_K` iff
`C_K^{(1)} = N_{H_K/K} C_{H_K} ≤ N_{L/K} C_L` (`range_norm_hilbertClassField`), i.e. iff `𝔣(L/K)`
divides the trivial modulus (`congruenceSubgroup_conductor_le_range_norm`,
`Modulus.congruenceSubgroup_le_of_dvd`): iff no prime divides `𝔣(L/K)_f` (a proper nonzero ideal
lies in a maximal ideal) and `𝔣(L/K)_∞ = ∅`. The conductor detects ramification
(`dvd_conductor_iff_isRamified`). (NSW VIII §3: the conductor and ramification; the
characterisation of `H_K` is standard, not in NSW.) -/
-- blueprint: thm:hilbert-class-field
theorem le_hilbertClassField_iff (L : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    L ≤ hilbertClassField K ↔
      (∀ P : HeightOneSpectrum (𝓞 K), (P.toFinitePlace K).IsUnramifiedIn L) ∧
        ∀ w : InfinitePlace L, w.IsUnramified K := by
  have : NumberField L := NumberField.of_module_finite K L
  obtain ⟨h𝔣, hmin⟩ := congruenceSubgroup_conductor_le_range_norm K L
  obtain ⟨hfin, hinf⟩ := dvd_conductor_iff_isRamified K L
  -- `L ⊆ H_K` iff `C_K^{(1)} ≤ N_{L/K} C_L`, iff `𝔣(L/K)` divides the trivial modulus
  rw [← IsGlobalField.IdeleClassGroup.range_norm_le_range_norm_iff K L (hilbertClassField K),
    range_norm_hilbertClassField]
  have hdvd : (Modulus.one K).congruenceSubgroup ≤
      (IsGlobalField.IdeleClassGroup.norm K L).range ↔
        (conductor K L).finite = ⊤ ∧ (conductor K L).infinite = ∅ := by
    refine ⟨fun h ↦ ?_, fun h ↦ (Modulus.congruenceSubgroup_le_of_dvd ?_ ?_).trans h𝔣⟩
    · obtain ⟨hf, hi⟩ := hmin _ h
      exact ⟨top_unique (Ideal.le_of_dvd hf), Finset.subset_empty.1 hi⟩
    · rw [h.1]
      exact dvd_rfl
    · rw [h.2]
      exact Finset.empty_subset _
  rw [hdvd]
  refine and_congr ⟨fun h P ↦ ?_, fun h ↦ ?_⟩ ⟨fun h w ↦ ?_, fun h ↦ ?_⟩
  · -- `𝔣(L/K)_f = 𝓞 K`: no prime divides it, so every prime is unramified
    by_contra hP
    exact P.isPrime.ne_top (top_unique (Ideal.le_of_dvd (h ▸ (hfin P).2 hP)))
  · -- every prime unramified: no maximal ideal contains `𝔣(L/K)_f`, so it is `𝓞 K`
    by_contra hne
    obtain ⟨M, hM, h𝔣M⟩ := Ideal.exists_le_maximal _ hne
    exact (hfin ⟨M, hM.isPrime, ne_bot_of_le_ne_bot (conductor K L).finite_ne_bot h𝔣M⟩).1
      (Ideal.dvd_iff_le.2 h𝔣M) (h _)
  · -- `𝔣(L/K)_∞ = ∅`: no real place of `K` becomes complex in `L`
    rw [InfinitePlace.isUnramified_iff]
    by_contra hw
    rw [not_or, InfinitePlace.not_isReal_iff_isComplex,
      InfinitePlace.not_isComplex_iff_isReal] at hw
    have hv := (hinf ⟨_, hw.2⟩).2 ⟨w, rfl, hw.1⟩
    rw [h] at hv
    exact Finset.notMem_empty _ hv
  · -- every infinite place unramified: no real place lies in `𝔣(L/K)_∞`
    refine Finset.eq_empty_of_forall_notMem fun v hv ↦ ?_
    obtain ⟨w, hwv, hwc⟩ := (hinf v).1 hv
    rcases InfinitePlace.isUnramified_iff.1 (h w) with hr | hc
    · exact InfinitePlace.not_isReal_iff_isComplex.2 hwc hr
    · exact InfinitePlace.not_isComplex_iff_isReal.2 v.property (hwv ▸ hc)

end NumberField
