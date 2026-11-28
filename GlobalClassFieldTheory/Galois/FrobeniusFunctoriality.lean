/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Galois.DecompositionGroup

/-!
# Functoriality of the Frobenius of a place

At a finite place `w` of a finite Galois extension `L / K` of global fields which is unramified
over `v = w|_K`, the Frobenius `Frob_w ∈ Gal(L/K)` (`IsGlobalField.FinitePlace.frobenius`) is the
unique element of the decomposition group `G_w` with `Frob_w(x) ≡ x ^ q_v (mod 𝔪_w)` on `𝒪_w`. So it
is functorial: the Frobenius of a conjugate place `γ w` is `γ Frob_w γ⁻¹`, the Frobenius of `w` in
a Galois subextension `M / K` is the restriction of `Frob_w`, and in a tower `K ⊆ E ⊆ L` the
Frobenius of `w` over `E` is `Frob_w` when `w|_E` has residue degree one over `v`.

## Main definitions

None: this file only states theorems.

## Main statements

* `IsGlobalField.FinitePlace.natCard_residueField_eq_pow_inertiaDeg`: `q_w = q_v ^ f(w|v)`.
* `IsGlobalField.FinitePlace.frobenius_eq_of_forall`: uniqueness of the Frobenius.
* `IsGlobalField.FinitePlace.frobenius_smul`: `Frob_{γ w} = γ Frob_w γ⁻¹`.
* `IsGlobalField.FinitePlace.restrictNormalHom_frobenius`: `Frob_w(L/K)|_M = Frob_{w|_M}(M/K)`.
* `IsGlobalField.FinitePlace.restrictScalars_frobenius`: `Frob_w(L/E) = Frob_w(L/K)` when
  `f(w|_E | v) = 1`.

## Implementation notes

This file formalises the node `thm:frobenius-functoriality` of blueprint chapter `chap:galois`, an
input of Čebotarev's theorem for function fields (`thm:ff-chebotarev`, chapter `chap:analytic`).
Uniqueness is read off the completions: an element `σ` of `G_w` is a `K_v`-automorphism `σ̂` of
`L_w` (`decompositionGroupMulEquivGal`), the residue field of `L_w` is that of `w`
(`HeightOneSpectrum.residue_comp_toIntegerAdicCompletion_surjective`), so the congruence on `𝒪_w`
says that `σ̂` reduces to the `q_v`-power map, as local-cft's Frobenius does
(`LocalField.galResidueHom_apply_of_isArithFrobAt`), and reduction is injective on the Galois group
of the unramified extension `L_w / K_v` (`LocalField.IsUnramified.galResidueHom_bijective`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., the paragraph
  before (9.1.3) (`Frob_𝔓`, recalled from algebraic number theory)

## Tags

Frobenius, decomposition group, unramified, functoriality
-/

@[expose] public noncomputable section

open IsDedekindDomain ValuativeRel
open scoped Pointwise

namespace IsGlobalField.FinitePlace

variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]

/-- **The residue field of a place over `v`**: `q_w = q_v ^ f(w|v)` for a finite place `w` of a
finite extension `L / K` of global fields, `v = w|_K`. Through the completions:
`#𝓀[L_w] = #𝓀[K_v] ^ f(L_w/K_v)` (local-cft's
`LocalField.natCard_residueField_eq_pow_inertiaDeg`),
the residue fields of `K_v` and `L_w` being those of `v` and `w`
(`HeightOneSpectrum.residueFieldEquivIntegerAdicCompletion`) and `f(w|v)` that of `L_w / K_v`
(`inertiaDeg_eq_localField`). (Not in NSW; standard.) -/
-- blueprint: thm:frobenius-functoriality
theorem natCard_residueField_eq_pow_inertiaDeg [IsGlobalField K] [FiniteDimensional K L]
    (w : FinitePlace L) :
    Nat.card (IsLocalRing.ResidueField w.val) =
      Nat.card (IsLocalRing.ResidueField (w.comap K).val) ^ w.inertiaDeg K := by
  have := IsGlobalField.of_finiteDimensional K L
  have h := LocalField.natCard_residueField_eq_pow_inertiaDeg (w.comap K).completion w.completion
  rw [inertiaDeg_eq_localField]
  rwa [← Nat.card_congr (HeightOneSpectrum.residueFieldEquivIntegerAdicCompletion L
      w.toHeightOneSpectrum).toEquiv,
    ← Nat.card_congr (HeightOneSpectrum.residueFieldEquivIntegerAdicCompletion K
      (w.comap K).toHeightOneSpectrum).toEquiv] at h

/-- **Uniqueness of the Frobenius.** For `L / K` finite Galois and a finite place `w` of `L` with
`e(w|v) = 1`, `v = w|_K`, an element `σ` of the decomposition group `G_w` with
`σ(x) ≡ x ^ q_v (mod 𝔪_w)` for all `x ∈ 𝒪_w` is the Frobenius `Frob_w`. Its extension `σ̂` to `L_w`
(`decompositionGroupMulEquivGal`) reduces to the `q_v`-power map on the residue field of `L_w`,
which is that of `w`, like local-cft's Frobenius; and the reduction is injective on
`Gal(L_w / K_v)`, `L_w / K_v` being unramified (`isUnramified_completion_iff`). (NSW, the paragraph
before (9.1.3): `Frob_𝔓` is the unique such element; recalled from algebraic number theory.) -/
-- blueprint: thm:frobenius-functoriality
theorem frobenius_eq_of_forall [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (w : FinitePlace L) (hw : w.ramificationIdx K = 1) {σ : Gal(L/K)}
    (hσ : σ ∈ Place.decompositionGroup K (Sum.inl w))
    (h : ∀ x ∈ w.val, w.val.valuation
      (σ x - x ^ Nat.card (IsLocalRing.ResidueField (w.comap K).val)) < 1) :
    frobenius K w = σ := by
  have := isGalois_completion K w
  have hunr := (isUnramified_completion_iff K w).1 hw
  set q := Nat.card (IsLocalRing.ResidueField (w.comap K).val)
  set σ' := decompositionGroupMulEquivGal K w ⟨σ, hσ⟩ with hσ'def
  have hσ' (x : L) : σ' (algebraMap L w.completion x) = algebraMap L w.completion (σ x) :=
    decompositionGroupMulEquivGal_apply K w ⟨σ, hσ⟩ x
  have hq : Nat.card (𝒪[(w.comap K).completion] ⧸ 𝓂[(w.comap K).completion]) = q :=
    (Nat.card_congr (HeightOneSpectrum.residueFieldEquivIntegerAdicCompletion K
      (w.comap K).toHeightOneSpectrum).toEquiv).symm
  -- `σ̂` reduces to the `q`-power map, like local-cft's Frobenius
  have hres : LocalField.galResidueHom (w.comap K).completion w.completion σ' =
      LocalField.galResidueHom (w.comap K).completion w.completion
        (LocalField.frobenius (w.comap K).completion w.completion) := by
    refine AlgEquiv.ext fun y ↦ ?_
    rw [LocalField.galResidueHom_apply_of_isArithFrobAt _ _
      (LocalField.isArithFrobAt_frobenius _ _), hq]
    -- `y` is the residue class of an element `r` of `𝒪_w`
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr⟩ := HeightOneSpectrum.residue_comp_toIntegerAdicCompletion_surjective L
      w.toHeightOneSpectrum (IsLocalRing.residue _ y)
    have hry : Ideal.Quotient.mk 𝓂[w.completion] y = Ideal.Quotient.mk 𝓂[w.completion]
        (HeightOneSpectrum.toIntegerAdicCompletion L w.toHeightOneSpectrum r) := hr.symm
    rw [hry, LocalField.galResidueHom_apply_mk, ← map_pow, Ideal.Quotient.eq,
      mem_maximalIdeal_iff_lt_one Valued.v]
    -- `σ̂ r - r ^ q` is the image of `σ r - r ^ q`, of valuation `< 1`
    have hσr : ((σ' • HeightOneSpectrum.toIntegerAdicCompletion L w.toHeightOneSpectrum r :
          𝒪[w.completion]) : w.completion) -
        ((HeightOneSpectrum.toIntegerAdicCompletion L w.toHeightOneSpectrum r) ^ q :
          𝒪[w.completion]) =
        algebraMap L w.completion (σ (r : L) - (r : L) ^ q) := by
      rw [LocalField.coe_smul_integer, SubmonoidClass.coe_pow,
        HeightOneSpectrum.coe_toIntegerAdicCompletion, IsScalarTower.algebraMap_apply w.val L,
        hσ', map_sub, map_pow]
      rfl
    have hval : Valued.v (algebraMap L w.completion (σ (r : L) - (r : L) ^ q)) =
        w.toHeightOneSpectrum.valuation L (σ (r : L) - (r : L) ^ q) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ _
    rw [AddSubgroupClass.coe_sub, hσr, hval]
    exact (IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv w.val).lt_one_iff_lt_one.2
      (h r r.property)
  -- reduction is injective on `Gal(L_w / K_v)`
  have h1 := hunr.galResidueHom_bijective.1 hres
  rw [frobenius, ← h1, hσ'def, MulEquiv.symm_apply_apply]

/-- The valuation of the translate `g • A` of a valuation subring: `(g • A)(x) < 1` iff
`A(g⁻¹ x) < 1` (`ValuationSubring.pointwise_smul_eq_comap`, `ValuationSubring.mem_nonunits_comap`).
(Not in NSW; bookkeeping.) -/
-- blueprint: thm:frobenius-functoriality
theorem _root_.ValuationSubring.valuation_pointwise_smul_lt_one_iff {G : Type*} [Group G]
    [MulSemiringAction G L] (g : G) (A : ValuationSubring L) (x : L) :
    (g • A).valuation x < 1 ↔ A.valuation (g⁻¹ • x) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.pointwise_smul_eq_comap, ValuationSubring.mem_nonunits_comap]
  rfl

/-- The valuation of the restriction `w|_K` of a finite place: `w|_K (x) < 1` iff `w(x) < 1`
(`ValuationSubring.mem_nonunits_comap`). (Not in NSW; bookkeeping.) -/
-- blueprint: thm:frobenius-functoriality
theorem valuation_comap_lt_one_iff [Algebra.IsAlgebraic K L] (w : FinitePlace L) (x : K) :
    (w.comap K).val.valuation x < 1 ↔ w.val.valuation (algebraMap K L x) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff]
  exact ValuationSubring.mem_nonunits_comap

/-- **The Frobenius of a conjugate place**: for `L / K` finite Galois, `γ ∈ Gal(L/K)` and finite
places `w' = γ w` over a place `v` unramified in `L`, `Frob_{w'} = γ Frob_w γ⁻¹`: the conjugate is
in `G_{γ w} = γ G_w γ⁻¹` and satisfies the congruence on `𝒪_{γ w} = γ 𝒪_w`, so it is the
Frobenius (`frobenius_eq_of_forall`). (NSW, the paragraph before (9.1.3): the Frobenius elements of
the places over `𝔭` form a conjugacy class.) -/
-- blueprint: thm:frobenius-functoriality
theorem frobenius_smul [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] {w w' : FinitePlace L} {γ : Gal(L/K)} (h : γ • w.val = w'.val)
    (hv : (w.comap K).IsUnramifiedIn L) :
    frobenius K w' = γ * frobenius K w * γ⁻¹ := by
  set x : Place L := Sum.inl w with hx
  set x' : Place L := Sum.inl w' with hx'
  have hinl : γ • x = x' := congrArg Sum.inl (Subtype.ext h)
  have hcomap : w'.comap K = w.comap K := by
    have := Place.comap_smul (K := K) γ x
    rw [hinl] at this
    exact Sum.inl_injective this
  have hF : frobenius K w • x = x :=
    (((decompositionGroupMulEquivGal K w).symm _).property :
      frobenius K w ∈ Place.decompositionGroup K x)
  refine frobenius_eq_of_forall K w' (hv w' hcomap) ?_ fun y hy ↦ ?_
  · -- `γ Frob_w γ⁻¹` stabilises `γ w`
    have hmem : γ * frobenius K w * γ⁻¹ ∈ MulAction.stabilizer Gal(L/K) x' := by
      rw [MulAction.mem_stabilizer_iff, ← hinl, mul_smul, mul_smul, inv_smul_smul, hF]
    exact hmem
  · -- the congruence on `𝒪_{γ w} = γ 𝒪_w`
    rw [← h, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem] at hy
    rw [← h, ValuationSubring.valuation_pointwise_smul_lt_one_iff, hcomap]
    have := isArithFrobAt_frobenius K w hv _ hy
    rw [smul_sub, smul_pow', AlgEquiv.smul_def, AlgEquiv.smul_def, AlgEquiv.mul_apply,
      AlgEquiv.mul_apply, ← AlgEquiv.mul_apply γ⁻¹ γ, inv_mul_cancel, AlgEquiv.one_apply]
    exact this

/-- `(w|_M)|_K = w|_K` for a tower `K ⊆ M ⊆ L`. -/
-- blueprint: thm:frobenius-functoriality
theorem comap_comap {M : Type} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    [Algebra.IsAlgebraic K M] [Algebra.IsAlgebraic M L] [Algebra.IsAlgebraic K L]
    (w : FinitePlace L) : (w.comap M).comap K = w.comap K :=
  Subtype.ext (congrArg w.val.comap (IsScalarTower.algebraMap_eq K M L).symm)

/-- **The Frobenius restricts to Galois subextensions**: for `L / K` finite Galois, a Galois
subextension `M / K` and a finite place `w` of `L` over a place `v` unramified in `L` and in `M`,
`Frob_w(L/K)|_M = Frob_{w|_M}(M/K)`. The restriction stabilises `w|_M = w ∩ M` and satisfies the
congruence on `𝒪_{w|_M} = 𝒪_w ∩ M`, so it is the Frobenius (`frobenius_eq_of_forall`). (NSW, the
paragraph before (9.1.3); standard.) -/
-- blueprint: thm:frobenius-functoriality
theorem restrictNormalHom_frobenius [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] {M : Type} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    [IsGlobalField M] [FiniteDimensional K M] [FiniteDimensional M L] [IsGalois K M]
    (w : FinitePlace L) (hw : (w.comap K).IsUnramifiedIn L) (hu : (w.comap K).IsUnramifiedIn M) :
    AlgEquiv.restrictNormalHom M (frobenius K w) = frobenius K (w.comap M) := by
  have hcomap := comap_comap K (M := M) w
  set σ := frobenius K w
  have hσ (y : M) : algebraMap M L (AlgEquiv.restrictNormalHom M σ y) = σ (algebraMap M L y) :=
    AlgEquiv.restrictNormal_commutes σ M y
  have hσ' (y : M) :
      algebraMap M L ((AlgEquiv.restrictNormalHom M σ)⁻¹ y) = σ⁻¹ (algebraMap M L y) := by
    rw [← map_inv]
    exact AlgEquiv.restrictNormal_commutes σ⁻¹ M y
  set x : Place L := Sum.inl w
  have hF : σ • x = x :=
    (((decompositionGroupMulEquivGal K w).symm _).property : σ ∈ Place.decompositionGroup K x)
  have hσw : σ • w.val = w.val := congrArg Subtype.val (Sum.inl_injective hF)
  refine (frobenius_eq_of_forall K (w.comap M) (hu _ hcomap) ?_ fun y hy ↦ ?_).symm
  · -- the restriction stabilises `w|_M`
    set u : Place M := Sum.inl (w.comap M)
    have hmem : AlgEquiv.restrictNormalHom M σ • u = u := by
      refine congrArg Sum.inl (Subtype.ext (SetLike.ext fun y ↦ ?_))
      have e1 (z : M) : z ∈ (w.comap M).val ↔ algebraMap M L z ∈ w.val := Iff.rfl
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, e1, e1, AlgEquiv.smul_def, hσ']
      conv_rhs => rw [← hσw, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      rfl
    exact (hmem : AlgEquiv.restrictNormalHom M σ ∈ MulAction.stabilizer Gal(M/K) u)
  · -- the congruence on `𝒪_{w|_M} = 𝒪_w ∩ M`
    rw [valuation_comap_lt_one_iff, map_sub, map_pow, hσ, hcomap]
    exact isArithFrobAt_frobenius K w hw _ hy

/-- **The Frobenius in a tower**: for `L / K` finite Galois, an intermediate field `E` and a finite
place `w` of `L` such that `w|_E` has residue degree `f(w|_E | v) = 1` over `v = w|_K`, with `v`
unramified in `L`, the Frobenius of `w` over `E` is the Frobenius of `w` over `K`: it lies in `G_w`
and satisfies the congruence with `q_{w|_E} = q_v` (`natCard_residueField_eq_pow_inertiaDeg`), so it
is `Frob_w(L/K)` (`frobenius_eq_of_forall`). (NSW, the paragraph before (9.1.3); standard: the
Frobenius of `L / E` at `w` is `Frob_w(L/K) ^ f(w|_E | v)`.) -/
-- blueprint: thm:frobenius-functoriality
theorem restrictScalars_frobenius [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] {E : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    [IsGlobalField E] [FiniteDimensional K E] [FiniteDimensional E L] [IsGalois E L]
    (w : FinitePlace L) (hw : (w.comap K).IsUnramifiedIn L) (hwE : (w.comap E).IsUnramifiedIn L)
    (hf : (w.comap E).inertiaDeg K = 1) :
    (frobenius E w).restrictScalars K = frobenius K w := by
  have hcomap := comap_comap K (M := E) w
  -- `q_{w|_E} = q_v`
  have hq : Nat.card (IsLocalRing.ResidueField (w.comap E).val) =
      Nat.card (IsLocalRing.ResidueField (w.comap K).val) := by
    rw [natCard_residueField_eq_pow_inertiaDeg K (w.comap E), hf, pow_one, hcomap]
  set σ := frobenius E w
  set x : Place L := Sum.inl w
  have hF : σ • x = x :=
    (((decompositionGroupMulEquivGal E w).symm _).property : σ ∈ Place.decompositionGroup E x)
  have hσw : σ • w.val = w.val := congrArg Subtype.val (Sum.inl_injective hF)
  refine (frobenius_eq_of_forall K w (hw w rfl) ?_ fun y hy ↦ ?_).symm
  · have hmem : σ.restrictScalars K • x = x := by
      refine congrArg Sum.inl (Subtype.ext (SetLike.ext fun y ↦ ?_))
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      conv_rhs => rw [← hσw, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      rfl
    exact (hmem : σ.restrictScalars K ∈ MulAction.stabilizer Gal(L/K) x)
  · have := isArithFrobAt_frobenius E w hwE y hy
    rw [hq] at this
    exact this

end IsGlobalField.FinitePlace
