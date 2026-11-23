/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.SecondInequality.Chevalley
public import GlobalClassFieldTheory.SecondInequality.ArtinSchreier

/-!
# The second inequality and the class field axiom

For every cyclic extension `L / K` of global fields of degree `n`, `[C_K : N_{L/K} C_L] ≤ n`: the
Kummer case (`μ_p ⊆ K`, prime degree `p ≠ char K`) and the Artin–Schreier case (`p = char K`)
extend to all cyclic extensions by base change to `K(μ_p)` (degree prime to `p`) and by induction
along a composition series. With the first inequality this is NSW's class field axiom (8.1.1):
`#Ĥ⁰(G, C_L) = [C_K : N C_L] = n`, `Ĥ^{-1}(G, C_L) = 0`, hence `H¹(G, C_L) = 0` and
`#H²(G, C_L) = n`.

## Main definitions

* `IsGlobalField.IdeleClassGroup.galRepResIso`: `C_L` restricted to `Gal(L/K') ≤ Gal(L/K)` is the
  `Gal(L/K')`-module `C_L`.

## Main statements

* `IsGlobalField.IdeleClassGroup.restrictScalars_smul` (and `IsGlobalField.AdeleRing.*`,
  `IsGlobalField.IdeleGroup.*`, `IsGlobalField.Place.completionEquivOfSMulEq_restrictScalars`):
  the Galois action on `𝔸_L`, `J_L`, `C_L` does not depend on the base.
* `IsGlobalField.IdeleClassGroup.norm_map_eq_prod_smul`: `C_{K'} → C_K → C_L` is `x ↦ ∏_σ σ x`
  (from `IsGlobalField.IdeleGroup.norm_map_eq_prod_smul` on idèles); on the way
  `Algebra.algebraMap_norm_eq_prod_of_isComplement` (`N_{K'/K}(x) = ∏_{σ ∈ T} σ x` in `L`),
  `Algebra.continuous_norm_of_finiteDimensional` and `IsGlobalField.Place.continuous_algebraNorm`
  (local norms are continuous).
* `IsGlobalField.IdeleClassGroup.index_norm_le_of_isCyclic_prime`,
  `IsGlobalField.IdeleClassGroup.index_norm_le_of_isCyclic`: the second inequality.
* `IsGlobalField.IdeleClassGroup.index_norm_eq_finrank_of_isCyclic`,
  `IsGlobalField.IdeleClassGroup.isZero_groupCohomology_one_of_isCyclic`,
  `IsGlobalField.IdeleClassGroup.natCard_groupCohomology_two_of_isCyclic`: the class field axiom.

## Implementation notes

This file formalises the nodes `thm:idele-class-base-change`, `thm:second-inequality-reduction` and
`thm:second-inequality` of blueprint chapter `chap:second-inequality`. The corestriction in degree
`0` is stated with a left transversal of `Gal(L/K') ≤ Gal(L/K)` (`Subgroup.IsComplement`).

Base change (`thm:idele-class-base-change`). The isomorphism `IdeleClassGroup.galRepResIso` is the
identity of `C_L`: for `σ ∈ Gal(L/K')`, the continuous extensions `σ_v : L_v → L_{σ v}` built from
`σ ∈ Gal(L/K')` and from its image in `Gal(L/K)` are the same map (both are built from the ring
automorphism `σ` of `L`, and the two actions on the places agree; the per-case proof of
`Place.completionEquivOfSMulEq_restrictScalars` is `rfl`), so the two actions on `𝔸_L`, `J_L` and
`C_L` agree. The corestriction formula is proved on idèles, place by place, by density rather than
by decomposing the local norms into conjugates: at a place `w ∣ v` both `w`-components of
`IdeleGroup.norm_map_eq_prod_smul` are continuous functions of the components at the places
`u ∣ v` of `K'` (the local norms are continuous, `Place.continuous_algebraNorm`, the
determinant of a matrix of continuous linear forms), they agree on the image of `K'`, where the left
side is the field norm (`Place.algebraMap_norm_eq_finprod`, NSW's `K' ⊗_K K_v = ∏_{u ∣ v} K'_u`) and
the field norm is the product of the conjugates over a left transversal
(`Algebra.algebraMap_norm_eq_prod_of_isComplement`), and that image is dense in `∏_{u ∣ v} K'_u` by
weak approximation (`Place.denseRange_algebraMap_pi_comap_eq`). The two generic lemmas
`Algebra.algebraMap_norm_eq_prod_of_isComplement` and `Algebra.continuous_norm_of_finiteDimensional`
are stated in the namespace Mathlib would use, directly above their users (upstream suggestions in
`dashboard/upstream-suggestions.md`, under these lemma names).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1,
  (8.1.1); the proof of (8.1.1) is not in NSW

## Tags

second inequality, class field axiom, idèle class group, norm index
-/

@[expose] public noncomputable section

open CategoryTheory

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

variable {L} in
/-- For `K ⊆ K' ⊆ L` and `σ ∈ Gal(L/K')`, the continuous extension `σ_v : L_v → L_w` of `σ` does
not depend on whether `σ` is viewed in `Gal(L/K')` or in `Gal(L/K)`: at a finite and at an
infinite place both are built from the same ring automorphism `σ` of `L`, and the two actions on
the places agree. (Not in NSW; the base-independence of NSW VIII §1's `σ : K_𝔓 → K_{σ𝔓}`.) -/
-- blueprint: thm:idele-class-base-change
theorem Place.completionEquivOfSMulEq_restrictScalars {K' : Type} [Field K'] [Algebra K K']
    [Algebra K' L] [IsScalarTower K K' L] (σ : Gal(L/K')) :
    ∀ {v w : Place L} (h : AlgEquiv.restrictScalars K σ • v = w) (h' : σ • v = w)
      (y : v.completion),
      Place.completionEquivOfSMulEq (AlgEquiv.restrictScalars K σ) h y =
        Place.completionEquivOfSMulEq σ h' y
  | .inl _, .inl _, _, _, _ => rfl
  | .inr _, .inr _, _, _, _ => rfl
  | .inl _, .inr _, h, _, _ => (Sum.inl_ne_inr h).elim
  | .inr _, .inl _, h, _, _ => (Sum.inr_ne_inl h).elim

variable {L} in
/-- For `K ⊆ K' ⊆ L`, the Galois action on `𝔸_L` does not depend on the base: `σ ∈ Gal(L/K')`
acts as its image in `Gal(L/K)`, componentwise by
`Place.completionEquivOfSMulEq_restrictScalars`. (NSW VIII §1, implicit.) -/
-- blueprint: thm:idele-class-base-change
@[simp]
theorem AdeleRing.restrictScalars_smul {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] (σ : Gal(L/K')) (x : AdeleRing L) :
    AlgEquiv.restrictScalars K σ • x = σ • x :=
  Subtype.ext <| funext fun _ => Place.completionEquivOfSMulEq_restrictScalars K σ _ _ _

variable {L} in
/-- For `K ⊆ K' ⊆ L`, the Galois action on `J_L` does not depend on the base
(`AdeleRing.restrictScalars_smul`). (NSW VIII §1, implicit.) -/
-- blueprint: thm:idele-class-base-change
@[simp]
theorem IdeleGroup.restrictScalars_smul {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] (σ : Gal(L/K')) (x : IdeleGroup L) :
    AlgEquiv.restrictScalars K σ • x = σ • x :=
  Units.ext (AdeleRing.restrictScalars_smul K σ x.val)

variable {L} in
/-- For `K ⊆ K' ⊆ L`, the Galois action on `C_L` does not depend on the base: on representatives
this is `IdeleGroup.restrictScalars_smul`. (NSW VIII §1, implicit.) -/
-- blueprint: thm:idele-class-base-change
@[simp]
theorem IdeleClassGroup.restrictScalars_smul {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] [IsGlobalField L] (σ : Gal(L/K')) (x : IdeleClassGroup L) :
    AlgEquiv.restrictScalars K σ • x = σ • x := by
  induction x using QuotientGroup.induction_on with
  | H y => exact congrArg QuotientGroup.mk (IdeleGroup.restrictScalars_smul K σ y)

/-- **Base change for idèle classes**: for `K ⊆ K' ⊆ L`, the restriction of the `Gal(L/K)`-module
`C_L` along `Gal(L/K') ≤ Gal(L/K)` is the `Gal(L/K')`-module `C_L` (the identity of `C_L`: the
Galois action on `J_L` does not depend on the base, `IdeleClassGroup.restrictScalars_smul`).
(NSW VIII §1.) -/
-- blueprint: thm:idele-class-base-change
def IdeleClassGroup.galRepResIso (K' : Type) [Field K'] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] [IsGlobalField L] :
    Rep.res (AlgEquiv.restrictScalarsHom K : Gal(L/K') →* Gal(L/K))
        (IdeleClassGroup.galRep K L) ≅
      IdeleClassGroup.galRep K' L :=
  Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℤ _) fun σ => LinearMap.ext fun x =>
    congrArg Additive.ofMul (IdeleClassGroup.restrictScalars_smul K σ x.toMul))

end IsGlobalField

/-- **The norm is the product of the conjugates over a left transversal**: for `K ⊆ K' ⊆ L` with
`L / K` finite Galois and a left transversal `T` of `Gal(L/K') ≤ Gal(L/K)`,
`N_{K'/K}(x) = ∏_{σ ∈ T} σ x` in `L` for `x ∈ K'`. Over an algebraic closure `E` of `L`,
`N_{K'/K}(x)` is the product of the images of `x` under the `K`-embeddings `K' → E` (Mathlib's
`Algebra.norm_eq_prod_embeddings`); `σ ↦ σ|_{K'}` maps `T` injectively to them (if `σ, τ ∈ T` agree
on `K'`, then `σ⁻¹ τ ∈ Gal(L/K')`, so `σ = τ`), and both sets have `[K' : K]` elements
(`#T = [Gal(L/K) : Gal(L/K')]`, Mathlib's `AlgHom.card`). (Not in NSW; standard.) -/
-- blueprint: thm:idele-class-base-change
theorem Algebra.algebraMap_norm_eq_prod_of_isComplement {K K' L : Type*} [Field K] [Field K']
    [Field L] [Algebra K K'] [Algebra K' L] [Algebra K L] [IsScalarTower K K' L]
    [FiniteDimensional K L] [IsGalois K L] {T : Finset Gal(L/K)}
    (hT : Subgroup.IsComplement (T : Set Gal(L/K))
      (AlgEquiv.restrictScalarsHom K : Gal(L/K') →* Gal(L/K)).range)
    (x : K') :
    algebraMap K L (Algebra.norm K x) = ∏ σ ∈ T, σ (algebraMap K' L x) := by
  classical
  have : FiniteDimensional K K' := FiniteDimensional.left K K' L
  have : FiniteDimensional K' L := FiniteDimensional.right K K' L
  have : Algebra.IsSeparable K K' := Algebra.isSeparable_tower_bot_of_isSeparable K K' L
  have : IsGalois K' L := IsGalois.tower_top_of_isGalois K K' L
  let E := AlgebraicClosure L
  -- the `K`-embeddings `K' → L → E` given by the elements of `T`
  let φ : T → (K' →ₐ[K] E) := fun σ =>
    ((IsScalarTower.toAlgHom K L E).comp (σ.val : L →ₐ[K] L)).comp
      (IsScalarTower.toAlgHom K K' L)
  have hφ (σ : T) (y : K') : φ σ y = algebraMap L E (σ.val (algebraMap K' L y)) := rfl
  -- `φ` is injective: if `σ, τ ∈ T` agree on `K'`, then `σ⁻¹ τ ∈ Gal(L/K')`, so `σ = τ`
  have hinj : Function.Injective φ := by
    intro σ τ h
    have hfix (y : K') : (σ.val⁻¹ * τ.val) (algebraMap K' L y) = algebraMap K' L y := by
      have : σ.val (algebraMap K' L y) = τ.val (algebraMap K' L y) :=
        (algebraMap L E).injective (by rw [← hφ σ y, ← hφ τ y, h])
      rw [AlgEquiv.mul_apply, ← this, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    let ρ : Gal(L/K') := { (σ.val⁻¹ * τ.val).toRingEquiv with commutes' := hfix }
    have hρ : AlgEquiv.restrictScalarsHom K ρ = σ.val⁻¹ * τ.val := AlgEquiv.ext fun _ => rfl
    have := hT.1 (a₁ := (⟨σ.val, σ.property⟩, ⟨_, ρ, hρ⟩))
      (a₂ := (⟨τ.val, τ.property⟩, 1)) (by simp)
    exact Subtype.ext (congrArg (fun p => p.1.val) this)
  -- `#T = [Gal(L/K) : Gal(L/K')] = [K' : K] = #Hom_K(K', E)`
  have hcard : Nat.card (K' →ₐ[K] E) ≤ Nat.card T := by
    have h1 : Nat.card T =
        (AlgEquiv.restrictScalarsHom K : Gal(L/K') →* Gal(L/K)).range.index :=
      hT.card_left
    have h2 := (AlgEquiv.restrictScalarsHom K : Gal(L/K') →* Gal(L/K)).range.index_mul_card
    rw [Nat.card_congr
        (MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective K)).toEquiv.symm,
      IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
      ← Module.finrank_mul_finrank K K' L, ← h1] at h2
    rw [Nat.card_eq_fintype_card (α := K' →ₐ[K] E), AlgHom.card,
      Nat.eq_of_mul_eq_mul_right Module.finrank_pos h2]
  have hbij := hinj.bijective_of_nat_card_le hcard
  apply (algebraMap L E).injective
  rw [← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings K E x, map_prod,
    ← Finset.prod_coe_sort T]
  exact (Fintype.prod_bijective φ hbij _ _ fun σ => (hφ σ x).symm).symm

/-- The norm of a finite-dimensional topological algebra over a complete nontrivially normed field
`𝕜` is continuous: in a basis it is the determinant of the matrix of multiplication, whose entries
are linear forms, continuous on a finite-dimensional Hausdorff topological vector space (Mathlib's
`LinearMap.continuous_of_finiteDimensional`). (Not in NSW; standard.) -/
-- blueprint: thm:idele-class-base-change
theorem Algebra.continuous_norm_of_finiteDimensional {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    [Algebra 𝕜 E] [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E] :
    Continuous (Algebra.norm 𝕜 : E → 𝕜) := by
  let b := Module.finBasis 𝕜 E
  have : (Algebra.norm 𝕜 : E → 𝕜) = fun x => (Algebra.leftMulMatrix b x).det :=
    funext fun x => Algebra.norm_eq_matrix_det b x
  rw [this]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have : (fun x => Algebra.leftMulMatrix b x i j) =
      (b.coord i).comp (LinearMap.mulRight 𝕜 (b j)) := by
    funext x
    simp [Algebra.leftMulMatrix_eq_repr_mul]
  rw [this]
  exact LinearMap.continuous_of_finiteDimensional _

namespace IsGlobalField

open scoped WithZero in
/-- The norm `N_{E/K_v} : E → K_v` of a finite-dimensional Hausdorff topological algebra `E` over
a completion `K_v` is continuous: `K_v` is a complete nontrivially normed field inducing its
topology (as in `Place.isClosed_of_finiteDimensional`: a rank-one normalisation of the discrete
valuation at a finite place, the absolute value at an infinite place), so
`Algebra.continuous_norm_of_finiteDimensional` applies. (Not in NSW; standard.) -/
-- blueprint: thm:idele-class-base-change
theorem Place.continuous_algebraNorm {K : Type*} [Field K] (v : Place K) {E : Type*}
    [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    [hE : Algebra v.completion E] [hc : ContinuousSMul v.completion E]
    [hf : FiniteDimensional v.completion E] :
    Continuous (Algebra.norm v.completion : E → v.completion) := by
  rcases v with v | v
  · let : (Valued.v : Valuation v.completion ℤᵐ⁰).RankOne :=
      Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two
    let : NontriviallyNormedField v.completion :=
      Valued.toNontriviallyNormedField v.completion ℤᵐ⁰
    let : Algebra v.completion E := hE
    have : ContinuousSMul v.completion E := hc
    have : FiniteDimensional v.completion E := hf
    exact Algebra.continuous_norm_of_finiteDimensional (𝕜 := v.completion)
  · have hiso := NumberField.InfinitePlace.Completion.isometry_extensionEmbedding v
    have h2 : ‖(2 : v.Completion)‖ = 2 := by
      rw [← hiso.norm_map_of_map_zero (map_zero _), map_ofNat, Complex.norm_ofNat]
    let : NontriviallyNormedField v.Completion :=
      .ofNormNeOne ⟨2, fun h => by simp [h] at h2, by rw [h2]; norm_num⟩
    let : Algebra v.Completion E := hE
    have : ContinuousSMul v.Completion E := hc
    have : FiniteDimensional v.Completion E := hf
    exact Algebra.continuous_norm_of_finiteDimensional (𝕜 := v.Completion)

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- **Corestriction in degree `0` on idèles**: for `K ⊆ K' ⊆ L` with `L / K` Galois and a left
transversal `T` of `Gal(L/K') ≤ Gal(L/K)`, the composite `J_{K'} → J_K → J_L` of the idèlic norm
and the embedding is `α ↦ ∏_{σ ∈ T} σ α`. (NSW VIII §1: the local norms are products of
conjugates.)

At a place `w` of `L` over `v` of `K`, the two `w`-components are continuous functions `F`, `G` of
the components `(α_u)_{u ∣ v}` of `α` at the places of `K'` over `v`:
`F(β) = ∏_{u ∣ v} N_{K'_u/K_v}(β_u)` (`IdeleGroup.norm_apply`; the local norms are continuous,
`Place.continuous_algebraNorm`) and `G(β) = ∏_{σ ∈ T} σ_{σ⁻¹ w}(β_{(σ⁻¹ w)|_{K'}})`
(`AdeleRing.smul_apply`; `σ_{σ⁻¹ w}` is continuous). They agree on the image of `x ∈ K'`, where `F`
is `N_{K'/K}(x)` (`Place.algebraMap_norm_eq_finprod`) and `G` is `∏_{σ ∈ T} σ x`
(`Place.completionEquivOfSMulEq_algebraMap`), equal by
`Algebra.algebraMap_norm_eq_prod_of_isComplement`; this image is dense in `∏_{u ∣ v} K'_u` (weak
approximation, `Place.denseRange_algebraMap_pi_comap_eq`) and `L_w` is Hausdorff, so `F = G`. -/
-- blueprint: thm:idele-class-base-change
theorem IdeleGroup.norm_map_eq_prod_smul (K' : Type) [Field K'] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] [IsGlobalField K] [IsGlobalField K'] [FiniteDimensional K K']
    [FiniteDimensional K' L] [FiniteDimensional K L] [IsGalois K L] (T : Finset Gal(L/K))
    (hT : Subgroup.IsComplement (T : Set Gal(L/K))
      (AlgEquiv.restrictScalarsHom K : Gal(L/K') →* Gal(L/K)).range)
    (α : IdeleGroup K') :
    IdeleGroup.map K L (IdeleGroup.norm K K' α) = ∏ σ ∈ T, σ • IdeleGroup.map K' L α := by
  classical
  refine Units.ext (DFunLike.ext _ _ fun w => ?_)
  have : Finite {u : Place K' // u.comap K = w.comap K} :=
    (Place.finite_comap_eq (L := K') (w.comap K)).to_subtype
  let : Fintype {u : Place K' // u.comap K = w.comap K} := Fintype.ofFinite _
  have (u : {u : Place K' // u.comap K = w.comap K}) : u.val.LiesOver (w.comap K) := ⟨u.property⟩
  -- the place of `K'` below `σ⁻¹ w` lies over `w|_K`
  have hσ (σ : Gal(L/K)) : ((σ⁻¹ • w).comap K').comap K = w.comap K := by
    rw [Place.comap_comap, Place.comap_smul]
  -- the two `w`-components as functions of the components at the places `u ∣ w|_K` of `K'`
  let F : (∀ u : {u : Place K' // u.comap K = w.comap K}, u.val.completion) → w.completion :=
    fun β => algebraMap (w.comap K).completion w.completion
      (∏ u, Algebra.norm (w.comap K).completion (β u))
  let G : (∀ u : {u : Place K' // u.comap K = w.comap K}, u.val.completion) → w.completion :=
    fun β => ∏ σ ∈ T, Place.completionEquivOfSMulEq σ (smul_inv_smul σ w)
      (algebraMap ((σ⁻¹ • w).comap K').completion (σ⁻¹ • w).completion
        (β ⟨(σ⁻¹ • w).comap K', hσ σ⟩))
  -- they are continuous and agree on the dense image of `K'`
  have hFG : F = G := by
    refine (Place.denseRange_algebraMap_pi_comap_eq (w.comap K)).equalizer ?_ ?_
      (funext fun x => ?_)
    · exact (continuous_algebraMap _ _).comp (continuous_finsetProd _ fun u _ =>
        (Place.continuous_algebraNorm _).comp (continuous_apply u))
    · exact continuous_finsetProd _ fun σ _ =>
        (Place.continuous_completionEquivOfSMulEq σ _).comp
          ((continuous_algebraMap _ _).comp (continuous_apply _))
    · simp only [Function.comp_apply, F, G]
      rw [← finprod_eq_prod_of_fintype, ← Place.algebraMap_norm_eq_finprod,
        Place.algebraMap_completion_algebraMap,
        Algebra.algebraMap_norm_eq_prod_of_isComplement hT, map_prod]
      refine Finset.prod_congr rfl fun σ _ => ?_
      rw [Place.algebraMap_completion_algebraMap, Place.completionEquivOfSMulEq_algebraMap]
  have h := congrFun hFG fun u => (α : AdeleRing K') u.val
  simp only [F, G] at h
  rw [Units.coe_prod, show ((∏ σ ∈ T, ((σ • IdeleGroup.map K' L α : IdeleGroup L) :
      AdeleRing L)) w) = AdeleRing.evalRingHom L w (∏ σ ∈ T, ((σ • IdeleGroup.map K' L α :
        IdeleGroup L) : AdeleRing L)) from rfl, map_prod]
  refine (congrArg _ ((IdeleGroup.norm_apply K K' α (w.comap K)).trans
    (finprod_eq_prod_of_fintype _))).trans (h.trans ?_)
  rfl

/-- **Corestriction in degree `0`**: for `K ⊆ K' ⊆ L` with `L / K` Galois and a left transversal
`T` of `Gal(L/K') ≤ Gal(L/K)`, the composite `C_{K'} → C_K → C_L` of the norm and the transition
map is `x ↦ ∏_{σ ∈ T} σ x`: on representatives this is `IdeleGroup.norm_map_eq_prod_smul`.
(NSW VIII §1.) -/
-- blueprint: thm:idele-class-base-change
theorem IdeleClassGroup.norm_map_eq_prod_smul (K' : Type) [Field K'] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] [IsGlobalField K] [IsGlobalField K'] [IsGlobalField L]
    [FiniteDimensional K K'] [FiniteDimensional K' L] [FiniteDimensional K L] [IsGalois K L]
    (T : Finset Gal(L/K))
    (hT : Subgroup.IsComplement (T : Set Gal(L/K))
      (AlgEquiv.restrictScalarsHom K : Gal(L/K') →* Gal(L/K)).range)
    (x : IdeleClassGroup K') :
    IdeleClassGroup.map K L (IdeleClassGroup.norm K K' x) =
      ∏ σ ∈ T, σ • IdeleClassGroup.map K' L x := by
  induction x using QuotientGroup.induction_on with
  | H α =>
    exact (congrArg QuotientGroup.mk (IdeleGroup.norm_map_eq_prod_smul K L K' T hT α)).trans
      (map_prod (QuotientGroup.mk' (IdeleGroup.principalSubgroup L)) _ T)

/-- **The second inequality, prime degree**: for `L / K` cyclic of prime degree `p`,
`[C_K : N_{L/K} C_L] ≤ p` (reduction to `μ_p ⊆ K` by base change to `K(μ_p)`, and to the
Artin–Schreier case if `p = char K`). (NSW (8.1.1); proof not in NSW.) -/
-- blueprint: thm:second-inequality-reduction
theorem IdeleClassGroup.index_norm_le_of_isCyclic_prime [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] (p : ℕ) [Fact p.Prime]
    (hL : Module.finrank K L = p) :
    (IdeleClassGroup.norm K L).range.index ≤ p :=
  sorry

/-- **The second inequality**: for every cyclic `L / K` of degree `n`, `[C_K : N_{L/K} C_L] ≤ n`
(induction along a composition series of the cyclic group). (NSW (8.1.1); proof not in NSW.) -/
-- blueprint: thm:second-inequality-reduction
theorem IdeleClassGroup.index_norm_le_of_isCyclic [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    (IdeleClassGroup.norm K L).range.index ≤ Module.finrank K L :=
  sorry

/-- **The class field axiom**, degree `0`: for `L / K` cyclic of degree `n`,
`[C_K : N_{L/K} C_L] = #Ĥ⁰(G, C_L) = n`. (NSW (8.1.1); proof not in NSW.) -/
-- blueprint: thm:second-inequality
theorem IdeleClassGroup.index_norm_eq_finrank_of_isCyclic [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    (IdeleClassGroup.norm K L).range.index = Module.finrank K L :=
  sorry

/-- **The class field axiom**, degree `1`: for `L / K` cyclic, `H¹(G, C_L) = 0`
(`Ĥ^{-1}(G, C_L) = 0` by the Herbrand quotient, and periodicity). -/
-- blueprint: thm:second-inequality
theorem IdeleClassGroup.isZero_groupCohomology_one_of_isCyclic [IsGlobalField K]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    Limits.IsZero (groupCohomology (IdeleClassGroup.galRep K L) 1) :=
  sorry

/-- **The class field axiom**, degree `2`: for `L / K` cyclic of degree `n`, `#H²(G, C_L) = n`. -/
-- blueprint: thm:second-inequality
theorem IdeleClassGroup.natCard_groupCohomology_two_of_isCyclic [IsGlobalField K]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    Nat.card (groupCohomology (IdeleClassGroup.galRep K L) 2) = Module.finrank K L :=
  sorry

end IsGlobalField
