/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.AdeleRing
public import GlobalClassFieldTheory.Galois.DecompositionGroup
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations
public import LocalClassFieldTheory.Foundations.GaloisUnitsMap

/-!
# The Galois action on adèles, idèles and idèle classes

For a finite extension `L / K` of global fields, `𝔸_K` embeds in `𝔸_L` componentwise, and for
`L / K` Galois the group `Gal(L/K)` acts on `𝔸_L`, `J_L` and `C_L` by permuting the places:
`(σx)_w = σ(x_{σ⁻¹w})`. The idèle group and the idèle class group become representations
`J_L, C_L : Rep ℤ Gal(L/K)`, with `0 → Lˣ → J_L → C_L → 0` short exact, `J_L^G = J_K` and, by
Hilbert 90, `C_L^G = C_K` (NSW VIII §1). The idèlic norm `N_{L/K} : J_L → J_K` is the product of the
local norms.

## Main definitions

* `IsGlobalField.AdeleRing.map`, `IsGlobalField.IdeleGroup.map`: `𝔸_K → 𝔸_L`, `J_K → J_L`.
* `IsGlobalField.AdeleRing.galAction`: `Gal(L/K)` acting on `𝔸_L`.
* `IsGlobalField.IdeleGroup.galRep`, `IsGlobalField.IdeleClassGroup.galRep`: `J_L`, `C_L` as
  `Rep ℤ Gal(L/K)`.
* `IsGlobalField.IdeleClassGroup.shortComplex`: `0 → Lˣ → J_L → C_L → 0`.
* `IsGlobalField.IdeleGroup.galRepInvariantsEquiv`,
  `IsGlobalField.IdeleClassGroup.galRepInvariantsEquiv`: the invariants of `J_L` and `C_L`.
* `IsGlobalField.IdeleClassGroup.map`: the transition map `C_K → C_L`.
* `IsGlobalField.IdeleClassGroup.galoisMap`: its effect on cohomology (inflation, restriction).
* `IsGlobalField.IdeleGroup.norm`, `IsGlobalField.IdeleClassGroup.norm`: idèlic norms.

## Main statements

* `IsGlobalField.AdeleRing.map_injective`, `IsGlobalField.AdeleRing.continuous_map`,
  `IsGlobalField.AdeleRing.map_algebraMap`, `IsGlobalField.IdeleGroup.map_injective`,
  `IsGlobalField.IdeleGroup.continuous_map`, `IsGlobalField.IdeleGroup.map_unitEmbedding`:
  `𝔸_K → 𝔸_L` and `J_K → J_L` are injective, continuous and extend `K → L`; on the way
  `IsGlobalField.Place.algebraMap_mem_integers_of_liesOver` (`K_v → L_w` maps `𝒪_v` into `𝒪_w`)
  and `IsGlobalField.Place.tendsto_comap_cofinite` (`w ↦ w|_K` has finite fibres).
* `IsGlobalField.AdeleRing.galAction_apply`, `IsGlobalField.AdeleRing.continuous_galAction`,
  `IsGlobalField.IdeleGroup.galAction_principalSubgroup`: the Galois action.
* `IsGlobalField.IdeleClassGroup.shortComplex_shortExact`: `0 → Lˣ → J_L → C_L → 0` is exact.
* `IsGlobalField.IdeleClassGroup.map_injective`, `IsGlobalField.IdeleClassGroup.map_comp`,
  `IsGlobalField.IdeleClassGroup.map_smul`: the transition maps.
* `IsGlobalField.IdeleGroup.norm_unitEmbedding`: the idèlic norm extends the field norm.

## Implementation notes

This file formalises the first part of blueprint chapter `chap:idele-cohomology` (nodes
`def:adele-map`, `def:idele-galois-action`, `thm:idele-galois-action-continuous`,
`thm:idele-invariants`, `def:idele-class-ses`, `thm:idele-class-invariants`,
`def:idele-norm-map`) and the node `def:idele-class-transition` of chapter `chap:formation-module`
(placed here because chapters 2–5 already use the map `C_K → C_L`). The Galois action on `𝔸_L` is
`sorry`-valued data pinned by `IsGlobalField.AdeleRing.galAction_apply` (componentwise, the unique
continuous extension of `σ : L → L` between completions); all other maps are explicit, with
proof obligations left open except those of `def:adele-map`. The embedding `𝔸_K → 𝔸_L` is written
out componentwise, so that `AdeleRing.map_apply` holds by `rfl`; as a function it is Mathlib's
`RestrictedProduct.mapAlong` along `w ↦ w|_K`, whence its continuity.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1

## Tags

adèle, idèle, idèle class group, Galois action, invariants, norm
-/

@[expose] public noncomputable section

open CategoryTheory ClassFieldTheory

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

variable {K L} in
/-- For finite places `w ∣ v`, the embedding `K_v → L_w` maps `𝒪_v` into `𝒪_w`: the valuation of
`L_w` restricts to the `e(w|v)`-th power of that of `K_v`
(`HeightOneSpectrum.adicCompletion.valued_liesOver` for the discrete valuation rings `A = v`,
`B = w`), so `|x|_v ≤ 1` implies `|x|_w ≤ 1`. (NSW VIII §1, implicit: `𝒪_𝔭 ⊆ 𝒪_𝔓`.) -/
-- blueprint: def:adele-map
theorem FinitePlace.algebraMap_mem_integers_of_liesOver {v : FinitePlace K} {w : FinitePlace L}
    [w.LiesOver v] {x : v.completion} (hx : x ∈ v.integers) :
    algebraMap v.completion w.completion x ∈ w.integers := by
  let := FinitePlace.algebraOfLiesOver v w
  rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] at hx ⊢
  rw [← IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_liesOver K L
    v.toHeightOneSpectrum w.toHeightOneSpectrum x]
  exact pow_le_one₀ zero_le hx

variable {K L} in
/-- For places `w ∣ v`, the embedding `K_v → L_w` maps `𝒪_v` into `𝒪_w`:
`FinitePlace.algebraMap_mem_integers_of_liesOver` at finite places, while `𝒪_w = L_w` at infinite
places. (NSW VIII §1, implicit.) -/
-- blueprint: def:adele-map
theorem Place.algebraMap_mem_integers_of_liesOver [Algebra.IsAlgebraic K L] {v : Place K}
    {w : Place L} [w.LiesOver v] {x : v.completion} (hx : x ∈ v.integers) :
    algebraMap v.completion w.completion x ∈ w.integers := by
  obtain ⟨rfl⟩ := ‹w.LiesOver v›
  rcases w with w | w
  · exact FinitePlace.algebraMap_mem_integers_of_liesOver (v := w.comap K) (w := w) hx
  · trivial

variable {K L} in
/-- For `L / K` finite, the restriction of places `w ↦ w|_K` has finite fibres
(`Place.finite_comap_eq`), so it tends to the cofinite filter along the cofinite filter: what holds
at almost all places of `K` holds at the places of `L` over them, which are almost all places of
`L`. (NSW VIII §1, implicit.) -/
-- blueprint: def:adele-map
theorem Place.tendsto_comap_cofinite [FiniteDimensional K L] :
    Filter.Tendsto (Place.comap K : Place L → Place K) Filter.cofinite Filter.cofinite :=
  .cofinite_of_finite_preimage_singleton fun v => (Place.finite_comap_eq v).to_subtype

/-- The embedding `𝔸_K → 𝔸_L`, `(x_v)_v ↦ (x_{w|_K})_w`, componentwise the embeddings
`K_v → L_w`: an injective continuous ring homomorphism extending `K → L`
(`AdeleRing.map_injective`, `AdeleRing.continuous_map`, `AdeleRing.map_algebraMap`). An adèle of
`K` is integral at almost all places `v`; its image is integral at the places of `L` over them
(`Place.algebraMap_mem_integers_of_liesOver`), which are almost all places of `L`
(`Place.tendsto_comap_cofinite`). (NSW VIII §1: "`I_k` naturally injects into `I_K`".) -/
-- blueprint: def:adele-map
def AdeleRing.map [FiniteDimensional K L] : AdeleRing K →+* AdeleRing L where
  toFun x := ⟨fun w => algebraMap (w.comap K).completion w.completion (x (w.comap K)),
    (Place.tendsto_comap_cofinite.eventually x.property).mono fun _ hx =>
      Place.algebraMap_mem_integers_of_liesOver hx⟩
  map_one' := Subtype.ext <| funext fun w => map_one (algebraMap (w.comap K).completion _)
  map_mul' x y := Subtype.ext <| funext fun w =>
    map_mul (algebraMap (w.comap K).completion w.completion) (x (w.comap K)) (y (w.comap K))
  map_zero' := Subtype.ext <| funext fun w => map_zero (algebraMap (w.comap K).completion _)
  map_add' x y := Subtype.ext <| funext fun w =>
    map_add (algebraMap (w.comap K).completion w.completion) (x (w.comap K)) (y (w.comap K))

/-- `AdeleRing.map` componentwise: the `w`-component of the image of `x` is `x_{w|_K} ∈ K_{w|_K}`
embedded in `L_w`. -/
-- blueprint: def:adele-map
@[simp]
theorem AdeleRing.map_apply [FiniteDimensional K L] (x : AdeleRing K) (w : Place L) :
    AdeleRing.map K L x w = algebraMap (w.comap K).completion w.completion (x (w.comap K)) :=
  rfl

/-- `𝔸_K → 𝔸_L` extends `K → L`: it sends the principal adèle of `x ∈ K` to the principal adèle of
`x ∈ L`, componentwise because `K_v → L_w` extends `K → L`
(`Place.algebraMap_completion_algebraMap`). (NSW VIII §1.) -/
-- blueprint: def:adele-map
theorem AdeleRing.map_algebraMap [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    (x : K) :
    AdeleRing.map K L (algebraMap K (AdeleRing K) x) =
      algebraMap L (AdeleRing L) (algebraMap K L x) :=
  Subtype.ext <| funext fun w => Place.algebraMap_completion_algebraMap (w.comap K) w x

/-- `𝔸_K → 𝔸_L` is continuous: it is Mathlib's `RestrictedProduct.mapAlong` along `w ↦ w|_K`
(`Place.tendsto_comap_cofinite`) of the continuous embeddings `K_v → L_w`
(`Place.continuousSMul_completion`), which map `𝒪_v` into `𝒪_w`, and such a map is continuous
(`RestrictedProduct.mapAlong_continuous`). (NSW VIII §1, implicit.) -/
-- blueprint: def:adele-map
theorem AdeleRing.continuous_map [FiniteDimensional K L] : Continuous (AdeleRing.map K L) :=
  RestrictedProduct.mapAlong_continuous (fun v : Place K => v.completion)
    (fun w : Place L => w.completion) (Place.comap K) Place.tendsto_comap_cofinite
    (fun w => algebraMap (w.comap K).completion w.completion)
    (.of_forall fun _ _ hx => Place.algebraMap_mem_integers_of_liesOver hx)
    fun w => continuous_algebraMap (w.comap K).completion w.completion

/-- `𝔸_K → 𝔸_L` is injective: every place `v` of `K` has a place `w ∣ v` of `L`
(`Place.exists_comap_eq`), and the field homomorphism `K_v → L_w` is injective. (NSW VIII §1:
"`I_k` naturally injects into `I_K`".) -/
-- blueprint: def:adele-map
theorem AdeleRing.map_injective [FiniteDimensional K L] :
    Function.Injective (AdeleRing.map K L) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext <| funext fun v => ?_
  obtain ⟨w, rfl⟩ := Place.exists_comap_eq (L := L) v
  exact (map_eq_zero_iff _ (algebraMap (w.comap K).completion w.completion).injective).1
    (congrArg (fun y : AdeleRing L => y w) hx)

/-- The embedding `J_K → J_L` of idèle groups. -/
-- blueprint: def:adele-map
def IdeleGroup.map [FiniteDimensional K L] : IdeleGroup K →* IdeleGroup L :=
  Units.map (AdeleRing.map K L).toMonoidHom

/-- `J_K → J_L` is injective, as `𝔸_K → 𝔸_L` is (`AdeleRing.map_injective`). (NSW VIII §1:
"`I_k` naturally injects into `I_K`".) -/
-- blueprint: def:adele-map
theorem IdeleGroup.map_injective [FiniteDimensional K L] :
    Function.Injective (IdeleGroup.map K L) :=
  Units.map_injective (AdeleRing.map_injective K L)

/-- `J_K → J_L` is continuous for the unit-group topologies, as `𝔸_K → 𝔸_L` is
(`AdeleRing.continuous_map`). -/
-- blueprint: def:adele-map
theorem IdeleGroup.continuous_map [FiniteDimensional K L] : Continuous (IdeleGroup.map K L) :=
  Units.continuous_map (AdeleRing.continuous_map K L)

/-- The action of `Gal(L/K)` on `𝔸_L` by ring automorphisms, `(σx)_{σw} = σ_w(x_w)` with
`σ_w : L_w → L_{σw}` the continuous extension of `σ`. Pinned by `AdeleRing.galAction_apply`.
(NSW VIII §1: "the idèle group `I_K` is then a `G`-module".) -/
-- blueprint: def:idele-galois-action
instance AdeleRing.galAction : MulSemiringAction Gal(L/K) (AdeleRing L) :=
  sorry

/-- The componentwise description of the Galois action on `𝔸_L`: `(σx)_w = f(x_{σ⁻¹w})` for the
unique continuous ring homomorphism `f : L_{σ⁻¹w} → L_w` extending `σ : L → L`. -/
-- blueprint: def:idele-galois-action
theorem AdeleRing.galAction_apply (σ : Gal(L/K)) (w : Place L) :
    ∃ f : (σ⁻¹ • w).completion →+* w.completion, Continuous f ∧
      (∀ a : L, f (algebraMap L (σ⁻¹ • w).completion a) = algebraMap L w.completion (σ a)) ∧
      ∀ x : AdeleRing L, (σ • x) w = f (x (σ⁻¹ • w)) :=
  sorry

instance IdeleGroup.instMulDistribMulAction : MulDistribMulAction Gal(L/K) (IdeleGroup L) :=
  Units.mulDistribMulActionRight

/-- The idèle group `J_L` as a `Gal(L/K)`-representation. -/
-- blueprint: def:idele-galois-action
abbrev IdeleGroup.galRep : Rep ℤ Gal(L/K) :=
  Rep.ofMulDistribMulAction Gal(L/K) (IdeleGroup L)

/-- `Gal(L/K)` acts on `C_L`: the action on `J_L` preserves the principal idèles. -/
-- blueprint: def:idele-galois-action
instance IdeleClassGroup.instMulDistribMulAction [IsGlobalField L] :
    MulDistribMulAction Gal(L/K) (IdeleClassGroup L) where
  smul σ := QuotientGroup.map _ _ (MulDistribMulAction.toMonoidHom (IdeleGroup L) σ) sorry
  one_smul := sorry
  mul_smul := sorry
  smul_mul := sorry
  smul_one := sorry

/-- The idèle class group `C_L` as a `Gal(L/K)`-representation. -/
-- blueprint: def:idele-galois-action
abbrev IdeleClassGroup.galRep [IsGlobalField L] : Rep ℤ Gal(L/K) :=
  Rep.ofMulDistribMulAction Gal(L/K) (IdeleClassGroup L)

variable {K L}

/-- Each `σ ∈ Gal(L/K)` acts on `𝔸_L` by a homeomorphism (it permutes the places and is an isometry
`L_w → L_{σw}`). (NSW VIII §1.) -/
-- blueprint: thm:idele-galois-action-continuous
theorem AdeleRing.continuous_galAction (σ : Gal(L/K)) :
    Continuous (fun x : AdeleRing L => σ • x) :=
  sorry

/-- The Galois action preserves the principal idèles: `σ(Lˣ) = Lˣ`. -/
-- blueprint: thm:idele-galois-action-continuous
theorem IdeleGroup.galAction_principalSubgroup [IsGlobalField L] (σ : Gal(L/K)) :
    (IdeleGroup.principalSubgroup L).map (MulDistribMulAction.toMonoidHom (IdeleGroup L) σ) =
      IdeleGroup.principalSubgroup L :=
  sorry

variable (K L)

/-- **Invariant idèles**: `J_L^{Gal(L/K)} = J_K`, the map `J_K → J_L` being an isomorphism onto the
invariants. (NSW VIII §1: "`I_K = I^{G_K}`".) -/
-- blueprint: thm:idele-invariants
def IdeleGroup.galRepInvariantsEquiv [FiniteDimensional K L] [IsGalois K L] :
    classInv (IdeleGroup.galRep K L) ≃+ Additive (IdeleGroup K) :=
  (AddEquiv.ofBijective
    ({ toFun := fun x => ⟨Additive.ofMul (IdeleGroup.map K L x.toMul), sorry⟩
       map_zero' := sorry
       map_add' := sorry } : Additive (IdeleGroup K) →+ classInv (IdeleGroup.galRep K L))
    sorry).symm

/-- The idèle class sequence `0 → Lˣ → J_L → C_L → 0` in `Rep ℤ Gal(L/K)`. (NSW VIII §1.) -/
-- blueprint: def:idele-class-ses
def IdeleClassGroup.shortComplex [IsGlobalField L] : ShortComplex (Rep ℤ Gal(L/K)) where
  X₁ := Rep.ofAlgebraAutOnUnits K L
  X₂ := IdeleGroup.galRep K L
  X₃ := IdeleClassGroup.galRep K L
  f := Rep.ofHom
    { toLinearMap := (IdeleGroup.unitEmbedding L).toAdditive.toIntLinearMap
      isIntertwining' := sorry }
  g := Rep.ofHom
    { toLinearMap := (QuotientGroup.mk' (IdeleGroup.principalSubgroup L)).toAdditive.toIntLinearMap
      isIntertwining' := sorry }
  zero := sorry

/-- The idèle class sequence is short exact. -/
-- blueprint: def:idele-class-ses
theorem IdeleClassGroup.shortComplex_shortExact [IsGlobalField L] :
    (IdeleClassGroup.shortComplex K L).ShortExact :=
  sorry

/-- `J_K → J_L` maps principal idèles to principal idèles: the principal idèle of `x ∈ Kˣ` goes to
that of `x ∈ Lˣ` (`AdeleRing.map_algebraMap`). (NSW VIII §1.) -/
-- blueprint: def:adele-map
theorem IdeleGroup.map_unitEmbedding [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    (x : Kˣ) :
    IdeleGroup.map K L (IdeleGroup.unitEmbedding K x) =
      IdeleGroup.unitEmbedding L (Units.map (algebraMap K L : K →* L) x) :=
  Units.ext (AdeleRing.map_algebraMap K L x)

/-- The transition map `C_K → C_L` induced by `J_K → J_L`, which maps `Kˣ` into `Lˣ`
(`IdeleGroup.map_unitEmbedding`). (NSW VIII §1: `C = lim C_K`.) -/
-- blueprint: def:adele-map
def IdeleClassGroup.map [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] :
    IdeleClassGroup K →* IdeleClassGroup L :=
  QuotientGroup.map _ _ (IdeleGroup.map K L) <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨Units.map (algebraMap K L : K →* L) x, (IdeleGroup.map_unitEmbedding K L x).symm⟩

/-- The transition map `C_K → C_L` is injective (for `L / K` Galois, `C_K = C_L^{Gal(L/K)}`; in
general pass to a Galois closure). -/
-- blueprint: def:idele-class-transition
theorem IdeleClassGroup.map_injective [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] : Function.Injective (IdeleClassGroup.map K L) :=
  sorry

/-- The transition maps are functorial in towers `K ⊆ L ⊆ M`. -/
-- blueprint: def:idele-class-transition
theorem IdeleClassGroup.map_comp {M : Type} [Field M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [IsGlobalField K] [IsGlobalField L] [IsGlobalField M]
    [FiniteDimensional K L] [FiniteDimensional L M] [FiniteDimensional K M] :
    (IdeleClassGroup.map L M).comp (IdeleClassGroup.map K L) = IdeleClassGroup.map K M :=
  sorry

/-- The transition maps are equivariant: for `K ⊆ L ⊆ M` with `L / K` normal and `σ ∈ Gal(M/K)`,
`σ (map x) = map (σ|_L x)`. -/
-- blueprint: def:idele-class-transition
theorem IdeleClassGroup.map_smul {M : Type} [Field M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [IsGlobalField L] [IsGlobalField M] [FiniteDimensional L M]
    [Normal K L] (σ : Gal(M/K)) (x : IdeleClassGroup L) :
    σ • IdeleClassGroup.map L M x = IdeleClassGroup.map L M (AlgEquiv.restrictNormal σ L • x) :=
  sorry

/-- The change-of-layer map `Hⁿ(Gal(M/K), C_M) → Hⁿ(Gal(N/L), C_N)` for compatible towers, induced
by the transition map `C_M → C_N` (the analogue of local-cft's `groupCohomology.galoisUnitsMap`):
inflation for `K = L`, restriction for `M = N`. -/
-- blueprint: def:idele-class-transition
def IdeleClassGroup.galoisMap (K L M N : Type) [Field K] [Field L] [Field M] [Field N]
    [Algebra K L] [Algebra K M] [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N]
    [IsScalarTower K M N] [Normal K M] [IsGlobalField M] [IsGlobalField N] [FiniteDimensional M N]
    (n : ℕ) :
    groupCohomology (IdeleClassGroup.galRep K M) n ⟶
      groupCohomology (IdeleClassGroup.galRep L N) n :=
  groupCohomology.map (groupCohomology.galoisRestrictHom K L M N)
    (Rep.ofHom
      { toLinearMap := (IdeleClassGroup.map M N).toAdditive.toIntLinearMap
        isIntertwining' := sorry }) n

/-- **Invariant idèle classes**: `C_L^{Gal(L/K)} = C_K` via `C_K → C_L` (Hilbert 90 for `Lˣ`). (NSW
VIII §1: "a straightforward application of Hilbert's Satz 90 implies `C_K = C^{G_K}`".) -/
-- blueprint: thm:idele-class-invariants
def IdeleClassGroup.galRepInvariantsEquiv [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] :
    classInv (IdeleClassGroup.galRep K L) ≃+ Additive (IdeleClassGroup K) :=
  (AddEquiv.ofBijective
    ({ toFun := fun x => ⟨Additive.ofMul (IdeleClassGroup.map K L x.toMul), sorry⟩
       map_zero' := sorry
       map_add' := sorry } :
      Additive (IdeleClassGroup K) →+ classInv (IdeleClassGroup.galRep K L))
    sorry).symm

/-- The **idèlic norm** `N_{L/K} : J_L → J_K`, `(Nα)_v = ∏_{w ∣ v} N_{L_w/K_v}(α_w)` (a finite
product). (NSW VIII §1.) -/
-- blueprint: def:idele-norm-map
def IdeleGroup.norm [FiniteDimensional K L] : IdeleGroup L →* IdeleGroup K where
  toFun α :=
    let n : (v : Place K) → (v.completion)ˣ := fun v =>
      ∏ᶠ w : {w : Place L // w.comap K = v},
        haveI : w.val.LiesOver v := ⟨w.property⟩
        Units.map (Algebra.norm v.completion : w.val.completion →* v.completion)
          (IdeleGroup.component L w.val α)
    ⟨⟨fun v => (n v : v.completion), sorry⟩, ⟨fun v => ((n v)⁻¹ : (v.completion)ˣ), sorry⟩,
      sorry, sorry⟩
  map_one' := sorry
  map_mul' := sorry

/-- The idèlic norm extends the field norm: `N_{L/K}(x) = N_{L/K}(x)` for principal idèles. -/
-- blueprint: def:idele-norm-map
theorem IdeleGroup.norm_unitEmbedding [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] (x : Lˣ) :
    IdeleGroup.norm K L (IdeleGroup.unitEmbedding L x) =
      IdeleGroup.unitEmbedding K (Units.map (Algebra.norm K : L →* K) x) :=
  sorry

/-- The norm `N_{L/K} : C_L → C_K` induced by the idèlic norm. -/
-- blueprint: def:idele-norm-map
def IdeleClassGroup.norm [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] :
    IdeleClassGroup L →* IdeleClassGroup K :=
  QuotientGroup.map _ _ (IdeleGroup.norm K L) sorry

end IsGlobalField
