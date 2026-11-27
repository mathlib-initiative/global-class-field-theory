/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.InvariantMap.Reciprocity

/-!
# The global invariant map

For a cyclic extension `L / K` of global fields, `0 → H²(G, Lˣ) → H²(G, J_L) → H²(G, C_L) → 0` is
exact and the idèlic invariant map, which kills the global Brauer classes and is onto, induces
`inv_{L/K} : H²(G, C_L) ≃+ (1/n)ℤ/ℤ` (NSW (8.1.15)). For a general finite Galois `L / K` the map
`H²(G, J_L) → H²(G, C_L)` need not be onto (NSW, before (8.1.20)); following NSW (8.1.20)–(8.1.21),
`inv_{L/K}` is transported from a cyclic extension `M / K` of the same degree, the inflations of
`H²(L|K)` and `H²(M|K)` to a common `H²(N|K)` coinciding.

## Main definitions

* `IsGlobalField.IdeleClassGroup.invOfIsCyclic`: the invariant map of a cyclic layer.
* `IsGlobalField.IdeleClassGroup.inv`: `inv_{L/K} : H²(G, C_L) ≃+ (1/n)ℤ/ℤ`.

## Main statements

* `groupCohomology.isZero_groupCohomology_ofAlgebraAutOnUnits_of_odd`: `Hⁱ(Aut(E/F), Eˣ) = 0` in
  odd degrees `i` for a finite extension of fields with cyclic automorphism group.
* `IsGlobalField.IdeleClassGroup.groupCohomologyTwo_shortExact_of_isCyclic`: for `L / K` cyclic,
  `0 → H²(G, Lˣ) → H²(G, J_L) → H²(G, C_L) → 0` is exact.
* `IsGlobalField.IdeleClassGroup.invOfIsCyclic_map_ideles`: `invOfIsCyclic` is induced by the
  idèlic invariant map.
* `IsGlobalField.IdeleClassGroup.injective_galoisMap_two_and_range_eq_ker`: degree-two
  inflation–restriction for idèle classes, `0 → H²(L|K) → H²(N|K) → H²(N|L)` is exact.
* `IsGlobalField.IdeleGroup.galoisMap_comp`, `IsGlobalField.IdeleClassGroup.galoisMap_comp`: the
  change-of-layer maps on the cohomology of the idèles and of the idèle classes compose.
* `IsGlobalField.IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_g_comp_galoisMap`: the
  projection `J → C` commutes with the change-of-layer maps.
* `IsGlobalField.IdeleClassGroup.galoisMap_eq_zero_of_isCyclic`: for `M / K` cyclic of degree
  dividing `[L : K]`, the change-of-layer map `H²(M|K) → H²(N|L)` is zero.
* `IsGlobalField.IdeleClassGroup.range_inflation_eq_of_isCyclic`: NSW (8.1.20), the inflations of
  `H²(L|K)` and `H²(M|K)` to `H²(N|K)` coincide for `M / K` cyclic of degree `[L : K]`.
* `IsGlobalField.IdeleClassGroup.coe_inv_eq_of_galoisMap_eq`: NSW (8.1.21), `inv_{L/K}` does not
  depend on the choices: `inv(x) = invOfIsCyclic(y)` whenever `x` and `y ∈ H²(M|K)`, `M / K`
  cyclic, have the same inflation to some `H²(N|K)`.
* `IsGlobalField.IdeleClassGroup.coe_inv_eq_of_galoisMap_eq_map`: `inv(x) = inv_{N/K}(c)` for every
  idèlic class `c` of a finite Galois `N ⊇ L` lifting the inflation of `x`.
* `IsGlobalField.IdeleGroup.coe_inv_eq_coe_inv_of_galoisMap_eq_map`: two idèlic lifts of the
  inflations of the same class have the same invariant.
* `IsGlobalField.IdeleGroup.inv_eq_of_groupCohomologyFunctor_map_shortComplex_g_eq`: the idèlic
  invariant map is constant on the fibres of `H²(G, J_L) → H²(G, C_L)` (the reciprocity law).
* `IsGlobalField.IdeleClassGroup.natCard_groupCohomology_two`,
  `IsGlobalField.IdeleClassGroup.inv_eq_invOfIsCyclic`,
  `IsGlobalField.IdeleClassGroup.inv_map_ideles`: NSW (8.1.21).
* `IsGlobalField.IdeleClassGroup.galoisMap_self`: the change-of-layer map along `K ⊆ L ⊆ L` is
  the identity.

## Implementation notes

This file formalises the nodes `def:global-inv-cyclic`, `thm:h2-cyclic-comparison`,
`def:global-inv` and `thm:global-inv-iso` of blueprint chapter `chap:invariant-map`. Deviation from
the spec brief (`rem:lean-conventions`, I): `inv_{L/K}` is not induced from the idèles for
non-cyclic `L / K`.

The cyclic invariant map `invOfIsCyclic` is explicit: the map induced by the idèlic invariant map
`IsGlobalField.IdeleGroup.inv` along `H²(G, J_L) → H²(G, C_L)` (`AddMonoidHom.liftOfSurjective`).
For cyclic `L / K` that map is onto (`groupCohomologyTwo_shortExact_of_isCyclic`: the long exact
sequence continues with `H³(G, Lˣ) ≅ H¹(G, Lˣ) = 0`, by Mathlib's periodic resolution of a finite
cyclic group and Hilbert 90), and its kernel, the image of `H²(G, Lˣ)`, is killed by the
reciprocity law for cyclic extensions (`IsGlobalField.inv_map_units_eq_zero_of_isCyclic`). The
induced map is onto because `IdeleGroup.inv` is
(`IsGlobalField.IdeleGroup.inv_surjective_of_isCyclic`), hence bijective, both groups having order
`n` (`IdeleClassGroup.natCard_groupCohomology_two_of_isCyclic`); its pin `invOfIsCyclic_map_ideles`
holds by construction.

The comparison `range_inflation_eq_of_isCyclic` is NSW's proof of (8.1.20). Degree-two
inflation–restriction for idèle classes (`injective_galoisMap_two_and_range_eq_ker`) is CFT_clean's
`TateCohomology.infResComplexHigher` for the kernel `H` of `Gal(N/K) → Gal(L/K)`, with
`H¹(H, C_N) = 0` (NSW (8.1.12)), transported along `Gal(N/K)/H ≅ Gal(L/K)` and `C_N^H = C_L`
(`thm:idele-class-invariants` for `N / L`), exactly as local-cft does it for the units. The image
of `H²(M|K)` restricts to `0` over `L` (`galoisMap_eq_zero_of_isCyclic`): the restriction factors
through the cyclic layer `F / L`, `F ⊆ N` the fixed field of the kernel of `Gal(N/L) → Gal(M/K)`
(the compositum `LM`, built as an `IntermediateField L N` with the algebra `M → F` by
co-restriction), where the cyclic invariant map `invOfIsCyclic` is injective and, computed on the
idèles (`invOfIsCyclic_map_ideles`; `IdeleGroup.inv_inf`, `IdeleGroup.inv_res` through `N`), gives
`[L : K] · inv_{M/K} = 0`. The orders `#H²(M|K) = n` and `#H²(L|K) ∣ n` conclude.

The global invariant map `inv` is NSW's construction (8.1.21), explicit up to two auxiliary
choices: a cyclic `M ⊆ Kˢᵉᵖ` of degree `n = [L : K]` (`IsGlobalField.exists_isCyclic_finrank_eq`,
where NSW takes the layer of the cyclotomic, resp. constant-field, `Ẑ`-extension) and an
embedding `L → Kˢᵉᵖ` (Mathlib's `IsSepClosed.lift`). In the compositum `N = LM` the inflations of
`H²(L|K)` and `H²(M|K)` are injective with the same image (`range_inflation_eq_of_isCyclic`), which
identifies `H²(L|K)` with `H²(M|K)` (`LinearEquiv.ofInjective`); `inv` is `invOfIsCyclic` of
`M / K` transported along this identification. Its spec lemmas are proved from the construction,
and show that the choices do not matter: `inv(x) = inv_{N/K}(c)` for every idèlic lift `c` of the
inflation of `x` to any finite Galois `N ⊇ L` (`coe_inv_eq_of_galoisMap_eq_map`), hence
`inv(x) = invOfIsCyclic(y)` for every cyclic `M / K` and `y ∈ H²(M|K)` with the inflation of `x`
(`coe_inv_eq_of_galoisMap_eq`). The core is the comparison of two idèlic lifts in the compositum
inside `Kˢᵉᵖ` (`IdeleGroup.coe_inv_eq_coe_inv_of_galoisMap_eq_map`), where the reciprocity law
`IsGlobalField.inv_map_units_eq_zero` makes the idèlic invariant map constant on the fibres of
`H²(G, J) → H²(G, C)`. Facts about two intermediate fields `M ⊆ N` of `Kˢᵉᵖ`
(`IsScalarTower K M N`, `FiniteDimensional M N`) are introduced without a type ascription
(`IsScalarTower.of_algebraMap_eq (R := K) (S := M) (A := N)`, `FiniteDimensional.right K M N`):
elaborating the ascribed type searches `SMul M N`, resp. `Module M N`, through
`IntermediateField.instSMulSubtypeMem` first, at 20000 to 35000 heartbeats a search, which took the
comparison of idèlic lifts over the default heartbeat budget.

The statements of NSW (8.1.21) are read off the construction: `#H²(G, C_L) = [L : K]` as `inv` is
an isomorphism onto `(1/n)ℤ/ℤ`; for cyclic `L / K`, `inv = invOfIsCyclic` by the independence of
the choices for the cyclic layer `M = L` itself (`coe_inv_eq_of_galoisMap_eq`, `N = L`); and
`inv(c̄) = inv_{L/K}(c)` for `c ∈ H²(G, J_L)`, as `c` is an idèlic lift of `c̄` in `N = L`
(`coe_inv_eq_of_galoisMap_eq_map`), the change-of-layer map along `K ⊆ L ⊆ L` being the identity
(`galoisMap_self`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., I §5, (1.6.7),
  (1.7.1), (6.2.1), (8.1.10), (8.1.12), (8.1.15), (8.1.19)–(8.1.21)

## Tags

invariant map, idèle class group, second cohomology, cyclic extension
-/

@[expose] public noncomputable section

open CategoryTheory ClassFieldTheory

namespace IsGlobalField.IdeleClassGroup

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- **The odd-degree cohomology of the units of a cyclic extension vanishes**: for a finite
extension `E / F` with cyclic automorphism group `G = Aut(E/F)`, `Hⁱ(G, Eˣ) = 0` for every odd `i`.
The cohomology of a finite cyclic group is the same in all odd degrees (Mathlib's
`Rep.FiniteCyclicGroup.groupCohomologyIsoOdd`, from the periodic resolution; the periodicity of
NSW (1.7.1)), so `Hⁱ(G, Eˣ) ≅ H¹(G, Eˣ)`, which is trivial by Hilbert's Satz 90
(`groupCohomology.H1ofAutOnUnitsUnique`; NSW (6.2.1)). `E / F` need not be Galois. (For `i = 3`:
NSW, the paragraph after (8.1.19), `H³(G, Lˣ) ≅ H¹(G, Lˣ) = 0`.) -/
-- blueprint: def:global-inv-cyclic
theorem _root_.groupCohomology.isZero_groupCohomology_ofAlgebraAutOnUnits_of_odd
    (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsCyclic Gal(E/F)]
    {i : ℕ} (hi : Odd i) :
    Limits.IsZero (groupCohomology (Rep.ofAlgebraAutOnUnits F E) i) := by
  let := IsCyclic.commGroup (α := Gal(E/F))
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(E/F))
  -- Hilbert 90: `H¹(G, Eˣ) = 0`
  have : Subsingleton (groupCohomology (Rep.ofAlgebraAutOnUnits F E) 1) :=
    (groupCohomology.H1ofAutOnUnitsUnique F E).instSubsingleton
  -- `Hⁱ(G, Eˣ)` and `H¹(G, Eˣ)` are the same homology group of the periodic complex
  exact (ModuleCat.isZero_of_subsingleton _).of_iso
    (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd _ σ hσ i hi ≪≫
      (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd _ σ hσ 1 odd_one).symm)

/-- **The Brauer sequence of a cyclic layer is short exact**: for `L / K` cyclic,
`0 → H²(G, Lˣ) → H²(G, J_L) → H²(G, C_L) → 0` is exact. Left exactness is the Brauer sequence of
every finite layer (`groupCohomologyTwo_exact`: `H¹(G, C_L) = 0`); on the right, the long exact
cohomology sequence of `0 → Lˣ → J_L → C_L → 0` continues `H²(G, J_L) → H²(G, C_L) → H³(G, Lˣ)`
(`groupCohomology.mapShortComplex₃_exact`), and `H³(G, Lˣ) = 0`
(`groupCohomology.isZero_groupCohomology_ofAlgebraAutOnUnits_of_odd`). In particular every class of
`H²(G, C_L)` comes from an idèlic class. (NSW, the paragraph after (8.1.19).) -/
-- blueprint: def:global-inv-cyclic
theorem groupCohomologyTwo_shortExact_of_isCyclic [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] :
    ((shortComplex K L).map (groupCohomology.functor ℤ Gal(L/K) 2)).ShortExact where
  exact := (groupCohomologyTwo_exact K L).2
  mono_f := (groupCohomologyTwo_exact K L).1
  -- `H²(G, J_L) → H²(G, C_L) → H³(G, Lˣ)` is exact, with `H³(G, Lˣ) = 0`
  epi_g :=
    (groupCohomology.mapShortComplex₃_exact (shortComplex_shortExact K L) (i := 2) (j := 3)
      rfl).epi_f <|
      (groupCohomology.isZero_groupCohomology_ofAlgebraAutOnUnits_of_odd K L (i := 3)
        (by decide)).eq_of_tgt _ _

/-- **The invariant map of a cyclic layer**: for `L / K` cyclic, `inv_{L/K}` induces
`H²(G, C_L) ≃+ (1/n)ℤ/ℤ` (the idèlic invariant map kills `H²(G, Lˣ)`, is onto, and
`0 → H²(G, Lˣ) → H²(G, J_L) → H²(G, C_L) → 0` is exact as `H³(G, Lˣ) ≅ H¹(G, Lˣ) = 0`). Pinned by
`invOfIsCyclic_map_ideles`. (NSW (8.1.15) and the paragraph after (8.1.19).)

The construction: `H²(G, J_L) → H²(G, C_L)` is onto (`groupCohomologyTwo_shortExact_of_isCyclic`)
with kernel the image of `H²(G, Lˣ)`, which the idèlic invariant map `IdeleGroup.inv` kills (the
reciprocity law for cyclic extensions, `IsGlobalField.inv_map_units_eq_zero_of_isCyclic`), so
`IdeleGroup.inv` factors through it (`AddMonoidHom.liftOfSurjective`). The induced map is onto as
`IdeleGroup.inv` is (`IdeleGroup.inv_surjective_of_isCyclic`), hence bijective, a surjection between
groups of order `n` (`natCard_groupCohomology_two_of_isCyclic`; `#(1/n)ℤ/ℤ = n` is CFT_clean's
`addOrderOf_cyclicGen`). -/
-- blueprint: def:global-inv-cyclic
def invOfIsCyclic [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic Gal(L/K)] :
    groupCohomology (galRep K L) 2 ≃+ cyclicTarget (Module.finrank K L) :=
  AddEquiv.ofBijective
    -- `inv_{L/K}` kills the kernel `H²(G, Lˣ)` of the surjection `H²(G, J_L) → H²(G, C_L)`
    (AddMonoidHom.liftOfSurjective
      ((groupCohomology.functor ℤ Gal(L/K) 2).map (shortComplex K L).g).hom.toAddMonoidHom
      ((ModuleCat.epi_iff_surjective _).1 (groupCohomologyTwo_shortExact_of_isCyclic K L).epi_g)
      ⟨IdeleGroup.inv K L, fun c hc ↦ by
        obtain ⟨x, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
          (groupCohomologyTwo_shortExact_of_isCyclic K L).exact c hc
        exact inv_map_units_eq_zero_of_isCyclic K L x⟩) <| by
    -- a surjection (`inv_{L/K}` is onto) between two groups of order `n`
    have hn : Module.finrank K L ≠ 0 := Module.finrank_pos.ne'
    have : Finite (groupCohomology (galRep K L) 2) := Nat.finite_of_card_ne_zero
      ((natCard_groupCohomology_two_of_isCyclic K L).trans_ne hn)
    refine Function.Surjective.bijective_of_nat_card_le (fun y ↦ ?_) ?_
    · obtain ⟨c, rfl⟩ := IdeleGroup.inv_surjective_of_isCyclic K L y
      exact ⟨_, AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ c⟩
    · rw [natCard_groupCohomology_two_of_isCyclic, cyclicTarget, Nat.card_zmultiples,
        addOrderOf_cyclicGen hn]

/-- The cyclic invariant map is induced by the idèlic invariant map:
`invOfIsCyclic(c̄) = inv_{L/K}(c)` for `c ∈ H²(G, J_L)`. By construction: `invOfIsCyclic` is the
map induced by `IdeleGroup.inv` along `H²(G, J_L) → H²(G, C_L)`
(`AddMonoidHom.liftOfRightInverse_comp_apply`). Since `H²(G, J_L) → H²(G, C_L)` is onto
(`groupCohomologyTwo_shortExact_of_isCyclic`), this determines `invOfIsCyclic`. -/
-- blueprint: def:global-inv-cyclic
theorem invOfIsCyclic_map_ideles [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] (c : groupCohomology (IdeleGroup.galRep K L) 2) :
    invOfIsCyclic K L
        (((groupCohomology.functor ℤ Gal(L/K) 2).map (shortComplex K L).g).hom c) =
      IdeleGroup.inv K L c :=
  (AddEquiv.ofBijective_apply _ _ _).trans (AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ c)

/-- **Degree-two inflation–restriction for idèle classes**: for `K ⊆ L ⊆ N` with `N / K` finite
Galois and `L / K` normal, the inflation `H²(Gal(L/K), C_L) → H²(Gal(N/K), C_N)` is injective, and
its image is the kernel of the restriction `H²(Gal(N/K), C_N) → H²(Gal(N/L), C_N)`. (NSW (1.6.7)
for the normal subgroup `Gal(N/L)` of `Gal(N/K)`, as `H¹(Gal(N/L), C_N) = 0` by (8.1.12) and
`C_N^{Gal(N/L)} = C_L`; used in the proof of (8.1.20).)

CFT_clean's degree-two inflation–restriction sequence `TateCohomology.infResComplexHigher` for
`H = ker(Gal(N/K) → Gal(L/K))`, whose `H¹(H, C_N)` vanishes
(`IdeleClassGroup.isZero_groupCohomology_one_res`), transported along `Gal(N/K)/H ≅ Gal(L/K)` and
the transition map `C_L → C_N^H` on the inflation side, and along `Gal(N/L) ≅ H` and
`C_N → C_N` on the restriction side. The transition map `C_L → C_N^H` is a bijection: injective
for the Galois extension `N / L` (`IdeleClassGroup.map_injective_of_isGalois`), and onto, as an
`H`-invariant class is `Gal(N/L)`-invariant (`Gal(N/L)` acts on `C_N` through its image in
`Gal(N/K)`, `IdeleClassGroup.restrictScalars_smul`), hence comes from `C_L`
(`IdeleClassGroup.exists_map_eq_of_forall_smul_eq`); `C_N → C_N` is the identity
(`IdeleClassGroup.map_comp`, `IdeleClassGroup.map_injective_of_isGalois`). The idèle-class
analogue of local-cft's `groupCohomology.injective_galoisUnitsMap_two` and
`groupCohomology.range_galoisUnitsMap_two_eq_ker`, whose proof it follows. -/
-- blueprint: thm:h2-cyclic-comparison
theorem injective_galoisMap_two_and_range_eq_ker [IsGlobalField K] [IsGlobalField L]
    (N : Type) [Field N] [Algebra K N] [Algebra L N] [IsScalarTower K L N] [IsGlobalField N]
    [Normal K L] [FiniteDimensional K N] [IsGalois K N] [FiniteDimensional L N] :
    Function.Injective (galoisMap K K L N 2).hom ∧
      LinearMap.range (galoisMap K K L N 2).hom = LinearMap.ker (galoisMap K L N N 2).hom := by
  have : IsGalois L N := IsGalois.tower_top_of_isGalois K L N
  set A := galRep K N
  set r := groupCohomology.galoisRestrictHom K K L N
  set H := r.ker
  have hrs : Function.Surjective r := fun τ => by
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) (E := N) τ
    exact ⟨σ, by rw [← hσ]; rfl⟩
  have hH (σ : Gal(N/K)) : σ ∈ H ↔ ∀ y : L, σ (algebraMap L N y) = algebraMap L N y :=
    MonoidHom.mem_ker.trans (groupCohomology.galoisRestrictHom_eq_one_iff K L N σ)
  -- `H¹(H, C_N) = 0`, so CFT_clean's degree-two inflation–restriction sequence for `H` is exact
  have hvanish : ∀ i, 1 ≤ i → i ≤ 2 - 1 →
      Limits.IsZero (groupCohomology (Rep.res H.subtype A) i) := by
    intro i hi1 hi2
    obtain rfl : i = 1 := by omega
    exact isZero_groupCohomology_one_res K N H
  have hinf : Function.Injective (TateCohomology.inf A H 2).hom :=
    (ModuleCat.mono_iff_injective _).mp
      (TateCohomology.infResComplexHigher_mono A H 2 (by norm_num) hvanish)
  have hinfres : LinearMap.range (TateCohomology.inf A H 2).hom =
      LinearMap.ker (TateCohomology.res A H 2).hom := by
    have := (TateCohomology.infResComplexHigher_exact A H 2 (by norm_num)
      hvanish).moduleCat_range_eq_ker
    ext x
    have hx := congrArg (x ∈ ·) this
    simp only [LinearMap.mem_range, LinearMap.mem_ker, eq_iff_iff] at hx ⊢
    exact hx.trans Subtype.ext_iff
  -- inflation side: `Gal(N/K)/H ≅ Gal(L/K)` and the transition map `C_L → C_N^H`
  let f : Gal(N/K) ⧸ H →* Gal(L/K) := QuotientGroup.kerLift r
  have hf : Function.Bijective f := ⟨QuotientGroup.kerLift_injective r, fun τ => by
    obtain ⟨σ, rfl⟩ := hrs τ
    exact ⟨QuotientGroup.mk σ, rfl⟩⟩
  let φ : Rep.res f (galRep K L) ⟶ Rep.quotientToInvariants A H :=
    Rep.ofHom
      { toLinearMap := LinearMap.codRestrict _ (map L N).toAdditive.toIntLinearMap fun c h =>
          congrArg Additive.ofMul <|
            (smul_map_eq_map_smul (τ := (1 : Gal(L/L))) (fun y => (hH h.val).1 h.property y)
              (Additive.toMul c)).trans (congrArg _ (one_smul _ _))
        isIntertwining' := fun q => by
          induction q using QuotientGroup.induction_on with
          | H σ =>
            refine LinearMap.ext fun x => Subtype.ext ?_
            exact congrArg Additive.ofMul (smul_map_eq_map_smul (σ := σ) (τ := r σ)
              (fun a => (AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) L a).symm)
              (Additive.toMul x)).symm }
  have hφ : Function.Bijective φ.hom := by
    refine ⟨fun x y hxy => Additive.toMul.injective <| map_injective_of_isGalois L N
      (congrArg (fun z : (Rep.quotientToInvariants A H).V => Additive.toMul z.val) hxy),
      fun z => ?_⟩
    -- an `H`-invariant class is `Gal(N/L)`-invariant, hence comes from `C_L`
    obtain ⟨y, hy⟩ := exists_map_eq_of_forall_smul_eq (K := L) (c := Additive.toMul z.val)
      fun τ => by
        have hg : τ.restrictScalars K ∈ H := (hH _).2 fun y => τ.commutes y
        rw [← restrictScalars_smul K τ]
        exact congrArg Additive.toMul (z.property ⟨_, hg⟩)
    exact ⟨Additive.ofMul y, Subtype.ext (congrArg Additive.ofMul hy)⟩
  have hinfl : galoisMap K K L N 2 = groupCohomology.map f φ 2 ≫ TateCohomology.inf A H 2 := by
    rw [TateCohomology.inf, ← groupCohomology.map_comp]
    exact groupCohomology.map_congr (MonoidHom.ext fun _ => rfl) rfl 2
  -- restriction side: `Gal(N/L) ≅ H` and `C_N → C_N`, the identity
  let j : Gal(N/L) →* H := (groupCohomology.galoisRestrictHom K L N N).codRestrict H fun σ =>
    (hH _).2 fun y => by
      rw [groupCohomology.galoisRestrictHom_self_apply]
      exact σ.commutes y
  have hj : Function.Bijective j := by
    refine ⟨fun σ τ h => ?_, fun τ => ?_⟩
    · ext x
      have := congrArg (fun ρ : H => (ρ : Gal(N/K)) x) h
      simp only [j, MonoidHom.codRestrict_apply] at this
      rwa [groupCohomology.galoisRestrictHom_self_apply,
        groupCohomology.galoisRestrictHom_self_apply] at this
    · refine ⟨AlgEquiv.ofRingEquiv (f := (τ : Gal(N/K)).toRingEquiv)
        fun y => (hH _).1 τ.property y, ?_⟩
      ext x
      exact groupCohomology.galoisRestrictHom_self_apply K L N _ x
  let ψ : Rep.res j (Rep.res H.subtype A) ⟶ galRep L N :=
    Rep.ofHom
      { toLinearMap := (map N N).toAdditive.toIntLinearMap
        isIntertwining' := fun σ => LinearMap.ext fun x => congrArg Additive.ofMul
          (smul_map_eq_map_smul (σ := σ) (τ := groupCohomology.galoisRestrictHom K L N N σ)
            (fun a => (groupCohomology.galoisRestrictHom_self_apply K L N σ a).symm)
            (Additive.toMul x)).symm }
  have hψ : Function.Bijective ψ.hom := by
    have hinj : Function.Injective (map N N) := map_injective_of_isGalois N N
    refine ⟨fun x y hxy => Additive.toMul.injective (hinj (congrArg Additive.toMul hxy)),
      fun z => ⟨z, congrArg Additive.ofMul (hinj ?_)⟩⟩
    exact DFunLike.congr_fun (map_comp N N (M := N)) (Additive.toMul z)
  have hres : galoisMap K L N N 2 = TateCohomology.res A H 2 ≫ groupCohomology.map j ψ 2 := by
    rw [TateCohomology.res, ← groupCohomology.map_comp]
    exact groupCohomology.map_congr (MonoidHom.ext fun _ => rfl) rfl 2
  have hmapf := groupCohomology.map_bijective_of_bijective f φ hf hφ 2
  have hmapj := groupCohomology.map_bijective_of_bijective j ψ hj hψ 2
  refine ⟨?_, ?_⟩
  · rw [hinfl, ModuleCat.hom_comp]
    exact hinf.comp hmapf.1
  · rw [hinfl, hres, ModuleCat.hom_comp, ModuleCat.hom_comp,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hmapf.2),
      LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 hmapj.1), hinfres]

/-- **Functoriality of the change-of-layer maps on the cohomology of the idèles**:
`map_{N/L → N'/L'} ∘ map_{M/K → N/L} = map_{M/K → N'/L'}`; in particular inflation commutes with
restriction. Both sides are `groupCohomology.map`s (`groupCohomology.map_comp`): the restrictions
`Gal(N'/L') → Gal(N/L) → Gal(M/K)` compose to `Gal(N'/L') → Gal(M/K)` (Mathlib's
`AlgEquiv.restrictNormal_commutes`), and the transition maps `J_M → J_N → J_{N'}` to `J_M → J_{N'}`
(`IdeleGroup.map_map`). The idèlic analogue of local-cft's `groupCohomology.galoisUnitsMap_comp`.
(NSW I §5: the maps induced by compatible pairs are functorial; used in the proof of (8.1.20).) -/
-- blueprint: thm:h2-cyclic-comparison
theorem _root_.IsGlobalField.IdeleGroup.galoisMap_comp (M N L' N' : Type) [Field M] [Field N]
    [Field L'] [Field N'] [Algebra K M] [Algebra K N] [Algebra L N] [Algebra M N]
    [IsScalarTower K L N] [IsScalarTower K M N] [Normal K M] [Algebra K L'] [Algebra L L']
    [Algebra K N'] [Algebra L N'] [Algebra L' N'] [Algebra M N'] [Algebra N N']
    [IsScalarTower K L' N'] [IsScalarTower K M N'] [IsScalarTower L L' N'] [IsScalarTower L N N']
    [IsScalarTower M N N'] [Normal L N] [FiniteDimensional M N] [FiniteDimensional N N']
    [FiniteDimensional M N'] (n : ℕ) :
    IdeleGroup.galoisMap K L M N n ≫ IdeleGroup.galoisMap L L' N N' n =
      IdeleGroup.galoisMap K L' M N' n := by
  refine (groupCohomology.map_comp _ _ _ _ n).symm.trans (groupCohomology.map_congr ?_ ?_ n)
  · -- `(σ|_N)|_M = σ|_M` for `σ ∈ Gal(N'/L')`, read in `N'`
    ext σ x
    apply (algebraMap M N').injective
    simp only [MonoidHom.comp_apply, AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply,
      AlgEquiv.restrictScalarsHom_apply]
    rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictScalars_apply,
      IsScalarTower.algebraMap_apply M N N', AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictScalars_apply, AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictScalars_apply, ← IsScalarTower.algebraMap_apply M N N']
  · -- `J_M → J_N → J_{N'}` is `J_M → J_{N'}`
    exact LinearMap.ext fun x => congrArg Additive.ofMul
      (IdeleGroup.map_map M N (Additive.toMul x))

/-- **Functoriality of the change-of-layer maps on the cohomology of the idèle classes**:
`map_{N/L → N'/L'} ∘ map_{M/K → N/L} = map_{M/K → N'/L'}`; in particular inflation commutes with
restriction. As for the idèles (`IdeleGroup.galoisMap_comp`), with the functoriality of the
transition maps `C_M → C_N → C_{N'}` (`IdeleClassGroup.map_comp`). (NSW I §5: the maps induced by
compatible pairs are functorial; used in the proof of (8.1.20).) -/
-- blueprint: thm:h2-cyclic-comparison
theorem galoisMap_comp (M N L' N' : Type) [Field M] [Field N] [Field L'] [Field N'] [Algebra K M]
    [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N]
    [Normal K M] [Algebra K L'] [Algebra L L'] [Algebra K N'] [Algebra L N'] [Algebra L' N']
    [Algebra M N'] [Algebra N N'] [IsScalarTower K L' N'] [IsScalarTower K M N']
    [IsScalarTower L L' N'] [IsScalarTower L N N'] [IsScalarTower M N N'] [Normal L N]
    [IsGlobalField M] [IsGlobalField N] [IsGlobalField N'] [FiniteDimensional M N]
    [FiniteDimensional N N'] [FiniteDimensional M N'] (n : ℕ) :
    galoisMap K L M N n ≫ galoisMap L L' N N' n = galoisMap K L' M N' n := by
  refine (groupCohomology.map_comp _ _ _ _ n).symm.trans (groupCohomology.map_congr ?_ ?_ n)
  · -- `(σ|_N)|_M = σ|_M` for `σ ∈ Gal(N'/L')`, read in `N'`
    ext σ x
    apply (algebraMap M N').injective
    simp only [MonoidHom.comp_apply, AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply,
      AlgEquiv.restrictScalarsHom_apply]
    rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictScalars_apply,
      IsScalarTower.algebraMap_apply M N N', AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictScalars_apply, AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictScalars_apply, ← IsScalarTower.algebraMap_apply M N N']
  · -- `C_M → C_N → C_{N'}` is `C_M → C_{N'}`
    exact LinearMap.ext fun x => congrArg Additive.ofMul
      (DFunLike.congr_fun (map_comp M N) (Additive.toMul x))

/-- **The projection `J → C` commutes with the change-of-layer maps**: for compatible towers
`K ⊆ M ⊆ N` and `K ⊆ L ⊆ N` with `M / K` normal, the map `Hⁿ(Gal(M/K), J_M) → Hⁿ(Gal(M/K), C_M)`
of the projection `J_M → C_M` (`IdeleClassGroup.shortComplex`) followed by
`Hⁿ(Gal(M/K), C_M) → Hⁿ(Gal(N/L), C_N)` (`IdeleClassGroup.galoisMap`) is
`Hⁿ(Gal(M/K), J_M) → Hⁿ(Gal(N/L), J_N)` (`IdeleGroup.galoisMap`) followed by the map of the
projection `J_N → C_N`. Both composites are `groupCohomology.map`s along the restriction
`Gal(N/L) → Gal(M/K)` (`groupCohomology.map_comp`), and their coefficient maps `J_M → C_N` agree
by definition: `C_M → C_N` is induced by `J_M → J_N` (`IdeleClassGroup.map`). The idèle-class
companion of `IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_galoisMap`. (NSW VIII
§1: inflation and restriction are compatible with `I_K → C_K`; used in the proof of (8.1.20).) -/
-- blueprint: thm:h2-cyclic-comparison
theorem groupCohomologyFunctor_map_shortComplex_g_comp_galoisMap (M N : Type) [Field M] [Field N]
    [Algebra K M] [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N]
    [IsScalarTower K M N] [Normal K M] [IsGlobalField M] [IsGlobalField N]
    [FiniteDimensional M N] (n : ℕ) :
    (groupCohomology.functor ℤ Gal(M/K) n).map (shortComplex K M).g ≫ galoisMap K L M N n =
      IdeleGroup.galoisMap K L M N n ≫
        (groupCohomology.functor ℤ Gal(N/L) n).map (shortComplex L N).g := by
  refine ((groupCohomology.map_comp _ _ _ _ n).symm.trans ?_).trans
    (groupCohomology.map_comp _ _ _ _ n)
  exact groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl) rfl n

/-- The projection `J → C` commutes with the change-of-layer maps, on elements: the elementwise
form of `IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_g_comp_galoisMap`. (NSW VIII §1;
used in the proof of (8.1.20).) -/
-- blueprint: thm:h2-cyclic-comparison
theorem groupCohomologyFunctor_map_shortComplex_g_comp_galoisMap_apply (M N : Type) [Field M]
    [Field N] [Algebra K M] [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N]
    [IsScalarTower K M N] [Normal K M] [IsGlobalField M] [IsGlobalField N]
    [FiniteDimensional M N] (n : ℕ) (c : groupCohomology (IdeleGroup.galRep K M) n) :
    (galoisMap K L M N n).hom
        (((groupCohomology.functor ℤ Gal(M/K) n).map (shortComplex K M).g).hom c) =
      ((groupCohomology.functor ℤ Gal(N/L) n).map (shortComplex L N).g).hom
        ((IdeleGroup.galoisMap K L M N n).hom c) :=
  congrArg (fun f ↦ f.hom c) (groupCohomologyFunctor_map_shortComplex_g_comp_galoisMap K L M N n)

/-- **A cyclic layer of degree dividing `[L : K]` dies over `L`**: for `K ⊆ L ⊆ N` and
`K ⊆ M ⊆ N` with `N / K` finite Galois and `M / K` cyclic of degree dividing `[L : K]`, the
change-of-layer map `H²(Gal(M/K), C_M) → H²(Gal(N/L), C_N)` is zero. (NSW, proof of (8.1.20), in
its notation `K|k` for `L / K` and `k_n|k` for `M / K`: the image of `H²(k_n|k)` restricts to `0`
over `K`, its cyclic invariant being `n · inv = 0`.)

The map factors through the cyclic layer `F / L`, `F = N^U` the fixed field of the kernel `U` of the
restriction `Gal(N/L) → Gal(M/K)` (the compositum of `L` and `M` in `N`, which contains `M`):
`Gal(F/L) ≅ Gal(N/L)/U` (Mathlib's `IsGalois.normalAutEquivQuotient`) embeds in the cyclic group
`Gal(M/K)`, and the map is `H²(Gal(M/K), C_M) → H²(Gal(F/L), C_F)` followed by inflation
(`IdeleClassGroup.galoisMap_comp`). The invariant map `invOfIsCyclic` of `F / L` is injective. A
class `y` of `H²(Gal(M/K), C_M)` comes from an idèlic class `c` (`M / K` is cyclic,
`groupCohomologyTwo_shortExact_of_isCyclic`), so the invariant of the image of `y` in
`H²(Gal(F/L), C_F)` is the idèlic invariant of the image of `c` in `H²(Gal(F/L), J_F)`
(`groupCohomologyFunctor_map_shortComplex_g_comp_galoisMap_apply`, `invOfIsCyclic_map_ideles`).
Inflating to `N` and restricting (`IdeleGroup.inv_inf`, `IdeleGroup.inv_res`,
`IdeleGroup.galoisMap_comp`; NSW (8.1.10)), this is `[L : K] · inv_{M/K}(c)`, which vanishes as
`inv_{M/K}(c) ∈ (1/[M:K])ℤ/ℤ` and `[M : K] ∣ [L : K]`. The idèle-class analogue of local-cft's
`LocalField.IsUnramified.galoisUnitsMap_eq_zero_of_finrank_eq`. -/
-- blueprint: thm:h2-cyclic-comparison
theorem galoisMap_eq_zero_of_isCyclic {M N : Type} [Field M] [Field N] [Algebra K M]
    [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N]
    [IsGlobalField K] [IsGlobalField L] [IsGlobalField M] [IsGlobalField N]
    [FiniteDimensional K L] [FiniteDimensional K M] [IsGalois K M] [IsCyclic Gal(M/K)]
    [FiniteDimensional K N] [IsGalois K N] [FiniteDimensional L N] [FiniteDimensional M N]
    (h : Module.finrank K M ∣ Module.finrank K L) (y : groupCohomology (galRep K M) 2) :
    (galoisMap K L M N 2).hom y = 0 := by
  have : IsGalois L N := IsGalois.tower_top_of_isGalois K L N
  -- the cyclic layer `F / L`: `F` is the fixed field of the kernel of `Gal(N/L) → Gal(M/K)`
  let r := groupCohomology.galoisRestrictHom K L M N
  let F : IntermediateField L N := IntermediateField.fixedField r.ker
  have : IsGalois L F := IsGalois.of_fixedField_normal_subgroup r.ker
  have : IsGlobalField F := IsGlobalField.of_finiteDimensional L F
  have : IsCyclic Gal(F/L) :=
    (IsGalois.normalAutEquivQuotient r.ker).isCyclic.1
      ((QuotientGroup.quotientKerEquivRange r).isCyclic.2 inferInstance)
  -- `M ⊆ F`: the kernel fixes `M`
  have hMF (x : M) : algebraMap M N x ∈ F :=
    (IntermediateField.mem_fixedField_iff _ _).2 fun σ hσ => by
      have hx := AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) M x
      have hσ' : (σ.restrictScalars K).restrictNormal M = 1 := hσ
      rw [hσ', AlgEquiv.one_apply, AlgEquiv.restrictScalars_apply] at hx
      exact hx.symm
  let : Algebra M F := ((algebraMap M N).codRestrict F hMF).toAlgebra
  have : IsScalarTower M F N := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K M F := .of_algebraMap_eq fun a => Subtype.ext <|
    IsScalarTower.algebraMap_apply K M N a
  have : FiniteDimensional K F := Module.Finite.trans L F
  have : FiniteDimensional M F := FiniteDimensional.right K M F
  -- the map factors through `H²(Gal(F/L), C_F)`
  rw [← galoisMap_comp K L M F L N 2, ModuleCat.hom_comp, LinearMap.comp_apply]
  suffices hz : (galoisMap K L M F 2).hom y = 0 by
    rw [hz, map_zero]
  -- `y` comes from an idèlic class `c`, as `M / K` is cyclic
  have hsurj : Function.Surjective
      ((groupCohomology.functor ℤ Gal(M/K) 2).map (shortComplex K M).g).hom :=
    (ModuleCat.epi_iff_surjective _).1 (groupCohomologyTwo_shortExact_of_isCyclic K M).epi_g
  obtain ⟨c, rfl⟩ : ∃ c : groupCohomology (IdeleGroup.galRep K M) 2,
      ((groupCohomology.functor ℤ Gal(M/K) 2).map (shortComplex K M).g).hom c = y := hsurj y
  -- the idèlic invariant of the image of `c` over `F / L` is `[L : K] • inv_{M/K}(c) = 0`
  have key : (IdeleGroup.inv L F ((IdeleGroup.galoisMap K L M F 2).hom c) : QModZ) = 0 := by
    rw [← IdeleGroup.inv_inf L F (L' := N), ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      IdeleGroup.galoisMap_comp K L M F L N 2, ← IdeleGroup.galoisMap_comp K K M N L N 2,
      ModuleCat.hom_comp, LinearMap.comp_apply, IdeleGroup.inv_res K N (K' := L),
      IdeleGroup.inv_inf K M (L' := N)]
    -- `inv_{M/K}(c) ∈ (1/[M:K])ℤ/ℤ` is killed by `[L : K]`, a multiple of `[M : K]`
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (IdeleGroup.inv K M c).property
    have h0 : Module.finrank K L • cyclicGen (Module.finrank K M) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.1 (by rwa [addOrderOf_cyclicGen Module.finrank_pos.ne'])
    rw [← hk, smul_comm, h0, smul_zero]
  -- so the image of `y` in `H²(Gal(F/L), C_F)` has invariant `0`
  refine (invOfIsCyclic L F).injective ?_
  exact ((congrArg (invOfIsCyclic L F)
    (groupCohomologyFunctor_map_shortComplex_g_comp_galoisMap_apply K L M F 2 c)).trans
    (invOfIsCyclic_map_ideles L F _)).trans ((Subtype.ext key).trans (map_zero _).symm)

/-- **Comparison with a cyclic layer of the same degree**: for `L / K` finite Galois of degree `n`,
`M / K` cyclic of degree `n` and `N ⊇ LM` finite Galois over `K`, the inflations of
`H²(Gal(L/K), C_L)` and `H²(Gal(M/K), C_M)` to `H²(Gal(N/K), C_N)` coincide. (NSW (8.1.20), proof of
the claim `H²(K|k) = H²(k_n|k)`.)

NSW's proof. The inflation of `H²(M|K)` is injective and its image restricts to `0` in `H²(N|L)`
(`galoisMap_eq_zero_of_isCyclic`, restriction after inflation being the change-of-layer map
`H²(M|K) → H²(N|L)`, `galoisMap_comp`), so it lies in the kernel of the restriction, which is the
image of the injective inflation of `H²(L|K)` (`injective_galoisMap_two_and_range_eq_ker`). The two
images have orders `#H²(M|K) = n` (`natCard_groupCohomology_two_of_isCyclic`) and
`#H²(L|K) ∣ n` (`natCard_groupCohomology_two_dvd`), so the inclusion is an equality. -/
-- blueprint: thm:h2-cyclic-comparison
theorem range_inflation_eq_of_isCyclic {M N : Type} [Field M] [Field N] [Algebra K M]
    [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N]
    [IsGlobalField K] [IsGlobalField L] [IsGlobalField M] [IsGlobalField N]
    [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K M] [IsGalois K M]
    [IsCyclic Gal(M/K)] [FiniteDimensional K N] [IsGalois K N] [FiniteDimensional L N]
    [FiniteDimensional M N] (h : Module.finrank K L = Module.finrank K M) :
    LinearMap.range (galoisMap K K L N 2).hom = LinearMap.range (galoisMap K K M N 2).hom := by
  obtain ⟨hLinj, hLex⟩ := injective_galoisMap_two_and_range_eq_ker K L N
  have hMinj := (injective_galoisMap_two_and_range_eq_ker K M N).1
  -- `inf(H²(M|K)) ⊆ ker(res_{N/L}) = inf(H²(L|K))`
  have hle : LinearMap.range (galoisMap K K M N 2).hom ≤
      LinearMap.range (galoisMap K K L N 2).hom := by
    rw [hLex]
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      galoisMap_comp K K M N L N 2]
    exact galoisMap_eq_zero_of_isCyclic K L h.symm.dvd y
  -- orders: `#inf(H²(M|K)) = [M : K] = [L : K]`, and `#inf(H²(L|K)) = #H²(L|K)` divides `[L : K]`
  have hn : Module.finrank K L ≠ 0 := Module.finrank_pos.ne'
  have hcardL : Nat.card (LinearMap.range (galoisMap K K L N 2).hom) =
      Nat.card (groupCohomology (galRep K L) 2) :=
    (Nat.card_congr (LinearEquiv.ofInjective _ hLinj).toEquiv).symm
  have hcardM : Nat.card (LinearMap.range (galoisMap K K M N 2).hom) = Module.finrank K L := by
    rw [← Nat.card_congr (LinearEquiv.ofInjective _ hMinj).toEquiv,
      natCard_groupCohomology_two_of_isCyclic, h]
  have hdvd := natCard_groupCohomology_two_dvd K L
  have : Finite (LinearMap.range (galoisMap K K L N 2).hom) :=
    Nat.finite_of_card_ne_zero (hcardL ▸ ne_zero_of_dvd_ne_zero hn hdvd)
  refine (Submodule.toAddSubgroup_injective ?_).symm
  exact AddSubgroup.eq_of_le_of_card_ge hle
    ((hcardL.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)).trans_eq hcardM.symm)

/-- **The global invariant map** `inv_{L/K} : H²(Gal(L/K), C_L) ≃+ (1/n)ℤ/ℤ`, `n = [L : K]`: for
`x`, choose a cyclic `M / K` of degree `n` and `y ∈ H²(M|K)` with the same inflation to `LM`, and
put `inv(x) = invOfIsCyclic(y)`; independent of the choices (`coe_inv_eq_of_galoisMap_eq`). (NSW
(8.1.21). Deviation from the spec brief: not induced from the idèles for non-cyclic `L / K`,
`rem:lean-conventions`, I.)

The construction is NSW's. `M ⊆ Kˢᵉᵖ` is a cyclic extension of degree `n` chosen by
`IsGlobalField.exists_isCyclic_finrank_eq` (NSW takes the layer of degree `n` of the cyclotomic,
resp. constant-field, `Ẑ`-extension), `L` is embedded into `Kˢᵉᵖ` (Mathlib's `IsSepClosed.lift`)
and `N = LM` is the compositum. The inflations `H²(L|K) → H²(N|K)` and `H²(M|K) → H²(N|K)` are
injective (`injective_galoisMap_two_and_range_eq_ker`) with the same image
(`range_inflation_eq_of_isCyclic`, NSW (8.1.20)), so they identify `H²(L|K)` with `H²(M|K)`
(`LinearEquiv.ofInjective`), and `inv_{L/K}` is the cyclic invariant map `invOfIsCyclic` of
`M / K` transported along this identification. Neither the choice of `M` nor that of the
embedding matters (`coe_inv_eq_of_galoisMap_eq`). -/
-- blueprint: def:global-inv
def inv [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] :
    groupCohomology (galRep K L) 2 ≃+ cyclicTarget (Module.finrank K L) :=
  -- a cyclic `M / K` of degree `n = [L : K]` inside `Kˢᵉᵖ`
  let hM := exists_isCyclic_finrank_eq K (Module.finrank K L) Module.finrank_pos
  let M := hM.choose
  haveI : FiniteDimensional K M := hM.choose_spec.1
  haveI : IsGalois K M := hM.choose_spec.2.1
  haveI : IsCyclic Gal(M/K) := hM.choose_spec.2.2.1
  haveI : IsGlobalField M := of_finiteDimensional K M
  -- `L` inside `Kˢᵉᵖ` (`IsSepClosed.lift`) and the compositum `N = LM`
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let e : L ≃ₐ[K] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  haveI : FiniteDimensional K ι.fieldRange := e.toLinearEquiv.finiteDimensional
  haveI : IsGalois K ι.fieldRange := IsGalois.of_algEquiv e
  let N : IntermediateField K (SeparableClosure K) := ι.fieldRange ⊔ M
  let φ : L →ₐ[K] N := (IntermediateField.inclusion le_sup_left).comp e.toAlgHom
  letI : Algebra L N := φ.toAlgebra
  haveI : IsScalarTower K L N := .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  letI : Algebra M N := (IntermediateField.inclusion le_sup_right).toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq (R := K) (S := M) (A := N) fun _ ↦ rfl
  haveI : IsGlobalField N := of_finiteDimensional K N
  haveI := FiniteDimensional.right K M N
  haveI : FiniteDimensional L N := FiniteDimensional.right K L N
  have hn : Module.finrank K L = Module.finrank K M := hM.choose_spec.2.2.2.symm
  -- `H²(L|K) ≅ H²(M|K)`, the two injective inflations to `H²(N|K)` having the same image
  ((LinearEquiv.ofInjective _ (injective_galoisMap_two_and_range_eq_ker K L N).1).trans
    ((LinearEquiv.ofEq _ _ (range_inflation_eq_of_isCyclic K L hn)).trans
      (LinearEquiv.ofInjective _
        (injective_galoisMap_two_and_range_eq_ker K M N).1).symm)).toAddEquiv.trans
    ((invOfIsCyclic K M).trans (AddEquiv.addSubgroupCongr (congrArg cyclicTarget hn.symm)))

/-- **The idèlic invariant map is constant on the fibres of `H²(G, J_L) → H²(G, C_L)`**: for
`L / K` finite Galois and `c, c' ∈ H²(G, J_L)` with the same image in `H²(G, C_L)`,
`inv_{L/K}(c) = inv_{L/K}(c')`. The difference `c - c'` comes from `H²(G, Lˣ)` (the long exact
cohomology sequence of `0 → Lˣ → J_L → C_L → 0`, `groupCohomology.mapShortComplex₂_exact`), where
the idèlic invariant map vanishes by the reciprocity law (`IsGlobalField.inv_map_units_eq_zero`).
(NSW (8.1.15) and its proof: `inv_{K|k}` induces a map on the image of `H²(G, I_K)` in
`H²(G, C_K)`; used in the proof of (8.1.21).) -/
-- blueprint: def:global-inv
theorem _root_.IsGlobalField.IdeleGroup.inv_eq_of_groupCohomologyFunctor_map_shortComplex_g_eq
    {P : Type} [Field P] [Algebra K P] [IsGlobalField K] [IsGlobalField P]
    [FiniteDimensional K P] [IsGalois K P] {c c' : groupCohomology (IdeleGroup.galRep K P) 2}
    (h : ((groupCohomology.functor ℤ Gal(P/K) 2).map (shortComplex K P).g).hom c =
      ((groupCohomology.functor ℤ Gal(P/K) 2).map (shortComplex K P).g).hom c') :
    IdeleGroup.inv K P c = IdeleGroup.inv K P c' := by
  -- `c - c'` maps to `0` in `H²(Gal(P/K), C_P)`, so it comes from `H²(Gal(P/K), Pˣ)`
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (groupCohomology.mapShortComplex₂_exact (shortComplex_shortExact K P) 2) (c - c')
    ((map_sub _ c c').trans (sub_eq_zero.2 h))
  rw [← sub_eq_zero, ← map_sub, ← hz]
  exact inv_map_units_eq_zero K P z

/-- **Idèlic lifts and inflation**: for `K ⊆ L ⊆ N ⊆ P`, if the inflation of `x ∈ H²(L|K)` to
`H²(N|K)` is the image of an idèlic class `c ∈ H²(Gal(N/K), J_N)`, then its inflation to `H²(P|K)`
is the image of the inflation of `c` to `H²(Gal(P/K), J_P)`: inflation is transitive
(`IdeleClassGroup.galoisMap_comp`) and commutes with the projection `J → C`
(`groupCohomologyFunctor_map_shortComplex_g_comp_galoisMap_apply`). (NSW VIII §1; used in the proof
of (8.1.21).) -/
-- blueprint: def:global-inv
theorem galoisMap_eq_map_galoisMap_of_galoisMap_eq_map {N P : Type} [Field N] [Field P]
    [Algebra K N] [Algebra L N] [IsScalarTower K L N] [Algebra K P] [Algebra L P] [Algebra N P]
    [IsScalarTower K L P] [IsScalarTower K N P] [IsScalarTower L N P] [IsGlobalField L]
    [IsGlobalField N] [IsGlobalField P] [Normal K L] [Normal K N] [FiniteDimensional L N]
    [FiniteDimensional N P] [FiniteDimensional L P] {x : groupCohomology (galRep K L) 2}
    {c : groupCohomology (IdeleGroup.galRep K N) 2}
    (hc : (galoisMap K K L N 2).hom x =
      ((groupCohomology.functor ℤ Gal(N/K) 2).map (shortComplex K N).g).hom c) :
    (galoisMap K K L P 2).hom x = ((groupCohomology.functor ℤ Gal(P/K) 2).map
      (shortComplex K P).g).hom ((IdeleGroup.galoisMap K K N P 2).hom c) := by
  rw [← groupCohomologyFunctor_map_shortComplex_g_comp_galoisMap_apply K K N P 2 c, ← hc,
    ← galoisMap_comp K K L N K P 2]
  rfl

/-- **Idèlic lifts of the same class have the same invariant**: for `L / K` finite Galois,
`x ∈ H²(Gal(L/K), C_L)` and finite Galois extensions `N, N₀ ⊇ L` of `K` with `N₀ ⊆ Kˢᵉᵖ`, if the
images of `c ∈ H²(Gal(N/K), J_N)` in `H²(Gal(N/K), C_N)` and of `c₀ ∈ H²(Gal(N₀/K), J_{N₀})` in
`H²(Gal(N₀/K), C_{N₀})` are the inflations of `x`, then `inv_{N/K}(c) = inv_{N₀/K}(c₀)` in `ℚ/ℤ`.
(NSW, proof of (8.1.21): the independence of the choices.)

`N` embeds into `Kˢᵉᵖ` over `L` (Mathlib's `IsSepClosed.lift`, `L` acting on `Kˢᵉᵖ` through `N₀`).
In the compositum `P = N N₀` the inflations of `c` and of `c₀` both lift the inflation of `x`
(`galoisMap_eq_map_galoisMap_of_galoisMap_eq_map`), so they have the same idèlic invariant
(`IdeleGroup.inv_eq_of_groupCohomologyFunctor_map_shortComplex_g_eq`, the reciprocity law), which
is that of `c`, resp. of `c₀` (`IdeleGroup.inv_inf`, NSW (8.1.10)). -/
-- blueprint: def:global-inv
theorem _root_.IsGlobalField.IdeleGroup.coe_inv_eq_coe_inv_of_galoisMap_eq_map {N : Type}
    [Field N] [Algebra K N] [Algebra L N] [IsScalarTower K L N] [IsGlobalField K]
    [IsGlobalField L] [IsGlobalField N] [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional K N] [IsGalois K N] [FiniteDimensional L N]
    (N₀ : IntermediateField K (SeparableClosure K)) [Algebra L N₀] [IsScalarTower K L N₀]
    [FiniteDimensional K N₀] [IsGalois K N₀] [FiniteDimensional L N₀] [IsGlobalField N₀]
    {x : groupCohomology (galRep K L) 2} {c : groupCohomology (IdeleGroup.galRep K N) 2}
    {c₀ : groupCohomology (IdeleGroup.galRep K N₀) 2}
    (hc : (galoisMap K K L N 2).hom x =
      ((groupCohomology.functor ℤ Gal(N/K) 2).map (shortComplex K N).g).hom c)
    (hc₀ : (galoisMap K K L N₀ 2).hom x =
      ((groupCohomology.functor ℤ Gal(N₀/K) 2).map (shortComplex K N₀).g).hom c₀) :
    (IdeleGroup.inv K N c : QModZ) = IdeleGroup.inv K N₀ c₀ := by
  -- `N` embeds into `Kˢᵉᵖ` over `L`, `L` acting on `Kˢᵉᵖ` through `N₀`
  let ι : L →ₐ[K] SeparableClosure K := N₀.val.comp (IsScalarTower.toAlgHom K L N₀)
  have : IsGalois L N := IsGalois.tower_top_of_isGalois K L N
  obtain ⟨κ, hκ⟩ : ∃ κ : N →ₐ[K] SeparableClosure K, ∀ a : L, κ (algebraMap L N a) = ι a := by
    let : Algebra L (SeparableClosure K) := ι.toAlgebra
    have : IsScalarTower K L (SeparableClosure K) := IsScalarTower.of_algHom ι
    let κL : N →ₐ[L] SeparableClosure K := IsSepClosed.lift
    exact ⟨κL.restrictScalars K, κL.commutes⟩
  -- the compositum `P = N N₀` inside `Kˢᵉᵖ`
  let eN : N ≃ₐ[K] κ.fieldRange := AlgEquiv.ofInjectiveField κ
  have : FiniteDimensional K κ.fieldRange := eN.toLinearEquiv.finiteDimensional
  have : IsGalois K κ.fieldRange := IsGalois.of_algEquiv eN
  let P : IntermediateField K (SeparableClosure K) := κ.fieldRange ⊔ N₀
  let ψ : N →ₐ[K] P := (IntermediateField.inclusion le_sup_left).comp eN.toAlgHom
  let : Algebra N P := ψ.toAlgebra
  have : IsScalarTower K N P := .of_algebraMap_eq fun a ↦ (ψ.commutes a).symm
  let : Algebra N₀ P := (IntermediateField.inclusion le_sup_right).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := K) (S := N₀) (A := P) fun _ ↦ rfl
  let : Algebra L P := ((algebraMap N P).comp (algebraMap L N)).toAlgebra
  have : IsScalarTower L N P := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K L P := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply K N P, IsScalarTower.algebraMap_apply K L N]; rfl
  -- `L → N → P` and `L → N₀ → P` agree: both are `ι`
  have hψ (y : N) : ((algebraMap N P y : P) : SeparableClosure K) = κ y := rfl
  have hφ (a : L) : ((algebraMap N₀ P (algebraMap L N₀ a) : P) : SeparableClosure K) = ι a := rfl
  have := IsScalarTower.of_algebraMap_eq (R := L) (S := N₀) (A := P) fun a ↦
    Subtype.ext ((hψ (algebraMap L N a)).trans ((hκ a).trans (hφ a).symm))
  have : IsGlobalField P := of_finiteDimensional K P
  have := FiniteDimensional.right K N P
  have := FiniteDimensional.right K N₀ P
  have := FiniteDimensional.right K L P
  -- in `P`, the inflations of `c` and `c₀` lift the inflation of `x`: the reciprocity law
  have key := IdeleGroup.inv_eq_of_groupCohomologyFunctor_map_shortComplex_g_eq K
    ((galoisMap_eq_map_galoisMap_of_galoisMap_eq_map K L (P := P) hc).symm.trans
      (galoisMap_eq_map_galoisMap_of_galoisMap_eq_map K L (P := P) hc₀))
  rw [← IdeleGroup.inv_inf K N (L' := P), ← IdeleGroup.inv_inf K N₀ (L' := P), key]

/-- **`inv_{L/K}` is computed by any idèlic lift**: for a finite Galois `N ⊇ L` over `K` and an
idèlic class `c ∈ H²(Gal(N/K), J_N)` whose image in `H²(Gal(N/K), C_N)` is the inflation of
`x ∈ H²(Gal(L/K), C_L)`, `inv_{L/K}(x) = inv_{N/K}(c)` in `ℚ/ℤ`. (NSW (8.1.21) and the diagram
after it.)

For the data of `inv` (`M ⊆ Kˢᵉᵖ` cyclic of degree `[L : K]`, `N₀ = LM`), `inv_{L/K}(x)` is the
cyclic invariant of the class `y ∈ H²(M|K)` with the inflation of `x` to `N₀`. As `M / K` is
cyclic, `y` is the image of an idèlic class `d` (`groupCohomologyTwo_shortExact_of_isCyclic`),
so `invOfIsCyclic(y) = inv_{M/K}(d)` (`invOfIsCyclic_map_ideles`), which is the invariant of the
inflation of `d` to `N₀` (`IdeleGroup.inv_inf`), an idèlic lift of the inflation of `x`; conclude
by `IdeleGroup.coe_inv_eq_coe_inv_of_galoisMap_eq_map`. -/
-- blueprint: def:global-inv
theorem coe_inv_eq_of_galoisMap_eq_map {N : Type} [Field N] [Algebra K N] [Algebra L N]
    [IsScalarTower K L N] [IsGlobalField K] [IsGlobalField L] [IsGlobalField N]
    [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K N] [IsGalois K N]
    [FiniteDimensional L N] {x : groupCohomology (galRep K L) 2}
    {c : groupCohomology (IdeleGroup.galRep K N) 2}
    (hc : (galoisMap K K L N 2).hom x =
      ((groupCohomology.functor ℤ Gal(N/K) 2).map (shortComplex K N).g).hom c) :
    (inv K L x : QModZ) = IdeleGroup.inv K N c := by
  -- the data of `inv`, re-installed: `M₀ / K` cyclic of degree `[L : K]`, `N₀ = LM₀ ⊆ Kˢᵉᵖ`
  let hM := exists_isCyclic_finrank_eq K (Module.finrank K L) Module.finrank_pos
  let M₀ := hM.choose
  have : FiniteDimensional K M₀ := hM.choose_spec.1
  have : IsGalois K M₀ := hM.choose_spec.2.1
  have : IsCyclic Gal(M₀/K) := hM.choose_spec.2.2.1
  have : IsGlobalField M₀ := of_finiteDimensional K M₀
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let e : L ≃ₐ[K] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have : FiniteDimensional K ι.fieldRange := e.toLinearEquiv.finiteDimensional
  have : IsGalois K ι.fieldRange := IsGalois.of_algEquiv e
  let N₀ : IntermediateField K (SeparableClosure K) := ι.fieldRange ⊔ M₀
  let φ : L →ₐ[K] N₀ := (IntermediateField.inclusion le_sup_left).comp e.toAlgHom
  let : Algebra L N₀ := φ.toAlgebra
  have : IsScalarTower K L N₀ := .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  let : Algebra M₀ N₀ := (IntermediateField.inclusion le_sup_right).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := K) (S := M₀) (A := N₀) fun _ ↦ rfl
  have : IsGlobalField N₀ := of_finiteDimensional K N₀
  have := FiniteDimensional.right K M₀ N₀
  have : FiniteDimensional L N₀ := FiniteDimensional.right K L N₀
  have hn : Module.finrank K L = Module.finrank K M₀ := hM.choose_spec.2.2.2.symm
  -- `inv x = invOfIsCyclic y₀` for the class `y₀ ∈ H²(M₀|K)` with the inflation of `x`
  let y₀ := ((LinearEquiv.ofInjective _ (injective_galoisMap_two_and_range_eq_ker K L N₀).1).trans
    ((LinearEquiv.ofEq _ _ (range_inflation_eq_of_isCyclic K L hn)).trans
      (LinearEquiv.ofInjective _ (injective_galoisMap_two_and_range_eq_ker K M₀ N₀).1).symm)) x
  have hinv : (inv K L x : QModZ) = invOfIsCyclic K M₀ y₀ := rfl
  have hy₀ : (galoisMap K K M₀ N₀ 2).hom y₀ = (galoisMap K K L N₀ 2).hom x := by
    simp only [y₀, LinearEquiv.trans_apply, LinearEquiv.ofInjective_symm_apply,
      LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply]
  -- `y₀` comes from an idèlic class `d₀`, as `M₀ / K` is cyclic
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : groupCohomology (IdeleGroup.galRep K M₀) 2,
      ((groupCohomology.functor ℤ Gal(M₀/K) 2).map (shortComplex K M₀).g).hom d₀ = y₀ :=
    (ModuleCat.epi_iff_surjective _).1 (groupCohomologyTwo_shortExact_of_isCyclic K M₀).epi_g y₀
  -- `inv x = inv_{M₀/K}(d₀) = inv_{N₀/K}(inf d₀)`, and `inf d₀` lifts the inflation of `x`
  rw [hinv, ← hd₀, invOfIsCyclic_map_ideles, ← IdeleGroup.inv_inf K M₀ (L' := N₀)]
  refine (IdeleGroup.coe_inv_eq_coe_inv_of_galoisMap_eq_map K L N₀ hc ?_).symm
  rw [← groupCohomologyFunctor_map_shortComplex_g_comp_galoisMap_apply K K M₀ N₀ 2 d₀, hd₀, hy₀]

/-- **The global invariant map does not depend on the choices**: for every cyclic `M / K` (of any
degree), finite Galois `N ⊇ L, M` over `K` and `y ∈ H²(Gal(M/K), C_M)` with the same inflation to
`H²(Gal(N/K), C_N)` as `x ∈ H²(Gal(L/K), C_L)`, `inv_{L/K}(x) = invOfIsCyclic(y)` in `ℚ/ℤ`. (NSW
(8.1.21): `inv_{K|k}` does not depend on the cyclic layer `k_n|k`.)

As `M / K` is cyclic, `y` is the image of an idèlic class `d`
(`groupCohomologyTwo_shortExact_of_isCyclic`), so `invOfIsCyclic(y) = inv_{M/K}(d)`
(`invOfIsCyclic_map_ideles`) `= inv_{N/K}(inf d)` (`IdeleGroup.inv_inf`), and `inf d` lifts the
inflation of `x` (`groupCohomologyFunctor_map_shortComplex_g_comp_galoisMap_apply`); conclude by
`coe_inv_eq_of_galoisMap_eq_map`. -/
-- blueprint: def:global-inv
theorem coe_inv_eq_of_galoisMap_eq {M N : Type} [Field M] [Field N] [Algebra K M]
    [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N]
    [IsGlobalField K] [IsGlobalField L] [IsGlobalField M] [IsGlobalField N]
    [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K M] [IsGalois K M]
    [IsCyclic Gal(M/K)] [FiniteDimensional K N] [IsGalois K N] [FiniteDimensional L N]
    [FiniteDimensional M N] {x : groupCohomology (galRep K L) 2}
    {y : groupCohomology (galRep K M) 2}
    (h : (galoisMap K K L N 2).hom x = (galoisMap K K M N 2).hom y) :
    (inv K L x : QModZ) = invOfIsCyclic K M y := by
  -- `y` comes from an idèlic class `d`, as `M / K` is cyclic
  obtain ⟨d, rfl⟩ : ∃ d : groupCohomology (IdeleGroup.galRep K M) 2,
      ((groupCohomology.functor ℤ Gal(M/K) 2).map (shortComplex K M).g).hom d = y :=
    (ModuleCat.epi_iff_surjective _).1 (groupCohomologyTwo_shortExact_of_isCyclic K M).epi_g y
  rw [invOfIsCyclic_map_ideles, ← IdeleGroup.inv_inf K M (L' := N)]
  exact coe_inv_eq_of_galoisMap_eq_map K L
    (h.trans (groupCohomologyFunctor_map_shortComplex_g_comp_galoisMap_apply K K M N 2 d))

/-- **`H²(G, C_L)` is cyclic of order `[L : K]`**: `#H²(G, C_L) = [L : K]`. (NSW (8.1.21).)

`inv_{L/K}` is an isomorphism onto `(1/n)ℤ/ℤ` (`IdeleClassGroup.inv`; NSW's
`inv_{K|k} : H²(K|k) ≅ (1/[K:k])ℤ/ℤ`, the diagram after (8.1.21)), the cyclic group of order `n`
generated by `1/n` (CFT_clean's `cyclicTarget`, `cyclicGen n` having additive order `n`,
`addOrderOf_cyclicGen`). -/
-- blueprint: thm:global-inv-iso
theorem natCard_groupCohomology_two [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] :
    Nat.card (groupCohomology (galRep K L) 2) = Module.finrank K L := by
  rw [Nat.card_congr (inv K L).toEquiv, cyclicTarget, Nat.card_zmultiples,
    addOrderOf_cyclicGen Module.finrank_pos.ne']

/-- For `L / K` cyclic, `inv_{L/K}` is the cyclic invariant map. (NSW (8.1.21) and the diagram
after it; for `K|k` cyclic, `H²(G, I_K) → H²(K|k)` is onto with kernel the image of `H²(G, Kˣ)`,
the proof of (8.1.20), which the idèlic invariant map kills, (8.1.15).)

`L / K` is itself a cyclic layer of degree `[L : K]`, and `x` has the same inflation to `N = L` as
`y = x`, so this is the independence of the choices (`coe_inv_eq_of_galoisMap_eq`) for `M = N = L`.
-/
-- blueprint: thm:global-inv-iso
theorem inv_eq_invOfIsCyclic [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] (x : groupCohomology (galRep K L) 2) :
    inv K L x = invOfIsCyclic K L x :=
  Subtype.ext (coe_inv_eq_of_galoisMap_eq K L (M := L) (N := L) rfl)

/-- **The change-of-layer map along `K ⊆ L ⊆ L` is the identity**: for `L / K` normal,
`galoisMap K K L L n` is the identity of `Hⁿ(Gal(L/K), C_L)`. The restriction
`Gal(L/K) → Gal(L/K)` is the identity (local-cft's `groupCohomology.galoisRestrictHom_self_apply`)
and so is the transition map `C_L → C_L`, which is idempotent (`IdeleClassGroup.map_comp` for
`L ⊆ L ⊆ L`) and injective (`IdeleClassGroup.map_injective`); conclude by `groupCohomology.map_id`.
(Not in NSW; bookkeeping: an idèlic class of `L` is an idèlic lift of its image in `N = L`, used
in the proof of the diagram after (8.1.21).) -/
-- blueprint: thm:global-inv-iso
theorem galoisMap_self [IsGlobalField L] [Normal K L] (n : ℕ) :
    galoisMap K K L L n = 𝟙 (groupCohomology (galRep K L) n) := by
  refine (groupCohomology.map_congr ?_ ?_ n).trans (groupCohomology.map_id n)
  · -- the restriction `Gal(L/K) → Gal(L/K)` is the identity
    ext σ a
    exact groupCohomology.galoisRestrictHom_self_apply K K L σ a
  · -- `C_L → C_L` is the identity: idempotent and injective
    refine LinearMap.ext fun x ↦ congrArg Additive.ofMul (map_injective L L ?_)
    exact DFunLike.congr_fun (map_comp L L (M := L)) (Additive.toMul x)

/-- `inv_{L/K}(c̄) = inv_{L/K}(c)` for the image `c̄ ∈ H²(G, C_L)` of `c ∈ H²(G, J_L)`. (NSW
(8.1.21) and the diagram after it.)

`c` is an idèlic lift of the inflation of `c̄` to `N = L`, the change-of-layer map along
`K ⊆ L ⊆ L` being the identity (`galoisMap_self`), so this is `coe_inv_eq_of_galoisMap_eq_map`
for `N = L`. -/
-- blueprint: thm:global-inv-iso
theorem inv_map_ideles [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (c : groupCohomology (IdeleGroup.galRep K L) 2) :
    inv K L (((groupCohomology.functor ℤ Gal(L/K) 2).map (shortComplex K L).g).hom c) =
      IdeleGroup.inv K L c :=
  Subtype.ext (coe_inv_eq_of_galoisMap_eq_map K L (N := L) (by rw [galoisMap_self]; rfl))

end IsGlobalField.IdeleClassGroup
