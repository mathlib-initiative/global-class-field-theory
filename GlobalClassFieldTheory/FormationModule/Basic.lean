/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.FormationModule.Layers
public import GlobalClassFieldTheory.InvariantMap.Basic

/-!
# The global formation module

The idèle class module `C` of a global field `K` is a formation module in the sense of CFT_clean
(NSW (8.1.22)): the layer invariant maps `inv_{U/V} : Ĥ²(U/V, C^V) ≃+ (1/[U:V])ℤ/ℤ` are the global
invariant maps `inv_{F_V/F_U}` transported along the layer bridge, axiom (I) is `H¹ = 0` on the
layers, and axiom (II) follows from the compatibility of the global invariant maps with inflation
and restriction. Hence `(G_K, C)` is a class formation.

## Main definitions

* `IsGlobalField.layerInv`: the layer invariant maps.
* `IsGlobalField.formationModule`: `C` as a `ClassFieldTheory.FormationModule`.

## Main statements

* `IsGlobalField.IdeleClassGroup.exists_galoisMap_eq_map_of_isCyclic`: in the compositum of `L`
  with a cyclic extension of degree `[L : K]`, the inflation of every class of `H²(G, C_L)` comes
  from the idèles.
* `IsGlobalField.IdeleClassGroup.exists_galoisMap_eq_map`: every class of `H²(G, C_L)` becomes
  idèlic after inflation to a larger finite Galois extension.
* `IsGlobalField.IdeleClassGroup.inv_inf`, `IsGlobalField.IdeleClassGroup.inv_res`: NSW (8.1.21),
  the global invariant maps are compatible with inflation and restriction.
* `IsGlobalField.layerInv_inf`, `IsGlobalField.layerInv_res`: axiom (II).
* `IsGlobalField.isClassFormation`: `(G_K, C)` is a class formation.

## Implementation notes

This file formalises the nodes `thm:global-inv-inf-res`, `def:layer-inv`, `thm:layer-inv-inf-res`,
`def:global-formation-module` and `thm:is-class-formation` of blueprint chapter
`chap:formation-module` (`rem:lean-conventions`, item 11). It mirrors local-cft's
`LocalField.layerInv` and `LocalField.formationModule`; `IsGlobalField.layerInv` and
`IsGlobalField.formationModule` are explicit (no `sorry` of their own), the fixed fields carrying
their global-field structure through `SeparableClosure.isGlobalField_fixedField`.

The compatibilities of `IdeleClassGroup.inv` with inflation and restriction are read on idèlic
lifts, `IdeleClassGroup.inv` being computed by any of them
(`IdeleClassGroup.coe_inv_eq_of_galoisMap_eq_map`). Every class has one after inflation
(`exists_galoisMap_eq_map`): in the compositum `N = LM` of `L` with a cyclic `M / K` of degree
`[L : K]` inside `Kˢᵉᵖ`, the inflation of a class of `H²(L|K)` is that of a class of `H²(M|K)`
(NSW (8.1.20)), which comes from the idèles, `M / K` being cyclic. Inflation then reduces to the
transitivity of inflation, and restriction to the restriction compatibility of the idèlic invariant
map (`IdeleGroup.inv_res`, NSW (8.1.10)), restriction and inflation commuting with each other and
with the projection `J → C`.

Axiom (II) is local-cft's argument for `LocalField.layerInv_inf`, `LocalField.layerInv_res`, with
the squares `IdeleClassGroup.inv_inf`, `IdeleClassGroup.inv_res` for the local ones and the bridge
squares `SeparableClosure.layerCohH2IdeleClassIso_inf`,
`SeparableClosure.layerCohH2IdeleClassIso_res` for those of the units: in `ℚ/ℤ` both sides are
global invariants of classes the bridge identifies (`coe_layerInv_apply`). Each square is one
chain of equations, checked at reducible transparency (`with_reducible`). The instances of the
tower `F_U ⊆ F_V ⊆ F_W` are `let`-bound in the proofs, whereas the statements of
`coe_layerInv_apply` and of the bridge squares carry them inlined; at default transparency the
unifier compares the coercions `↑(IdeleClassGroup.inv _ _ y)`, projections, by unfolding them, and
so works through the construction of `IdeleClassGroup.inv` (the closing `exact` of the inflation
square took about 100 s), whereas at reducible transparency it compares their arguments, the
`let`-bound instances unfolding to their values (about 25k heartbeats per square). A `rw` chain
also works, but each rewrite traverses the large goal (85k and 147k heartbeats).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.10),
  (8.1.19)–(8.1.22)

## Tags

class formation, formation module, invariant map, idèle class group
-/

@[expose] public noncomputable section

open CategoryTheory IntermediateField ClassFieldTheory

namespace IsGlobalField

/-- **Inflated classes are idèlic over a cyclic layer of the same degree**: for `L / K` finite
Galois of degree `n`, `M / K` cyclic of degree `n` and `N ⊇ L, M` finite Galois over `K`, the
inflation of every `x ∈ H²(Gal(L/K), C_L)` to `H²(Gal(N/K), C_N)` is the image of an idèlic class
`c ∈ H²(Gal(N/K), J_N)`. (NSW, proof of (8.1.21): `H²(K|k) = H²(k_n|k)` inside `H²(Kk_n|k)`
by (8.1.20), and `H²(G, I_{k_n}) → H²(k_n|k)` is onto, the paragraph after (8.1.19).)

The inflation of `x` is that of a class `y ∈ H²(M|K)` (`range_inflation_eq_of_isCyclic`, NSW
(8.1.20)); `y` is the image of an idèlic class `d`, as `M / K` is cyclic
(`groupCohomologyTwo_shortExact_of_isCyclic`); and the inflation of `d` to `H²(Gal(N/K), J_N)` is
the lift, the projection `J → C` commuting with inflation
(`groupCohomologyFunctor_map_shortComplex_g_comp_galoisMap_apply`). -/
-- blueprint: thm:global-inv-inf-res
theorem IdeleClassGroup.exists_galoisMap_eq_map_of_isCyclic (K L : Type) {M N : Type} [Field K]
    [Field L] [Field M] [Field N] [Algebra K L] [Algebra K M] [Algebra K N] [Algebra L N]
    [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N] [IsGlobalField K] [IsGlobalField L]
    [IsGlobalField M] [IsGlobalField N] [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional K M] [IsGalois K M] [IsCyclic Gal(M/K)] [FiniteDimensional K N]
    [IsGalois K N] [FiniteDimensional L N] [FiniteDimensional M N]
    (h : Module.finrank K L = Module.finrank K M)
    (x : groupCohomology (IdeleClassGroup.galRep K L) 2) :
    ∃ c : groupCohomology (IdeleGroup.galRep K N) 2,
      (IdeleClassGroup.galoisMap K K L N 2).hom x = ((groupCohomology.functor ℤ Gal(N/K) 2).map
        (IdeleClassGroup.shortComplex K N).g).hom c := by
  -- the inflation of `x` is that of some `y ∈ H²(M|K)` (NSW (8.1.20))
  obtain ⟨y, hy⟩ : (galoisMap K K L N 2).hom x ∈ LinearMap.range (galoisMap K K M N 2).hom := by
    rw [← range_inflation_eq_of_isCyclic K L h]
    exact LinearMap.mem_range_self _ x
  -- `y` is the image of an idèlic class `d`, as `M / K` is cyclic
  obtain ⟨d, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (groupCohomologyTwo_shortExact_of_isCyclic K M).epi_g y
  -- the inflation of `d` lifts the inflation of `x`
  exact ⟨_, hy.symm.trans
    (groupCohomologyFunctor_map_shortComplex_g_comp_galoisMap_apply K K M N 2 d)⟩

/-- **Every class becomes idèlic after inflation**: for `L / K` finite Galois and
`x ∈ H²(Gal(L/K), C_L)` there are a finite Galois extension `N ⊇ L` of `K` and an idèlic class
`c ∈ H²(Gal(N/K), J_N)` whose image in `H²(Gal(N/K), C_N)` is the inflation of `x` (an idèlic lift
of the inflation of `x`, in the language of `IdeleClassGroup.coe_inv_eq_of_galoisMap_eq_map`).
(NSW, proof of (8.1.21): `H²(K|k)` is read in `H²(Kk_n|k)`, where it is the image of
`H²(k_n|k)`, whose classes come from the idèles.)

`N = LM` is the compositum inside `Kˢᵉᵖ` of `L`, embedded by Mathlib's `IsSepClosed.lift`, with a
cyclic `M / K` of degree `[L : K]` (`IsGlobalField.exists_isCyclic_finrank_eq`), where
`exists_galoisMap_eq_map_of_isCyclic` applies: the data of `IdeleClassGroup.inv`, chosen afresh. -/
-- blueprint: thm:global-inv-inf-res
theorem IdeleClassGroup.exists_galoisMap_eq_map (K L : Type) [Field K] [Field L] [Algebra K L]
    [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L]
    (x : groupCohomology (IdeleClassGroup.galRep K L) 2) :
    ∃ (N : Type) (_ : Field N) (_ : Algebra K N) (_ : Algebra L N) (_ : IsScalarTower K L N)
      (_ : IsGlobalField N) (_ : FiniteDimensional K N) (_ : IsGalois K N)
      (_ : FiniteDimensional L N) (c : groupCohomology (IdeleGroup.galRep K N) 2),
      (IdeleClassGroup.galoisMap K K L N 2).hom x = ((groupCohomology.functor ℤ Gal(N/K) 2).map
        (IdeleClassGroup.shortComplex K N).g).hom c := by
  -- a cyclic `M / K` of degree `[L : K]` and the compositum `N = LM` inside `Kˢᵉᵖ`
  obtain ⟨M, _, _, _, hM⟩ :=
    exists_isCyclic_finrank_eq K (Module.finrank K L) Module.finrank_pos
  have : IsGlobalField M := of_finiteDimensional K M
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let e : L ≃ₐ[K] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have : FiniteDimensional K ι.fieldRange := e.toLinearEquiv.finiteDimensional
  have : IsGalois K ι.fieldRange := IsGalois.of_algEquiv e
  let N : IntermediateField K (SeparableClosure K) := ι.fieldRange ⊔ M
  let φ : L →ₐ[K] N := (IntermediateField.inclusion le_sup_left).comp e.toAlgHom
  let : Algebra L N := φ.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := K) (S := L) (A := N) fun a ↦ (φ.commutes a).symm
  let : Algebra M N := (IntermediateField.inclusion le_sup_right).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := K) (S := M) (A := N) fun _ ↦ rfl
  have : IsGlobalField N := of_finiteDimensional K N
  have := FiniteDimensional.right K M N
  have := FiniteDimensional.right K L N
  -- in `N ⊇ L, M` the inflation of `x` is idèlic
  obtain ⟨c, hc⟩ :=
    IdeleClassGroup.exists_galoisMap_eq_map_of_isCyclic K L (M := M) (N := N) hM.symm x
  exact ⟨N, _, _, _, _, _, inferInstance, inferInstance, inferInstance, c, hc⟩

/-- **The global invariant map and inflation**: for `K ⊆ L ⊆ L'` with `L / K`, `L' / K` finite
Galois, `inv_{L'/K} ∘ inf = inv_{L/K}` in `ℚ/ℤ`. (NSW (8.1.21), the compatibility "which follows
from (8.1.10)".)

Both sides are read on one idèlic class: an idèlic lift `c ∈ H²(Gal(N/K), J_N)` of the inflation of
`inf x` to a finite Galois `N ⊇ L'` (`IdeleClassGroup.exists_galoisMap_eq_map`) is also one of the
inflation of `x`, inflation being transitive (`IdeleClassGroup.galoisMap_comp`), so both sides are
`inv_{N/K}(c)` (`IdeleClassGroup.coe_inv_eq_of_galoisMap_eq_map`, which rests on the inflation
compatibility of the idèlic invariant map, NSW (8.1.10)). -/
-- blueprint: thm:global-inv-inf-res
theorem IdeleClassGroup.inv_inf (K L L' : Type) [Field K] [Field L] [Field L'] [Algebra K L]
    [Algebra K L'] [Algebra L L'] [IsScalarTower K L L'] [IsGlobalField K] [IsGlobalField L]
    [IsGlobalField L'] [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K L']
    [IsGalois K L'] [FiniteDimensional L L'] (x : groupCohomology (IdeleClassGroup.galRep K L) 2) :
    (IdeleClassGroup.inv K L' ((IdeleClassGroup.galoisMap K K L L' 2).hom x) : QModZ) =
      IdeleClassGroup.inv K L x := by
  -- an idèlic lift `c` of the inflation of `inf x` to a finite Galois `N ⊇ L'`
  obtain ⟨N, _, _, _, _, _, _, _, _, c, hc⟩ :=
    IdeleClassGroup.exists_galoisMap_eq_map K L' ((IdeleClassGroup.galoisMap K K L L' 2).hom x)
  -- the tower `L ⊆ L' ⊆ N`
  let : Algebra L N := ((algebraMap L' N).comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' N := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K L N := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply K L' N, IsScalarTower.algebraMap_apply K L L']; rfl
  have : FiniteDimensional L N := FiniteDimensional.right K L N
  -- `c` is also an idèlic lift of the inflation of `x`, inflation being transitive
  have hc' : (IdeleClassGroup.galoisMap K K L N 2).hom x =
      ((groupCohomology.functor ℤ Gal(N/K) 2).map (IdeleClassGroup.shortComplex K N).g).hom c := by
    rw [← IdeleClassGroup.galoisMap_comp K K L L' K N 2]
    exact hc
  rw [IdeleClassGroup.coe_inv_eq_of_galoisMap_eq_map K L' hc,
    IdeleClassGroup.coe_inv_eq_of_galoisMap_eq_map K L hc']

/-- **The global invariant map and restriction**: for `K ⊆ K' ⊆ L` with `L / K` finite Galois,
`inv_{L/K'} ∘ res = [K' : K] · inv_{L/K}` in `ℚ/ℤ`. (NSW (8.1.21).)

Let `c ∈ H²(Gal(N/K), J_N)` be an idèlic lift of the inflation of `x` to a finite Galois `N ⊇ L`
(`IdeleClassGroup.exists_galoisMap_eq_map`). Its restriction to `Gal(N/K')` is an idèlic lift of
the inflation of `res x` to `N`: restriction and inflation commute, both composites being the
change-of-layer map along `K ⊆ K' ⊆ L ⊆ N` (`IdeleClassGroup.galoisMap_comp`), and they commute
with the projection `J → C` (`groupCohomologyFunctor_map_shortComplex_g_comp_galoisMap_apply`).
So `inv_{L/K'}(res x) = inv_{N/K'}(res c) = [K' : K] · inv_{N/K}(c) = [K' : K] · inv_{L/K}(x)`
(`IdeleClassGroup.coe_inv_eq_of_galoisMap_eq_map`; `IdeleGroup.inv_res`, NSW (8.1.10)). -/
-- blueprint: thm:global-inv-inf-res
theorem IdeleClassGroup.inv_res (K K' L : Type) [Field K] [Field K'] [Field L] [Algebra K K']
    [Algebra K L] [Algebra K' L] [IsScalarTower K K' L] [IsGlobalField K] [IsGlobalField K']
    [IsGlobalField L] [FiniteDimensional K K'] [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional K' L] [IsGalois K' L] (x : groupCohomology (IdeleClassGroup.galRep K L) 2) :
    (IdeleClassGroup.inv K' L ((IdeleClassGroup.galoisMap K K' L L 2).hom x) : QModZ) =
      Module.finrank K K' • (IdeleClassGroup.inv K L x : QModZ) := by
  -- an idèlic lift `c` of the inflation of `x` to a finite Galois `N ⊇ L`
  obtain ⟨N, _, _, _, _, _, _, _, _, c, hc⟩ := IdeleClassGroup.exists_galoisMap_eq_map K L x
  -- the tower `K' ⊆ L ⊆ N`
  let : Algebra K' N := ((algebraMap L N).comp (algebraMap K' L)).toAlgebra
  have : IsScalarTower K' L N := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K K' N := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply K L N, IsScalarTower.algebraMap_apply K K' L]; rfl
  have : FiniteDimensional K' N := Module.Finite.trans L N
  have : IsGalois K' N := IsGalois.tower_top_of_isGalois K K' N
  -- the restriction of `c` to `Gal(N/K')` is an idèlic lift of the inflation of `res x`
  have hc' : (IdeleClassGroup.galoisMap K' K' L N 2).hom
      ((IdeleClassGroup.galoisMap K K' L L 2).hom x) =
      ((groupCohomology.functor ℤ Gal(N/K') 2).map (IdeleClassGroup.shortComplex K' N).g).hom
        ((IdeleGroup.galoisMap K K' N N 2).hom c) := by
    rw [← IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_g_comp_galoisMap_apply K K' N N
      2 c, ← hc, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      IdeleClassGroup.galoisMap_comp K K' L L K' N 2, ← LinearMap.comp_apply,
      ← ModuleCat.hom_comp, IdeleClassGroup.galoisMap_comp K K L N K' N 2]
  -- `inv_{L/K'}(res x) = inv_{N/K'}(res c) = [K' : K] · inv_{N/K}(c) = [K' : K] · inv_{L/K}(x)`
  rw [IdeleClassGroup.coe_inv_eq_of_galoisMap_eq_map K' L hc', IdeleGroup.inv_res K N (K' := K'),
    IdeleClassGroup.coe_inv_eq_of_galoisMap_eq_map K L hc]

variable (K : Type) [Field K] [IsGlobalField K]

/-- The **layer invariant map** `inv_{U/V} : Ĥ²(U/V, C^V) ≃+ (1/[U:V])ℤ/ℤ` for open `V ⊴ U ≤ G_K`:
the transport of `IsGlobalField.IdeleClassGroup.inv (F_U) (F_V)` along the layer bridge
`SeparableClosure.layerCohH2IdeleClassIso` and `[U : V] = [F_V : F_U]`
(`SeparableClosure.layerIndex_eq_finrank`). (NSW (8.1.21)–(8.1.22); mirrors
`LocalField.layerInv`.) -/
-- blueprint: def:layer-inv
def layerInv (U V : OpenSubgroup Gal(SeparableClosure K/K)) (hVU : V ≤ U)
    [((V : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal] :
    layerCohH2 (SeparableClosure.ideleClassRep K) U V hVU ≃+ cyclicTarget (layerIndex U V) :=
  letI := SeparableClosure.fixedFieldAlgebra K
    (show (V : Subgroup Gal(SeparableClosure K/K)) ≤ U from hVU)
  haveI := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).1
  haveI := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).2
  (SeparableClosure.layerCohH2IdeleClassIso K U V hVU).toLinearEquiv.toAddEquiv.trans
    ((IdeleClassGroup.inv (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
        (fixedField (V : Subgroup Gal(SeparableClosure K/K)))).trans
      (AddEquiv.addSubgroupCongr
        (congrArg cyclicTarget (SeparableClosure.layerIndex_eq_finrank K U V hVU).symm)))

/-- The layer invariant map, as a value in `ℚ/ℤ`, is `inv_{F_V/F_U}` of the image of `x` under the
layer bridge.

By unfolding `layerInv` (the cast along `[U : V] = [F_V : F_U]` is invisible in `ℚ/ℤ`), not by
`rfl`: the two sides are definitionally equal, but at default transparency the unifier compares
the coercions to `ℚ/ℤ`, projections, by unfolding them, and so works through the construction of
`IdeleClassGroup.inv` (the `rfl` cost about 160 s of the module's build). -/
-- blueprint: def:layer-inv
theorem coe_layerInv_apply (U V : OpenSubgroup Gal(SeparableClosure K/K)) (hVU : V ≤ U)
    [((V : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal]
    (x : layerCohH2 (SeparableClosure.ideleClassRep K) U V hVU) :
    letI := SeparableClosure.fixedFieldAlgebra K
      (show (V : Subgroup Gal(SeparableClosure K/K)) ≤ U from hVU)
    haveI := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).1
    haveI := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).2
    (layerInv K U V hVU x : QModZ) =
      IdeleClassGroup.inv (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
        (fixedField (V : Subgroup Gal(SeparableClosure K/K)))
        ((SeparableClosure.layerCohH2IdeleClassIso K U V hVU).hom.hom x) := by
  simp only [layerInv, AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply,
    LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply, Iso.toLinearEquiv_apply]

/-- **Axiom (II), inflation square**: `inv_{U/W} ∘ layerInf = cyclicIncl ∘ inv_{U/V}` for open
`W ≤ V ≤ U` normal in `U` (the shape of `ClassFieldTheory.FormationModule.inf_square`). (NSW
(8.1.22); mirrors `LocalField.layerInv_inf`.)

`cyclicIncl` is an inclusion, so the square is an identity in `ℚ/ℤ`, between global invariants
(`coe_layerInv_apply`): the bridge carries `layerInf` to the inflation
`H²(Gal(F_V/F_U), C_{F_V}) → H²(Gal(F_W/F_U), C_{F_W})`
(`SeparableClosure.layerCohH2IdeleClassIso_inf`), and `inv_{F_W/F_U} ∘ inf = inv_{F_V/F_U}`
(`IdeleClassGroup.inv_inf`, NSW (8.1.21)). The chain is checked at reducible transparency (see
the module docstring). -/
-- blueprint: thm:layer-inv-inf-res
theorem layerInv_inf (U V W : OpenSubgroup Gal(SeparableClosure K/K)) (hWV : W ≤ V) (hVU : V ≤ U)
    [((V : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal]
    [((W : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal]
    (x : layerCohH2 (SeparableClosure.ideleClassRep K) U V hVU) :
    layerInv K U W (hWV.trans hVU)
        ((layerInf (SeparableClosure.ideleClassRep K) U V W hWV hVU).hom x) =
      cyclicIncl (layerIndex_dvd_inf hWV hVU)
        (SeparableClosure.layerIndex_ne_zero K U W (hWV.trans hVU)) (layerInv K U V hVU x) := by
  -- the tower `F_U ⊆ F_V ⊆ F_W` of global fields, `F_V / F_U` and `F_W / F_U` finite Galois
  let := SeparableClosure.fixedFieldAlgebra K
    (show (V : Subgroup Gal(SeparableClosure K/K)) ≤ U from hVU)
  let := SeparableClosure.fixedFieldAlgebra K
    (show (W : Subgroup Gal(SeparableClosure K/K)) ≤ U from hWV.trans hVU)
  let := SeparableClosure.fixedFieldAlgebra K
    (show (W : Subgroup Gal(SeparableClosure K/K)) ≤ V from hWV)
  have := SeparableClosure.isScalarTower_fixedField_fixedField K hVU hWV
  have := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).1
  have := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).2
  have := (SeparableClosure.isGalois_fixedField_of_normal K U W (hWV.trans hVU)).1
  have := (SeparableClosure.isGalois_fixedField_of_normal K U W (hWV.trans hVU)).2
  have := SeparableClosure.finiteDimensional_fixedField_of_le K W hWV
  apply Subtype.ext
  rw [cyclicIncl, AddSubgroup.coe_inclusion]
  -- `inv_{F_W/F_U}(bridge (inf x)) = inv_{F_W/F_U}(inf (bridge x)) = inv_{F_V/F_U}(bridge x)`
  with_reducible
    exact (coe_layerInv_apply K U W (hWV.trans hVU) _).trans
      ((congrArg (fun y ↦ (IdeleClassGroup.inv
          (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
          (fixedField (W : Subgroup Gal(SeparableClosure K/K))) y : QModZ))
          (SeparableClosure.layerCohH2IdeleClassIso_inf K U V W hWV hVU x)).trans
        ((IdeleClassGroup.inv_inf _ _ _ _).trans (coe_layerInv_apply K U V hVU x).symm))

/-- **Axiom (II), restriction square**: `inv_{V/W} ∘ layerRes = (·[U:V]) ∘ inv_{U/W}` for open
`W ≤ V ≤ U` with `V, W` normal in `U` and `W` normal in `V` (the shape of
`ClassFieldTheory.FormationModule.res_square`). (NSW (8.1.22); mirrors
`LocalField.layerInv_res`.)

In `ℚ/ℤ`, `cyclicMul` multiplies by `[U : V]` (`coe_cyclicMul`, the index cast
`coe_cyclicTarget_cast` being invisible there), and both invariants are global ones
(`coe_layerInv_apply`): the bridge carries `layerRes` to the restriction
`H²(Gal(F_W/F_U), C_{F_W}) → H²(Gal(F_W/F_V), C_{F_W})`
(`SeparableClosure.layerCohH2IdeleClassIso_res`),
`inv_{F_W/F_V} ∘ res = [F_V : F_U] · inv_{F_W/F_U}` (`IdeleClassGroup.inv_res`, NSW (8.1.21)), and
`[U : V] = [F_V : F_U]` (`SeparableClosure.layerIndex_eq_finrank`). The chain is checked at
reducible transparency (see the module docstring). -/
-- blueprint: thm:layer-inv-inf-res
theorem layerInv_res (U V W : OpenSubgroup Gal(SeparableClosure K/K)) (hWV : W ≤ V) (hVU : V ≤ U)
    [((V : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal]
    [((W : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (U : Subgroup Gal(SeparableClosure K/K))).Normal]
    [((W : Subgroup Gal(SeparableClosure K/K)).subgroupOf
      (V : Subgroup Gal(SeparableClosure K/K))).Normal]
    (x : layerCohH2 (SeparableClosure.ideleClassRep K) U W (hWV.trans hVU)) :
    layerInv K V W hWV ((layerRes (SeparableClosure.ideleClassRep K) U V W hWV hVU).hom x) =
      cyclicMul (layerIndex U V) (layerIndex V W)
        (SeparableClosure.layerIndex_ne_zero K U V hVU)
        (SeparableClosure.layerIndex_ne_zero K V W hWV)
        (layerIndex_mul hWV hVU ▸ layerInv K U W (hWV.trans hVU) x) := by
  -- the tower `F_U ⊆ F_V ⊆ F_W` of global fields, `F_W / F_U` and `F_W / F_V` finite Galois
  let := SeparableClosure.fixedFieldAlgebra K
    (show (V : Subgroup Gal(SeparableClosure K/K)) ≤ U from hVU)
  let := SeparableClosure.fixedFieldAlgebra K
    (show (W : Subgroup Gal(SeparableClosure K/K)) ≤ U from hWV.trans hVU)
  let := SeparableClosure.fixedFieldAlgebra K
    (show (W : Subgroup Gal(SeparableClosure K/K)) ≤ V from hWV)
  have := SeparableClosure.isScalarTower_fixedField_fixedField K hVU hWV
  have := (SeparableClosure.isGalois_fixedField_of_normal K U V hVU).1
  have := (SeparableClosure.isGalois_fixedField_of_normal K V W hWV).1
  have := (SeparableClosure.isGalois_fixedField_of_normal K V W hWV).2
  have := (SeparableClosure.isGalois_fixedField_of_normal K U W (hWV.trans hVU)).1
  have := (SeparableClosure.isGalois_fixedField_of_normal K U W (hWV.trans hVU)).2
  apply Subtype.ext
  rw [coe_cyclicMul, coe_cyclicTarget_cast]
  -- `inv_{F_W/F_V}(bridge (res x)) = inv_{F_W/F_V}(res (bridge x))`
  -- `= [F_V : F_U] · inv_{F_W/F_U}(bridge x) = [U : V] · inv_{F_W/F_U}(bridge x)`
  with_reducible
    exact (coe_layerInv_apply K V W hWV _).trans
      ((congrArg (fun y ↦ (IdeleClassGroup.inv
          (fixedField (V : Subgroup Gal(SeparableClosure K/K)))
          (fixedField (W : Subgroup Gal(SeparableClosure K/K))) y : QModZ))
          (SeparableClosure.layerCohH2IdeleClassIso_res K U V W hWV hVU x)).trans
        ((IdeleClassGroup.inv_res (fixedField (U : Subgroup Gal(SeparableClosure K/K)))
            (fixedField (V : Subgroup Gal(SeparableClosure K/K)))
            (fixedField (W : Subgroup Gal(SeparableClosure K/K))) _).trans
          ((congrArg (· • _) (SeparableClosure.layerIndex_eq_finrank K U V hVU).symm).trans
            (congrArg (layerIndex U V • ·) (coe_layerInv_apply K U W (hWV.trans hVU) x).symm))))

/-- **The global formation module**: `C = SeparableClosure.ideleClassRep K` with the layer invariant
maps `IsGlobalField.layerInv`, axiom (I) from `H¹ = 0` on the layers and axiom (II) from
`layerInv_inf`, `layerInv_res`. (NSW (8.1.22): "`C` is a formation module".) -/
-- blueprint: def:global-formation-module
def formationModule : FormationModule (SeparableClosure.ideleClassRep K) where
  inv U V hVU _ := layerInv K U V hVU
  index_ne_zero := SeparableClosure.layerIndex_ne_zero K
  h1_trivial U V hVU _ := SeparableClosure.isZero_layerCohH1_ideleClassRep K U V hVU
  inf_square U V W hWV hVU _ _ x := layerInv_inf K U V W hWV hVU x
  res_square U V W hWV hVU _ _ _ x := layerInv_res K U V W hWV hVU x

/-- **The global class formation**: `(G_K, C)` is a class formation. (NSW (8.1.22).) -/
-- blueprint: thm:is-class-formation
theorem isClassFormation : IsClassFormation (SeparableClosure.ideleClassRep K) :=
  ⟨formationModule K⟩

end IsGlobalField
