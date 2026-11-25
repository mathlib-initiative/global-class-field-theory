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

None: this file only states theorems.

## Main statements

* `IsGlobalField.IdeleClassGroup.index_norm_le_of_isCyclic_prime`,
  `IsGlobalField.IdeleClassGroup.index_norm_le_of_isCyclic`: the second inequality.
* `IsGlobalField.IdeleGroup.norm_map`, `IsGlobalField.IdeleClassGroup.norm_map`: on the image of
  `J_K` (resp. `C_K`), the norm `N_{L/K}` is `x ↦ x ^ [L : K]`.
* `IsGlobalField.IdeleClassGroup.index_norm_dvd_of_coprime`: `[C_K : N_{L/K} C_L]` divides
  `[C_{K'} : N_{L'/K'} C_{L'}]` if `[L : K]` is prime to `[K' : K]` (`L, K' ⊆ L'`).
* `IsGlobalField.IdeleClassGroup.index_norm_eq_finrank_of_isCyclic`,
  `IsGlobalField.IdeleClassGroup.isZero_groupCohomology_one_of_isCyclic`,
  `IsGlobalField.IdeleClassGroup.natCard_groupCohomology_two_of_isCyclic`: the class field axiom.

## Implementation notes

This file formalises the nodes `thm:second-inequality-reduction` and `thm:second-inequality` of
blueprint chapter `chap:second-inequality`. The base change for idèle classes that the reduction
steps use (`thm:idele-class-base-change`: the restriction of `C_L` to `Gal(L/K') ≤ Gal(L/K)` and
the corestriction in degree `0`) was first proved in this file and lives in
`GlobalClassFieldTheory.IdeleCohomology.BaseChange`, upstream of
`GlobalClassFieldTheory.FirstInequality.Basic`, whose norm-index form of the first inequality needs
the corestriction formula too; it reaches this file through
`GlobalClassFieldTheory.FirstInequality.Basic`.

The reduction of prime degree `p ≠ char K` to `μ_p ⊆ K` works in degree `0` with norms only. For
`L' = L(μ_p)` (Mathlib's `CyclotomicField p L`) and `K' = K(ζ) ⊆ L'`, `ζ` a primitive `p`-th root
of unity, `[K' : K] ≤ p - 1` is prime to `p`, `L' / K'` is cyclic of degree `p`, and the norm
`N_{K'/K}` maps `C_{K'} / N_{L'/K'} C_{L'}` onto `C_K / N_{L/K} C_L`
(`IdeleClassGroup.index_norm_dvd_of_coprime`): it maps `N_{L'/K'} C_{L'}` into `N_{L/K} C_L`
(transitivity of the norm), and its composite with `C_K → C_{K'}` is `x ↦ x ^ [K' : K]`
(`IdeleClassGroup.norm_map`, the degree-`0` form of `cor ∘ res = [K' : K]`), which is onto modulo
`N_{L/K} C_L ∋ x ^ p`. The first inequality makes the index over `K'` finite (it is `p`), so the
Kummer case over `K'` bounds the index over `K`. This replaces the blueprint sketch's injectivity
of `res` on the `p`-primary part of `Ĥ⁰`, which needs the compatibility of `C_K → C_{K'}` with the
norms, by the surjectivity of `cor`, which needs only the transitivity of the norm.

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

/-- **The norm of an idèle of the base**: for `L / K` finite, the idèlic norm of the image of
`α ∈ J_K` in `J_L` is `α ^ [L : K]`. At a place `v` of `K` the components of the image at the places
`w ∣ v` are `α_v ∈ K_v ⊆ L_w`, and `N_{L_w/K_v}(α_v) = α_v ^ [L_w : K_v]` (Mathlib's
`Algebra.norm_algebraMap`), so `(N_{L/K} α)_v = α_v ^ n` with `n = ∑_{w ∣ v} [L_w : K_v] = [L : K]`
(`Place.finsum_finrank_completion_eq`). (Not stated separately in NSW; the idèlic form of
`N_{L/K}(a) = a ^ [L : K]` for `a ∈ K`.) -/
-- blueprint: thm:second-inequality-reduction
theorem IdeleGroup.norm_map [IsGlobalField K] [FiniteDimensional K L] (α : IdeleGroup K) :
    IdeleGroup.norm K L (IdeleGroup.map K L α) = α ^ Module.finrank K L := by
  refine Units.ext (DFunLike.ext _ _ fun v => ?_)
  have : Finite {w : Place L // w.comap K = v} := (Place.finite_comap_eq (L := L) v).to_subtype
  let : Fintype {w : Place L // w.comap K = v} := Fintype.ofFinite _
  rw [IdeleGroup.norm_apply, finprod_eq_prod_of_fintype]
  -- each local norm: `N_{L_w/K_v}(α_v) = α_v ^ [L_w : K_v]`
  have h (w : {w : Place L // w.comap K = v}) :
      haveI : w.val.LiesOver v := ⟨w.property⟩
      Algebra.norm v.completion ((IdeleGroup.map K L α : AdeleRing L) w.val) =
        (α : AdeleRing K) v ^ Module.finrank v.completion w.val.completion := by
    have : w.val.LiesOver v := ⟨w.property⟩
    rw [← Algebra.norm_algebraMap]
    exact congrArg _
      (Place.algebraMap_completion_apply_congr (⇑(α : AdeleRing K)) w.property w.val)
  -- and `∑_{w ∣ v} [L_w : K_v] = [L : K]`
  rw [Finset.prod_congr rfl fun w _ => h w, Finset.prod_pow_eq_pow_sum,
    ← finsum_eq_sum_of_fintype, Place.finsum_finrank_completion_eq v, Units.val_pow_eq_pow_val]
  exact (map_pow (AdeleRing.evalRingHom K v) _ _).symm

/-- **The norm of an idèle class of the base**: for `L / K` finite, `N_{L/K}` maps the image of
`x ∈ C_K` in `C_L` to `x ^ [L : K]`, on representatives `IdeleGroup.norm_map`. (Not stated
separately in NSW; the degree-`0` form of `cor ∘ res = [L : K]`.) -/
-- blueprint: thm:second-inequality-reduction
theorem IdeleClassGroup.norm_map [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    (x : IdeleClassGroup K) :
    IdeleClassGroup.norm K L (IdeleClassGroup.map K L x) = x ^ Module.finrank K L := by
  induction x using QuotientGroup.induction_on with
  | H α => exact congrArg QuotientGroup.mk (IdeleGroup.norm_map K L α)

/-- **Norm indices under a base change of coprime degree**: let `L` and `K'` be finite extensions
of `K` inside a finite extension `L'` of `K'`, with `[L : K]` prime to `[K' : K]`. Then
`[C_K : N_{L/K} C_L]` divides `[C_{K'} : N_{L'/K'} C_{L'}]`. The norm `N_{K'/K}` maps
`N_{L'/K'} C_{L'}` into `N_{L/K} C_L`, as `N_{K'/K} ∘ N_{L'/K'} = N_{L'/K} = N_{L/K} ∘ N_{L'/L}`
(`IdeleClassGroup.norm_norm`), and its image generates `C_K` together with `N_{L/K} C_L`: for
`x ∈ C_K`, `x ^ [L : K] = N_{L/K}(x)` and `x ^ [K' : K] = N_{K'/K}(x)` (`IdeleClassGroup.norm_map`),
with coprime exponents. So `C_K / N_{L/K} C_L` is a quotient of `C_{K'} / N_{L'/K'} C_{L'}` (an
infinite index counts as `0` in Mathlib's `Subgroup.index`, and every number divides `0`). (Not in
NSW, which refers to other texts for the proof of (8.1.1); the degree-`0` form of its reduction
step `cor ∘ res = [K' : K]`.) -/
-- blueprint: thm:second-inequality-reduction
theorem IdeleClassGroup.index_norm_dvd_of_coprime (K' L' : Type) [Field K'] [Field L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L'] [Algebra L L'] [IsScalarTower K K' L']
    [IsScalarTower K L L'] [IsGlobalField K] [IsGlobalField L] [IsGlobalField K']
    [IsGlobalField L'] [FiniteDimensional K L] [FiniteDimensional K K'] [FiniteDimensional K' L']
    (h : (Module.finrank K L).Coprime (Module.finrank K K')) :
    (IdeleClassGroup.norm K L).range.index ∣ (IdeleClassGroup.norm K' L').range.index := by
  have : FiniteDimensional K L' := Module.Finite.trans K' L'
  have : FiniteDimensional L L' := FiniteDimensional.right K L L'
  set H := (IdeleClassGroup.norm K L).range
  set f := IdeleClassGroup.norm K K'
  -- `N_{K'/K} (N_{L'/K'} C_{L'}) = N_{L'/K} C_{L'} ⊆ N_{L/K} C_L`
  have hle : (IdeleClassGroup.norm K' L').range ≤ H.comap f := by
    rintro _ ⟨z, rfl⟩
    exact ⟨IdeleClassGroup.norm L L' z, by
      rw [IdeleClassGroup.norm_norm K L' L, IdeleClassGroup.norm_norm K L' K']⟩
  -- `C_K = N_{L/K} C_L · N_{K'/K} C_{K'}`: both contain a power of `x` with coprime exponents
  have hsup : H ⊔ f.range = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have h1 : x ^ Module.finrank K L ∈ H ⊔ f.range :=
      Subgroup.mem_sup_left ⟨IdeleClassGroup.map K L x, IdeleClassGroup.norm_map K L x⟩
    have h2 : x ^ Module.finrank K K' ∈ H ⊔ f.range :=
      Subgroup.mem_sup_right ⟨IdeleClassGroup.map K K' x, IdeleClassGroup.norm_map K K' x⟩
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 h
    have hx : x = (x ^ Module.finrank K L) ^ u * (x ^ Module.finrank K K') ^ v := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
        show (Module.finrank K L : ℤ) * u + Module.finrank K K' * v = 1 by
          linear_combination huv, zpow_one]
    rw [hx]
    exact mul_mem (zpow_mem h1 u) (zpow_mem h2 v)
  -- `[C_K : N_{L/K} C_L] = [C_{K'} : N_{K'/K}⁻¹ (N_{L/K} C_L)]`
  rw [← Subgroup.relIndex_top_right, ← hsup, Subgroup.relIndex_sup_left, ← Subgroup.index_comap]
  exact Subgroup.index_dvd_of_le hle

/-- **The second inequality, prime degree**: for `L / K` cyclic of prime degree `p`,
`[C_K : N_{L/K} C_L] ≤ p` (reduction to `μ_p ⊆ K` by base change to `K(μ_p)`, and to the
Artin–Schreier case if `p = char K`). (NSW (8.1.1); proof not in NSW.)

If `p = char K`, this is the Artin–Schreier case `IdeleClassGroup.index_norm_le_of_isCyclic_charP`.
Otherwise let `L' = L(μ_p)` (Mathlib's `CyclotomicField p L`) and `K' = K(ζ) ⊆ L'` for a primitive
`p`-th root of unity `ζ`. Then `[K' : K] ≤ p - 1` (`ζ` is a root of `Φ_p`) and `[L' : L] ≤ [K' : K]`
(`L' = L(ζ)`); `L' / K` is Galois (the splitting field of `f · Φ_p` if `L` is that of `f`), hence
so is `L' / K'`, of degree `p` because `[K' : K] [L' : K'] = p [L' : L]` and `p ∤ [K' : K]`; so
`L' / K'` is cyclic of degree `p` and `μ_p ⊆ K'`. By the Kummer case
(`IdeleClassGroup.index_norm_le_of_isCyclic_prime_of_hasEnoughRootsOfUnity`) and the first
inequality (`IdeleClassGroup.finrank_le_index_norm`), `[C_{K'} : N_{L'/K'} C_{L'}] = p`, and
`[C_K : N_{L/K} C_L]` divides it (`IdeleClassGroup.index_norm_dvd_of_coprime`). Deviation from the
blueprint's sketch: instead of the injectivity of `res` on the `p`-primary part of `Ĥ⁰`, the
surjectivity of `cor = N_{K'/K}` onto `C_K / N_{L/K} C_L`; both come from `cor ∘ res = [K' : K]`. -/
-- blueprint: thm:second-inequality-reduction
theorem IdeleClassGroup.index_norm_le_of_isCyclic_prime [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)] (p : ℕ) [Fact p.Prime]
    (hL : Module.finrank K L = p) :
    (IdeleClassGroup.norm K L).range.index ≤ p := by
  have hp := (Fact.out : p.Prime)
  -- `p = char K`: the Artin–Schreier case
  by_cases hpK : (p : K) = 0
  · have : CharP K p := (CharP.charP_iff_prime_eq_zero hp).2 hpK
    exact IdeleClassGroup.index_norm_le_of_isCyclic_charP p hL
  -- `p ≠ char K`: `L' = L(μ_p)` and `K' = K(ζ) ⊆ L'` for a primitive `p`-th root of unity `ζ`
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p : L) := ⟨by rw [← map_natCast (algebraMap K L)]; exact (map_ne_zero _).2 hpK⟩
  let L' := CyclotomicField p L
  set ζ := IsCyclotomicExtension.zeta p L L'
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p L L'
  have : FiniteDimensional L L' := IsCyclotomicExtension.finiteDimensional {p} L L'
  have : FiniteDimensional K L' := Module.Finite.trans L L'
  have hζK : IsIntegral K ζ := .of_finite K ζ
  let K' := IntermediateField.adjoin K {ζ}
  have : FiniteDimensional K K' := IntermediateField.adjoin.finiteDimensional hζK
  have : FiniteDimensional K' L' := FiniteDimensional.right K K' L'
  -- `L' / K` is Galois: the splitting field of `f · Φ_p` for `L` the splitting field of `f`
  have : IsGalois K L' := by
    obtain ⟨f, hf, hfL⟩ := ((IsGalois.tfae (F := K) (E := L)).out 1 4).1 ‹_›
    have : Polynomial.IsSplittingField L L'
        ((Polynomial.cyclotomic p K).map (algebraMap K L)) := by
      rw [Polynomial.map_cyclotomic]
      exact IsCyclotomicExtension.splitting_field_cyclotomic p L L'
    have := Polynomial.IsSplittingField.mul (K := L) L' f (Polynomial.cyclotomic p K) hf.ne_zero
      (Polynomial.cyclotomic_ne_zero p K)
    have : Normal K L' := Normal.of_isSplittingField (f * Polynomial.cyclotomic p K)
    have : IsGalois L L' := IsCyclotomicExtension.isGalois {p} L L'
    have : Algebra.IsSeparable K L' := Algebra.IsSeparable.trans K L L'
    exact ⟨⟩
  have : IsGalois K' L' := IsGalois.tower_top_of_isGalois K K' L'
  -- `[K' : K] ≤ p - 1`: `ζ` is a root of `Φ_p`, of degree `p - 1`
  have hd : Module.finrank K K' ≤ p - 1 := by
    rw [IntermediateField.adjoin.finrank hζK, ← Nat.totient_prime hp,
      ← Polynomial.natDegree_cyclotomic p K]
    refine Polynomial.natDegree_le_of_dvd (minpoly.dvd K ζ ?_) (Polynomial.cyclotomic_ne_zero p K)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic (NeZero.pos p)
  -- `[L' : L] ≤ [K' : K]`: `L' = L(ζ)`
  have hm : Module.finrank L L' ≤ Module.finrank K K' := by
    rw [(hζ.powerBasis L).finrank, IsPrimitiveRoot.powerBasis_dim,
      IntermediateField.adjoin.finrank hζK]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower K L ζ)
      (Polynomial.map_monic_ne_zero (minpoly.monic hζK))).trans Polynomial.natDegree_map_le
  -- hence `[L' : K'] = p`, as `[K' : K] [L' : K'] = p [L' : L]` and `p ∤ [K' : K]`
  have htow : Module.finrank K K' * Module.finrank K' L' =
      Module.finrank K L * Module.finrank L L' := by
    rw [Module.finrank_mul_finrank K K' L', Module.finrank_mul_finrank K L L']
  rw [hL] at htow
  have hcop : p.Coprime (Module.finrank K K') := (Nat.Prime.coprime_iff_not_dvd hp).2
    (Nat.not_dvd_of_pos_of_lt Module.finrank_pos (by have := hp.two_le; omega))
  have hq : Module.finrank K' L' = p := by
    refine le_antisymm ?_ (Nat.le_of_dvd Module.finrank_pos
      (hcop.dvd_of_dvd_mul_left ⟨_, htow⟩))
    refine Nat.le_of_mul_le_mul_left ?_ (Module.finrank_pos (R := K) (M := K'))
    rw [htow, mul_comm (Module.finrank K K')]
    exact Nat.mul_le_mul_left p hm
  -- `L' / K'` is cyclic of degree `p` and `μ_p ⊆ K'`
  have : IsCyclic Gal(L'/K') :=
    isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank K' L').trans hq)
  have := IsGlobalField.of_finiteDimensional K K'
  have := IsGlobalField.of_finiteDimensional K L'
  have hpK' : (p : K') ≠ 0 := by
    rw [← map_natCast (algebraMap K K')]
    exact (map_ne_zero _).2 hpK
  have : HasEnoughRootsOfUnity K' p :=
    ⟨⟨⟨ζ, IntermediateField.mem_adjoin_simple_self K ζ⟩,
      IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ⟩, rootsOfUnity.isCyclic _ _⟩
  -- `[C_{K'} : N_{L'/K'} C_{L'}] = p` (the Kummer case and the first inequality), and
  -- `[C_K : N_{L/K} C_L]` divides it
  have h1 :=
    IdeleClassGroup.index_norm_le_of_isCyclic_prime_of_hasEnoughRootsOfUnity K' p hpK' hq
  have h2 := hq ▸ IdeleClassGroup.finrank_le_index_norm K' L'
  have h3 := IdeleClassGroup.index_norm_dvd_of_coprime K L K' L' (hL ▸ hcop)
  exact (Nat.le_of_dvd (by have := hp.pos; omega) h3).trans h1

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
