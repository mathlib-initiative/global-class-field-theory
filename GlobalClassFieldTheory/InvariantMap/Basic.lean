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
* `IsGlobalField.IdeleClassGroup.range_inflation_eq_of_isCyclic`: NSW (8.1.20).
* `IsGlobalField.IdeleClassGroup.natCard_groupCohomology_two`,
  `IsGlobalField.IdeleClassGroup.inv_eq_invOfIsCyclic`,
  `IsGlobalField.IdeleClassGroup.inv_map_ideles`: NSW (8.1.21).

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
holds by construction. The global invariant map `inv` is `sorry`-valued, pinned by
`inv_eq_invOfIsCyclic` together with the inflation compatibility
`IsGlobalField.IdeleClassGroup.inv_inf` and `range_inflation_eq_of_isCyclic`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.7.1), (6.2.1),
  (8.1.15), (8.1.19)–(8.1.21)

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

/-- **Comparison with a cyclic layer of the same degree**: for `L / K` finite Galois of degree `n`,
`M / K` cyclic of degree `n` and `N ⊇ LM` finite Galois over `K`, the inflations of
`H²(Gal(L/K), C_L)` and `H²(Gal(M/K), C_M)` to `H²(Gal(N/K), C_N)` coincide. (NSW (8.1.20), proof of
the claim `H²(K|k) = H²(k_n|k)`.) -/
-- blueprint: thm:h2-cyclic-comparison
theorem range_inflation_eq_of_isCyclic {M N : Type} [Field M] [Field N] [Algebra K M]
    [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N]
    [IsGlobalField K] [IsGlobalField L] [IsGlobalField M] [IsGlobalField N]
    [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K M] [IsGalois K M]
    [IsCyclic Gal(M/K)] [FiniteDimensional K N] [IsGalois K N] [FiniteDimensional L N]
    [FiniteDimensional M N] (h : Module.finrank K L = Module.finrank K M) :
    LinearMap.range (galoisMap K K L N 2).hom = LinearMap.range (galoisMap K K M N 2).hom :=
  sorry

/-- **The global invariant map** `inv_{L/K} : H²(Gal(L/K), C_L) ≃+ (1/n)ℤ/ℤ`: for `x`, choose a
cyclic `M / K` of degree `n` and `y ∈ H²(M|K)` with the same inflation to `LM`, and put
`inv(x) = invOfIsCyclic(y)`; independent of the choices. (NSW (8.1.21). Deviation from the spec
brief: not induced from the idèles for non-cyclic `L / K`, `rem:lean-conventions`, I.) -/
-- blueprint: def:global-inv
def inv [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L] :
    groupCohomology (galRep K L) 2 ≃+ cyclicTarget (Module.finrank K L) :=
  sorry

/-- **`H²(G, C_L)` is cyclic of order `[L : K]`**: `#H²(G, C_L) = [L : K]`. (NSW (8.1.21).) -/
-- blueprint: thm:global-inv-iso
theorem natCard_groupCohomology_two [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] :
    Nat.card (groupCohomology (galRep K L) 2) = Module.finrank K L :=
  sorry

/-- For `L / K` cyclic, `inv_{L/K}` is the cyclic invariant map. -/
-- blueprint: thm:global-inv-iso
theorem inv_eq_invOfIsCyclic [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] (x : groupCohomology (galRep K L) 2) :
    inv K L x = invOfIsCyclic K L x :=
  sorry

/-- `inv_{L/K}(c̄) = inv_{L/K}(c)` for the image `c̄ ∈ H²(G, C_L)` of `c ∈ H²(G, J_L)`. (NSW
(8.1.21) and the diagram after it.) -/
-- blueprint: thm:global-inv-iso
theorem inv_map_ideles [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (c : groupCohomology (IdeleGroup.galRep K L) 2) :
    inv K L (((groupCohomology.functor ℤ Gal(L/K) 2).map (shortComplex K L).g).hom c) =
      IdeleGroup.inv K L c :=
  sorry

end IsGlobalField.IdeleClassGroup
