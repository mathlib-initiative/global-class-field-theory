/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.PoitouTate.ExactSequence

import GlobalClassFieldTheory.Galois.PlacesOver
import GlobalClassFieldTheory.PoitouTate.ShaOneFinite

/-!
# Duality and finiteness of the global Tate–Shafarevich group

For a global field `K` and a finite discrete `G_K`-module `A` with Cartier dual
`A' = cartierDualSha`, the global Poitou–Tate theorem gives a perfect duality
`Ш²(K, A') ≅ Ш¹(K, A)^∨` between the second Tate–Shafarevich group of the dual and the Pontryagin
dual of the first Tate–Shafarevich group of `A` (Neukirch–Schmidt–Wingberg VIII §6, theorem T2),
and the Tate–Shafarevich groups are finite.

## Main statements

* `ContinuousCohomology.tateShafarevichDuality`: `Ш²(K, A') ≅ Ш¹(K, A)^∨`.
* `ContinuousCohomology.finite_tateShafarevich`: `Ш^i(K, A)` is finite for `A` finite and discrete.
* `ContinuousCohomology.tateShafarevich_zero_eq_bot`: `Ш⁰(K, A) = 0` for every `A`.
* `ContinuousCohomology.map_zero_injective`: the restriction `H^0(G, X) → H^0(H, X)` along a
  continuous homomorphism `H → G` is injective.

## Implementation notes

`ContinuousCohomology.finite_tateShafarevich` is a case split on the degree: degrees `0` and `1`
are proved (`ContinuousCohomology.tateShafarevich_zero_eq_bot`, and
`ContinuousCohomology.finite_tateShafarevich_one` of the module
`GlobalClassFieldTheory.PoitouTate.ShaOneFinite`), the degrees `≥ 2` are still a `sorry`. Its
statement was corrected at review (task gcft-406). The scaffold's pin lacked
`[DiscreteTopology A]`: it took `A` finite with open stabilisers only, whereas NSW's `Ш^i` (8.6.2)
is for discrete modules. Its carrier of `A` was also universe-polymorphic, whereas
`ContinuousCohomology.localizationCochain` and
`ContinuousCohomology.tateShafarevich_eq_ker_localizationCochain` take `A` with carrier in `Type`.
The corrected statement takes `A : TopRep.{0}`, finite, with the discrete topology and open
stabilisers (`hA : ContinuousCohomology.IsDiscrete (TopRep.toRep A)`), the hypotheses of
`localizationCochain` since task gcft-404; it needs no hypothesis relating `#A` to `char K`.
The reason for the correction: a `TopRep` may carry any group topology, and for the indiscrete
topology every cochain is continuous, so the continuous cohomology is the abstract cohomology of
`G_K`. For `K = ℚ` and `A = ℤ/2ℤ` (indiscrete, trivial action), `Ш¹` then contains every
abstract homomorphism `G_ℚ → ℤ/2ℤ` vanishing on the decomposition groups. Their images in
`V = Gal(ℚ(√p : p prime)/ℚ) ≅ ∏_p ℤ/2ℤ` are finite (a local field has finitely many quadratic
extensions), so they generate a countable subgroup `W`, and each of the uncountably many linear
forms on the uncountable `𝔽₂`-vector space `V ⧸ W` gives such a homomorphism: the original
statement is false.

The statement gathers four theorems of NSW: in degree `0` it is `tateShafarevich_zero_eq_bot`; in
degree `1` NSW (8.6.3), (8.6.4) (class field theory: an abelian extension in which every place
splits completely is trivial), `finite_tateShafarevich_one`; in degree `2` the Poitou–Tate
duality (8.6.7), `Ш²(K, A) ≅ Ш¹(K, A')^∨` (for function fields, the `p`-primary part in
characteristic `p` vanishes, `cd_p G_K ≤ 1` by (6.5.10)); in degrees `≥ 3` the vanishing of
NSW (8.6.10)(ii) (with (8.3.17) for function fields).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I §2 and §5
  (`H^0(G, A) = A^G`, restriction), Chapter VI §5 ((6.5.10)), Chapter VIII §3 ((8.3.17)) and §6
  ((8.6.2)–(8.6.4), (8.6.7), (8.6.10))

## Tags

Tate–Shafarevich group, Poitou–Tate duality, global field, Galois cohomology
-/

@[expose] public noncomputable section

open CategoryTheory IsGlobalField LocalField

namespace ContinuousCohomology

variable {K : Type} [Field K] [IsGlobalField K]

/-- **Tate–Shafarevich duality** (Neukirch–Schmidt–Wingberg VIII §6, T2): for a finite discrete
`G_K`-module `A` with Cartier dual `A' = cartierDualSha K A`, the second Tate–Shafarevich group of
the dual is isomorphic to the Pontryagin dual of the first Tate–Shafarevich group of `A`,
`Ш²(K, A') ≅ Ш¹(K, A)^∨` (the Pontryagin dual presented additively via `Additive`). -/
-- blueprint: thm:pt-sha-duality
def tateShafarevichDuality (A : TopRep ℤ (Field.absoluteGaloisGroup K)) :
    tateShafarevich (Place.completion (K := K)) (cartierDualSha K A) 2 ≃+
      Additive (PontryaginDual
        (Multiplicative (tateShafarevich (Place.completion (K := K)) A 1))) :=
  sorry

section ZeroDegree

universe u v

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- **Restriction is injective on `H^0`**: for a continuous homomorphism `φ : H →ₜ* G` and a
topological `G`-representation `X`, the restriction `H^0(G, X) → H^0(H, X)` (`map φ (𝟙 _) 0`) is
injective. Under Mathlib's `H^0(G, X) ≅ X^G` (`ContinuousCohomology.zeroIso`) it is the inclusion
of the `G`-invariants into the `H`-invariants (`ContinuousCohomology.map_comp_zeroIso_hom`), as in
Neukirch–Schmidt–Wingberg I §5 (`H^0(G, A) = A^G`, NSW I §2). -/
-- blueprint: thm:pt-sha-finite
theorem map_zero_injective (X : TopRep.{v} k G) (φ : H →ₜ* G) :
    Function.Injective (map φ (𝟙 (TopRep.res (φ : H →* G) X)) 0).hom := by
  intro x y hxy
  have key := congr($(map_comp_zeroIso_hom φ (𝟙 (TopRep.res (φ : H →* G) X))).hom)
  have hx := congr($key x)
  have hy := congr($key y)
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at hx hy
  -- the invariants map `X^G → X^H` is the identity on underlying vectors
  refine (zeroIso X).toContinuousLinearEquiv.injective (Subtype.ext ?_)
  exact congr(($(hx.symm.trans ((congrArg _ hxy).trans hy)) : TopRep.res (φ : H →* G) X))

end ZeroDegree

/-- **`Ш⁰(K, A)` vanishes**: for every topological `G_K`-module `A` (with carrier in `Type`), the
Tate–Shafarevich group in degree `0` is trivial. The localisation at a place `v` (which exists,
`IsGlobalField.Place.instNonempty`) is the restriction `H^0(G_K, A) → H^0(G_{K_v}, A)`, injective
as the inclusion `A^{G_K} ⊆ A^{G_{K_v}}` (`ContinuousCohomology.map_zero_injective`). This is the
degree-`0` case of `ContinuousCohomology.finite_tateShafarevich`, with `Ш^i` as in
Neukirch–Schmidt–Wingberg (8.6.2); it needs neither finiteness nor discreteness of `A`. -/
-- blueprint: thm:pt-sha-finite
theorem tateShafarevich_zero_eq_bot (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup K)) :
    tateShafarevich (Place.completion (K := K)) A 0 = ⊥ := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (Place K))
  refine eq_bot_iff.2 fun x hx => ?_
  rw [mem_tateShafarevich] at hx
  rw [AddSubgroup.mem_bot]
  refine map_zero_injective A (Field.absoluteGaloisGroup.map (algebraMap K v.completion)) ?_
  rw [hx v, map_zero]

/-- **The global Tate–Shafarevich group is finite**: for a finite discrete `G_K`-module `A`
(discrete topology, open stabilisers), `Ш^i(K, A)` is finite in every degree `i`. In degree `0` it
vanishes (`ContinuousCohomology.tateShafarevich_zero_eq_bot`); in degree `1` this is
Neukirch–Schmidt–Wingberg (8.6.3), (8.6.4) (`ContinuousCohomology.finite_tateShafarevich_one`); in
degree `2` it is NSW's corollary of the Poitou–Tate duality (8.6.7) (in characteristic `p` the
`p`-primary part vanishes, as `cd_p G_K ≤ 1` by NSW (6.5.10)); in degrees `≥ 3` it vanishes by
NSW (8.6.10)(ii). -/
-- blueprint: thm:pt-sha-finite
theorem finite_tateShafarevich (A : TopRep.{0} ℤ (Field.absoluteGaloisGroup K)) [Finite A]
    [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) :
    Finite (tateShafarevich (Place.completion (K := K)) A i) := by
  rcases i with _ | _ | i
  · rw [tateShafarevich_zero_eq_bot]
    infer_instance
  · exact finite_tateShafarevich_one A hA
  · -- degrees `≥ 2`: NSW (8.6.7) in degree `2`, (8.6.10)(ii) in degrees `≥ 3`
    sorry

end ContinuousCohomology
