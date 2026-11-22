/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations
public import CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandG
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Herbrand quotients of coinduced modules and of lattices

Two pieces of pure Herbrand-quotient algebra for a finite cyclic group `G` (NSW I §7): the
Herbrand quotient of a coinduced module equals that of the module it is coinduced from (Shapiro in
degrees `0` and `-1`), and two `G`-stable full lattices in the same real representation have the
same Herbrand quotient (they are commensurable up to isomorphism, finite modules have `h = 1`, and
`h` is multiplicative).

## Main definitions

None: this file only states theorems.

## Main statements

* `groupCohomology.herbrandG_coind`: `h(G, Coind_H^G A) = h(H, A)`.
* `groupCohomology.herbrandG_eq_of_isZLattice`: `h(M₁) = h(M₂)` for lattices spanning the same real
  representation.

## Implementation notes

This file formalises the nodes `thm:herbrand-induced` and `def:lattice-herbrand` of blueprint
chapter `chap:first-inequality` (hard node 3). Both are dependency-change candidates for CFT_clean
(spec brief §4). The lattice statement is phrased with two `ℤ`-representations `A`, `B` embedded
equivariantly in a real representation `V` with images full `ℤ`-lattices.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.7.1)–(1.7.6);
  the proof of (8.1.1) is not in NSW

## Tags

Herbrand quotient, coinduced module, lattice, cyclic group
-/

@[expose] public section

open CategoryTheory

namespace groupCohomology

/-- **Herbrand quotients of coinduced modules**: for `G` finite cyclic, `H ≤ G` and an `H`-module
`A` with defined Herbrand quotient, `h(G, Coind_H^G A) = h(H, A)` (Shapiro in degrees `0` and
`-1`, `TateCohomology.tateSh`). (NSW (1.7.4) with the Tate form of Shapiro's lemma, the remark
after (1.6.4).) Pending dependency change: the proposal `upstream/cft/0003-herbrand-coind/` adds
this exact statement, proved, to CFT_clean's `FiniteCyclic/HerbrandG.lean`; this declaration stays
`sorry` until the pin bump, which deletes it (its README spells out the adoption diff). -/
-- blueprint: thm:herbrand-induced
theorem herbrandG_coind {G : Type} [CommGroup G] [Finite G] [IsCyclic G] (H : Subgroup G)
    (A : Rep ℤ H) (hA : HerbrandGDefined A) :
    HerbrandGDefined (Rep.coind H.subtype A) ∧ herbrandG (Rep.coind H.subtype A) = herbrandG A :=
  sorry

/-- **Herbrand quotients of lattices**: for `G` finite cyclic acting `ℝ`-linearly on a
finite-dimensional real vector space `V`, and two `G`-modules `A`, `B` embedded `G`-equivariantly
in `V` as full `ℤ`-lattices, both Herbrand quotients are defined and `h(G, A) = h(G, B)`. (Proof of
NSW (8.1.1), not in NSW. Dependency-change candidate for CFT_clean; hard node 3.)

Proved upstream, with this exact statement, by the CFT_clean proposal
`upstream/cft/0004-herbrand-lattice/` (module
`CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandLattice`); this
declaration stays `sorry` until the pin bump, which deletes it in favour of the upstream one. -/
-- blueprint: def:lattice-herbrand
theorem herbrandG_eq_of_isZLattice {G : Type} [CommGroup G] [Finite G] [IsCyclic G] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (A B : Rep ℤ G) (i : A →ₗ[ℤ] V) (j : B →ₗ[ℤ] V) (hi : Function.Injective i)
    (hj : Function.Injective j) (hiρ : ∀ g a, i (A.ρ g a) = ρ g (i a))
    (hjρ : ∀ g b, j (B.ρ g b) = ρ g (j b)) [DiscreteTopology (LinearMap.range i)]
    [DiscreteTopology (LinearMap.range j)] [IsZLattice ℝ (LinearMap.range i)]
    [IsZLattice ℝ (LinearMap.range j)] :
    HerbrandGDefined A ∧ HerbrandGDefined B ∧ herbrandG A = herbrandG B :=
  sorry

end groupCohomology
