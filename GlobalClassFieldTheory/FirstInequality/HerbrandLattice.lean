/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations
public import CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandG
public import CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandLattice

/-!
# Herbrand quotients of lattices

Pure Herbrand-quotient algebra for a finite cyclic group `G` (NSW I §7): two `G`-stable full
lattices in the same real representation have the same Herbrand quotient (they are commensurable up
to isomorphism, finite modules have `h = 1`, and `h` is multiplicative). Its companion, the
Herbrand quotient of a coinduced module, is CFT_clean's `groupCohomology.herbrandG_coind`.

## Main definitions

None: this module re-exports CFT_clean's statements.

## Main statements

None of its own; see the implementation notes.

## Implementation notes

This file formalises the node `def:lattice-herbrand` of blueprint chapter `chap:first-inequality`
(hard node 3), a dependency change for CFT_clean (spec brief §4): the lattice statement
`groupCohomology.herbrandG_eq_of_isZLattice` (`h(M₁) = h(M₂)` for lattices spanning the same real
representation, phrased with two `ℤ`-representations `A`, `B` embedded equivariantly in a real
representation `V` with images full `ℤ`-lattices) is provided by CFT_clean
(`CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandLattice`, landed from
the dependency change `upstream/cft/0004-herbrand-lattice`; the sorried copy this file carried
until the pin bump of 2026-11-23 was deleted then). Its companion node `thm:herbrand-induced` is
CFT_clean's `groupCohomology.herbrandG_coind` (`FiniteCyclic/HerbrandG.lean`, imported above),
landed from the dependency change `upstream/cft/0003-herbrand-coind`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.7.1)–(1.7.6);
  the proof of (8.1.1) is not in NSW

## Tags

Herbrand quotient, lattice, cyclic group
-/

@[expose] public section

end
