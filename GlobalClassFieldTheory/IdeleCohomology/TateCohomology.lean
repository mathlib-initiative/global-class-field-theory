/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations

/-!
# Tate cohomology of finite groups, products and filtered colimits

For a finite group `G`, Tate cohomology commutes with arbitrary products of `G`-modules (the
complete standard resolution is degreewise finitely generated free) and with filtered colimits
(cochains of a finite group commute with filtered colimits, which are exact). These are the two
pieces of homological algebra behind NSW (8.1.2), `Ĥ^q(G, J_L) = ⊕_v Ĥ^q(G_w, L_wˣ)`.

## Main definitions

* `TateCohomology.tateCohomologyPiIso`: `Ĥ^q(G, ∏_i A_i) ≅ ∏_i Ĥ^q(G, A_i)`.
* `TateCohomology.isColimitTateCohomologyOfIsFiltered`: Tate cohomology preserves filtered
  colimits.

## Main statements

The two definitions above are the statements: an isomorphism and a colimit structure.

## Implementation notes

This file formalises the nodes `thm:tate-cohomology-pi` and `thm:tate-cohomology-colimit` of
blueprint chapter `chap:idele-cohomology` (hard node 2 (b), (c)). Both are dependency changes for
CFT_clean (spec brief §4). The product statement is proved upstream, with exactly this statement,
by the proposal `upstream/cft/0001-tate-cohomology-pi` (CFT_clean
`CFT/RepresentationTheory/Homological/TateCohomology/Products.lean`); the declaration here stays a
sorried placeholder until the operator's pin bump, which deletes it (adoption diff in that
proposal's README). The colimit statement is phrased for an arbitrary filtered diagram of
`G`-modules (a directed union of submodules being a special case).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., proof of (8.1.2)

## Tags

Tate cohomology, product, filtered colimit
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

/-- **Tate cohomology commutes with products**: for a finite group `G` and a family `(A_i)` of
`G`-modules, `Ĥ^q(G, ∏_i A_i) ≅ ∏_i Ĥ^q(G, A_i)`. (NSW (8.1.2) proof.) Dependency change: proved
in CFT_clean by the proposal `upstream/cft/0001-tate-cohomology-pi` as the comparison map of
`TateCohomology.preservesLimitsOfShape_tateCohomologyFunctor` (same name and statement); this
placeholder is deleted at the pin bump. -/
-- blueprint: thm:tate-cohomology-pi
def tateCohomologyPiIso {ι : Type u} (A : ι → Rep.{u} k G) (n : ℤ) :
    tateCohomology (∏ᶜ A) n ≅ ∏ᶜ fun i => tateCohomology (A i) n :=
  sorry

/-- **Tate cohomology commutes with filtered colimits**: for a finite group `G`, a filtered diagram
`F` of `G`-modules (e.g. a directed family of submodules of `A` with union `A`) and a colimit cocone
`c`, the image of `c` under `Ĥ^q(G, -)` is a colimit cocone in `ModuleCat`, i.e.
`Ĥ^q(G, A) = lim→ Ĥ^q(G, A_i)`. (NSW (8.1.2) proof. Dependency-change candidate for CFT_clean.) -/
-- blueprint: thm:tate-cohomology-colimit
def isColimitTateCohomologyOfIsFiltered {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ Rep.{u} k G) (c : Cocone F) (hc : IsColimit c) (n : ℤ) :
    IsColimit ((tateCohomologyFunctor n).mapCocone c) :=
  sorry

end TateCohomology
