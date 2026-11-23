/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations
public import CFT.RepresentationTheory.Homological.TateCohomology.FilteredColimit
public import CFT.RepresentationTheory.Homological.TateCohomology.Products

/-!
# Tate cohomology of finite groups, products and filtered colimits

For a finite group `G`, Tate cohomology commutes with arbitrary products of `G`-modules (the
complete standard resolution is degreewise finitely generated free) and with filtered colimits
(cochains of a finite group commute with filtered colimits, which are exact). These are the two
pieces of homological algebra behind NSW (8.1.2), `Ĥ^q(G, J_L) = ⊕_v Ĥ^q(G_w, L_wˣ)`.

## Main definitions

None: this module re-exports CFT_clean's two statements.

## Main statements

Both are CFT_clean's, imported here for the chapter: the product isomorphism
`TateCohomology.tateCohomologyPiIso` (`Ĥ^q(G, ∏_i A_i) ≅ ∏_i Ĥ^q(G, A_i)`, from
`CFT.RepresentationTheory.Homological.TateCohomology.Products`) and the filtered-colimit statement
`TateCohomology.isColimitTateCohomologyOfIsFiltered` (Tate cohomology preserves filtered colimits,
from `CFT.RepresentationTheory.Homological.TateCohomology.FilteredColimit`).

## Implementation notes

This file formalises the nodes `thm:tate-cohomology-pi` and `thm:tate-cohomology-colimit` of
blueprint chapter `chap:idele-cohomology` (hard node 2 (b), (c)), both dependency changes for
CFT_clean (spec brief §4) that landed upstream from the proposals
`upstream/cft/0001-tate-cohomology-pi` (Products: CFT_clean's `TateCohomology.tateCohomologyPiIso`,
`Products.lean`) and `upstream/cft/0002-tate-cohomology-colimit`; the colimit statement is phrased
for an arbitrary filtered diagram of `G`-modules (a directed union of submodules being a special
case). The sorried placeholders this file carried until the pin bump of 2026-11-23 were deleted
then, in favour of the upstream declarations of the same names.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., proof of (8.1.2)

## Tags

Tate cohomology, product, filtered colimit
-/

@[expose] public noncomputable section

end
