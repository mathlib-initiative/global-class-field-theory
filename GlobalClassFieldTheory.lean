/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

-- Imports must come right after `module`, before any command — including a `/-! -/` docstring
-- (the module-system header grammar is `module >> prelude? >> import*`).
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations
public import LocalClassFieldTheory
public import GlobalClassFieldTheory.Analytic.Chebotarev
public import GlobalClassFieldTheory.Analytic.ConstantFieldChebotarev
public import GlobalClassFieldTheory.Analytic.Continuation
public import GlobalClassFieldTheory.Analytic.Density
public import GlobalClassFieldTheory.Analytic.EffectiveDivisors
public import GlobalClassFieldTheory.Analytic.FunctionFieldChebotarev
public import GlobalClassFieldTheory.Analytic.FunctionFieldZeta
public import GlobalClassFieldTheory.Analytic.FundamentalConeCount
public import GlobalClassFieldTheory.Analytic.FundamentalConeCountError
public import GlobalClassFieldTheory.Analytic.LatticeCount
public import GlobalClassFieldTheory.Analytic.LatticeCountError
public import GlobalClassFieldTheory.Analytic.Nonvanishing
public import GlobalClassFieldTheory.Analytic.PlaceFibres
public import GlobalClassFieldTheory.Analytic.RayClassCharacter
public import GlobalClassFieldTheory.Analytic.RayClassCount
public import GlobalClassFieldTheory.Analytic.RayClassCountError
public import GlobalClassFieldTheory.Analytic.RiemannRoch
public import GlobalClassFieldTheory.Archimedean.Basic
public import GlobalClassFieldTheory.Archimedean.InvariantMap
public import GlobalClassFieldTheory.Cohomology.H1Trivial
public import GlobalClassFieldTheory.Cohomology.H2Order
public import GlobalClassFieldTheory.FirstInequality.Basic
public import GlobalClassFieldTheory.FirstInequality.HerbrandLattice
public import GlobalClassFieldTheory.FirstInequality.SUnitsHerbrand
public import GlobalClassFieldTheory.FormationModule.Basic
public import GlobalClassFieldTheory.FormationModule.IdeleClassRep
public import GlobalClassFieldTheory.FormationModule.Layers
public import GlobalClassFieldTheory.Foundations.AdeleRing
public import GlobalClassFieldTheory.Foundations.FunctionFieldGenus
public import GlobalClassFieldTheory.Foundations.GlobalField
public import GlobalClassFieldTheory.Foundations.IdeleNorm
public import GlobalClassFieldTheory.Foundations.LocalFieldAtPlace
public import GlobalClassFieldTheory.Foundations.Place
public import GlobalClassFieldTheory.Foundations.SIdeles
public import GlobalClassFieldTheory.Foundations.SUnits
public import GlobalClassFieldTheory.Foundations.StrongApproximation
public import GlobalClassFieldTheory.Foundations.WeakApproximation
public import GlobalClassFieldTheory.FunctionField.ArtinMap
public import GlobalClassFieldTheory.FunctionField.ConstantFieldExtension
public import GlobalClassFieldTheory.FunctionField.DegreeSurjective
public import GlobalClassFieldTheory.Galois.AbsoluteGalois
public import GlobalClassFieldTheory.Galois.DecompositionGroup
public import GlobalClassFieldTheory.Galois.FrobeniusFunctoriality
public import GlobalClassFieldTheory.Galois.PlacesOver
public import GlobalClassFieldTheory.IdealTheoretic.ArtinMapIdeals
public import GlobalClassFieldTheory.IdealTheoretic.Conductor
public import GlobalClassFieldTheory.IdealTheoretic.CongruenceSubgroup
public import GlobalClassFieldTheory.IdealTheoretic.HilbertClassField
public import GlobalClassFieldTheory.IdealTheoretic.KroneckerWeber
public import GlobalClassFieldTheory.IdealTheoretic.Modulus
public import GlobalClassFieldTheory.IdeleCohomology.BaseChange
public import GlobalClassFieldTheory.IdeleCohomology.GaloisAction
public import GlobalClassFieldTheory.IdeleCohomology.LocalFactors
public import GlobalClassFieldTheory.IdeleCohomology.SIdelesCohomology
public import GlobalClassFieldTheory.IdeleCohomology.TateCohomology
public import GlobalClassFieldTheory.InvariantMap.Basic
public import GlobalClassFieldTheory.InvariantMap.BrauerHasseNoether
public import GlobalClassFieldTheory.InvariantMap.CyclotomicNormGroup
public import GlobalClassFieldTheory.InvariantMap.CyclotomicSplitting
public import GlobalClassFieldTheory.InvariantMap.Reciprocity
public import GlobalClassFieldTheory.InvariantMap.SumLocal
public import GlobalClassFieldTheory.PoitouTate.ExactSequence
public import GlobalClassFieldTheory.PoitouTate.GlobalPairing
public import GlobalClassFieldTheory.PoitouTate.GmTemplate
public import GlobalClassFieldTheory.PoitouTate.Localization
public import GlobalClassFieldTheory.PoitouTate.RestrictedProduct
public import GlobalClassFieldTheory.PoitouTate.ShaDuality
public import GlobalClassFieldTheory.PoitouTate.UnramifiedAnnihilation
public import GlobalClassFieldTheory.Reciprocity.ArtinMap
public import GlobalClassFieldTheory.Reciprocity.Existence
public import GlobalClassFieldTheory.Reciprocity.NormGroups
public import GlobalClassFieldTheory.SecondInequality.ArtinSchreier
public import GlobalClassFieldTheory.SecondInequality.ArtinSchreierCount
public import GlobalClassFieldTheory.SecondInequality.ArtinSchreierNorm
public import GlobalClassFieldTheory.SecondInequality.ArtinSchreierReciprocity
public import GlobalClassFieldTheory.SecondInequality.ArtinSchreierSymbol
public import GlobalClassFieldTheory.SecondInequality.ArtinSchreierUnits
public import GlobalClassFieldTheory.SecondInequality.Basic
public import GlobalClassFieldTheory.SecondInequality.Chevalley
public import GlobalClassFieldTheory.SecondInequality.KummerTheory
public import GlobalClassFieldTheory.SecondInequality.LocalIndices

/-!
# Global class field theory

This is the root module of the development. It imports the abstract class-formation machinery of
`CFT_clean` (`CFT.NumberTheory.ClassFieldTheory.ClassFormations`), the local class field theory of
`local-class-field-theory` (`LocalClassFieldTheory`), and every module of this repository (the
imports above, so that the axiom sweep `scripts/axiom_sweep.lean` sees the whole tree).

For `K` a global field — a number field or a global function field — with absolute Galois group
`G_K = Gal(Kˢᵉᵖ/K)`, the development constructs the global class formation on the idèle class groups
`C = lim_L C_L` by the cohomological route of Neukirch–Schmidt–Wingberg (*Cohomology of Number
Fields*, Chapter VIII), feeds it to `CFT_clean`'s `ClassFieldTheory.rec` to obtain the Artin
reciprocity map, and derives the Brauer–Hasse–Noether theorem, the Hasse norm theorem, the existence
theorem, the ideal-theoretic reciprocity law (ray class groups, conductors, Kronecker–Weber, the
Hilbert class field) and, last, the Chebotarev density theorem (NSW (9.1.3)).

The modules mirror the blueprint `blueprint/src/content.tex` one directory per chapter;
this root declares nothing.

## Layout

* `Foundations/` — global fields, places, completions as local fields, adèles and idèles, `S`-idèles
  and `S`-units (`chap:foundations`).
* `Galois/` — places in extensions, decomposition groups, Frobenius, decomposition embeddings
  (`chap:galois`).
* `IdeleCohomology/` — `Ĥ^q(G, J_L) = ⊕_v Ĥ^q(G_w, L_wˣ)` (`chap:idele-cohomology`).
* `Archimedean/` — the local theory at the archimedean places (`chap:archimedean`).
* `FirstInequality/`, `SecondInequality/`, `Cohomology/` — `h(C_L) = [L : K]`, the algebraic second
  inequality, `H¹(G, C_L) = 0` and `#H²(G, C_L) ∣ [L : K]` (`chap:first-inequality`,
  `chap:second-inequality`, `chap:h1-h2`).
* `InvariantMap/` — `inv_{L/K} = ∑_v inv_v`, the reciprocity law, Albert–Brauer–Hasse–Noether
  (`chap:invariant-map`).
* `FormationModule/` — the global `ClassFieldTheory.FormationModule` (`chap:formation-module`).
* `Reciprocity/` — the Artin map, norm groups, the existence theorem (`chap:reciprocity`).
* `IdealTheoretic/`, `FunctionField/` — ray class groups, conductors, the Artin map on ideals,
  Kronecker–Weber, the Hilbert class field, constant field extensions (`chap:ideal-theoretic`).
* `Analytic/` — `L`-series of ray class characters, the count of the ideals of a ray class (lattice
  points of translated lattices, with error term by the Lipschitz principle), the continuation of
  `L(s, χ)` to `Re s ≥ 1`, densities, Čebotarev, the adelic Riemann–Roch identity for function
  fields, and Čebotarev for constant-field extensions; sequenced last, no deliverable depends on it
  (`chap:analytic`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII,
  (9.1.2)–(9.1.3)

## Tags

global class field theory, class formation, idèle class group, Artin reciprocity, Brauer group,
existence theorem, Chebotarev
-/
