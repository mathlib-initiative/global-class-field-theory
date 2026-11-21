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

/-!
# Global class field theory

This is the root module of the development. It imports the abstract class-formation machinery of
`CFT_clean` (`CFT.NumberTheory.ClassFieldTheory.ClassFormations`), the local class field theory of
`local-class-field-theory` (`LocalClassFieldTheory`), and every module of this repository listed
below.

For `K` a global field — a number field or a global function field — with absolute Galois group
`G_K = Gal(Kˢᵉᵖ/K)`, the development constructs the global class formation on the idèle class groups
`C = lim_L C_L` by the cohomological route of Neukirch–Schmidt–Wingberg (*Cohomology of Number
Fields*, Chapter VIII), feeds it to `CFT_clean`'s `ClassFieldTheory.rec` to obtain the Artin
reciprocity map, and derives the Brauer–Hasse–Noether theorem, the Hasse norm theorem, the existence
theorem, the ideal-theoretic reciprocity law (ray class groups, conductors, Kronecker–Weber, the
Hilbert class field) and, last, the Chebotarev density theorem (Chapter VII).

The modules are added by the blueprint-first scaffold (`blueprint/src/content.tex`); this root
declares nothing.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapters VII–VIII

## Tags

global class field theory, class formation, idèle class group, Artin reciprocity, Brauer group,
existence theorem, Chebotarev
-/
