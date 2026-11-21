/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.FirstInequality.Basic
public import GlobalClassFieldTheory.FunctionField.ConstantFieldExtension

/-!
# The degree of idèles is surjective (F. K. Schmidt)

For a global function field `K` with constant field `κ`, the degree `deg : J_K → ℤ` is surjective:
the degrees `[κ(v) : κ]` of the places of `K` have greatest common divisor `1`. With `d` the gcd,
every place splits completely in the constant-field extension `K_d`, so
`N_{K_d/K} C_{K_d} = C_K` and `K_d = K` by the first inequality. Hence
`0 → C_K^0 → C_K → ℤ → 0` is exact (NSW (8.1.26)).

## Main definitions

None: this file only states theorems.

## Main statements

* `IsGlobalField.IdeleClassGroup.degree_surjective`: F. K. Schmidt's theorem.

## Implementation notes

This file formalises the node `thm:ff-degree-surjective` of blueprint chapter
`chap:ideal-theoretic`. Although stated with the degree of chapter `chap:foundations`, it is proved
with the first inequality, so it lives in a module importing `FirstInequality/Basic.lean` and the
constant-field extensions. The surjectivity is stated for `deg` on `J_K`, which factors through
`C_K` by the product formula.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.26) and its
  footnote

## Tags

function field, degree, idèle, F. K. Schmidt
-/

@[expose] public section

namespace IsGlobalField.IdeleClassGroup

/-- **F. K. Schmidt's theorem**: for a global function field `K` (characteristic `p > 0`), the
degree `deg : J_K → ℤ` (which factors through `C_K` by the product formula) is surjective: the
degrees of the places of `K` have greatest common divisor `1`. (NSW (8.1.26) and its footnote.) -/
-- blueprint: thm:ff-degree-surjective
theorem degree_surjective (K : Type) [Field K] [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [CharP K p] : Function.Surjective (IdeleGroup.degree K) :=
  sorry

end IsGlobalField.IdeleClassGroup
