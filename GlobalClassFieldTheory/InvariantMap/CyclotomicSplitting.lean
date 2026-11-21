/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.InvariantMap.SumLocal

/-!
# Cyclic extensions with prescribed local degrees, and cyclic splitting of Brauer classes

A global field has cyclic extensions of every degree inside `Kˢᵉᵖ` (layers of the cyclotomic,
resp. constant-field, `Ẑ`-extension), and for a finite set `S` of places and `m ≥ 1` a cyclic
extension whose local degrees at the finite places of `S` are divisible by `m` and which makes the
real places of `S` complex (NSW (8.1.9)). Taking `S` the support of the local invariants of a
global Brauer class and `m = [L : K]`, the class is split by a cyclic extension (NSW (8.1.14)(i)).

## Main definitions

None: this file only states theorems.

## Main statements

* `IsGlobalField.exists_isCyclic_finrank_eq`: cyclic extensions of every degree.
* `IsGlobalField.exists_isCyclic_forall_dvd_localDegree`: prescribed local degrees.
* `IsGlobalField.exists_isCyclic_mem_range_inflation`: Brauer classes are split by cyclic
  extensions.

## Implementation notes

This file formalises the nodes `thm:exists-cyclic-of-degree`, `thm:cyclotomic-local-degrees` and
`thm:brauer-split-cyclic` of blueprint chapter `chap:invariant-map`. The cyclotomic lemma is
proved from `IsCyclotomicExtension.autEquivPow` and `IsCyclotomicExtension.Rat.inertiaDeg_eq`,
avoiding `cyclotomicCharacter` (`rem:lean-conventions`, C). The splitting statement quantifies over
fields `M`, `N` with their algebra structures.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.9),
  (8.1.14)(i)

## Tags

cyclotomic extension, cyclic extension, local degree, Brauer group, splitting field
-/

@[expose] public noncomputable section

open CategoryTheory NumberField

namespace IsGlobalField

variable (K : Type) [Field K]

/-- **Cyclic extensions of every degree**: for every `n ≥ 1` a global field `K` has a cyclic
extension of degree `n` inside `Kˢᵉᵖ`. (NSW VIII §1 before (8.1.9): the cyclotomic, resp.
constant-field, `Ẑ`-extension has a layer of each degree.) -/
-- blueprint: thm:exists-cyclic-of-degree
theorem exists_isCyclic_finrank_eq [IsGlobalField K] (n : ℕ) (hn : 0 < n) :
    ∃ M : IntermediateField K (SeparableClosure K), FiniteDimensional K M ∧ IsGalois K M ∧
      IsCyclic Gal(M/K) ∧ Module.finrank K M = n :=
  sorry

/-- **Cyclic extensions with prescribed local degrees**: for a finite set `S` of places of a global
field and `m ≥ 1` there is a finite cyclic `M / K` with `m ∣ [M_w : K_v]` for every finite `v ∈ S`
and `w ∣ v`, in which every real place of `S` becomes complex. (NSW (8.1.9) and its proof.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem exists_isCyclic_forall_dvd_localDegree [IsGlobalField K] (S : Finset (Place K)) (m : ℕ)
    (hm : 0 < m) :
    ∃ M : IntermediateField K (SeparableClosure K), ∃ _ : FiniteDimensional K M,
      IsGalois K M ∧ IsCyclic Gal(M/K) ∧
      (∀ v : FinitePlace K, Sum.inl v ∈ S →
        ∀ w : Place M, w.comap K = Sum.inl v → m ∣ w.localDegree K) ∧
      ∀ v : InfinitePlace K, Sum.inr v ∈ S → v.IsReal →
        ∀ w : InfinitePlace M, w.comap (algebraMap K M) = v → w.IsComplex :=
  sorry

/-- **Brauer classes are split by cyclic extensions**: every `x ∈ H²(Gal(L/K), Lˣ)` becomes, after
inflation to a common finite Galois extension `N`, the inflation of a class of
`H²(Gal(M/K), Mˣ)` for some finite cyclic `M / K`. (NSW (8.1.14)(i).) -/
-- blueprint: thm:brauer-split-cyclic
theorem exists_isCyclic_mem_range_inflation (L : Type) [Field L] [Algebra K L] [IsGlobalField K]
    [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L]
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    ∃ (M N : Type) (_ : Field M) (_ : Field N) (_ : Algebra K M) (_ : Algebra K N)
      (_ : Algebra L N) (_ : Algebra M N) (_ : IsScalarTower K L N) (_ : IsScalarTower K M N)
      (_ : FiniteDimensional K M) (_ : IsGalois K M) (_ : IsCyclic Gal(M/K))
      (_ : FiniteDimensional K N) (_ : IsGalois K N),
      ∃ y : groupCohomology (Rep.ofAlgebraAutOnUnits K M) 2,
        (groupCohomology.galoisUnitsMap K K L N 2).hom x =
          (groupCohomology.galoisUnitsMap K K M N 2).hom y :=
  sorry

end IsGlobalField
