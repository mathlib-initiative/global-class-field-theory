/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.InvariantMap.SumLocal

import GlobalClassFieldTheory.FunctionField.ConstantFieldExtension
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.ZMod.UnitsCyclic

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
* `NumberField.exists_isCyclic_finrank_eq`: its number-field case, inside `K(ζ_ℓ)`.
* `IntermediateField.exists_le_isCyclic_finrank_eq_of_dvd`: a cyclic extension `L / K` has a
  cyclic subextension of every degree dividing `[L : K]`.
* `IsGlobalField.exists_isCyclic_forall_dvd_localDegree`: prescribed local degrees.
* `IsGlobalField.exists_isCyclic_mem_range_inflation`: Brauer classes are split by cyclic
  extensions.

## Implementation notes

This file formalises the nodes `thm:exists-cyclic-of-degree`, `thm:cyclotomic-local-degrees` and
`thm:brauer-split-cyclic` of blueprint chapter `chap:invariant-map`. The cyclotomic lemma is
proved from `IsCyclotomicExtension.autEquivPow` and `IsCyclotomicExtension.Rat.inertiaDeg_eq`,
avoiding `cyclotomicCharacter` (`rem:lean-conventions`, C). The splitting statement quantifies over
fields `M`, `N` with their algebra structures.

Cyclic extensions of degree `n` are constant-field extensions for function fields
(`FunctionField.isCyclic_constantFieldExtension`). For a number field `K` they are layers of
`K(ζ_ℓ) / K` for a prime `ℓ ≡ 1 mod n [K : ℚ]` (`Nat.exists_prime_gt_modEq_one`): its Galois
group embeds into the cyclic `(ℤ/ℓ)ˣ` (`IsPrimitiveRoot.autToPow_injective`), and
`ℓ - 1 = [ℚ(ζ_ℓ) : ℚ]` divides `[K(ζ_ℓ) : ℚ] = [K(ζ_ℓ) : K] [K : ℚ]`, so
`n ∣ [K(ζ_ℓ) : K]`. This replaces NSW's compositum of cyclotomic fields of prime-power degree by
a single cyclotomic field. The Galois-theoretic step
`IntermediateField.exists_le_isCyclic_finrank_eq_of_dvd` and the number-field case are
Mathlib-shaped (upstream suggestion in `dashboard/upstream-suggestions.md`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.9),
  (8.1.14)(i)

## Tags

cyclotomic extension, cyclic extension, local degree, Brauer group, splitting field
-/

@[expose] public noncomputable section

open CategoryTheory NumberField

namespace IntermediateField

/-- **Cyclic subextensions of a cyclic extension.** Let `L / K` be a finite Galois extension with
cyclic Galois group, given as an intermediate field of `Ω / K`. For every `n ∣ [L : K]` there is
an intermediate field `M ≤ L` with `M / K` cyclic of degree `n`: the fixed field of the subgroup
`H` of `n`-th powers, of index `gcd([L : K], n) = n` (`IsCyclic.index_powMonoidHom_range`), with
`Gal(M / K) ≃ Gal(L / K) ⧸ H` cyclic (`IsGalois.normalAutEquivQuotient`). (Not in NSW; standard
Galois theory.) -/
-- blueprint: thm:exists-cyclic-of-degree
theorem exists_le_isCyclic_finrank_eq_of_dvd {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    {n : ℕ} (hn : n ∣ Module.finrank K L) :
    ∃ M : IntermediateField K Ω, M ≤ L ∧ FiniteDimensional K M ∧ IsGalois K M ∧
      IsCyclic Gal(M/K) ∧ Module.finrank K M = n := by
  let := IsCyclic.commGroup (α := Gal(L/K))
  -- the subgroup of `n`-th powers has index `n`
  let H : Subgroup Gal(L/K) := (powMonoidHom n : Gal(L/K) →* Gal(L/K)).range
  have hH : H.index = n := by
    rw [IsCyclic.index_powMonoidHom_range, IsGalois.card_aut_eq_finrank, Nat.gcd_eq_right hn]
  -- `M` is the image in `Ω` of the fixed field `L ^ H`, with `Gal(M / K) ≃ Gal(L / K) ⧸ H`
  let e := liftAlgEquiv (fixedField H)
  let f := (IsGalois.normalAutEquivQuotient H).trans e.autCongr
  have : FiniteDimensional K (lift (fixedField H)) := e.toLinearEquiv.finiteDimensional
  have : IsGalois K (lift (fixedField H)) := IsGalois.of_algEquiv e
  refine ⟨_, lift_le _, inferInstance, inferInstance,
    isCyclic_of_surjective (f.toMonoidHom.comp (QuotientGroup.mk' H))
      (f.surjective.comp (QuotientGroup.mk'_surjective H)), ?_⟩
  rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr f.toEquiv, ← hH, Subgroup.index]

end IntermediateField

namespace NumberField

open IntermediateField Polynomial in
/-- **Cyclic extensions of every degree of a number field**: for every `n ≥ 1` a number field `K`
has a cyclic extension of degree `n` inside `Kˢᵉᵖ`. (NSW VIII §1 before (8.1.9), the cyclotomic
`Ẑ`-extension having a layer of each degree.)

Deviation from NSW: the cyclic extension is a layer of `K(ζ_ℓ) / K` for one prime
`ℓ ≡ 1 mod n [K : ℚ]` (`Nat.exists_prime_gt_modEq_one`). `Gal(K(ζ_ℓ) / K)` embeds into the
cyclic group `(ℤ/ℓ)ˣ` (`IsPrimitiveRoot.autToPow_injective`), and `ℓ - 1 = [ℚ(ζ_ℓ) : ℚ]`
(`Polynomial.cyclotomic_eq_minpoly_rat`) divides `[K(ζ_ℓ) : ℚ] = [K : ℚ] [K(ζ_ℓ) : K]`, so
`n ∣ [K(ζ_ℓ) : K]`; then `IntermediateField.exists_le_isCyclic_finrank_eq_of_dvd`. -/
-- blueprint: thm:exists-cyclic-of-degree
theorem exists_isCyclic_finrank_eq (K : Type*) [Field K] [NumberField K] (n : ℕ) (hn : 0 < n) :
    ∃ M : IntermediateField K (SeparableClosure K), FiniteDimensional K M ∧ IsGalois K M ∧
      IsCyclic Gal(M/K) ∧ Module.finrank K M = n := by
  -- a prime `ℓ ≡ 1 mod n [K : ℚ]` and a primitive `ℓ`-th root of unity `ζ ∈ Kˢᵉᵖ`
  obtain ⟨ℓ, hℓ, -, hmod⟩ := Nat.exists_prime_gt_modEq_one 0
    (Nat.mul_ne_zero hn.ne' (Module.finrank_pos (R := ℚ) (M := K)).ne')
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure K) ℓ
  -- `K(ζ) / K` is a cyclotomic extension, Galois with group embedded in `(ℤ/ℓ)ˣ`
  have : IsCyclotomicExtension {ℓ} K K⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension K
  have : FiniteDimensional K K⟮ζ⟯ := IsCyclotomicExtension.finiteDimensional {ℓ} K _
  have : FiniteDimensional ℚ K⟮ζ⟯ := Module.Finite.trans K _
  have : IsGalois K K⟮ζ⟯ := IsCyclotomicExtension.isGalois {ℓ} K _
  have hζ' := IsCyclotomicExtension.zeta_spec ℓ K K⟮ζ⟯
  have := ZMod.isCyclic_units_prime hℓ
  have : IsCyclic Gal(K⟮ζ⟯/K) := isCyclic_of_injective _ (hζ'.autToPow_injective K)
  -- `n [K : ℚ] ∣ ℓ - 1 = [ℚ(ζ) : ℚ] ∣ [K(ζ) : ℚ] = [K : ℚ] [K(ζ) : K]`
  have h1 : n * Module.finrank ℚ K ∣ ℓ - 1 := (Nat.modEq_iff_dvd' hℓ.one_le).mp hmod.symm
  have h2 : ℓ - 1 ∣ Module.finrank ℚ K * Module.finrank K K⟮ζ⟯ := by
    rw [Module.finrank_mul_finrank ℚ K, ← Nat.totient_prime hℓ, ← natDegree_cyclotomic ℓ ℚ,
      cyclotomic_eq_minpoly_rat hζ' hℓ.pos]
    exact minpoly.degree_dvd (Algebra.IsIntegral.isIntegral _)
  have hdvd : n ∣ Module.finrank K K⟮ζ⟯ :=
    Nat.dvd_of_mul_dvd_mul_left Module.finrank_pos (by rw [mul_comm]; exact h1.trans h2)
  obtain ⟨M, -, hM⟩ := exists_le_isCyclic_finrank_eq_of_dvd K⟮ζ⟯ hdvd
  exact ⟨M, hM⟩

end NumberField

namespace IsGlobalField

variable (K : Type) [Field K]

/-- **Cyclic extensions of every degree**: for every `n ≥ 1` a global field `K` has a cyclic
extension of degree `n` inside `Kˢᵉᵖ`. (NSW VIII §1 before (8.1.9): the cyclotomic, resp.
constant-field, `Ẑ`-extension has a layer of each degree.)

Number fields: `NumberField.exists_isCyclic_finrank_eq`, a layer of `K(ζ_ℓ) / K`. Function fields
of characteristic `p`: the constant-field extension `K 𝔽_{q^n}`
(`FunctionField.isCyclic_constantFieldExtension`). -/
-- blueprint: thm:exists-cyclic-of-degree
theorem exists_isCyclic_finrank_eq [IsGlobalField K] (n : ℕ) (hn : 0 < n) :
    ∃ M : IntermediateField K (SeparableClosure K), FiniteDimensional K M ∧ IsGalois K M ∧
      IsCyclic Gal(M/K) ∧ Module.finrank K M = n := by
  obtain _ | ⟨p, _, _, _⟩ := IsGlobalField.out (K := K)
  · exact NumberField.exists_isCyclic_finrank_eq K n hn
  -- `K` has characteristic `p` through `𝔽_p(t) → K`
  have : CharP K p := charP_of_injective_algebraMap' (RatFunc (ZMod p)) p
  exact ⟨_, FunctionField.isCyclic_constantFieldExtension K p n hn⟩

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
