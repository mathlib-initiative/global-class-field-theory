/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.InvariantMap.SumLocal
public import Mathlib.Data.ZMod.Units

import GlobalClassFieldTheory.FunctionField.ConstantFieldExtension
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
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
* `IsGlobalField.exists_isCyclic_forall_dvd_localDegree`: prescribed local degrees, with its cases
  `NumberField.exists_isCyclic_forall_dvd_localDegree` and
  `FunctionField.exists_isCyclic_forall_dvd_localDegree`. On the way (number fields):
  `NumberField.pow_dvd_localDegree_of_isPrimitiveRoot` (the local degrees of `K(ζ_{ℓ^{k+1}}) / K`
  at a finite place are divisible by `ℓ ^ a` for `k` large),
  `NumberField.exists_isCyclic_pow_dvd_localDegree` (one prime `ℓ` at a time; totally complex
  for `ℓ = 2`) and `NumberField.exists_isCyclic_forall_pow_dvd_localDegree` (the compositum);
  the Mathlib-shaped `IntermediateField.exists_le_isCyclic_of_monoidHom`,
  `ZMod.isCyclic_units_two_pow_quotient_zpowers`, `ZMod.pow_dvd_of_natCast_pow_eq_one` and
  `NumberField.InfinitePlace.isComplex_of_algebraMap_eq_sub_inv`.
* `IsGlobalField.exists_isCyclic_mem_range_inflation`: Brauer classes are split by cyclic
  extensions. On the way: `IsGlobalField.galoisUnitsMap_mem_range_of_localDegree_dvd` (a class is
  split by any `M` whose local degrees are multiples of those of `L` at the places where the
  class is locally nonzero),
  `IsGlobalField.IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_galoisMap` and
  its `_apply` form (`Lˣ → J_L` commutes with inflation and restriction), and the archimedean
  local degrees `IsGlobalField.Place.localDegree_inr_eq_one_of_isUnramified`,
  `IsGlobalField.Place.localDegree_inr_eq_two_of_isRamified`.

## Implementation notes

This file formalises the nodes `thm:exists-cyclic-of-degree`, `thm:cyclotomic-local-degrees` and
`thm:brauer-split-cyclic` of blueprint chapter `chap:invariant-map`. The cyclotomic lemma is
proved from `IsPrimitiveRoot.autToPow` and
`IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime_pow`, avoiding `cyclotomicCharacter`
(`rem:lean-conventions`, C). The splitting statement quantifies over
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

Prescribed local degrees. Function fields: the constant-field extension of degree
`r = m ∏_{v ∈ S} deg v`, of local degree `r / gcd(r, deg v) = r / deg v` at `w ∣ v`
(`FunctionField.localDegree_constantFieldExtension`). Number fields: for each prime `ℓ ∣ 2m` a
cyclic `M_ℓ` of `ℓ`-power degree with `ℓ ^ v_ℓ(m)` dividing its local degrees at the finite places
of `S`, inside `L = K(ζ)`, `ζ` a primitive `ℓ ^ (k + 1)`-th root of unity, `k` large. Their
compositum is cyclic (`IntermediateField.restrictNormalHomSupProd_injective`,
`Group.isCyclic_prod_iff`), and local degrees grow in towers
(`IsGlobalField.Place.localDegree_mul_localDegree`). The local degree `d = [L_w : K_v]` is
divisible by a large power of `ℓ`. If `v ∤ ℓ`, the reduction of `ζ` is a primitive
`ℓ ^ (k + 1)`-th root of unity in the residue field of `L_w`, so `ℓ ^ (k + 1) ∣ q_v ^ d - 1`, and
the order of `q_v` modulo `ℓ ^ (k + 1)` divides `ℓ ^ k (ℓ - 1)`. If `v ∣ ℓ`, `ℚ(ζ) ⊆ L` has
ramification index `ℓ ^ k (ℓ - 1)` at `ℓ` (Mathlib, compared with the intrinsic one by
`HeightOneSpectrum.ramificationIdx_toFinitePlace`), which divides `[L_w : ℚ_ℓ] = d [K_v : ℚ_ℓ]`,
with `[K_v : ℚ_ℓ] ≤ [K : ℚ]`. For `ℓ` odd, `L / K` is cyclic and `M_ℓ` is its `ℓ`-primary
subextension; for `ℓ = 2`, `M_2` is the fixed field of the preimage of `⟨2 ^ k - 1⟩` under
`Gal(L/K) ↪ (ℤ/2^{k+1})ˣ` (with cyclic quotient, generated by `5`), i.e. of `ζ ↦ -ζ⁻¹`: it contains
`ζ - ζ⁻¹`, which no complex embedding maps to a real number, so every infinite place of `M_2` is
complex. Deviation from NSW, whose proof uses the cyclotomic `Ẑ`-extension (the decomposition
groups of its finite primes are open) and an auxiliary totally imaginary quadratic field for the
real places: the finite layers `K(ζ_{ℓ^{k+1}})` are used with explicit bounds, and the real places
are made complex by the `2`-part itself. The number-theoretic, Galois-theoretic and archimedean
helpers are Mathlib-shaped (`dashboard/upstream-suggestions.md`).

Cyclic splitting, NSW's argument. For `M` as above with `S` the places where `x_v ≠ 0` and
`m = [L : K]`, every local degree `[L_w : K_v]`, `v ∈ S`, divides `[M_u : K_v]` for `u ∣ v`
(at a real `v ∈ S`, `[L_w : K_v] = 2 = [M_u : K_v]`). Inside `N = LM` (the compositum in `Kˢᵉᵖ`,
`L` embedded by `IsSepClosed.lift`), the restriction `z` to `Gal(N/M)` of the inflation of `x` has
local components the local restrictions of the local inflations of the `x_v`
(`IdeleGroup.localComponent_res`, `IdeleGroup.localComponent_inf`, after commuting `Lˣ → J_L`
with inflation and restriction), with invariants `[M_u : K_v] inv_v(x_v) = 0` (`Place.inv_res`,
`Place.inv_inf`). So `z = 0` by the Hasse principle for `N / M`
(`groupCohomologyTwo_units_injective_localization`), and the inflation of `x` comes from
`H²(Gal(M/K), Mˣ)` by local-cft's degree-two inflation–restriction for units
(`groupCohomology.range_galoisUnitsMap_two_eq_ker`, Hilbert 90 for `N / M`). The cohomological
part (`galoisUnitsMap_mem_range_of_localDegree_dvd`) is stated for arbitrary fields `M`, `N` with
their algebra structures, so that its instance problems never unfold the intermediate fields of
`Kˢᵉᵖ`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.4), (8.1.9),
  (8.1.14)(i), (8.1.17)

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

end IsGlobalField

/-! ### Cyclic extensions with prescribed local degrees -/

open IsDedekindDomain

/-- If `q ≥ 2` and `q ^ d ≡ 1 mod ℓ ^ r` for a prime `ℓ`, `d > 0` and `q ^ ℓ ^ a ≤ ℓ ^ r`, then
`ℓ ^ a ∣ d`: the order `o` of `q` modulo `ℓ ^ r` divides `d` and `φ(ℓ ^ r) = ℓ ^ (r - 1) (ℓ - 1)`,
so `o = ℓ ^ i t` with `t ≤ ℓ - 1`, and `ℓ ^ r < q ^ o` forces `i ≥ a`. (Not in NSW; elementary.
A step of the proof of (8.1.9): the residue degrees of `ℚ(ζ_{ℓ^r}) / ℚ` at `p ≠ ℓ` are
unbounded `ℓ`-adically.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem ZMod.pow_dvd_of_natCast_pow_eq_one {ℓ r a q d : ℕ} (hℓ : ℓ.Prime) (hq : 2 ≤ q)
    (hd : 0 < d) (h : (q : ZMod (ℓ ^ r)) ^ d = 1) (hle : q ^ ℓ ^ a ≤ ℓ ^ r) : ℓ ^ a ∣ d := by
  have hr : r ≠ 0 := by
    rintro rfl
    have : q ≤ q ^ ℓ ^ a := Nat.le_self_pow (pow_ne_zero _ hℓ.ne_zero) q
    rw [pow_zero] at hle
    omega
  have hu : IsUnit (q : ZMod (ℓ ^ r)) := IsUnit.of_pow_eq_one h hd.ne'
  set o := orderOf (q : ZMod (ℓ ^ r))
  have hod : o ∣ d := orderOf_dvd_of_pow_eq_one h
  have ho : 0 < o := (isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, h⟩).orderOf_pos
  -- `o ∣ φ(ℓ ^ r) = ℓ ^ (r - 1) (ℓ - 1)`
  have hφ : o ∣ ℓ ^ (r - 1) * (ℓ - 1) := by
    rw [← Nat.totient_prime_pow hℓ (Nat.pos_of_ne_zero hr)]
    refine orderOf_dvd_of_pow_eq_one ?_
    have := ZMod.pow_totient hu.unit
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at this
    exact this
  obtain ⟨y, t, hy, ht, hyt⟩ := Nat.dvd_mul.1 hφ
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hℓ).1 hy
  -- `ℓ ^ r ∣ q ^ o - 1`, so `ℓ ^ r < q ^ o`
  have hlt : ℓ ^ r < q ^ o := by
    have h1 : 1 ≤ q ^ o := Nat.one_le_pow _ _ (by omega)
    have h2 : ((q ^ o : ℕ) : ZMod (ℓ ^ r)) = ((1 : ℕ) : ZMod (ℓ ^ r)) := by
      rw [Nat.cast_pow, pow_orderOf_eq_one, Nat.cast_one]
    have h3 := (Nat.modEq_iff_dvd' h1).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 h2).symm
    have h4 : q ≤ q ^ o := Nat.le_self_pow ho.ne' q
    have := Nat.le_of_dvd (by omega) h3
    omega
  -- if `i < a`, then `o = ℓ ^ i t < ℓ ^ (i + 1) ≤ ℓ ^ a` and `q ^ o < q ^ ℓ ^ a ≤ ℓ ^ r`
  have hia : a ≤ i := by
    refine Nat.le_of_not_lt fun hia ↦ ?_
    have ht' : t ≤ ℓ - 1 := Nat.le_of_dvd (by have := hℓ.two_le; omega) ht
    have h5 : o < ℓ ^ a := by
      rw [← hyt]
      calc ℓ ^ i * t ≤ ℓ ^ i * (ℓ - 1) := Nat.mul_le_mul_left _ ht'
        _ < ℓ ^ i * ℓ := Nat.mul_lt_mul_of_pos_left (by have := hℓ.two_le; omega)
            (pow_pos hℓ.pos _)
        _ = ℓ ^ (i + 1) := (pow_succ _ _).symm
        _ ≤ ℓ ^ a := Nat.pow_le_pow_right hℓ.pos hia
    have := Nat.pow_lt_pow_right (by omega : 1 < q) h5
    omega
  exact (pow_dvd_pow ℓ hia).trans ((Dvd.intro t hyt).trans hod)

/-- If `ℓ ^ b ∣ d c` for a prime `ℓ`, `d ≠ 0` and `0 < c ≤ D` with `a + D ≤ b`, then `ℓ ^ a ∣ d`:
the `ℓ`-adic valuation of `c` is less than `c` (`Nat.factorization_lt`). (Not in NSW;
elementary.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem Nat.Prime.pow_dvd_of_pow_dvd_mul_of_le {ℓ a b c d D : ℕ} (hℓ : ℓ.Prime) (hd : d ≠ 0)
    (hc : c ≠ 0) (hcD : c ≤ D) (hb : a + D ≤ b) (h : ℓ ^ b ∣ d * c) : ℓ ^ a ∣ d := by
  rw [hℓ.pow_dvd_iff_le_factorization (mul_ne_zero hd hc), Nat.factorization_mul hd hc,
    Finsupp.add_apply] at h
  have := Nat.factorization_lt ℓ hc
  exact (hℓ.pow_dvd_iff_le_factorization hd).2 (by omega)

namespace IsGlobalField

/-- Local degrees of a finite extension are positive. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem Place.localDegree_pos {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (w : Place L) : 0 < w.localDegree K :=
  Module.finrank_pos

/-- `[L_w : K_v] ≤ [L : K]` at a finite place `w` of a finite extension `L / K`:
`HeightOneSpectrum.adicCompletion.finrank_le_of_liesOver` for the discrete valuation rings of
`v = w|_K` and `w`. (NSW VIII §1: `K_𝔓 = i_𝔓(K) k_𝔭`.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem FinitePlace.localDegree_le_finrank {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (w : FinitePlace L) :
    Place.localDegree K (Sum.inl w : Place L) ≤ Module.finrank K L := by
  let := algebraOfLiesOver (w.comap K) w
  exact HeightOneSpectrum.adicCompletion.finrank_le_of_liesOver K L (w.comap K).toHeightOneSpectrum
    w.toHeightOneSpectrum

/-- For `L / K` finite Galois, the local degree `[L_w : K_v] = #G_w` at a finite place divides
`[L : K]` (`FinitePlace.card_decompositionGroup`, Lagrange). (NSW VIII §1.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem FinitePlace.localDegree_dvd_finrank {K L : Type} [Field K] [Field L] [Algebra K L]
    [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (w : FinitePlace L) :
    Place.localDegree K (Sum.inl w : Place L) ∣ Module.finrank K L := by
  rw [← IsGalois.card_aut_eq_finrank]
  calc Place.localDegree K (Sum.inl w : Place L)
      = Nat.card (Place.decompositionGroup K (Sum.inl w : Place L)) :=
        (card_decompositionGroup K w).symm
    _ ∣ Nat.card Gal(L/K) := Subgroup.card_subgroup_dvd_card _

/-- For intermediate fields `A ≤ B` of `Ω / K`, `B / K` finite Galois, every finite place `u` of
`A` lies under a place `w` of `B` with `[B_w : K_v] [A : K] ∣ [A_u : K_v] [B : K]`:
`[B_w : K_v] = [B_w : A_u] [A_u : K_v]` (`Place.localDegree_mul_localDegree`) and
`[B_w : A_u] ∣ [B : A]` (`FinitePlace.localDegree_dvd_finrank` for the Galois `B / A`).
(Not in NSW; bookkeeping.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem FinitePlace.exists_localDegree_mul_finrank_dvd {K Ω : Type} [Field K] [IsGlobalField K]
    [Field Ω] [Algebra K Ω] {A B : IntermediateField K Ω} (h : A ≤ B) [FiniteDimensional K A]
    [FiniteDimensional K B] [IsGalois K B] (u : FinitePlace A) :
    ∃ w : FinitePlace B, w.comap K = u.comap K ∧
      Place.localDegree K (Sum.inl w : Place B) * Module.finrank K A ∣
        Place.localDegree K (Sum.inl u : Place A) * Module.finrank K B := by
  let : Algebra A B := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower K A B := .of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional A B := FiniteDimensional.right K A B
  have : IsGalois A B := IsGalois.tower_top_of_isGalois K A B
  have : IsGlobalField A := IsGlobalField.of_finiteDimensional K A
  obtain ⟨w, hw⟩ := exists_comap_eq (K := A) (L := B) u
  have hc := Place.comap_comap (K := K) (L := A) (Sum.inl w : Place B)
  refine ⟨w, ?_, ?_⟩
  · rw [← hw]
    exact (Sum.inl_injective hc).symm
  · have h1 := Place.localDegree_mul_localDegree (K := K) (M := A) (Sum.inl w : Place B)
    have h2 : Place.comap A (Sum.inl w : Place B) = Sum.inl (w.comap A) := rfl
    obtain ⟨c, hc'⟩ := localDegree_dvd_finrank (K := A) w
    rw [h2, hw] at h1
    rw [← Module.finrank_mul_finrank K A B, ← h1, hc']
    exact ⟨c, by ring⟩

open IsLocalRing ValuativeRel in
/-- **Roots of unity in residue fields.** Let `L / K` be a finite extension of global fields, `w`
a finite place of `L` over `v = w|_K` and `ζ ∈ L` a primitive `N`-th root of unity with `N` a
unit at `w`. Then `q ^ [L_w : K_v] ≡ 1 mod N`, `q = #κ(v)`: the reduction of `ζ` is a primitive
`N`-th root of unity in the residue field `𝓀[L_w]` (for `ζ ^ j ≠ 1`, `ζ ^ j - 1` divides the
unit `N`, Mathlib's `sub_one_dvd_natCast_of_pow_eq_one`), which has `q ^ f` elements
(local-cft's `LocalField.natCard_residueField_eq_pow_inertiaDeg`), and `f ∣ e f = [L_w : K_v]`.
(NSW VIII §1, implicit; standard: the residue degree of `ℚ(ζ_N)` at `p ∤ N` is the order of `p`
modulo `N`.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem FinitePlace.natCast_card_residueField_pow_localDegree_eq_one {K L : Type} [Field K]
    [Field L] [Algebra K L] [IsGlobalField K] [FiniteDimensional K L] (w : FinitePlace L) {N : ℕ}
    [NeZero N] {ζ : L} (hζ : IsPrimitiveRoot ζ N) (hN : (N : L)⁻¹ ∈ w.val) :
    (Nat.card (ResidueField (w.comap K).val) : ZMod N) ^ Place.localDegree K (Sum.inl w : Place L) =
      1 := by
  have : IsGlobalField L := IsGlobalField.of_finiteDimensional K L
  set v := w.comap K
  -- `#𝓀[L_w] = #κ(v) ^ f` and `e f = [L_w : K_v]`
  have hQ : Nat.card 𝓀[v.completion] = Nat.card (ResidueField v.val) :=
    (Nat.card_congr (HeightOneSpectrum.residueFieldEquivIntegerAdicCompletion K
      v.toHeightOneSpectrum).toEquiv).symm
  have hcard := LocalField.natCard_residueField_eq_pow_inertiaDeg v.completion w.completion
  have hef := LocalField.ramificationIdx_mul_inertiaDeg v.completion w.completion
  -- the image of `ζ` lies in `𝒪[L_w]`, where `N` is a unit
  have hz : algebraMap L w.completion ζ ∈ 𝒪[w.completion] :=
    LocalField.mem_integer_of_pow_eq_self w.completion (N := N + 1)
      (by have := NeZero.pos N; omega)
      (by rw [pow_succ, ← map_pow, hζ.pow_eq_one, map_one, one_mul])
  have := hζ.neZero'
  have hNu : IsUnit (N : 𝒪[w.completion]) := by
    have h1 : algebraMap L w.completion (N : L)⁻¹ ∈ 𝒪[w.completion] :=
      (mem_integer_iff_le_one Valued.v _).2 ((w.algebraMap_mem_integers_iff _).2 hN)
    refine IsUnit.of_mul_eq_one ⟨_, h1⟩ (Subtype.ext ?_)
    rw [Subring.coe_mul, Subring.coe_natCast, Subring.coe_one, ← map_natCast (algebraMap L _),
      ← map_mul, mul_inv_cancel₀ (NeZero.ne _), map_one]
  -- the residue of the image of `ζ` is a primitive `N`-th root of unity
  have hz' : IsPrimitiveRoot (⟨_, hz⟩ : 𝒪[w.completion]) N :=
    IsPrimitiveRoot.coe_submonoidClass_iff.1
      (hζ.map_of_injective (algebraMap L w.completion).injective)
  have hres : IsPrimitiveRoot (residue 𝒪[w.completion] ⟨_, hz⟩) N := by
    refine ⟨by rw [← map_pow, hz'.pow_eq_one, map_one], fun l hl ↦ hz'.dvd_of_pow_eq_one l ?_⟩
    by_contra hne
    have hdvd := sub_one_dvd_natCast_of_pow_eq_one
      (by rw [← pow_mul, mul_comm, pow_mul, hz'.pow_eq_one, one_pow]) hne
    have hmem : (⟨_, hz⟩ : 𝒪[w.completion]) ^ l - 1 ∈ maximalIdeal 𝒪[w.completion] := by
      rw [← residue_eq_zero_iff, map_sub, map_pow, hl, map_one, sub_self]
    exact (mem_maximalIdeal _).1 hmem (isUnit_of_dvd_unit hdvd hNu)
  -- so `N ∣ #𝓀[L_w] - 1 = q ^ f - 1`
  have := Fintype.ofFinite 𝓀[w.completion]
  have hdvd : N ∣ Nat.card 𝓀[w.completion] - 1 := by
    rw [Nat.card_eq_fintype_card]
    exact hres.dvd_of_pow_eq_one _
      (FiniteField.pow_card_sub_one_eq_one _ (hres.ne_zero (NeZero.ne N)))
  have hqf : (Nat.card (ResidueField v.val) : ZMod N) ^
      LocalField.inertiaDeg v.completion w.completion = 1 := by
    have h1 : 1 ≤ Nat.card 𝓀[w.completion] := Finite.card_pos
    have h2 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    rw [Nat.cast_sub h1, Nat.cast_one, sub_eq_zero, hcard, hQ, Nat.cast_pow] at h2
    exact h2
  have hd : Place.localDegree K (Sum.inl w : Place L) =
      Module.finrank v.completion w.completion := rfl
  rw [hd, ← hef, mul_comm, pow_mul, hqf, one_pow]

/-- **The cyclotomic ramification at `ℓ`.** Let `K, F ⊆ L` be number fields with
`F = ℚ(ζ_{ℓ^{k+1}})` and `w` a finite place of `L` over `ℓ` (the prime `𝔭` of `ℤ` under `w`
contains `ℓ`). Then `ℓ ^ k (ℓ - 1) ∣ [L_w : K_v] [K_v : ℚ_ℓ]`, `v = w|_K`: both
`[L_w : K_v] [K_v : ℚ_ℓ]` and `[L_w : F_u] [F_u : ℚ_ℓ]`, `u = w|_F`, are `[L_w : ℚ_ℓ]`
(`Place.localDegree_mul_localDegree`), and `[F_u : ℚ_ℓ] = e f` is divisible by
`e(u|ℓ) = ℓ ^ k (ℓ - 1)`: Mathlib's `IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime_pow`
for the prime of `𝓞 F` under `u`, compared with the intrinsic and local ramification indices
(`HeightOneSpectrum.ramificationIdx_toFinitePlace`, `FinitePlace.ramificationIdx_eq_localField`,
local-cft's `LocalField.ramificationIdx_mul_inertiaDeg`). (Not in NSW; standard: `ℓ` is totally
ramified in `ℚ(ζ_{ℓ^{k+1}})`.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem FinitePlace.pow_mul_sub_one_dvd_localDegree_mul_localDegree {K F L : Type} [Field K]
    [Field F] [Field L] [NumberField K] [NumberField F] [NumberField L] [Algebra K L]
    [Algebra F L] {ℓ k : ℕ} [Fact ℓ.Prime] [IsCyclotomicExtension {ℓ ^ (k + 1)} ℚ F]
    (w : FinitePlace L) (𝔭 : HeightOneSpectrum ℤ) (h𝔭 : 𝔭.toFinitePlace ℚ = w.comap ℚ)
    (hℓ : (ℓ : ℤ) ∈ 𝔭.asIdeal) :
    ℓ ^ k * (ℓ - 1) ∣ Place.localDegree K (Sum.inl w : Place L) *
      Place.localDegree ℚ (Sum.inl (w.comap K) : Place K) := by
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  -- the towers `ℚ ⊆ K ⊆ L` and `ℚ ⊆ F ⊆ L`
  have h1 := Place.localDegree_mul_localDegree (K := ℚ) (M := K) (Sum.inl w : Place L)
  have h2 := Place.localDegree_mul_localDegree (K := ℚ) (M := F) (Sum.inl w : Place L)
  rw [← h1] at h2
  -- the place `u = w|_F` is the localisation of `𝓞 F` at a prime `Q` over `ℓ`
  set u := w.comap F
  obtain ⟨Q, hQ⟩ := HeightOneSpectrum.exists_toFinitePlace_eq (R := 𝓞 F) u
    (RingOfIntegers.algebraMap_mem_valuationSubring u.val)
  have hQ𝔭 : Q.under ℤ = 𝔭 := by
    refine HeightOneSpectrum.toFinitePlace_injective ℚ ?_
    rw [← HeightOneSpectrum.comap_toFinitePlace ℚ F Q, hQ, h𝔭]
    exact Sum.inl_injective (Place.comap_comap (K := ℚ) (L := F) (Sum.inl w : Place L))
  have hspan : Ideal.span {(ℓ : ℤ)} = 𝔭.asIdeal := by
    have hℓ' : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.1 (Fact.out : ℓ.Prime)
    have hmax : (Ideal.span {(ℓ : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime hℓ'.ne_zero).2 hℓ').isMaximal
        (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hℓ'.ne_zero)
    exact hmax.eq_of_le 𝔭.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hℓ)
  have : Q.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) := ⟨by rw [hspan, ← hQ𝔭]; rfl⟩
  -- `e(u|ℓ) = ℓ ^ k (ℓ - 1)` divides `[F_u : ℚ_ℓ]`
  have he : u.ramificationIdx ℚ = ℓ ^ k * (ℓ - 1) := by
    rw [← hQ, ← HeightOneSpectrum.ramificationIdx_toFinitePlace (A := ℤ) ℚ F Q]
    exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime_pow ℓ k F Q.asIdeal
  have hdvd : u.ramificationIdx ℚ ∣ Place.localDegree ℚ (Sum.inl u : Place F) := by
    rw [ramificationIdx_eq_localField]
    exact Dvd.intro _ (LocalField.ramificationIdx_mul_inertiaDeg _ _)
  rw [← he]
  exact hdvd.trans (Dvd.intro_left _ h2)

end IsGlobalField

open IntermediateField in
/-- **Local degrees of cyclotomic extensions.** Let `L / K` be an extension of number fields,
`ζ ∈ L` a primitive `ℓ ^ (k + 1)`-th root of unity and `w` a finite place of `L` over `v = w|_K`.
If `a + [K : ℚ] ≤ k` and `q_v ^ ℓ ^ a ≤ ℓ ^ (k + 1)`, `q_v = #κ(v)`, then `ℓ ^ a ∣ [L_w : K_v]`.
If `v ∤ ℓ`, `q_v ^ [L_w : K_v] ≡ 1 mod ℓ ^ (k + 1)`
(`FinitePlace.natCast_card_residueField_pow_localDegree_eq_one`), and
`ZMod.pow_dvd_of_natCast_pow_eq_one` applies; if `v ∣ ℓ`,
`ℓ ^ k (ℓ - 1) ∣ [L_w : K_v] [K_v : ℚ_ℓ]`
(`FinitePlace.pow_mul_sub_one_dvd_localDegree_mul_localDegree` for `F = ℚ(ζ)`) with
`[K_v : ℚ_ℓ] ≤ [K : ℚ]`. (NSW's proof of (8.1.9): the decomposition groups of
finite primes in the cyclotomic `Ẑ`-extension are open. Deviation: the finite layers
`K(ζ_{ℓ^{k+1}})` with an explicit bound.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem NumberField.pow_dvd_localDegree_of_isPrimitiveRoot {K L : Type} [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L] {ℓ k a : ℕ} [Fact ℓ.Prime] {ζ : L}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ (k + 1))) (w : IsGlobalField.FinitePlace L)
    (hk : a + Module.finrank ℚ K ≤ k)
    (hq : Nat.card (IsLocalRing.ResidueField (w.comap K).val) ^ ℓ ^ a ≤ ℓ ^ (k + 1)) :
    ℓ ^ a ∣ IsGlobalField.Place.localDegree K (Sum.inl w : IsGlobalField.Place L) := by
  have hℓ : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hd := (IsGlobalField.Place.localDegree_pos (K := K)
    (Sum.inl w : IsGlobalField.Place L)).ne'
  -- the prime `𝔭` of `ℤ` under `w`
  obtain ⟨𝔭, h𝔭⟩ := HeightOneSpectrum.exists_toFinitePlace_eq (R := ℤ) (w.comap ℚ)
    fun r ↦ by rw [eq_intCast]; exact intCast_mem _ r
  by_cases hℓ𝔭 : (ℓ : ℤ) ∈ 𝔭.asIdeal
  · -- `w ∣ ℓ`: the totally ramified `ℚ(ζ) ⊆ L`
    have : IsCyclotomicExtension {ℓ ^ (k + 1)} ℚ ℚ⟮ζ⟯ :=
      hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
    have : NumberField ℚ⟮ζ⟯ := IsCyclotomicExtension.numberField {ℓ ^ (k + 1)} ℚ _
    have h := IsGlobalField.FinitePlace.pow_mul_sub_one_dvd_localDegree_mul_localDegree (K := K)
      (F := ℚ⟮ζ⟯) (ℓ := ℓ) (k := k) w 𝔭 h𝔭 hℓ𝔭
    have hc := (IsGlobalField.Place.localDegree_pos (K := ℚ)
      (Sum.inl (w.comap K) : IsGlobalField.Place K)).ne'
    exact hℓ.pow_dvd_of_pow_dvd_mul_of_le hd hc
      (IsGlobalField.FinitePlace.localDegree_le_finrank (w.comap K)) hk
      ((Dvd.intro _ rfl).trans h)
  · -- `w ∤ ℓ`: the residue field of `L_w` has a primitive `ℓ ^ (k + 1)`-th root of unity
    have hinv : ((ℓ ^ (k + 1) : ℕ) : L)⁻¹ ∈ w.val := by
      have h := HeightOneSpectrum.inv_algebraMap_mem_valuationSubringAtPrime (K := ℚ) 𝔭 hℓ𝔭
      rw [← HeightOneSpectrum.coe_toFinitePlace, h𝔭] at h
      have h' : algebraMap ℚ L ((algebraMap ℤ ℚ ℓ)⁻¹) ∈ w.val := h
      rw [map_inv₀, eq_intCast, map_intCast, Int.cast_natCast] at h'
      rw [Nat.cast_pow, ← inv_pow]
      exact pow_mem h' _
    have := (w.comap K).finite_residueField
    exact ZMod.pow_dvd_of_natCast_pow_eq_one hℓ Finite.one_lt_card (Nat.pos_of_ne_zero hd)
      (IsGlobalField.FinitePlace.natCast_card_residueField_pow_localDegree_eq_one w hζ hinv) hq

open IntermediateField in
/-- **Cyclic quotients of a Galois group.** Let `L / K` be a finite Galois extension, given as an
intermediate field of `Ω / K`, and `f : Gal(L/K) →* Q` with `Q` cyclic. The image `M ≤ L` in `Ω`
of the fixed field of `ker f` is Galois over `K` with `Gal(M/K) ≃ Gal(L/K) ⧸ ker f ↪ Q` cyclic
(`IsGalois.normalAutEquivQuotient`, `QuotientGroup.kerLift_injective`), of degree
`[L : K] / #ker f`, and contains every element of `L` fixed by `ker f`. (Not in NSW; standard
Galois theory.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem IntermediateField.exists_le_isCyclic_of_monoidHom {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L] {Q : Type*}
    [Group Q] [IsCyclic Q] (f : Gal(L/K) →* Q) :
    ∃ M : IntermediateField K Ω, M ≤ L ∧ FiniteDimensional K M ∧ IsGalois K M ∧
      IsCyclic Gal(M/K) ∧ Module.finrank K M * Nat.card f.ker = Module.finrank K L ∧
      ∀ x : L, (∀ σ ∈ f.ker, σ x = x) → (x : Ω) ∈ M := by
  -- `M` is the image in `Ω` of the fixed field `L ^ ker f`, with `Gal(M / K) ≃ Gal(L / K) ⧸ ker f`
  let e := liftAlgEquiv (fixedField f.ker)
  let g := (IsGalois.normalAutEquivQuotient f.ker).trans e.autCongr
  have : FiniteDimensional K (lift (fixedField f.ker)) := e.toLinearEquiv.finiteDimensional
  have : IsGalois K (lift (fixedField f.ker)) := IsGalois.of_algEquiv e
  have : IsCyclic (Gal(L/K) ⧸ f.ker) :=
    isCyclic_of_injective (QuotientGroup.kerLift f) (QuotientGroup.kerLift_injective f)
  refine ⟨_, lift_le _, inferInstance, inferInstance, isCyclic_of_surjective g.toMonoidHom
    g.surjective, ?_, fun x hx ↦ (mem_lift x).2 ((mem_fixedField_iff _ _).2 hx)⟩
  rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr g.toEquiv, ← IsGalois.card_aut_eq_finrank,
    Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker]

/-- For `n ≥ 2` and a unit `τ` of `ZMod (2 ^ n)` with `τ ^ 2 = 1` and `τ ≡ -1 mod 4`, the quotient
`(ZMod (2 ^ n))ˣ ⧸ ⟨τ⟩` is cyclic, generated by the class of `5`: `#⟨τ⟩ = 2`, so the quotient has
order `2 ^ (n - 2)`, the order of `5` (`ZMod.orderOf_unitFive`), and no nontrivial power of `5`
lies in `⟨τ⟩`, the powers of `5` being `1 mod 4`. (Not in NSW; elementary. The companion of
Mathlib's `ZMod.isCyclic_units_two_pow_quotient_neg_one`.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem ZMod.isCyclic_units_two_pow_quotient_zpowers {n : ℕ} (hn : 2 ≤ n) (τ : (ZMod (2 ^ n))ˣ)
    (hτ : τ ^ 2 = 1) (hτ4 : ZMod.unitsMap (pow_dvd_pow 2 hn) τ = -1) :
    IsCyclic ((ZMod (2 ^ n))ˣ ⧸ Subgroup.zpowers τ) := by
  have : Nontrivial (ZMod (2 ^ 2)) := ZMod.nontrivial_iff.mpr (by norm_num)
  have h4 : orderOf (-1 : (ZMod (2 ^ 2))ˣ) = 2 := by
    rw [Units.orderOf_neg_one, ZMod.ringChar_zmod_n]
    norm_num
  have hχ5 : ZMod.unitsMap (pow_dvd_pow 2 hn) ZMod.unitFive = 1 := by
    rw [ZMod.unitsMap_unitFive, ZMod.unitFive_eq_one le_rfl]
  have hτ1 : τ ≠ 1 := fun h ↦ by
    rw [h, map_one] at hτ4
    rw [← hτ4, orderOf_one] at h4
    exact absurd h4 (by norm_num)
  have horder : orderOf τ = 2 := orderOf_eq_prime hτ hτ1
  -- the powers of `5` in `⟨τ⟩` are trivial: their reductions mod `4` are trivial
  have hdisj (j : ℕ) (hj : (ZMod.unitFive : (ZMod (2 ^ n))ˣ) ^ j ∈ Subgroup.zpowers τ) :
      (ZMod.unitFive : (ZMod (2 ^ n))ˣ) ^ j = 1 := by
    obtain ⟨l, hl⟩ := hj
    dsimp only at hl
    have h := congrArg (ZMod.unitsMap (pow_dvd_pow 2 hn)) hl
    rw [map_zpow, map_pow, hχ5, one_pow, hτ4, ← orderOf_dvd_iff_zpow_eq_one, h4] at h
    obtain ⟨m, rfl⟩ := h
    rw [← hl, zpow_mul, zpow_natCast, hτ, one_zpow]
  -- `#((ZMod (2 ^ n))ˣ ⧸ ⟨τ⟩) = 2 ^ (n - 2)`
  have hcard : Nat.card ((ZMod (2 ^ n))ˣ ⧸ Subgroup.zpowers τ) = 2 ^ (n - 2) := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers τ)
    rw [Nat.card_zpowers, horder, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_two (by omega)] at h
    have : 2 ^ (n - 1) = 2 ^ (n - 2) * 2 := by rw [← pow_succ]; congr 1; omega
    omega
  -- the class of `5` has order `2 ^ (n - 2)`
  obtain ⟨j, rfl⟩ | h2 : (∃ j, n = j + 3) ∨ n = 2 := by
    rcases Nat.lt_or_ge n 3 with h | h
    · right; omega
    · left; exact ⟨n - 3, by omega⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h5 := ZMod.orderOf_unitFive (j + 3)
    rw [show j + 3 - 2 = j + 1 by omega] at h5 hcard
    refine isCyclic_of_orderOf_eq_card (QuotientGroup.mk ZMod.unitFive) ?_
    rw [hcard]
    refine orderOf_eq_prime_pow ?_ ?_
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      intro hj
      have := orderOf_dvd_of_pow_eq_one (hdisj _ hj)
      rw [h5] at this
      exact absurd (Nat.le_of_dvd (by positivity) this) (by
        have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_succ_self j)
        omega)
    · rw [← QuotientGroup.mk_pow, ← h5, pow_orderOf_eq_one, QuotientGroup.mk_one]
  · subst h2
    have : Subsingleton ((ZMod (2 ^ 2))ˣ ⧸ Subgroup.zpowers τ) := by
      rw [← Finite.card_le_one_iff_subsingleton, hcard]
      norm_num
    exact isCyclic_of_subsingleton

/-- For `k ≥ 2` the unit `τ = 2 ^ k - 1` of `ZMod (2 ^ (k + 1))` satisfies `τ ^ 2 = 1`, and
`(ZMod (2 ^ (k + 1)))ˣ ⧸ ⟨τ⟩` is cyclic (`ZMod.isCyclic_units_two_pow_quotient_zpowers`:
`τ ≡ -1 mod 4`). (Not in NSW; elementary.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem ZMod.exists_isCyclic_units_two_pow_quotient_zpowers {k : ℕ} (hk : 2 ≤ k) :
    ∃ τ : (ZMod (2 ^ (k + 1)))ˣ, τ ^ 2 = 1 ∧ (τ : ZMod (2 ^ (k + 1))).val = 2 ^ k - 1 ∧
      IsCyclic ((ZMod (2 ^ (k + 1)))ˣ ⧸ Subgroup.zpowers τ) := by
  have hcop : Nat.Coprime (2 ^ k - 1) (2 ^ (k + 1)) := by
    refine Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_two_right]
    exact Nat.Even.sub_odd Nat.one_le_two_pow (Nat.even_pow.2 ⟨even_two, by omega⟩) odd_one
  have hτ2 : ZMod.unitOfCoprime (2 ^ k - 1) hcop ^ 2 = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one,
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hx : (2 : ZMod (2 ^ (k + 1))) ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h0 : (2 : ZMod (2 ^ (k + 1))) ^ (k + 1) = 0 := by
      exact_mod_cast ZMod.natCast_self (2 ^ (k + 1))
    linear_combination (2 ^ k : ZMod (2 ^ (k + 1))) * hx + (2 ^ (k - 1) - 1) * h0
  have hτ4 : ZMod.unitsMap (pow_dvd_pow 2 (by omega : 2 ≤ k + 1))
      (ZMod.unitOfCoprime (2 ^ k - 1) hcop) = -1 := by
    ext
    rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply,
      ZMod.coe_unitOfCoprime, ZMod.cast_natCast (pow_dvd_pow 2 (by omega : 2 ≤ k + 1)),
      Units.val_neg, Units.val_one, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
    have h0 : (2 : ZMod (2 ^ 2)) ^ 2 = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ 2)
    rw [show k = 2 + (k - 2) by omega, pow_add, h0, zero_mul, zero_sub]
  refine ⟨_, hτ2, ?_, ZMod.isCyclic_units_two_pow_quotient_zpowers (by omega) _ hτ2 hτ4⟩
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.sub_lt (pow_pos two_pos k)
    one_pos).trans (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self k)))]

/-- For a primitive `2 ^ (k + 1)`-th root of unity `ζ`, `ζ ^ (2 ^ k - 1) = -ζ⁻¹`, as
`ζ ^ 2 ^ k = -1`. (Not in NSW; elementary.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem IsPrimitiveRoot.pow_two_pow_sub_one_eq_neg_inv {L : Type*} [Field L] {k : ℕ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ (2 ^ (k + 1))) : ζ ^ (2 ^ k - 1) = -ζ⁻¹ := by
  have hz0 : ζ ≠ 0 := hζ.ne_zero (pow_ne_zero _ two_ne_zero)
  have h := hζ.pow_of_dvd (pow_ne_zero k two_ne_zero) (pow_dvd_pow 2 (Nat.le_succ k))
  rw [show 2 ^ (k + 1) / 2 ^ k = 2 by
    rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos two_pos k)]] at h
  rw [eq_neg_iff_add_eq_zero, ← mul_left_inj' hz0, add_mul, ← pow_succ,
    Nat.sub_add_cancel Nat.one_le_two_pow, h.eq_neg_one_of_two_right, inv_mul_cancel₀ hz0,
    zero_mul, neg_add_cancel]

/-- If an algebraic extension `L` of a field `E` contains a primitive `N`-th root of unity `z`,
`N > 2`, with `z - z⁻¹ ∈ E`, then every infinite place of `E` is complex: an embedding of `E`
into `ℂ` extends to `L` (`IsAlgClosed.lift`), sending `z` to `u` with `conj u = u⁻¹`; if it were
real, `u⁻¹ - u = u - u⁻¹`, i.e. `u ^ 2 = 1`. (Not in NSW; elementary. In the proof of (8.1.9) it
replaces NSW's auxiliary totally imaginary quadratic field.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem NumberField.InfinitePlace.isComplex_of_algebraMap_eq_sub_inv {E L : Type*} [Field E]
    [Field L] [Algebra E L] [Algebra.IsAlgebraic E L] {N : ℕ} (hN : 2 < N) {z : L}
    (hz : IsPrimitiveRoot z N) {x : E} (hx : algebraMap E L x = z - z⁻¹) (w : InfinitePlace E) :
    w.IsComplex := by
  rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff,
    ComplexEmbedding.isReal_iff]
  intro h
  let := w.embedding.toAlgebra
  -- extend the embedding of `w` to `L`
  let ψ : L →ₐ[E] ℂ := IsAlgClosed.lift
  have hψ : ψ (z - z⁻¹) = w.embedding x := by
    rw [← hx, AlgHom.commutes]
    rfl
  -- `ψ z` is a root of unity of order `N`, so `conj (ψ z) = (ψ z)⁻¹`
  have hu : IsPrimitiveRoot (ψ z) N := hz.map_of_injective ψ.injective
  have hu0 : ψ z ≠ 0 := hu.ne_zero (by omega)
  have hconj : starRingEnd ℂ (ψ z) = (ψ z)⁻¹ := by
    have h1 := Complex.mul_conj (ψ z)
    rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one hu.pow_eq_one (by omega),
      one_pow, Complex.ofReal_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  -- the embedding is real: `conj (ψ z - (ψ z)⁻¹) = ψ z - (ψ z)⁻¹`, so `(ψ z) ^ 2 = 1`
  have h2 := congrArg (· x) h
  simp only [ComplexEmbedding.conjugate_coe_eq] at h2
  rw [← hψ, map_sub, map_inv₀, map_sub, map_inv₀, hconj, inv_inv] at h2
  have h3 : ψ z ^ 2 = 1 := by
    have h4 : (ψ z)⁻¹ = ψ z := by linear_combination h2 / 2
    rw [sq, ← inv_mul_cancel₀ hu0, h4]
  have := Nat.le_of_dvd two_pos (hu.dvd_of_pow_eq_one 2 h3)
  omega

open IntermediateField in
/-- **The `2`-part.** For `k ≥ 2` and a primitive `2 ^ (k + 1)`-th root of unity `ζ ∈ Kˢᵉᵖ` there
is a cyclic subextension `M ≤ K(ζ)` of `2`-power degree with `[K(ζ) : M] ∣ 2` all of whose
infinite places are complex: the fixed field of the preimage of `⟨2 ^ k - 1⟩` under
`Gal(K(ζ)/K) ↪ (ℤ/2^{k+1})ˣ` (`IsPrimitiveRoot.autToPow`), a subgroup with cyclic quotient
(`ZMod.exists_isCyclic_units_two_pow_quotient_zpowers`). It contains `ζ - ζ⁻¹`, fixed by
`ζ ↦ ζ ^ (2 ^ k - 1) = -ζ⁻¹`, so its infinite places are complex
(`InfinitePlace.isComplex_of_algebraMap_eq_sub_inv`). (NSW's proof of (8.1.9) uses an auxiliary
totally imaginary quadratic field for the real places instead.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem NumberField.exists_le_isCyclic_two_pow (K : Type) [Field K] [NumberField K] {k : ℕ}
    (hk : 2 ≤ k) {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ (2 ^ (k + 1))) :
    ∃ M : IntermediateField K (SeparableClosure K), M ≤ K⟮ζ⟯ ∧ FiniteDimensional K M ∧
      IsGalois K M ∧ IsCyclic Gal(M/K) ∧ (∃ j, Module.finrank K M = 2 ^ j) ∧
      (∃ c, Module.finrank K K⟮ζ⟯ = Module.finrank K M * c ∧ c ∣ 2) ∧
      ∀ w : InfinitePlace M, w.IsComplex := by
  have : IsCyclotomicExtension {2 ^ (k + 1)} K K⟮ζ⟯ :=
    hζ.intermediateField_adjoin_isCyclotomicExtension K
  have : FiniteDimensional K K⟮ζ⟯ := IsCyclotomicExtension.finiteDimensional {2 ^ (k + 1)} K _
  have : IsGalois K K⟮ζ⟯ := IsCyclotomicExtension.isGalois {2 ^ (k + 1)} K _
  set ζ₀ := IsCyclotomicExtension.zeta (2 ^ (k + 1)) K K⟮ζ⟯
  have hζ₀ : IsPrimitiveRoot ζ₀ (2 ^ (k + 1)) := IsCyclotomicExtension.zeta_spec _ K _
  -- `Gal(K(ζ) / K) → (ZMod (2 ^ (k + 1)))ˣ ⧸ ⟨τ⟩`, `τ = 2 ^ k - 1`, has cyclic target
  obtain ⟨τ, hτ2, hτval, hcyc⟩ := ZMod.exists_isCyclic_units_two_pow_quotient_zpowers hk
  let f := (QuotientGroup.mk' (Subgroup.zpowers τ)).comp (hζ₀.autToPow K)
  have hker : f.ker = (Subgroup.zpowers τ).comap (hζ₀.autToPow K) := by
    ext σ
    rw [MonoidHom.mem_ker, Subgroup.mem_comap, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
  obtain ⟨M, hML, hfd, hgal, hMcyc, hdeg, hmem⟩ :=
    IntermediateField.exists_le_isCyclic_of_monoidHom K⟮ζ⟯ f
  refine ⟨M, hML, hfd, hgal, hMcyc, ?_, ⟨_, hdeg.symm, ?_⟩, ?_⟩
  · -- `[M : K] ∣ [K(ζ) : K] = #Gal(K(ζ) / K) ∣ #(ZMod (2 ^ (k + 1)))ˣ = 2 ^ k`
    have h1 : Module.finrank K M ∣ 2 ^ k := by
      refine (Dvd.intro _ hdeg).trans ?_
      rw [← IsGalois.card_aut_eq_finrank]
      refine (Subgroup.card_dvd_of_injective _ (hζ₀.autToPow_injective K)).trans ?_
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow Nat.prime_two (by omega), Nat.add_sub_cancel]
      simp
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
    exact ⟨j, hj⟩
  · -- `#ker f ∣ #⟨τ⟩ ∣ 2`
    rw [hker]
    refine (Subgroup.card_comap_dvd_of_injective _ _ (hζ₀.autToPow_injective K)).trans ?_
    rw [Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one hτ2
  · -- `ζ - ζ⁻¹ ∈ M`, so the infinite places of `M` are complex
    have hη (σ : Gal(K⟮ζ⟯/K)) (hσ : σ ∈ f.ker) : σ (ζ₀ - ζ₀⁻¹) = ζ₀ - ζ₀⁻¹ := by
      rw [hker, Subgroup.mem_comap] at hσ
      obtain ⟨n, hn⟩ := hσ
      dsimp only at hn
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h1 : hζ₀.autToPow K σ = 1 := by
          rw [← hn, ← two_mul, zpow_mul, zpow_ofNat, hτ2, one_zpow]
        obtain rfl : σ = 1 := hζ₀.autToPow_injective K (by rw [h1, map_one])
        rfl
      · have h1 : hζ₀.autToPow K σ = τ := by
          rw [← hn, zpow_add_one, zpow_mul, zpow_ofNat, hτ2, one_zpow, one_mul]
        have hσζ : σ ζ₀ = -ζ₀⁻¹ := by
          rw [← hζ₀.autToPow_spec K σ, h1, hτval, hζ₀.pow_two_pow_sub_one_eq_neg_inv]
        rw [map_sub, map_inv₀, hσζ, inv_neg, inv_inv]
        ring
    let : Algebra M K⟮ζ⟯ := (IntermediateField.inclusion hML).toAlgebra
    have : IsScalarTower K M K⟮ζ⟯ := .of_algebraMap_eq fun _ ↦ rfl
    have : FiniteDimensional M K⟮ζ⟯ := FiniteDimensional.right K M K⟮ζ⟯
    intro w
    refine InfinitePlace.isComplex_of_algebraMap_eq_sub_inv (L := K⟮ζ⟯) ?_ hζ₀
      (x := (⟨(ζ₀ - ζ₀⁻¹ : K⟮ζ⟯), hmem _ hη⟩ : M)) (Subtype.ext rfl) w
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right two_pos (by omega)

open IntermediateField in
/-- **The `ℓ`-part, `ℓ` odd.** For an odd prime `ℓ` and a primitive `ℓ ^ (k + 1)`-th root of unity
`ζ ∈ Kˢᵉᵖ`, `K(ζ) / K` is cyclic (`Gal(K(ζ)/K) ↪ (ℤ/ℓ^{k+1})ˣ`, cyclic by
`ZMod.isCyclic_units_of_prime_pow`), and its subextension `M` of degree `ℓ ^ v_ℓ([K(ζ) : K])`
(`IntermediateField.exists_le_isCyclic_finrank_eq_of_dvd`) has `[K(ζ) : M]` prime to `ℓ`.
(Not in NSW; standard.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem IsPrimitiveRoot.exists_le_isCyclic_prime_pow (K : Type) [Field K] {ℓ k : ℕ}
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) {ζ : SeparableClosure K}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ (k + 1))) :
    ∃ M : IntermediateField K (SeparableClosure K), M ≤ K⟮ζ⟯ ∧ FiniteDimensional K M ∧
      IsGalois K M ∧ IsCyclic Gal(M/K) ∧ (∃ j, Module.finrank K M = ℓ ^ j) ∧
      ∃ c, Module.finrank K K⟮ζ⟯ = Module.finrank K M * c ∧ Nat.Coprime ℓ c := by
  have : NeZero (ℓ ^ (k + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  have : IsCyclotomicExtension {ℓ ^ (k + 1)} K K⟮ζ⟯ :=
    hζ.intermediateField_adjoin_isCyclotomicExtension K
  have : FiniteDimensional K K⟮ζ⟯ := IsCyclotomicExtension.finiteDimensional {ℓ ^ (k + 1)} K _
  have : IsGalois K K⟮ζ⟯ := IsCyclotomicExtension.isGalois {ℓ ^ (k + 1)} K _
  have hζ₀ := IsCyclotomicExtension.zeta_spec (ℓ ^ (k + 1)) K K⟮ζ⟯
  have := ZMod.isCyclic_units_of_prime_pow ℓ hℓ hℓ2 (k + 1)
  have : IsCyclic Gal(K⟮ζ⟯/K) := isCyclic_of_injective _ (hζ₀.autToPow_injective K)
  obtain ⟨M, hML, hfd, hgal, hcyc, hdeg⟩ := IntermediateField.exists_le_isCyclic_finrank_eq_of_dvd
    K⟮ζ⟯ (Nat.ordProj_dvd (Module.finrank K K⟮ζ⟯) ℓ)
  exact ⟨M, hML, hfd, hgal, hcyc, ⟨_, hdeg⟩,
    Module.finrank K K⟮ζ⟯ / ℓ ^ (Module.finrank K K⟮ζ⟯).factorization ℓ,
    by rw [hdeg, Nat.ordProj_mul_ordCompl_eq_self], Nat.coprime_ordCompl hℓ Module.finrank_pos.ne'⟩

open IntermediateField in
/-- **Cyclic extensions of prime-power degree with prescribed local degrees.** For a prime `ℓ`,
`a ∈ ℕ` and a finite set `S` of places of a number field `K`, there is a cyclic `M / K` of
`ℓ`-power degree with `ℓ ^ a ∣ [M_w : K_v]` for the finite places `v ∈ S` and all `w ∣ v`, all of
whose infinite places are complex if `ℓ = 2`. `M ≤ K(ζ)`, `ζ` a primitive `ℓ ^ (k + 1)`-th root of
unity for `k` large, is given by `IsPrimitiveRoot.exists_le_isCyclic_prime_pow` (`ℓ` odd) or
`exists_le_isCyclic_two_pow` (`ℓ = 2`): the local degrees of `K(ζ) / K` at these places are
divisible by `ℓ ^ (a + 1)` (`pow_dvd_localDegree_of_isPrimitiveRoot`) and `[K(ζ) : M]` is prime to
`ℓ`, resp. divides `2` (`FinitePlace.exists_localDegree_mul_finrank_dvd`). (NSW's proof of (8.1.9),
one prime at a time.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem NumberField.exists_isCyclic_pow_dvd_localDegree (K : Type) [Field K] [NumberField K]
    (S : Finset (IsGlobalField.Place K)) {ℓ : ℕ} (hℓ : ℓ.Prime) (a : ℕ) :
    ∃ M : IntermediateField K (SeparableClosure K), FiniteDimensional K M ∧ IsGalois K M ∧
      IsCyclic Gal(M/K) ∧ (∃ j, Module.finrank K M = ℓ ^ j) ∧
      (∀ v : IsGlobalField.FinitePlace K, Sum.inl v ∈ S → ∀ w : IsGlobalField.Place M,
        w.comap K = Sum.inl v → ℓ ^ a ∣ w.localDegree K) ∧
      (ℓ = 2 → ∀ w : InfinitePlace M, w.IsComplex) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  -- `k` is large: `ℓ ^ (k + 1) ≥ #κ(v) ^ ℓ ^ (a + 1)` for the finite places `v ∈ S`
  let f : IsGlobalField.Place K → ℕ := Sum.elim (fun v : IsGlobalField.FinitePlace K ↦
    Nat.card (IsLocalRing.ResidueField v.val) ^ ℓ ^ (a + 1)) (fun _ ↦ 0)
  set k := a + 1 + Module.finrank ℚ K + ∑ v ∈ S, f v + 2 with hkdef
  have hq (v : IsGlobalField.FinitePlace K) (hv : Sum.inl v ∈ S) :
      Nat.card (IsLocalRing.ResidueField v.val) ^ ℓ ^ (a + 1) ≤ ℓ ^ (k + 1) := by
    have h : Nat.card (IsLocalRing.ResidueField v.val) ^ ℓ ^ (a + 1) ≤ ∑ v ∈ S, f v :=
      Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) hv
    have h' : k + 1 < ℓ ^ (k + 1) := Nat.lt_pow_self hℓ.one_lt
    omega
  -- a primitive `ℓ ^ (k + 1)`-th root of unity `ζ`; `ℓ ^ (a + 1)` divides the local degrees of
  -- `K(ζ) / K` at the finite places of `S`
  have : NeZero (ℓ ^ (k + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure K) (ℓ ^ (k + 1))
  have : IsCyclotomicExtension {ℓ ^ (k + 1)} K K⟮ζ⟯ :=
    hζ.intermediateField_adjoin_isCyclotomicExtension K
  have : FiniteDimensional K K⟮ζ⟯ := IsCyclotomicExtension.finiteDimensional {ℓ ^ (k + 1)} K _
  have : IsGalois K K⟮ζ⟯ := IsCyclotomicExtension.isGalois {ℓ ^ (k + 1)} K _
  have : NumberField K⟮ζ⟯ := NumberField.of_module_finite K _
  have hL (v : IsGlobalField.FinitePlace K) (hv : Sum.inl v ∈ S)
      (w : IsGlobalField.FinitePlace K⟮ζ⟯) (hw : w.comap K = v) :
      ℓ ^ (a + 1) ∣ IsGlobalField.Place.localDegree K (Sum.inl w : IsGlobalField.Place K⟮ζ⟯) :=
    NumberField.pow_dvd_localDegree_of_isPrimitiveRoot
      (IsCyclotomicExtension.zeta_spec (ℓ ^ (k + 1)) K K⟮ζ⟯) w (by omega) (hw ▸ hq v hv)
  -- a cyclic `M ≤ K(ζ)` of `ℓ`-power degree, with `[K(ζ) : M]` prime to `ℓ` or dividing `2`
  obtain ⟨M, hML, hfd, hgal, hcyc, hdeg, c, hc, hcdvd, hinf⟩ :
      ∃ M : IntermediateField K (SeparableClosure K), M ≤ K⟮ζ⟯ ∧ FiniteDimensional K M ∧
        IsGalois K M ∧ IsCyclic Gal(M/K) ∧ (∃ j, Module.finrank K M = ℓ ^ j) ∧
        ∃ c, Module.finrank K K⟮ζ⟯ = Module.finrank K M * c ∧
          (∀ e, ℓ ^ (a + 1) ∣ e * c → ℓ ^ a ∣ e) ∧
          (ℓ = 2 → ∀ w : InfinitePlace M, w.IsComplex) := by
    rcases eq_or_ne ℓ 2 with rfl | hℓ2
    · obtain ⟨M, hML, hfd, hgal, hcyc, hdeg, ⟨c, hc, hc2⟩, hinf⟩ :=
        NumberField.exists_le_isCyclic_two_pow K (by omega) hζ
      refine ⟨M, hML, hfd, hgal, hcyc, hdeg, c, hc, fun e he ↦ ?_, fun _ ↦ hinf⟩
      rw [pow_succ] at he
      exact Nat.dvd_of_mul_dvd_mul_right two_pos (he.trans (Nat.mul_dvd_mul_left e hc2))
    · obtain ⟨M, hML, hfd, hgal, hcyc, hdeg, c, hc, hcop⟩ :=
        hζ.exists_le_isCyclic_prime_pow K hℓ hℓ2
      refine ⟨M, hML, hfd, hgal, hcyc, hdeg, c, hc, fun e he ↦ ?_, fun h ↦ absurd h hℓ2⟩
      exact (pow_dvd_pow ℓ (Nat.le_succ a)).trans
        ((hcop.pow_left (a + 1)).dvd_of_dvd_mul_right he)
  refine ⟨M, hfd, hgal, hcyc, hdeg, fun v hv w hw ↦ ?_, hinf⟩
  rcases w with u | u
  · obtain ⟨w', hw', hdvd⟩ := IsGlobalField.FinitePlace.exists_localDegree_mul_finrank_dvd hML u
    rw [hc, mul_comm (Module.finrank K M) c, ← mul_assoc] at hdvd
    exact hcdvd _ ((hL v hv w' (hw'.trans (Sum.inl_injective hw))).trans
      (Nat.dvd_of_mul_dvd_mul_right Module.finrank_pos hdvd))
  · exact (Sum.inr_ne_inl hw).elim

/-- For intermediate fields `A ≤ B` of `Ω / K`, finite over `K`, every place `w` of `B` lies over
the place `u = w|_A` of `A`, and `[A_u : K_v] ∣ [B_w : K_v]` (`Place.localDegree_mul_localDegree`).
(Not in NSW; bookkeeping.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem IsGlobalField.Place.exists_comap_eq_localDegree_dvd {K Ω : Type} [Field K] [Field Ω]
    [Algebra K Ω] {A B : IntermediateField K Ω} (h : A ≤ B) [FiniteDimensional K A]
    [FiniteDimensional K B] (w : IsGlobalField.Place B) :
    ∃ u : IsGlobalField.Place A, u.comap K = w.comap K ∧ u.localDegree K ∣ w.localDegree K := by
  let : Algebra A B := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower K A B := .of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional A B := FiniteDimensional.right K A B
  exact ⟨w.comap A, comap_comap w, Dvd.intro_left _ (localDegree_mul_localDegree w)⟩

/-- If every infinite place of an intermediate field `A ≤ B` is complex, so is every infinite place
of `B`: the restriction of a real place is real (`InfinitePlace.IsReal.comap`). (Not in NSW;
bookkeeping.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem NumberField.InfinitePlace.isComplex_of_le {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {A B : IntermediateField K Ω} (h : A ≤ B) (hA : ∀ u : InfinitePlace A, u.IsComplex)
    (w : InfinitePlace B) : w.IsComplex :=
  not_isReal_iff_isComplex.1 fun hw ↦ not_isReal_iff_isComplex.2 (hA _)
    (hw.comap (IntermediateField.inclusion h : A →+* B))

/-- **Compositum over the primes.** For a finite set `P` of primes and exponents `a ℓ`, a number
field `K` has a cyclic extension `M` of degree with prime factors in `P` such that
`ℓ ^ a ℓ ∣ [M_w : K_v]` for `ℓ ∈ P`, the finite places `v ∈ S` and `w ∣ v`, all of whose infinite
places are complex if `2 ∈ P`: by induction on `P`, the compositum of the extension for `P` with
that of `exists_isCyclic_pow_dvd_localDegree` for a new prime `ℓ`, cyclic since the degrees are
coprime (`IntermediateField.restrictNormalHomSupProd_injective`, `Group.isCyclic_prod_iff`); local
degrees grow in towers (`IsGlobalField.Place.exists_comap_eq_localDegree_dvd`). (NSW's proof of
(8.1.9).) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem NumberField.exists_isCyclic_forall_pow_dvd_localDegree (K : Type) [Field K]
    [NumberField K] (S : Finset (IsGlobalField.Place K)) (a : ℕ → ℕ) (P : Finset ℕ)
    (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    ∃ M : IntermediateField K (SeparableClosure K), FiniteDimensional K M ∧ IsGalois K M ∧
      IsCyclic Gal(M/K) ∧ (∀ q : ℕ, q.Prime → q ∣ Module.finrank K M → q ∈ P) ∧
      (∀ ℓ ∈ P, ∀ v : IsGlobalField.FinitePlace K, Sum.inl v ∈ S → ∀ w : IsGlobalField.Place M,
        w.comap K = Sum.inl v → ℓ ^ a ℓ ∣ w.localDegree K) ∧
      (2 ∈ P → ∀ w : InfinitePlace M, w.IsComplex) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    have : IsCyclic Gal(↥(⊥ : IntermediateField K (SeparableClosure K))/K) := by
      refine isCyclic_of_orderOf_eq_card 1 ?_
      rw [orderOf_one, IsGalois.card_aut_eq_finrank, IntermediateField.finrank_bot]
    refine ⟨⊥, inferInstance, inferInstance, this, fun q hq hdvd ↦ ?_,
      fun ℓ h ↦ absurd h (Finset.notMem_empty ℓ), fun h ↦ absurd h (Finset.notMem_empty 2)⟩
    rw [IntermediateField.finrank_bot] at hdvd
    exact absurd (Nat.le_of_dvd one_pos hdvd) (not_le.2 hq.one_lt)
  | insert ℓ P hℓP ih =>
    have hℓ : ℓ.Prime := hP ℓ (Finset.mem_insert_self ℓ P)
    obtain ⟨M, hfd, hgal, hcyc, hdeg, hloc, hinf⟩ :=
      ih fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨M', hfd', hgal', hcyc', ⟨j, hj⟩, hloc', hinf'⟩ :=
      NumberField.exists_isCyclic_pow_dvd_localDegree K S hℓ (a ℓ)
    -- `[M : K]` is prime to `ℓ`, so `M ⊔ M'` is cyclic
    have hcop : Nat.Coprime (Module.finrank K M) (Module.finrank K M') := by
      rw [hj]
      exact Nat.Coprime.pow_right _ ((Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hℓ).2
        fun h ↦ hℓP (hdeg ℓ hℓ h))))
    have : IsCyclic Gal(↥(M ⊔ M')/K) := by
      have : IsCyclic (Gal(M/K) × Gal(M'/K)) := Group.isCyclic_prod_iff.2 ⟨hcyc, hcyc', by
        rwa [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank]⟩
      exact isCyclic_of_injective _ (IntermediateField.restrictNormalHomSupProd_injective M M')
    refine ⟨M ⊔ M', inferInstance, inferInstance, this, fun q hq hqd ↦ ?_,
      fun ℓ' hℓ' v hv w hw ↦ ?_, fun h2 w ↦ ?_⟩
    · -- `[M ⊔ M' : K] ∣ [M : K] [M' : K]`
      have h : Module.finrank K ↥(M ⊔ M') ∣ Module.finrank K M * Module.finrank K M' := by
        rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank,
          ← IsGalois.card_aut_eq_finrank, ← Nat.card_prod]
        exact Subgroup.card_dvd_of_injective _
          (IntermediateField.restrictNormalHomSupProd_injective M M')
      rcases (Nat.Prime.dvd_mul hq).1 (hqd.trans h) with h | h
      · exact Finset.mem_insert_of_mem (hdeg q hq h)
      · rw [hj] at h
        rw [(Nat.prime_dvd_prime_iff_eq hq hℓ).1 (hq.dvd_of_dvd_pow h)]
        exact Finset.mem_insert_self ℓ P
    · rcases Finset.mem_insert.1 hℓ' with rfl | hℓ'
      · obtain ⟨u, hu, hdvd⟩ :=
          IsGlobalField.Place.exists_comap_eq_localDegree_dvd (le_sup_right : M' ≤ M ⊔ M') w
        exact (hloc' v hv u (hu.trans hw)).trans hdvd
      · obtain ⟨u, hu, hdvd⟩ :=
          IsGlobalField.Place.exists_comap_eq_localDegree_dvd (le_sup_left : M ≤ M ⊔ M') w
        exact (hloc ℓ' hℓ' v hv u (hu.trans hw)).trans hdvd
    · rcases Finset.mem_insert.1 h2 with h | h
      · exact InfinitePlace.isComplex_of_le le_sup_right (hinf' h.symm) w
      · exact InfinitePlace.isComplex_of_le le_sup_left (hinf h) w

/-- The number-field case of `IsGlobalField.exists_isCyclic_forall_dvd_localDegree`:
`exists_isCyclic_forall_pow_dvd_localDegree` for the primes `ℓ ∣ 2m`, with exponents `v_ℓ(m)`;
the prime `2` makes the real places complex. (NSW (8.1.9) and its proof.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem NumberField.exists_isCyclic_forall_dvd_localDegree (K : Type) [Field K] [NumberField K]
    (S : Finset (IsGlobalField.Place K)) (m : ℕ) (hm : 0 < m) :
    ∃ M : IntermediateField K (SeparableClosure K), ∃ _ : FiniteDimensional K M,
      IsGalois K M ∧ IsCyclic Gal(M/K) ∧
      (∀ v : IsGlobalField.FinitePlace K, Sum.inl v ∈ S →
        ∀ w : IsGlobalField.Place M, w.comap K = Sum.inl v → m ∣ w.localDegree K) ∧
      ∀ v : InfinitePlace K, Sum.inr v ∈ S → v.IsReal →
        ∀ w : InfinitePlace M, w.comap (algebraMap K M) = v → w.IsComplex := by
  obtain ⟨M, hfd, hgal, hcyc, -, hloc, hinf⟩ :=
    NumberField.exists_isCyclic_forall_pow_dvd_localDegree K S m.factorization
      (insert 2 m.primeFactors) fun ℓ hℓ ↦ by
        rcases Finset.mem_insert.1 hℓ with rfl | hℓ
        exacts [Nat.prime_two, Nat.prime_of_mem_primeFactors hℓ]
  refine ⟨M, hfd, hgal, hcyc, fun v hv w hw ↦ ?_,
    fun _ _ _ w _ ↦ hinf (Finset.mem_insert_self 2 _) w⟩
  -- `ℓ ^ v_ℓ(m) ∣ [M_w : K_v]` for every prime `ℓ`
  have hd : w.localDegree K ≠ 0 := (IsGlobalField.Place.localDegree_pos w).ne'
  refine (Nat.factorization_prime_le_iff_dvd hm.ne' hd).1 fun ℓ hℓ ↦ ?_
  by_cases hℓm : ℓ ∈ m.primeFactors
  · exact (hℓ.pow_dvd_iff_le_factorization hd).1
      (hloc ℓ (Finset.mem_insert_of_mem hℓm) v hv w hw)
  · rw [Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])]
    exact Nat.zero_le _

/-- The function-field case of `IsGlobalField.exists_isCyclic_forall_dvd_localDegree`, for a
global field of characteristic `p`: the constant-field extension of degree
`r = m ∏_{v ∈ S} deg v`, cyclic (`FunctionField.isCyclic_constantFieldExtension`), with local
degree `r / gcd(r, deg v) = r / deg v` at `w ∣ v`
(`FunctionField.localDegree_constantFieldExtension`); there are no infinite places. (NSW (8.1.9):
`k̃` the constant-field `Ẑ`-extension.) -/
-- blueprint: thm:cyclotomic-local-degrees
theorem FunctionField.exists_isCyclic_forall_dvd_localDegree (K : Type) [Field K]
    [IsGlobalField K] (p : ℕ) [Fact p.Prime] [CharP K p] (S : Finset (IsGlobalField.Place K))
    (m : ℕ) (hm : 0 < m) :
    ∃ M : IntermediateField K (SeparableClosure K), ∃ _ : FiniteDimensional K M,
      IsGalois K M ∧ IsCyclic Gal(M/K) ∧
      (∀ v : IsGlobalField.FinitePlace K, Sum.inl v ∈ S →
        ∀ w : IsGlobalField.Place M, w.comap K = Sum.inl v → m ∣ w.localDegree K) ∧
      ∀ v : NumberField.InfinitePlace K, Sum.inr v ∈ S → v.IsReal →
        ∀ w : NumberField.InfinitePlace M, w.comap (algebraMap K M) = v → w.IsComplex := by
  -- `r = m ∏_{v ∈ S} deg v`
  let g : IsGlobalField.Place K → ℕ := Sum.elim (fun v ↦ v.degree) fun _ ↦ 1
  have hg (v : IsGlobalField.Place K) : 0 < g v := by
    rcases v with v | v
    exacts [IsGlobalField.FinitePlace.degree_pos K p v, one_pos]
  have hr : 0 < m * ∏ v ∈ S, g v := Nat.mul_pos hm (Finset.prod_pos fun v _ ↦ hg v)
  obtain ⟨hfd, hgal, hcyc, -⟩ := FunctionField.isCyclic_constantFieldExtension K p _ hr
  refine ⟨_, hfd, hgal, hcyc, fun v hv w hw ↦ ?_,
    fun v ↦ (NumberField.InfinitePlace.isEmpty_of_charP K p).elim v⟩
  rcases w with w | w
  · rw [FunctionField.localDegree_constantFieldExtension K p _ hr w, Sum.inl_injective hw]
    -- `deg v ∣ ∏_{v ∈ S} deg v`, so `r / gcd(r, deg v) = m (∏_{v ∈ S} deg v / deg v)`
    have hdv : v.degree ∣ ∏ v ∈ S, g v := Finset.dvd_prod_of_mem g hv
    rw [Nat.gcd_eq_right (hdv.trans (Dvd.intro_left _ rfl)), Nat.mul_div_assoc _ hdv]
    exact Dvd.intro _ rfl
  · exact (Sum.inr_ne_inl hw).elim

namespace IsGlobalField

variable (K : Type) [Field K]

/-- **Cyclic extensions with prescribed local degrees**: for a finite set `S` of places of a global
field and `m ≥ 1` there is a finite cyclic `M / K` with `m ∣ [M_w : K_v]` for every finite `v ∈ S`
and `w ∣ v`, in which every real place of `S` becomes complex. (NSW (8.1.9) and its proof.)

Number fields: `NumberField.exists_isCyclic_forall_dvd_localDegree`, a compositum of cyclic
subextensions of `ℓ`-power degree of the cyclotomic fields `K(ζ_{ℓ^{k+1}})`, `ℓ ∣ 2m`. Function
fields of characteristic `p`: `FunctionField.exists_isCyclic_forall_dvd_localDegree`, a
constant-field extension. -/
-- blueprint: thm:cyclotomic-local-degrees
theorem exists_isCyclic_forall_dvd_localDegree [IsGlobalField K] (S : Finset (Place K)) (m : ℕ)
    (hm : 0 < m) :
    ∃ M : IntermediateField K (SeparableClosure K), ∃ _ : FiniteDimensional K M,
      IsGalois K M ∧ IsCyclic Gal(M/K) ∧
      (∀ v : FinitePlace K, Sum.inl v ∈ S →
        ∀ w : Place M, w.comap K = Sum.inl v → m ∣ w.localDegree K) ∧
      ∀ v : InfinitePlace K, Sum.inr v ∈ S → v.IsReal →
        ∀ w : InfinitePlace M, w.comap (algebraMap K M) = v → w.IsComplex := by
  obtain _ | ⟨p, _, _, _⟩ := IsGlobalField.out (K := K)
  · exact NumberField.exists_isCyclic_forall_dvd_localDegree K S m hm
  -- `K` has characteristic `p` through `𝔽_p(t) → K`
  have : CharP K p := charP_of_injective_algebraMap' (RatFunc (ZMod p)) p
  exact FunctionField.exists_isCyclic_forall_dvd_localDegree K p S m hm

variable {K} in
/-- At an infinite place `w` of `L` unramified over `K`, the local degree `[L_w : K_v]` is `1`:
Mathlib's `NumberField.InfinitePlace.IsUnramified.finrank_eq_one`, for the algebra
`K_v → L_w` of the places (`v = w|_K`). (NSW VIII §1: `[K_𝔓 : k_𝔭] = 1` at an archimedean `𝔓`
unless `𝔭` is real and `𝔓` complex.) -/
-- blueprint: thm:brauer-split-cyclic
theorem Place.localDegree_inr_eq_one_of_isUnramified {L : Type} [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] {w : InfinitePlace L} (h : w.IsUnramified K) :
    Place.localDegree K (.inr w : Place L) = 1 := by
  have : w.val.LiesOver (w.comap (algebraMap K L)).val := ⟨rfl⟩
  let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
  exact h.finrank_eq_one (w.comap (algebraMap K L))

variable {K} in
/-- At an infinite place `w` of `L` ramified over `K` (`w` complex over a real place), the local
degree `[L_w : K_v]` is `2`: Mathlib's `NumberField.InfinitePlace.IsRamified.finrank_eq_two`, for
the algebra `K_v → L_w` of the places (`v = w|_K`). (NSW VIII §1: `[K_𝔓 : k_𝔭] = 2` for `𝔭`
real and `𝔓` complex.) -/
-- blueprint: thm:brauer-split-cyclic
theorem Place.localDegree_inr_eq_two_of_isRamified {L : Type} [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] {w : InfinitePlace L} (h : w.IsRamified K) :
    Place.localDegree K (.inr w : Place L) = 2 := by
  have : w.val.LiesOver (w.comap (algebraMap K L)).val := ⟨rfl⟩
  let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
  exact h.finrank_eq_two (w.comap (algebraMap K L))

/-- **The diagonal embedding commutes with the change-of-layer maps**: for compatible towers
`K ⊆ M ⊆ N` and `K ⊆ L ⊆ N` with `M / K` normal, the map
`Hⁿ(Gal(M/K), Mˣ) → Hⁿ(Gal(M/K), J_M)` of the diagonal embedding `Mˣ → J_M`
(`IdeleClassGroup.shortComplex`) followed by `Hⁿ(Gal(M/K), J_M) → Hⁿ(Gal(N/L), J_N)`
(`IdeleGroup.galoisMap`) is local-cft's `Hⁿ(Gal(M/K), Mˣ) → Hⁿ(Gal(N/L), Nˣ)`
(`groupCohomology.galoisUnitsMap`) followed by the map of `Nˣ → J_N`. Both composites are
`groupCohomology.map`s along the restriction `Gal(N/L) → Gal(M/K)` (`groupCohomology.map_comp`),
and `ι_N(x) = ι_M(x)` in `J_N` for `x ∈ Mˣ` (`IdeleGroup.map_unitEmbedding`). For `L = K` and
`M = N` these are inflation and restriction. (NSW VIII §1: inflation and restriction are
compatible with `Kˣ ⊆ I_K`; used in the proof of (8.1.14).) -/
-- blueprint: thm:brauer-split-cyclic
theorem IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_galoisMap
    (L M N : Type) [Field L] [Field M] [Field N] [Algebra K L] [Algebra K M] [Algebra K N]
    [Algebra L N] [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N] [Normal K M]
    [IsGlobalField M] [IsGlobalField N] [FiniteDimensional M N] (n : ℕ) :
    (groupCohomology.functor ℤ Gal(M/K) n).map (IdeleClassGroup.shortComplex K M).f ≫
        IdeleGroup.galoisMap K L M N n =
      groupCohomology.galoisUnitsMap K L M N n ≫
        (groupCohomology.functor ℤ Gal(N/L) n).map (IdeleClassGroup.shortComplex L N).f := by
  refine ((groupCohomology.map_comp _ _ _ _ n).symm.trans ?_).trans
    (groupCohomology.map_comp _ _ _ _ n)
  refine groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl) ?_ n
  -- `ι_N(x) = ι_M(x)` in `J_N` for `x ∈ Mˣ`
  exact LinearMap.ext fun x ↦ congrArg Additive.ofMul
    (IdeleGroup.map_unitEmbedding M N (Additive.toMul x))

/-- The diagonal embedding commutes with the change-of-layer maps, on elements: the elementwise
form of `IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_galoisMap`. (NSW VIII §1;
used in the proof of (8.1.14).) -/
-- blueprint: thm:brauer-split-cyclic
theorem IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_galoisMap_apply
    (L M N : Type) [Field L] [Field M] [Field N] [Algebra K L] [Algebra K M] [Algebra K N]
    [Algebra L N] [Algebra M N] [IsScalarTower K L N] [IsScalarTower K M N] [Normal K M]
    [IsGlobalField M] [IsGlobalField N] [FiniteDimensional M N] (n : ℕ)
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K M) n) :
    (IdeleGroup.galoisMap K L M N n).hom
        (((groupCohomology.functor ℤ Gal(M/K) n).map (IdeleClassGroup.shortComplex K M).f).hom x) =
      ((groupCohomology.functor ℤ Gal(N/L) n).map (IdeleClassGroup.shortComplex L N).f).hom
        ((groupCohomology.galoisUnitsMap K L M N n).hom x) :=
  congrArg (fun f ↦ f.hom x)
    (IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_galoisMap K L M N n)

/-- **Splitting by an extension with large local degrees**: let `L / K`, `M / K` and `N / K` be
finite extensions of global fields with `L, M ⊆ N`, `L / K` and `N / K` Galois and `M / K`
normal, and `x ∈ H²(Gal(L/K), Lˣ)`. If `[L_w : K_v] ∣ [M_u : K_v]` at every place `u` of `M` over
a place `v` of `K` with `x_v ≠ 0` (`w ∣ v` the chosen place of `L`), then the inflation of `x` to
`N` is the inflation of a class of `H²(Gal(M/K), Mˣ)`.

By inflation–restriction (local-cft's `groupCohomology.range_galoisUnitsMap_two_eq_ker`, from
`H¹(Gal(N/M), Nˣ) = 0`) it suffices that the restriction `z` of the inflation of `x` to `Gal(N/M)`
vanishes, and by the Hasse principle for `N / M` (`groupCohomologyTwo_units_injective_localization`)
that the local components of `z` do. The image of `z` in `H²(Gal(N/M), J_N)` is the restriction of
the inflation of the image `c` of `x` in `H²(G, J_L)`
(`IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_galoisMap_apply`), so its local
component at `u` is the local restriction of the local inflation of `c_v`
(`IdeleGroup.localComponent_res`, `IdeleGroup.localComponent_inf`, at `w' ∣ u` and `w'|_L`). Its
invariant is `[M_u : K_v] • inv_v(x_v)` (`Place.inv_res`, `Place.inv_inf`, and the independence of
the place over `v`, `IdeleGroup.inv_localComponent_eq`), which vanishes: `inv_v(x_v)` lies in
`(1/[L_w : K_v])ℤ/ℤ`. (NSW (8.1.14)(i), proof: the local invariants of the restriction are
`[M_u : K_v] inv_v(x)`.) -/
-- blueprint: thm:brauer-split-cyclic
theorem galoisUnitsMap_mem_range_of_localDegree_dvd (L M N : Type) [Field L] [Field M] [Field N]
    [Algebra K L] [Algebra K M] [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N]
    [IsScalarTower K M N] [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] [FiniteDimensional K M] [Normal K M] [FiniteDimensional K N] [IsGalois K N]
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2)
    (h : ∀ u : Place M, (IdeleGroup.localComponent K L (u.comap K) (Place.over L (u.comap K))).hom
        (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom x) ≠
          0 → (Place.over L (u.comap K)).localDegree K ∣ u.localDegree K) :
    (groupCohomology.galoisUnitsMap K K L N 2).hom x ∈
      LinearMap.range (groupCohomology.galoisUnitsMap K K M N 2).hom := by
  have : IsGlobalField M := IsGlobalField.of_finiteDimensional K M
  have : IsGlobalField N := IsGlobalField.of_finiteDimensional K N
  have : FiniteDimensional M N := FiniteDimensional.right K M N
  have : IsGalois M N := IsGalois.tower_top_of_isGalois K M N
  have : FiniteDimensional L N := FiniteDimensional.right K L N
  -- by inflation–restriction, it suffices that the restriction to `Gal(N/M)` vanishes
  refine (groupCohomology.range_galoisUnitsMap_two_eq_ker K M N).ge ?_
  rw [LinearMap.mem_ker]
  -- by the Hasse principle for `N / M`, it suffices that its local components vanish
  refine groupCohomologyTwo_units_injective_localization M N (funext fun u ↦ ?_)
  -- the local components of `0` vanish
  have hz : ((groupCohomology.functor ℤ Gal(N/M) 2).map
      (IdeleClassGroup.shortComplex M N).f).hom 0 = 0 := LinearMap.map_zero _
  refine Eq.trans ?_ ((congrArg (IdeleGroup.localComponent M N u (Place.over N u)).hom hz).trans
    (LinearMap.map_zero _)).symm
  -- the image in `H²(Gal(N/M), J_N)` is the restriction of the inflation of `c`
  have h₁ := (IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_galoisMap_apply
    K M N N 2 ((groupCohomology.galoisUnitsMap K K L N 2).hom x)).symm.trans
    (congrArg (IdeleGroup.galoisMap K M N N 2).hom
      (IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_galoisMap_apply
        K K L N 2 x)).symm
  -- the places `w' = over N u` and `w'|_L` lie over `v = u|_K`
  have : (Place.over N u).LiesOver (u.comap K) :=
    ⟨(Place.comap_comap (Place.over N u)).symm.trans
      (congrArg (Place.comap K) Place.LiesOver.comap_eq)⟩
  have : ((Place.over N u).comap L).LiesOver (u.comap K) :=
    ⟨(Place.comap_comap (Place.over N u)).trans Place.LiesOver.comap_eq⟩
  -- the local component at `u` is the local restriction of the local inflation of `c_v`
  have h₂ := (congrArg (IdeleGroup.localComponent M N u (Place.over N u)).hom h₁).trans
    ((IdeleGroup.localComponent_res K N (u.comap K) u (Place.over N u) _).trans
      (congrArg _ (IdeleGroup.localComponent_inf K L (u.comap K) ((Place.over N u).comap L)
        (Place.over N u) _)))
  refine h₂.trans ((Place.inv u (Place.over N u)).map_eq_zero_iff.1 (ZeroMemClass.coe_eq_zero.1 ?_))
  -- its invariant is `[M_u : K_v] • inv_v(x_v)`
  refine (Place.inv_res (u.comap K) u (Place.over N u) _).trans ?_
  refine (congrArg (Module.finrank (u.comap K).completion u.completion • ·)
    ((Place.inv_inf (u.comap K) ((Place.over N u).comap L) (Place.over N u) _).trans
      (IdeleGroup.inv_localComponent_eq (u.comap K) (Place.over L (u.comap K))
        ((Place.over N u).comap L) _))).trans ?_
  by_cases hx : (IdeleGroup.localComponent K L (u.comap K) (Place.over L (u.comap K))).hom
      (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom x) =
        0
  · rw [hx, map_zero, ZeroMemClass.coe_zero, smul_zero]
  -- `inv_v(x_v) ∈ (1/[L_w : K_v])ℤ/ℤ` is killed by `[M_u : K_v]`, a multiple of `[L_w : K_v]`
  have hd := h u hx
  rw [Place.localDegree_eq_finrank _ (u.comap K), Place.localDegree_eq_finrank u (u.comap K),
    ← ClassFieldTheory.addOrderOf_cyclicGen Module.finrank_pos.ne'] at hd
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (Place.inv (u.comap K)
    (Place.over L (u.comap K)) ((IdeleGroup.localComponent K L (u.comap K)
      (Place.over L (u.comap K))).hom (((groupCohomology.functor ℤ Gal(L/K) 2).map
        (IdeleClassGroup.shortComplex K L).f).hom x))).property
  rw [← hk, smul_comm, addOrderOf_dvd_iff_nsmul_eq_zero.1 hd, zsmul_zero]

/-- **Brauer classes are split by cyclic extensions**: every `x ∈ H²(Gal(L/K), Lˣ)` becomes, after
inflation to a common finite Galois extension `N`, the inflation of a class of
`H²(Gal(M/K), Mˣ)` for some finite cyclic `M / K`. (NSW (8.1.14)(i).)

NSW's proof: the local components `x_v` vanish outside a finite set `S` of places
(`IdeleGroup.finite_setOf_localComponent_ne_zero`), and `M` is the cyclic extension of
`exists_isCyclic_forall_dvd_localDegree` for `S` and `m = [L : K]`. At a place `u` of `M` over
`v ∈ S` (`w ∣ v` the chosen place of `L`), `[L_w : K_v] ∣ [M_u : K_v]`: at finite `v`,
`[L_w : K_v] ∣ [L : K] ∣ [M_u : K_v]` (`Place.finrank_completion_dvd_finrank`); at infinite `v`,
`x_v ≠ 0` forces `[L_w : K_v] = 2` (`Place.two_le_finrank_completion_of_ne_zero`), so `w` is
ramified, `v` is real, `u` is complex and `[M_u : K_v] = 2`
(`Place.localDegree_inr_eq_two_of_isRamified`). `N = LM` is the compositum inside `Kˢᵉᵖ`, `L`
embedded by `IsSepClosed.lift`, and `galoisUnitsMap_mem_range_of_localDegree_dvd` (the Hasse
principle for `N / M` and inflation–restriction) concludes. -/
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
          (groupCohomology.galoisUnitsMap K K M N 2).hom y := by
  -- the finite set `S` of places `v` with `x_v ≠ 0`
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place K), ∀ v, v ∈ S ↔
      (IdeleGroup.localComponent K L v (Place.over L v)).hom
        (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom x) ≠
        0 :=
    ⟨_, fun v ↦ (IdeleGroup.finite_setOf_localComponent_ne_zero K L _).mem_toFinset⟩
  -- a cyclic `M / K` with `[L : K] ∣ [M_u : K_v]` at the finite `v ∈ S`, in which the real
  -- places of `S` become complex
  obtain ⟨M, hMfd, hMgal, hMcyc, hfin, hinf⟩ :=
    exists_isCyclic_forall_dvd_localDegree K S (Module.finrank K L) Module.finrank_pos
  -- at every place `u` of `M` over some `v ∈ S`, `[L_w : K_v] ∣ [M_u : K_v]`
  have hdiv (u : Place M) (hu : u.comap K ∈ S) :
      (Place.over L (u.comap K)).localDegree K ∣ u.localDegree K := by
    rcases u with u | u
    · -- finite places: `[L_w : K_v] ∣ [L : K] ∣ [M_u : K_v]`
      rw [Place.localDegree_eq_finrank (Place.over L _) (Place.comap K (.inl u : Place M))]
      exact (Place.finrank_completion_dvd_finrank _ _).trans (hfin _ hu (.inl u) rfl)
    · -- infinite places: `x_v ≠ 0` forces `[L_w : K_v] = 2`, so `v` is real and `u` complex
      have h2 : 2 ≤ (Place.over L (Place.comap K (.inr u : Place M))).localDegree K := by
        rw [Place.localDegree_eq_finrank _ (Place.comap K (.inr u : Place M))]
        exact Place.two_le_finrank_completion_of_ne_zero _ _ ((hS _).1 hu)
      obtain ⟨w, hw⟩ : ∃ w : InfinitePlace L,
          Place.over L (Place.comap K (.inr u : Place M)) = .inr w := by
        rcases hw : Place.over L (Place.comap K (.inr u : Place M)) with w | w
        · have h := (Place.liesOver_over (L := L) (Place.comap K (.inr u : Place M))).comap_eq
          rw [hw] at h
          exact (Sum.inl_ne_inr h).elim
        · exact ⟨w, rfl⟩
      have hwv : w.comap (algebraMap K L) = u.comap (algebraMap K M) := by
        have h := (Place.liesOver_over (L := L) (Place.comap K (.inr u : Place M))).comap_eq
        rw [hw] at h
        exact Sum.inr_injective h
      rw [hw] at h2 ⊢
      have hram : w.IsRamified K := (w.isUnramified_or_isRamified K).resolve_left fun h ↦ by
        rw [Place.localDegree_inr_eq_one_of_isUnramified h] at h2
        omega
      have hreal : (u.comap (algebraMap K M)).IsReal := hwv ▸ hram.isReal
      rw [Place.localDegree_inr_eq_two_of_isRamified hram,
        Place.localDegree_inr_eq_two_of_isRamified
          (InfinitePlace.isRamified_iff.2 ⟨hinf _ hu hreal u rfl, hreal⟩)]
  -- `L` inside `Kˢᵉᵖ` (`IsSepClosed.lift`) and the compositum `N = LM`
  obtain ⟨N, φ, hMN, hNfd, hNgal⟩ : ∃ (N : IntermediateField K (SeparableClosure K))
      (_ : L →ₐ[K] N), M ≤ N ∧ FiniteDimensional K N ∧ IsGalois K N := by
    let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
    let e : L ≃ₐ[K] ι.fieldRange := AlgEquiv.ofInjectiveField ι
    have : FiniteDimensional K ι.fieldRange := e.toLinearEquiv.finiteDimensional
    have : IsGalois K ι.fieldRange := IsGalois.of_algEquiv e
    exact ⟨ι.fieldRange ⊔ M, (IntermediateField.inclusion le_sup_left).comp e.toAlgHom,
      le_sup_right, inferInstance, inferInstance⟩
  let : Algebra L N := φ.toAlgebra
  have : IsScalarTower K L N := .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  let : Algebra M N := (IntermediateField.inclusion hMN).toAlgebra
  have : IsScalarTower K M N := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, hy⟩ := galoisUnitsMap_mem_range_of_localDegree_dvd K L M N x fun u hu ↦
    hdiv u ((hS _).2 hu)
  exact ⟨M, N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hMfd, hMgal, hMcyc, hNfd, hNgal, y, hy.symm⟩

end IsGlobalField
