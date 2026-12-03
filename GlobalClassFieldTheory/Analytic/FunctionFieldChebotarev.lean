/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Analytic.ConstantFieldChebotarev
public import GlobalClassFieldTheory.IdealTheoretic.HilbertClassField

import GlobalClassFieldTheory.FunctionField.ConstantFieldExtension

/-!
# Čebotarev's twisting argument for function fields

For a finite Galois extension `F / K` of global function fields of characteristic `p` containing
the `p ^ M` roots of `X ^ (p ^ M) - X`, the Frobenius elements of the places of `F` act on these
constants as powers of the `p`-Frobenius. An element `h ∈ Gal(F/K)` acting on them as a power of the
`p`-Frobenius and such that no nontrivial power of `h` fixes them is a Frobenius for a set of places
of density `1 / #Gal(F/K)` times the size of its conjugacy class: over the fixed field `E` of `h`,
`F / E` is a constant-field extension, where Čebotarev holds
(`IsGlobalField.FinitePlace.isBigO_mul_tsum_degree_modEq_sub`), and the places of `E` of residue
degree one over `K` with Frobenius `h` correspond to the places of `F` with Frobenius `h`
(Deuring's reduction). This is step (T) of the proof of
`FunctionField.hasDirichletDensity_frobenius_mem_conjClass`.

## Main definitions

None: this file only states theorems.

## Main statements

* `forall_pow_pow_eq_pow_pow_iff_modEq`: on the `p ^ M` roots of `X ^ (p ^ M) - X`,
  `x ^ p ^ a = x ^ p ^ b` for all `x` iff `a ≡ b (mod M)`.
* `IsGlobalField.FinitePlace.frobenius_apply_of_pow_pow_eq_self`: the Frobenius of a place acts on
  the constants as `x ↦ x ^ q_v`.
* `IsGlobalField.FinitePlace.inertiaDeg_eq_mul`, `IsGlobalField.FinitePlace.ramificationIdx_eq_mul`:
  `e` and `f` are multiplicative in towers.

## Implementation notes

This file formalises the node `thm:ff-twisting` of blueprint chapter `chap:analytic`, step (T) of
the proof of `thm:ff-chebotarev` (optional, research-level, sequenced last).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (9.1.3)
  (statement only; the twisting argument is Čebotarev's, with constant-field extensions in place of
  cyclotomic ones)

## Tags

Čebotarev density theorem, function field, Frobenius, Deuring reduction, twisting
-/

@[expose] public noncomputable section

open IsDedekindDomain Filter Topology Polynomial
open scoped Pointwise

section PowPowEqSelf

variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

omit [CharP F p] in
/-- **The constants of order `p ^ M`**: if `X ^ (p ^ M) - X` has `p ^ M` roots in a field of
characteristic `p`, then `x ^ p ^ a = x` for all of them iff `M ∣ a`. With `a = M t + r`,
`x ^ p ^ a = x ^ p ^ r` on the roots, and for `0 < r < M` the `p ^ M` roots would be roots of
`X ^ (p ^ r) - X`, of degree `p ^ r < p ^ M`. (Not in NSW; standard.) -/
-- blueprint: thm:ff-twisting
theorem forall_pow_pow_eq_self_iff_dvd {M : ℕ} (hM : 0 < M)
    (hR : Nat.card {x : F // x ^ p ^ M = x} = p ^ M) (a : ℕ) :
    (∀ x : F, x ^ p ^ M = x → x ^ p ^ a = x) ↔ M ∣ a := by
  have hp : p.Prime := Fact.out
  refine ⟨fun h ↦ ?_, fun h x hx ↦ pow_pow_eq_self_of_dvd hx h⟩
  have hr (x : F) (hx : x ^ p ^ M = x) : x ^ p ^ (a % M) = x := by
    have h2 : x ^ p ^ (M * (a / M)) = x := pow_pow_eq_self_of_dvd hx (dvd_mul_right _ _)
    have e : x ^ p ^ a = (x ^ p ^ (M * (a / M))) ^ p ^ (a % M) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    calc x ^ p ^ (a % M) = (x ^ p ^ (M * (a / M))) ^ p ^ (a % M) := by rw [h2]
      _ = x := e.symm.trans (h x hx)
  by_contra hdvd
  have hr0 : a % M ≠ 0 := fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
  have hlt : a % M < M := Nat.mod_lt _ hM
  have h1 : 1 < p ^ (a % M) := Nat.one_lt_pow hr0 hp.one_lt
  have hpoly : (X ^ p ^ (a % M) - X : F[X]) ≠ 0 := X_pow_sub_X_ne_zero h1
  have : Finite {x : F // x ^ p ^ M = x} :=
    Nat.finite_of_card_ne_zero (by rw [hR]; exact (pow_pos hp.pos M).ne')
  have : Fintype {x : F // x ^ p ^ M = x} := Fintype.ofFinite _
  set Z : Finset F := Finset.univ.map (Function.Embedding.subtype fun x : F ↦ x ^ p ^ M = x)
  have hZ : Z.card = p ^ M := by
    rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card, hR]
  have hsub : Z.val ⊆ (X ^ p ^ (a % M) - X : F[X]).roots := by
    intro x hx
    obtain ⟨⟨x, hxM⟩, -, rfl⟩ := Finset.mem_map.1 hx
    rw [mem_roots hpoly, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    exact hr x hxM
  have hcard := card_le_degree_of_subset_roots hsub
  rw [hZ, natDegree_X_pow_sub_X h1] at hcard
  exact absurd (Nat.pow_le_pow_iff_right hp.one_lt |>.1 hcard) (by omega)

/-- **Powers of the `p`-Frobenius on the constants of order `p ^ M`**: if `X ^ (p ^ M) - X` has
`p ^ M` roots in a field of characteristic `p`, then `x ^ p ^ a = x ^ p ^ b` for all of them iff
`a ≡ b (mod M)` (`forall_pow_pow_eq_self_iff_dvd`, the `p ^ b`-th power map being injective). (Not
in NSW; standard.) -/
-- blueprint: thm:ff-twisting
theorem forall_pow_pow_eq_pow_pow_iff_modEq {M : ℕ} (hM : 0 < M)
    (hR : Nat.card {x : F // x ^ p ^ M = x} = p ^ M) {a b : ℕ} :
    (∀ x : F, x ^ p ^ M = x → x ^ p ^ a = x ^ p ^ b) ↔ a ≡ b [MOD M] := by
  wlog hab : b ≤ a generalizing a b
  · rw [Nat.ModEq.comm, ← this (le_of_not_ge hab)]
    exact forall₂_congr fun x _ ↦ eq_comm
  have hinj := (iterateFrobenius F p b).injective
  have e (x : F) : x ^ p ^ a = (x ^ p ^ (a - b)) ^ p ^ b := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hab]
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hab, ← forall_pow_pow_eq_self_iff_dvd hM hR]
  refine forall₂_congr fun x _ ↦ ?_
  rw [e]
  exact ⟨fun h ↦ hinj (by simpa only [iterateFrobenius_def] using h),
    fun h ↦ by rw [h]⟩

end PowPowEqSelf

/-- **A linear congruence**: for `M > 0` and `gcd(M, k) ∣ c`, the solutions of `k d ≡ c (mod M)`
form one residue class modulo `M / gcd(M, k)`: cancel `g = gcd(M, k)`
(`Nat.ModEq.mul_left_cancel_iff'`) and invert `k / g` modulo the coprime `M / g`
(`Nat.exists_mul_mod_eq_of_coprime`,
`Nat.ModEq.cancel_left_of_coprime`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-twisting
theorem Nat.exists_forall_mul_modEq_iff {M k c : ℕ} (hM : 0 < M) (hgc : Nat.gcd M k ∣ c) :
    ∃ a : ℕ, ∀ d : ℕ, k * d ≡ c [MOD M] ↔ d ≡ a [MOD M / Nat.gcd M k] := by
  obtain ⟨M', hM'⟩ := Nat.gcd_dvd_left M k
  obtain ⟨k', hk'⟩ := Nat.gcd_dvd_right M k
  obtain ⟨c', hc'⟩ := hgc
  have hcop0 := Nat.coprime_div_gcd_div_gcd (m := M) (n := k) (Nat.gcd_pos_of_pos_left _ hM)
  set g := Nat.gcd M k
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hM
  have hM'0 : M' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hM'
    exact hM.ne' hM'
  have hMg : M / g = M' := by rw [hM', Nat.mul_div_cancel_left _ hg]
  have hkg : k / g = k' := by
    rw [hk', Nat.mul_div_cancel_left _ hg]
  have hcop : Nat.Coprime k' M' := by
    rw [hMg, hkg] at hcop0
    exact hcop0.symm
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_of_coprime c' hcop hM'0
  refine ⟨a, fun d ↦ ?_⟩
  rw [hMg]
  have e : k * d ≡ c [MOD M] ↔ k' * d ≡ c' [MOD M'] := by
    rw [hM', hk', hc', mul_assoc]
    exact Nat.ModEq.mul_left_cancel_iff' hg.ne'
  rw [e]
  have ha' : k' * a ≡ c' [MOD M'] := ha
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hcop) (h.trans ha'.symm)
  · intro h
    exact (Nat.ModEq.mul_left k' h).trans ha'

/-- `M ∣ k d ↔ M / gcd(M, k) ∣ d` (the case `c = 0` of `Nat.exists_forall_mul_modEq_iff`). (Not in
NSW; standard.) -/
-- blueprint: thm:ff-twisting
theorem Nat.dvd_mul_iff_div_gcd_dvd {M k : ℕ} (hM : 0 < M) (d : ℕ) :
    M ∣ k * d ↔ M / Nat.gcd M k ∣ d := by
  obtain ⟨a, ha⟩ := Nat.exists_forall_mul_modEq_iff (c := 0) (k := k) hM (dvd_zero _)
  have ha0 : 0 ≡ a [MOD M / Nat.gcd M k] := (ha 0).1 (by rw [mul_zero])
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd, ha d]
  exact ⟨fun h1 ↦ h1.trans ha0.symm, fun h1 ↦ h1.trans ha0⟩

/-- **Divisibility by a group order** (the order condition of the twisting argument): for
`G₀, k, J ≥ 1` and `c ≠ 0` with `ℓ ^ J ∤ c` for every prime `ℓ ∣ G₀`, `G₀` divides
`M / gcd(M, c)` for `M = k G₀ ^ J`: prime by prime,
`v_ℓ(G₀) + min(v_ℓ(M), v_ℓ(c)) ≤ v_ℓ(G₀) + J - 1 ≤ J v_ℓ(G₀) ≤ v_ℓ(M)`. (Not in NSW; standard.) -/
-- blueprint: thm:ff-twisting
theorem Nat.dvd_div_gcd_of_forall_not_pow_dvd {G₀ k J c : ℕ} (hG₀ : 0 < G₀) (hk : 0 < k)
    (hJ : 0 < J) (hc : c ≠ 0) (h : ∀ ℓ ∈ G₀.primeFactors, ¬ ℓ ^ J ∣ c) :
    G₀ ∣ k * G₀ ^ J / Nat.gcd (k * G₀ ^ J) c := by
  have hM : k * G₀ ^ J ≠ 0 := by positivity
  have hg : Nat.gcd (k * G₀ ^ J) c ≠ 0 := Nat.gcd_ne_zero_left hM
  refine Nat.dvd_div_of_mul_dvd ?_
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hg hG₀.ne') hM, Nat.factorization_mul hg hG₀.ne',
    Nat.factorization_gcd hM hc, Nat.factorization_mul hk.ne' (pow_ne_zero _ hG₀.ne'),
    Nat.factorization_pow, Finsupp.le_def]
  intro ℓ
  simp only [Finsupp.add_apply, Finsupp.inf_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hℓ : ℓ ∈ G₀.primeFactors
  · have hℓp := (Nat.mem_primeFactors.1 hℓ).1
    have h1 : c.factorization ℓ < J := by
      by_contra h2
      exact h ℓ hℓ ((hℓp.pow_dvd_iff_le_factorization hc).2 (not_lt.1 h2))
    have h2 : 1 ≤ G₀.factorization ℓ :=
      hℓp.factorization_pos_of_dvd hG₀.ne' (Nat.mem_primeFactors.1 hℓ).2.1
    have h3 := min_le_right (k.factorization ℓ + J * G₀.factorization ℓ) (c.factorization ℓ)
    obtain ⟨J', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
    nlinarith
  · have h0 : G₀.factorization ℓ = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hℓ
    rw [h0, add_zero]
    exact min_le_left _ _

/-- **The preimage of a subset under a surjective homomorphism of finite groups** has
`#Y · #ker` elements: `#ρ⁻¹(Y) · #G = #Y · #Γ` (the fibres are cosets of the kernel,
`MonoidHom.card_fiber_eq_of_mem_range`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-twisting
theorem MonoidHom.card_filter_mem_mul_card {Γ G : Type*} [Group Γ] [Group G] [Fintype Γ]
    [Fintype G] [DecidableEq G] (ρ : Γ →* G) (hρ : Function.Surjective ρ) (Y : Finset G) :
    (Finset.univ.filter fun g ↦ ρ g ∈ Y).card * Fintype.card G = Y.card * Fintype.card Γ := by
  have hfib (y : G) : (Finset.univ.filter fun g ↦ ρ g = y).card =
      (Finset.univ.filter fun g ↦ ρ g = 1).card :=
    MonoidHom.card_fiber_eq_of_mem_range ρ (hρ y) (hρ 1)
  have h1 : (Finset.univ.filter fun g ↦ ρ g ∈ Y).card =
      Y.card * (Finset.univ.filter fun g ↦ ρ g = 1).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ρ) (s := Finset.univ.filter fun g ↦ ρ g ∈ Y)
      (t := Y) fun g hg ↦ Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).2]
    rw [Finset.sum_congr rfl fun y hy ↦ ?_, Finset.sum_const, smul_eq_mul]
    rw [← hfib y, Finset.filter_filter]
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hy, h⟩⟩
  have h2 : Fintype.card Γ = Fintype.card G * (Finset.univ.filter fun g ↦ ρ g = 1).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := ρ) (s := Finset.univ)
      (t := Finset.univ) fun g _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)]
    rw [Finset.sum_congr rfl fun y _ ↦ hfib y, Finset.sum_const, smul_eq_mul, Finset.card_univ]
  rw [h1, h2]
  ring

namespace IsGlobalField.FinitePlace

variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]

/-- **The Frobenius on the constants**: at a finite place `w` of a finite Galois extension `L / K`
of global fields of characteristic `p`, over a place `v` unramified in `L`, `Frob_w x = x ^ q_v`
for every root `x` of `X ^ (p ^ M) - X` in `L`. The difference `d = Frob_w x - x ^ q_v` lies in
`𝔪_w` (`isArithFrobAt_frobenius`) and is again a root of `X ^ (p ^ M) - X`, so `d = 0` or `d` is a
unit. (The form of `FunctionField.frobenius_apply_of_pow_eq_self` for any extension; standard.) -/
-- blueprint: thm:ff-twisting
theorem frobenius_apply_of_pow_pow_eq_self [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] (p : ℕ) [Fact p.Prime] [CharP L p] (w : FinitePlace L)
    (hw : (w.comap K).IsUnramifiedIn L) {M : ℕ} (hM : 0 < M) {x : L} (hx : x ^ p ^ M = x) :
    frobenius K w x = x ^ Nat.card (IsLocalRing.ResidueField (w.comap K).val) := by
  have hp : p.Prime := Fact.out
  have hN : 1 < p ^ M := Nat.one_lt_pow hM.ne' hp.one_lt
  set q := Nat.card (IsLocalRing.ResidueField (w.comap K).val)
  have hxw : x ∈ w.val :=
    w.val.mem_of_isIntegral (S := ℤ) (fun n ↦ by simp) (isIntegral_of_pow_eq_self hN hx)
  have h := isArithFrobAt_frobenius K w hw x hxw
  set d := frobenius K w x - x ^ q
  have hd : d ^ p ^ M = d := by
    rw [sub_pow_expChar_pow, ← map_pow, hx, ← pow_mul, mul_comm, pow_mul, hx]
  by_contra hne
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have h1 : d ^ (p ^ M - 1) = 1 := by
    refine mul_right_cancel₀ hd0 ?_
    rw [← pow_succ, Nat.sub_add_cancel hN.le, hd, one_mul]
  have h2 := congrArg w.val.valuation h1
  rw [map_pow, map_one] at h2
  exact (pow_lt_one₀ zero_le h (by omega)).ne h2

/-- `q_v ≥ 2` at a finite place of a global field. -/
-- blueprint: thm:ff-twisting
theorem two_le_natCard_residueField [IsGlobalField K] (v : FinitePlace K) :
    2 ≤ Nat.card (IsLocalRing.ResidueField v.val) := by
  have := v.finite_residueField
  exact Finite.one_lt_card

variable {E : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]

/-- **The residue degree is multiplicative in towers**: `f(w|v) = f(w|u) f(u|v)` for
`K ⊆ E ⊆ L`, `u = w|_E`, `v = w|_K`, read off `q_w = q_u ^ f(w|u) = q_v ^ f(w|v)`
(`natCard_residueField_eq_pow_inertiaDeg`, `q_v ≥ 2`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-twisting
theorem inertiaDeg_eq_mul [IsGlobalField K] [FiniteDimensional K E] [FiniteDimensional E L]
    [FiniteDimensional K L] (w : FinitePlace L) :
    w.inertiaDeg K = w.inertiaDeg E * (w.comap E).inertiaDeg K := by
  have := IsGlobalField.of_finiteDimensional K E
  have hK := natCard_residueField_eq_pow_inertiaDeg K w
  have hE := natCard_residueField_eq_pow_inertiaDeg E w
  have hu := natCard_residueField_eq_pow_inertiaDeg K (w.comap E)
  rw [comap_comap] at hu
  rw [hE, hu, ← pow_mul] at hK
  exact (Nat.pow_right_injective (two_le_natCard_residueField K (w.comap K))).eq_iff.1
    hK.symm |>.trans (mul_comm _ _)

/-- The residue degree of a finite place over a global field is positive (`q_w ≥ 2`). -/
-- blueprint: thm:ff-twisting
theorem inertiaDeg_pos [IsGlobalField K] [FiniteDimensional K L] (w : FinitePlace L) :
    0 < w.inertiaDeg K := by
  have := IsGlobalField.of_finiteDimensional K L
  have h := natCard_residueField_eq_pow_inertiaDeg K w
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [h0, pow_zero] at h
  have h2 := two_le_natCard_residueField L w
  omega

/-- **The ramification index is multiplicative in towers**: `e(w|v) = e(w|u) e(u|v)`, from
`e f = [L_w : K_v]` (`ramificationIdx_mul_inertiaDeg`), the tower law for local degrees
(`Place.localDegree_mul_localDegree`) and `inertiaDeg_eq_mul`. (Not in NSW; standard.) -/
-- blueprint: thm:ff-twisting
theorem ramificationIdx_eq_mul [IsGlobalField K] [FiniteDimensional K E] [FiniteDimensional E L]
    [FiniteDimensional K L] (w : FinitePlace L) :
    w.ramificationIdx K = w.ramificationIdx E * (w.comap E).ramificationIdx K := by
  have := IsGlobalField.of_finiteDimensional K E
  have hK := ramificationIdx_mul_inertiaDeg K w
  have hE := ramificationIdx_mul_inertiaDeg E w
  have hu := ramificationIdx_mul_inertiaDeg K (w.comap E)
  have hloc := Place.localDegree_mul_localDegree (K := K) (M := E) (Sum.inl w : Place L)
  have hf := inertiaDeg_eq_mul K (E := E) w
  have hf0 := inertiaDeg_pos K w
  have e : Place.localDegree K (Sum.inl w : Place L) =
      Module.finrank (w.comap K).completion w.completion := rfl
  have e' : Place.localDegree E (Sum.inl w : Place L) =
      Module.finrank (w.comap E).completion w.completion := rfl
  have e'' : Place.localDegree K (Place.comap E (Sum.inl w : Place L)) =
      Module.finrank ((w.comap E).comap K).completion (w.comap E).completion := rfl
  rw [e, e', e'', ← hK, ← hE, ← hu, hf] at hloc
  refine Nat.eq_of_mul_eq_mul_right hf0 ?_
  rw [hf, ← hloc]
  ring

/-- **Places over an unramified place are unramified in a tower**: if `v` is unramified in `L`,
then for every place `w ∣ v` of `L` the place `u = w|_E` is unramified in `L` and over `v`
(`ramificationIdx_eq_mul`). (Not in NSW; standard.) -/
-- blueprint: thm:ff-twisting
theorem isUnramifiedIn_comap_of_isUnramifiedIn [IsGlobalField K] [FiniteDimensional K E]
    [FiniteDimensional E L] [FiniteDimensional K L] (w : FinitePlace L)
    (hv : (w.comap K).IsUnramifiedIn L) :
    (w.comap E).IsUnramifiedIn L ∧ (w.comap E).ramificationIdx K = 1 := by
  refine ⟨fun w' hw' ↦ ?_, ?_⟩
  · have h1 : w'.comap K = w.comap K := by
      rw [← comap_comap K (M := E) w', hw', comap_comap]
    have h := ramificationIdx_eq_mul K (E := E) w'
    rw [hv w' h1] at h
    exact Nat.eq_one_of_mul_eq_one_right h.symm
  · have h := ramificationIdx_eq_mul K (E := E) w
    rw [hv w rfl] at h
    exact Nat.eq_one_of_mul_eq_one_left h.symm

/-- **The fibre over an unramified place of a Galois extension**: for `F / E` finite Galois and a
place `u` of `E` unramified in `F`, all places `W ∣ u` have the same residue degree `f`, and the
fibre has `[F : E] / f` places of norm `q_u ^ f`: `f ∑_{W ∣ u} q_W^{-s} = [F : E] (q_u^{-s}) ^ f`.
The places over `u` are conjugate with the same local degree
(`finrank_completion_eq_of_isGalois`), which is `e f = f`; the local degrees add up to `[F : E]`
(`sum_finrank_completion_eq`), and `q_W = q_u ^ f` (`natCard_residueField_eq_pow_inertiaDeg`).
(NSW VIII §1; standard.) -/
-- blueprint: thm:ff-twisting
theorem inertiaDeg_mul_sum_rpow_neg_comap_eq [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (v : FinitePlace K) (hv : v.IsUnramifiedIn L) (w : FinitePlace L)
    (hw : w.comap K = v) (s : ℝ) :
    (w.inertiaDeg K : ℝ) * ∑ w' ∈ (finite_comap_eq (L := L) v).toFinset,
        (Nat.card (IsLocalRing.ResidueField w'.val) : ℝ) ^ (-s) =
      Module.finrank K L *
        ((Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)) ^ w.inertiaDeg K := by
  set T := (finite_comap_eq (L := L) v).toFinset
  have hT (w') (hw' : w' ∈ T) : w'.comap K = v := by simpa [T] using hw'
  -- every `w' ∣ v` has local degree `f = f(w|v)`
  have hloc (w') (hw' : w' ∈ T) :
      Module.finrank (w'.comap K).completion w'.completion = w.inertiaDeg K := by
    have : w'.LiesOver v := ⟨congrArg Subtype.val (hT w' hw')⟩
    have : w.LiesOver v := ⟨congrArg Subtype.val hw⟩
    have h1 := finrank_completion_eq_of_isGalois v w' w
    rw [← finrank_comap_completion w', ← finrank_comap_completion w,
      ← ramificationIdx_mul_inertiaDeg, ← ramificationIdx_mul_inertiaDeg, hv w hw,
      hv w' (hT w' hw'), one_mul, one_mul] at h1
    rw [← ramificationIdx_mul_inertiaDeg, hv w' (hT w' hw'), one_mul]
    exact h1
  have hres (w') (hw' : w' ∈ T) : Nat.card (IsLocalRing.ResidueField w'.val) =
      Nat.card (IsLocalRing.ResidueField v.val) ^ w.inertiaDeg K := by
    rw [natCard_residueField_eq_pow_inertiaDeg K w', hT w' hw']
    congr 1
    rw [← hloc w' hw', ← ramificationIdx_mul_inertiaDeg, hv w' (hT w' hw'), one_mul]
  have hcard : T.card * w.inertiaDeg K = Module.finrank K L := by
    rw [← sum_finrank_completion_eq v, Finset.sum_congr rfl hloc, Finset.sum_const, smul_eq_mul]
  have hqv : (0 : ℝ) ≤ (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) := Nat.cast_nonneg _
  rw [Finset.sum_congr rfl fun w' hw' ↦ by rw [hres w' hw', Nat.cast_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hqv, mul_comm, Real.rpow_mul hqv, Real.rpow_natCast], Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc, mul_comm (w.inertiaDeg K : ℝ), ← Nat.cast_mul, hcard]

end IsGlobalField.FinitePlace

namespace FunctionField

open IsGlobalField

variable {K : Type} [Field K] [IsGlobalField K]

/-- **The completely split places of a Galois extension of function fields**: for `L / K` finite
Galois, `[L : K] ∑_{v ∈ cs(L/K)} q_v^{-s} - ∑_w q_w^{-s}` is bounded as `s → 1⁺`, the second sum
over the finite places of `L`. Summed fibre by fibre (`FinitePlace.hasSum_sum_comap`), the fibre
over a completely split `v` has `[L : K]` places of norm `q_v`, the fibre over another unramified
`v` has at most `[L : K]` places of norm at least `q_v ^ 2`
(`FinitePlace.inertiaDeg_mul_sum_rpow_neg_comap_eq`), and finitely many places ramify
(`FinitePlace.finite_setOf_not_isUnramifiedIn`). (NSW, the relation
`δ_Ω(S) = δ_k(S ∩ cs(Ω|k)) [Ω : k]` printed after (9.1.3), for `S` the set of all places; the
function-field form of `NumberField.hasDirichletDensity_splitsCompletely`.) -/
-- blueprint: thm:ff-twisting
theorem isBigO_finrank_mul_tsum_splits_sub (p : ℕ) [Fact p.Prime] [CharP K p] (L : Type)
    [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    (fun s : ℝ ↦ (Module.finrank K L : ℝ) * ∑' v : {v : FinitePlace K | v.IsUnramifiedIn L ∧
        ∀ w : FinitePlace L, w.comap K = v → w.inertiaDeg K = 1},
        (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) -
      ∑' w : FinitePlace L, (Nat.card (IsLocalRing.ResidueField w.val) : ℝ) ^ (-s)) =O[𝓝[>] 1]
      (fun _ ↦ (1 : ℝ)) := by
  have := IsGlobalField.of_finiteDimensional K L
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  set n : ℝ := (Module.finrank K L : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  set cs : Set (FinitePlace K) := {v : FinitePlace K | v.IsUnramifiedIn L ∧
    ∀ w : FinitePlace L, w.comap K = v → w.inertiaDeg K = 1}
  have hram : {v : FinitePlace K | ¬ v.IsUnramifiedIn L}.Finite :=
    FinitePlace.finite_setOf_not_isUnramifiedIn K
  set R : Set (FinitePlace K) := {v : FinitePlace K | ¬ v.IsUnramifiedIn L}
  have hRs : Summable fun v : FinitePlace K ↦ R.indicator (fun _ ↦ n) v :=
    summable_of_ne_finset_zero (s := hram.toFinset) fun v hv ↦ by
      rw [Set.Finite.mem_toFinset] at hv
      exact Set.indicator_of_notMem hv _
  have hs2 := summable_natCard_residueField_rpow_neg (K := K) p (s := 2) one_lt_two
  refine Asymptotics.IsBigO.of_bound (n * ∑' v : FinitePlace K,
    (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-(2 : ℝ)) +
      ∑' v : FinitePlace K, R.indicator (fun _ ↦ n) v) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs1 : 1 < s)
  rw [norm_one, mul_one, Real.norm_eq_abs]
  have hqv (v : FinitePlace K) : (1 : ℝ) ≤ Nat.card (IsLocalRing.ResidueField v.val) := by
    exact_mod_cast (FinitePlace.natCard_residueField_pos (K := K) v)
  have hq1 (v : FinitePlace K) : (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hqv v) (by linarith)
  set g : FinitePlace K → ℝ := fun v ↦ (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)
  have hg := summable_natCard_residueField_rpow_neg (K := K) p hs1
  have hg2 : Summable fun v : FinitePlace K ↦
      (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-(2 * s)) :=
    summable_natCard_residueField_rpow_neg (K := K) p (by linarith)
  -- the fibre sums `a v` and the split part `b v`
  have hw := summable_natCard_residueField_rpow_neg (K := L) p hs1
  have hfib := FinitePlace.hasSum_sum_comap (K := K) hw.hasSum
  set a : FinitePlace K → ℝ := fun v ↦ ∑ w ∈ (FinitePlace.finite_comap_eq (L := L) v).toFinset,
    (Nat.card (IsLocalRing.ResidueField w.val) : ℝ) ^ (-s)
  set b : FinitePlace K → ℝ := fun v ↦ cs.indicator (fun v ↦ n * g v) v
  have hb : Summable b := (hg.mul_left n).indicator _
  have hbS : n * ∑' v : cs, (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) =
      ∑' v, b v := by
    rw [← tsum_mul_left, tsum_subtype cs (fun v ↦ n * g v)]
  -- `|a v - b v| ≤ n q_v^{-2s} + n [v ramified]`
  have hab (v : FinitePlace K) :
      |a v - b v| ≤ n * (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-(2 * s)) +
        R.indicator (fun _ ↦ n) v := by
    have ha0 : 0 ≤ a v := Finset.sum_nonneg fun w _ ↦ by positivity
    have h2 : (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-(2 * s)) = g v ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    by_cases hv : v.IsUnramifiedIn L
    · have hR0 : R.indicator (fun _ ↦ n) v = 0 := Set.indicator_of_notMem (not_not.2 hv) _
      obtain ⟨w, hwv⟩ := FinitePlace.exists_comap_eq (L := L) v
      have hfibv := FinitePlace.inertiaDeg_mul_sum_rpow_neg_comap_eq K v hv w hwv s
      have hf0 := FinitePlace.inertiaDeg_pos K w
      by_cases hcs : v ∈ cs
      · -- completely split: `a v = n q_v^{-s} = b v`
        have hf1 := hcs.2 w hwv
        rw [hf1, Nat.cast_one, one_mul, pow_one] at hfibv
        have : a v = b v := by
          simp only [a, b, Set.indicator_of_mem hcs]
          exact hfibv
        rw [this, sub_self, abs_zero, hR0, add_zero]
        positivity
      · -- not split: `f ≥ 2`, `a v ≤ n q_v^{-2s}`, `b v = 0`
        have hb0 : b v = 0 := Set.indicator_of_notMem hcs _
        have hf2 : 2 ≤ w.inertiaDeg K := by
          by_contra hlt
          have hf1 : w.inertiaDeg K = 1 := by omega
          refine hcs ⟨hv, fun w' hw' ↦ ?_⟩
          -- all places over `v` have the same residue degree
          have h' := FinitePlace.inertiaDeg_mul_sum_rpow_neg_comap_eq K v hv w' hw' 0
          have h'' := FinitePlace.inertiaDeg_mul_sum_rpow_neg_comap_eq K v hv w hwv 0
          simp only [neg_zero, Real.rpow_zero, one_pow, mul_one] at h' h''
          rw [hf1, Nat.cast_one, one_mul] at h''
          rw [h''] at h'
          have hn0 : (0 : ℝ) < Module.finrank K L := by exact_mod_cast Module.finrank_pos
          have := (mul_eq_right₀ hn0.ne').1 h'
          exact_mod_cast this
        rw [hb0, sub_zero, abs_of_nonneg ha0, hR0, add_zero, h2]
        have hgv0 : 0 ≤ g v := by positivity
        have hgv1 : g v ≤ 1 := hq1 v
        have hf : (1 : ℝ) ≤ w.inertiaDeg K := by exact_mod_cast hf0
        have hpow : g v ^ w.inertiaDeg K ≤ g v ^ 2 := pow_le_pow_of_le_one hgv0 hgv1 hf2
        have : (w.inertiaDeg K : ℝ) * a v ≤ (w.inertiaDeg K : ℝ) * (n * g v ^ 2) := by
          rw [hfibv]
          calc n * g v ^ w.inertiaDeg K ≤ n * g v ^ 2 := mul_le_mul_of_nonneg_left hpow hn
            _ ≤ (w.inertiaDeg K : ℝ) * (n * g v ^ 2) :=
              le_mul_of_one_le_left (by positivity) hf
        exact le_of_mul_le_mul_left this (by linarith)
    · -- ramified: `a v ≤ #fibre ≤ n`, `b v = 0`
      have hb0 : b v = 0 := Set.indicator_of_notMem
        (fun h ↦ hv (show v.IsUnramifiedIn L ∧ _ from h).1) _
      rw [hb0, sub_zero, abs_of_nonneg ha0, Set.indicator_of_mem (show v ∈ R from hv)]
      have hcard := FinitePlace.card_toFinset_comap_le (L := L) v
      have : a v ≤ n := by
        calc a v ≤ ∑ w ∈ (FinitePlace.finite_comap_eq (L := L) v).toFinset, (1 : ℝ) :=
              Finset.sum_le_sum fun w _ ↦ Real.rpow_le_one_of_one_le_of_nonpos
                (by exact_mod_cast FinitePlace.natCard_residueField_pos (K := L) w) (by linarith)
          _ ≤ n := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            simp only [n]
            exact_mod_cast hcard
      have : 0 ≤ n * (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-(2 * s)) := by positivity
      linarith
  have hc : Summable fun v : FinitePlace K ↦
      n * (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-(2 * s)) +
        R.indicator (fun _ ↦ n) v := (hg2.mul_left n).add hRs
  have hd : Summable fun v ↦ ‖a v - b v‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun v ↦ (Real.norm_eq_abs _).trans_le (hab v)) hc
  rw [hbS, ← hfib.tsum_eq, abs_sub_comm, ← hfib.summable.tsum_sub hb, ← Real.norm_eq_abs]
  calc ‖∑' v, (a v - b v)‖ ≤ ∑' v, ‖a v - b v‖ := norm_tsum_le_tsum_norm hd
    _ ≤ ∑' v, (n * (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-(2 * s)) +
          R.indicator (fun _ ↦ n) v) :=
        hd.tsum_le_tsum (fun v ↦ (Real.norm_eq_abs _).trans_le (hab v)) hc
    _ = n * ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-(2 * s)) +
          ∑' v : FinitePlace K, R.indicator (fun _ ↦ n) v := by
        rw [(hg2.mul_left n).tsum_add hRs, tsum_mul_left]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (hg2.tsum_le_tsum
          (fun v ↦ Real.rpow_le_rpow_of_exponent_le (hqv v) (by linarith)) hs2) hn) _

/-- **Changing a set of places by finitely many places** changes its Dirichlet series by `O(1)`:
`∑_{v ∈ S} q_v^{-s} - ∑_{v ∈ T} q_v^{-s}` is bounded by `#(S Δ T)` for `s > 1`. (Not in NSW;
standard.) -/
-- blueprint: thm:ff-twisting
theorem isBigO_tsum_sub_tsum_of_finite (p : ℕ) [Fact p.Prime] [CharP K p]
    {S T : Set (FinitePlace K)} (hST : (S \ T).Finite) (hTS : (T \ S).Finite) :
    (fun s : ℝ ↦ ∑' v : S, (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) -
      ∑' v : T, (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s)) =O[𝓝[>] 1]
      (fun _ ↦ (1 : ℝ)) := by
  have hfin : (S \ T ∪ T \ S).Finite := hST.union hTS
  refine Asymptotics.IsBigO.of_bound (hfin.toFinset.card : ℝ) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs1 : 1 < s)
  rw [norm_one, mul_one]
  set g : FinitePlace K → ℝ := fun v ↦ (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)
  have hg := summable_natCard_residueField_rpow_neg (K := K) p hs1
  have hg1 (v : FinitePlace K) : g v ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast FinitePlace.natCard_residueField_pos (K := K) v) (by linarith)
  rw [tsum_subtype S g, tsum_subtype T g, ← (hg.indicator S).tsum_sub (hg.indicator T)]
  -- the difference is supported on `S Δ T`, with terms of norm `≤ 1`
  have hsupp (v : FinitePlace K) (hv : v ∉ hfin.toFinset) :
      S.indicator g v - T.indicator g v = 0 := by
    rw [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_sdiff, Set.mem_sdiff] at hv
    by_cases hS : v ∈ S
    · have hT : v ∈ T := by by_contra hT; exact hv (Or.inl ⟨hS, hT⟩)
      rw [Set.indicator_of_mem hS, Set.indicator_of_mem hT, sub_self]
    · have hT : v ∉ T := fun hT ↦ hv (Or.inr ⟨hT, hS⟩)
      rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hT, sub_self]
  rw [tsum_eq_sum hsupp]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ v ∈ hfin.toFinset, ‖S.indicator g v - T.indicator g v‖ ≤ ∑ v ∈ hfin.toFinset, (1 : ℝ) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        rw [Real.norm_eq_abs]
        have h0 : 0 ≤ g v := by positivity
        unfold Set.indicator
        split_ifs <;> simp [abs_of_nonneg h0, hg1 v]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- If `(a - b) X(s)` is bounded as `s → 1⁺` and `X(s) → ∞`, then `a = b`. (Not in NSW;
bookkeeping.) -/
-- blueprint: thm:ff-twisting
theorem _root_.eq_of_isBigO_sub_mul_of_tendsto_atTop {a b : ℝ} {X : ℝ → ℝ}
    (hX : Tendsto X (𝓝[>] 1) atTop)
    (h : (fun s ↦ (a - b) * X s) =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ))) : a = b := by
  by_contra hab
  have hab' : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  obtain ⟨C, hC⟩ := h.bound
  have hev := hX.eventually_gt_atTop (max ((C + 1) / |a - b|) 0)
  obtain ⟨s, hs1, hs2⟩ := (hC.and hev).exists
  have hX0 : 0 < X s := lt_of_le_of_lt (le_max_right _ _) hs2
  have hs3 : (C + 1) / |a - b| < X s := lt_of_le_of_lt (le_max_left _ _) hs2
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hX0, norm_one, mul_one] at hs1
  rw [div_lt_iff₀ hab'] at hs3
  linarith

/-- If `c Y(s) - X(s)` is bounded as `s → 1⁺`, `c > 0` and `X(s) → ∞`, then `Y(s) → ∞`. (Not in
NSW; bookkeeping.) -/
-- blueprint: thm:ff-twisting
theorem _root_.tendsto_atTop_of_isBigO_mul_sub {c : ℝ} (hc : 0 < c) {X Y : ℝ → ℝ}
    (hX : Tendsto X (𝓝[>] 1) atTop)
    (h : (fun s ↦ c * Y s - X s) =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ))) :
    Tendsto Y (𝓝[>] 1) atTop := by
  obtain ⟨C, hC⟩ := h.bound
  have h1 : Tendsto (fun s ↦ (X s - C) / c) (𝓝[>] 1) atTop :=
    (tendsto_atTop_add_const_right _ (-C) hX).atTop_div_const hc
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [hC] with s hs
  rw [norm_one, mul_one, Real.norm_eq_abs] at hs
  rw [div_le_iff₀ hc]
  have := (abs_le.1 hs).1
  linarith

/-- **The Dirichlet series of a finite extension**: for `L / K` finite,
`∑_w q_w^{-s} - ∑_v q_v^{-s}` is bounded as `s → 1⁺`, both being `log (1 / (s - 1)) + O(1)`
(`IsGlobalField.exists_forall_abs_tsum_rpow_neg_sub_log_le` for `K` and for `L`). (Not in NSW;
standard.) -/
-- blueprint: thm:ff-twisting
theorem isBigO_tsum_sub_tsum_of_finiteDimensional (p : ℕ) [Fact p.Prime] [CharP K p] (L : Type)
    [Field L] [Algebra K L] [FiniteDimensional K L] :
    (fun s : ℝ ↦ ∑' w : FinitePlace L, (Nat.card (IsLocalRing.ResidueField w.val) : ℝ) ^ (-s) -
      ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)) =O[𝓝[>] 1]
      (fun _ ↦ (1 : ℝ)) := by
  have := IsGlobalField.of_finiteDimensional K L
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨C₁, hC₁⟩ := exists_forall_abs_tsum_rpow_neg_sub_log_le (K := L) p
  obtain ⟨C₂, hC₂⟩ := exists_forall_abs_tsum_rpow_neg_sub_log_le (K := K) p
  refine Asymptotics.IsBigO.of_bound (C₁ + C₂) ?_
  filter_upwards [hC₁, hC₂] with s h1 h2
  rw [norm_one, mul_one, Real.norm_eq_abs]
  have := abs_sub_le (∑' w : FinitePlace L, (Nat.card (IsLocalRing.ResidueField w.val) : ℝ) ^ (-s))
    (Real.log (1 / (s - 1)))
    (∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s))
  rw [abs_sub_comm (Real.log (1 / (s - 1)))] at this
  linarith

omit [IsGlobalField K] in
/-- **Čebotarev over the fixed field of a twisted element** (step (C) relative to `K`). Let `F / K`
be a finite Galois extension of global function fields of characteristic `p` in which
`X ^ (p ^ M) - X` has `p ^ M` roots `R`, `h ∈ Gal(F/K)` act on `R` as `x ↦ x ^ p ^ c` with no
nontrivial power of `h` fixing `R`, and `E ⊆ F` with `Gal(F/E) ⊆ ⟨h⟩` and `[F : E] = ord(h)`. Then
the places `u` of `E` with Frobenius `h` in `F / E` have density `1 / ord(h)`:
`ord(h) ∑_{Frob_u = h} q_u^{-s} - ∑_u q_u^{-s} = O(1)`.

`Frob_u` acts on `R` as `x ↦ x ^ q_u` (`FinitePlace.frobenius_apply_of_pow_pow_eq_self`), with
`q_u = p ^ (k deg u)`, `q_E = p ^ k`; as `Gal(F/E)` acts faithfully on `R`, `Frob_u = 1` iff
`M ∣ k deg u` and `Frob_u = h` iff `k deg u ≡ c (mod M)` (`forall_pow_pow_eq_pow_pow_iff_modEq`).
The places with `Frob_u = 1` split completely, so their density is `1 / [F : E]`
(`isBigO_finrank_mul_tsum_splits_sub`), and it is `gcd(M, k) / M` by Čebotarev for constant-field
extensions (`IsGlobalField.FinitePlace.isBigO_mul_tsum_degree_modEq_sub`):
`[F : E] = M / gcd(M, k)`.
As `ord(h) = M / gcd(M, c)`, `gcd(M, k) ∣ c`, and `k deg u ≡ c (mod M)` is a residue class of
`deg u` modulo `M / gcd(M, k)` (`Nat.exists_forall_mul_modEq_iff`), of density `1 / ord(h)`.
(Proof of NSW (9.1.3) for function fields; not in NSW.) -/
-- blueprint: thm:ff-twisting
theorem isBigO_orderOf_mul_tsum_frobenius_eq_sub (p : ℕ) [Fact p.Prime] [CharP K p]
    {F E : Type} [Field F] [Field E] [Algebra K F] [Algebra K E] [Algebra E F]
    [IsScalarTower K E F] [IsGlobalField E] [IsGlobalField F] [FiniteDimensional K F]
    [FiniteDimensional E F] [IsGalois E F]
    {M : ℕ} (hM : 0 < M) (hR : Nat.card {x : F // x ^ p ^ M = x} = p ^ M)
    {h : Gal(F/K)} {c : ℕ} (hc : ∀ x : F, x ^ p ^ M = x → h x = x ^ p ^ c)
    (hgood : ∀ j : ℕ, (∀ x : F, x ^ p ^ M = x → (h ^ j) x = x) → h ^ j = 1)
    (hH : ∀ τ : Gal(F/E), τ.restrictScalars K ∈ Subgroup.zpowers h)
    (hdeg : Module.finrank E F = orderOf h) :
    (fun s : ℝ ↦ (orderOf h : ℝ) * ∑' u : {u : FinitePlace E | u.IsUnramifiedIn F ∧
        ∃ W : FinitePlace F, W.comap E = u ∧ (W.frobenius E).restrictScalars K = h},
        (Nat.card (IsLocalRing.ResidueField u.val.val) : ℝ) ^ (-s) -
      ∑' u : FinitePlace E, (Nat.card (IsLocalRing.ResidueField u.val) : ℝ) ^ (-s)) =O[𝓝[>] 1]
      (fun _ ↦ (1 : ℝ)) := by
  have hp : p.Prime := Fact.out
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have : CharP F p := charP_of_injective_algebraMap (algebraMap E F).injective p
  obtain ⟨kE, -, hqE⟩ := IsGlobalField.exists_constantFieldCard_eq_pow E p
  have hqu (u : FinitePlace E) :
      Nat.card (IsLocalRing.ResidueField u.val) = p ^ (kE * u.degree) := by
    rw [FinitePlace.natCard_residueField_eq_pow_degree E p u, hqE, ← pow_mul]
  -- elements of `⟨h⟩` acting trivially on `R` are trivial
  have hfix (σ : Gal(F/K)) (hσ : σ ∈ Subgroup.zpowers h)
      (hσR : ∀ x : F, x ^ p ^ M = x → σ x = x) : σ = 1 := by
    obtain ⟨j, rfl⟩ := (mem_powers_iff_mem_zpowers).2 hσ
    exact hgood j hσR
  -- the Frobenius of `F / E` on `R`
  have hFrobR (W : FinitePlace F) (hu : (W.comap E).IsUnramifiedIn F) (x : F)
      (hx : x ^ p ^ M = x) :
      (W.frobenius E).restrictScalars K x = x ^ p ^ (kE * (W.comap E).degree) := by
    rw [AlgEquiv.restrictScalars_apply,
      FinitePlace.frobenius_apply_of_pow_pow_eq_self E p W hu hM hx, hqu]
  -- `Frob_u = 1` iff `M ∣ k deg u`
  have hone (W : FinitePlace F) (hu : (W.comap E).IsUnramifiedIn F) :
      W.frobenius E = 1 ↔ M ∣ kE * (W.comap E).degree := by
    rw [← forall_pow_pow_eq_self_iff_dvd hM hR]
    constructor
    · intro h1 x hx
      rw [← hFrobR W hu x hx, h1, AlgEquiv.restrictScalars_apply, AlgEquiv.one_apply]
    · intro h1
      have h2 := hfix _ (hH (W.frobenius E)) fun x hx ↦ by rw [hFrobR W hu x hx, h1 x hx]
      refine AlgEquiv.ext fun x ↦ ?_
      have := congrArg (fun σ : Gal(F/K) ↦ σ x) h2
      simpa using this
  -- `Frob_u = h` iff `k deg u ≡ c (mod M)`
  have hh (W : FinitePlace F) (hu : (W.comap E).IsUnramifiedIn F) :
      (W.frobenius E).restrictScalars K = h ↔ kE * (W.comap E).degree ≡ c [MOD M] := by
    rw [← forall_pow_pow_eq_pow_pow_iff_modEq hM hR]
    constructor
    · intro h1 x hx
      rw [← hFrobR W hu x hx, h1, hc x hx]
    · intro h1
      have hσ : ((W.frobenius E).restrictScalars K)⁻¹ * h ∈ Subgroup.zpowers h :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (hH _)) (Subgroup.mem_zpowers h)
      have h2 := hfix _ hσ fun x hx ↦ by
        rw [AlgEquiv.mul_apply, hc x hx, ← h1 x hx, ← hFrobR W hu x hx, ← AlgEquiv.mul_apply,
          inv_mul_cancel, AlgEquiv.one_apply]
      exact (inv_mul_eq_one.1 h2)
  have hram : {u : FinitePlace E | ¬ u.IsUnramifiedIn F}.Finite :=
    FinitePlace.finite_setOf_not_isUnramifiedIn E
  set g := Nat.gcd M kE
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hM
  have hMg : 0 < M / g := Nat.div_pos (Nat.gcd_le_left _ hM) hg0
  -- the completely split places are those of degree divisible by `M / g`, up to ramified places
  set cs : Set (FinitePlace E) := {u | u.IsUnramifiedIn F ∧
    ∀ W : FinitePlace F, W.comap E = u → W.inertiaDeg E = 1}
  set T₁ : Set (FinitePlace E) := {u | u.degree ≡ 0 [MOD M / g]}
  have hcsT₁ : cs ⊆ T₁ := by
    rintro u ⟨hu, hf⟩
    obtain ⟨W, hW⟩ := FinitePlace.exists_comap_eq (L := F) u
    have hWu : (W.comap E).IsUnramifiedIn F := by rw [hW]; exact hu
    have h1 : W.frobenius E = 1 := by
      rw [← orderOf_eq_one_iff, FinitePlace.orderOf_frobenius E W (hu W hW), hf W hW]
    have h2 := (hone W hWu).1 h1
    rw [hW, Nat.dvd_mul_iff_div_gcd_dvd hM] at h2
    exact Nat.modEq_zero_iff_dvd.2 h2
  have hT₁cs : T₁ \ cs ⊆ {u | ¬ u.IsUnramifiedIn F} := by
    rintro u ⟨hT, hcs⟩ hu
    refine hcs ⟨hu, fun W hW ↦ ?_⟩
    have hWu : (W.comap E).IsUnramifiedIn F := by rw [hW]; exact hu
    have h1 : W.frobenius E = 1 := (hone W hWu).2 (by
      rw [hW, Nat.dvd_mul_iff_div_gcd_dvd hM]
      exact Nat.modEq_zero_iff_dvd.1 hT)
    rw [← FinitePlace.orderOf_frobenius E W (hu W hW), h1, orderOf_one]
  -- the density of the completely split places, two ways: `[F : E] = M / g`
  have h1 := isBigO_finrank_mul_tsum_splits_sub (K := E) p F
  have h2 := isBigO_tsum_sub_tsum_of_finiteDimensional (K := E) p F
  have h3 := FinitePlace.isBigO_mul_tsum_degree_modEq_sub (K := E) p hMg 0
  have h4 := isBigO_tsum_sub_tsum_of_finite (K := E) p (S := T₁) (T := cs) (hram.subset hT₁cs)
    (by rw [Set.sdiff_eq_empty.2 hcsT₁]; exact Set.finite_empty)
  have h5 : (fun s : ℝ ↦ ((Module.finrank E F : ℝ) - ((M / g : ℕ) : ℝ)) *
      ∑' u : T₁, (Nat.card (IsLocalRing.ResidueField u.val.val) : ℝ) ^ (-s)) =O[𝓝[>] 1]
        (fun _ ↦ (1 : ℝ)) :=
    ((((h4.const_mul_left (Module.finrank E F : ℝ)).add h1).add h2).sub h3).congr_left
      fun s ↦ by ring
  have hT₁inf := tendsto_atTop_of_isBigO_mul_sub (by exact_mod_cast hMg)
    (FinitePlace.tendsto_tsum_rpow_neg_atTop (K := E) p) h3
  have hFE : Module.finrank E F = M / g := by
    exact_mod_cast eq_of_isBigO_sub_mul_of_tendsto_atTop hT₁inf h5
  -- `h ^ j` acts on `R` as `x ↦ x ^ p ^ (c j)`, so `ord(h) = M / gcd(M, c)`
  have hcj (j : ℕ) (x : F) (hx : x ^ p ^ M = x) : (h ^ j) x = x ^ p ^ (c * j) := by
    induction j generalizing x with
    | zero => simp
    | succ j ih =>
      have hx' : (x ^ p ^ c) ^ p ^ M = x ^ p ^ c := by rw [← pow_mul, mul_comm, pow_mul, hx]
      rw [pow_succ, AlgEquiv.mul_apply, hc x hx, ih _ hx', ← pow_mul, ← pow_add, mul_add,
        mul_one, add_comm]
  have hpow (j : ℕ) : h ^ j = 1 ↔ M ∣ c * j := by
    rw [← forall_pow_pow_eq_self_iff_dvd hM hR]
    constructor
    · intro h1 x hx
      rw [← hcj j x hx, h1, AlgEquiv.one_apply]
    · intro h1
      exact hgood j fun x hx ↦ by rw [hcj j x hx, h1 x hx]
  have hord : orderOf h = M / Nat.gcd M c := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((hpow _).2
      ((Nat.dvd_mul_iff_div_gcd_dvd hM _).2 dvd_rfl))) ?_
    exact (Nat.dvd_mul_iff_div_gcd_dvd hM _).1 ((hpow _).1 (pow_orderOf_eq_one h))
  have hgg : g = Nat.gcd M c := by
    have e : M / g = M / Nat.gcd M c := by rw [← hFE, hdeg, hord]
    have e1 : M / (M / g) = g := Nat.div_div_self (Nat.gcd_dvd_left M kE) hM.ne'
    have e2 : M / (M / Nat.gcd M c) = Nat.gcd M c :=
      Nat.div_div_self (Nat.gcd_dvd_left M c) hM.ne'
    rw [← e1, e, e2]
  have hgc : Nat.gcd M kE ∣ c := by
    rw [show Nat.gcd M kE = g from rfl, hgg]
    exact Nat.gcd_dvd_right M c
  -- the places with Frobenius `h` form a residue class of the degree modulo `M / g`
  obtain ⟨a, ha⟩ := Nat.exists_forall_mul_modEq_iff hM hgc
  set S : Set (FinitePlace E) := {u | u.IsUnramifiedIn F ∧
    ∃ W : FinitePlace F, W.comap E = u ∧ (W.frobenius E).restrictScalars K = h}
  set T₂ : Set (FinitePlace E) := {u | u.degree ≡ a [MOD M / g]}
  have hST₂ : S ⊆ T₂ := by
    rintro u ⟨hu, W, hW, hWh⟩
    have hWu : (W.comap E).IsUnramifiedIn F := by rw [hW]; exact hu
    have h6 := (hh W hWu).1 hWh
    rw [hW, ha] at h6
    exact h6
  have hT₂S : T₂ \ S ⊆ {u | ¬ u.IsUnramifiedIn F} := by
    rintro u ⟨hT, hS⟩ hu
    obtain ⟨W, hW⟩ := FinitePlace.exists_comap_eq (L := F) u
    have hWu : (W.comap E).IsUnramifiedIn F := by rw [hW]; exact hu
    refine hS ⟨hu, W, hW, (hh W hWu).2 ?_⟩
    rw [hW, ha]
    exact hT
  have h7 := FinitePlace.isBigO_mul_tsum_degree_modEq_sub (K := E) p hMg a
  have h8 := isBigO_tsum_sub_tsum_of_finite (K := E) p (S := S) (T := T₂)
    (by rw [Set.sdiff_eq_empty.2 hST₂]; exact Set.finite_empty) (hram.subset hT₂S)
  have hordg : (orderOf h : ℝ) = ((M / g : ℕ) : ℝ) := by rw [hord, ← hgg]
  refine ((h8.const_mul_left (orderOf h : ℝ)).add h7).congr_left fun s ↦ ?_
  rw [hordg]
  ring

/-- **The places of residue degree at least two contribute `O(1)`**: for `E / K` finite,
`∑_{f(u|v) ≥ 2} q_u^{-s} ≤ [E : K] ∑_v q_v^{-2}` for `s > 1`, the sum over the places `u` of `E`:
summed fibre by fibre, each fibre has at most `[E : K]` places
(`FinitePlace.card_toFinset_comap_le`), and `q_u = q_v ^ f(u|v) ≥ q_v ^ 2`. (Not in NSW;
standard.) -/
-- blueprint: thm:ff-twisting
theorem tsum_two_le_inertiaDeg_le (p : ℕ) [Fact p.Prime] [CharP K p] (E : Type) [Field E]
    [Algebra K E] [FiniteDimensional K E] {s : ℝ} (hs : 1 < s) :
    ∑' u : {u : FinitePlace E | 2 ≤ u.inertiaDeg K},
        (Nat.card (IsLocalRing.ResidueField u.val.val) : ℝ) ^ (-s) ≤
      Module.finrank K E * ∑' v : FinitePlace K,
        (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-(2 : ℝ)) := by
  have := IsGlobalField.of_finiteDimensional K E
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  set D : Set (FinitePlace E) := {u | 2 ≤ u.inertiaDeg K}
  set g : FinitePlace E → ℝ := fun u ↦ (Nat.card (IsLocalRing.ResidueField u.val) : ℝ) ^ (-s)
  have hg := summable_natCard_residueField_rpow_neg (K := E) p hs
  have hfib := FinitePlace.hasSum_sum_comap (K := K) (hg.indicator D).hasSum
  have hs2 := summable_natCard_residueField_rpow_neg (K := K) p (s := 2) one_lt_two
  rw [tsum_subtype D g, ← hfib.tsum_eq, ← tsum_mul_left]
  have hqv (v : FinitePlace K) : (1 : ℝ) ≤ Nat.card (IsLocalRing.ResidueField v.val) := by
    exact_mod_cast FinitePlace.natCard_residueField_pos (K := K) v
  refine hfib.summable.tsum_le_tsum (fun v ↦ ?_) (hs2.mul_left _)
  -- each term of the fibre is at most `q_v^{-2s} ≤ q_v^{-2}`
  have hterm (u) (hu : u ∈ (FinitePlace.finite_comap_eq (L := E) v).toFinset) :
      D.indicator g u ≤ (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-(2 : ℝ)) := by
    have huv : u.comap K = v := by simpa using hu
    have hq0 : (0 : ℝ) ≤ (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) := by positivity
    have hq1 : (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hqv v) (by linarith)
    have h2 : (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-(2 : ℝ)) ≥
        ((Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (hqv v) (by push_cast; linarith)
    by_cases hD : u ∈ D
    · rw [Set.indicator_of_mem hD]
      have hres := FinitePlace.natCard_residueField_eq_pow_inertiaDeg K u
      rw [huv] at hres
      simp only [g]
      rw [hres, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
      exact (pow_le_pow_of_le_one hq0 hq1 hD).trans h2
    · rw [Set.indicator_of_notMem hD]
      positivity
  calc ∑ u ∈ (FinitePlace.finite_comap_eq (L := E) v).toFinset, D.indicator g u
      ≤ ∑ u ∈ (FinitePlace.finite_comap_eq (L := E) v).toFinset,
          (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-(2 : ℝ)) := Finset.sum_le_sum hterm
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast FinitePlace.card_toFinset_comap_le v)
        (by positivity)

/-- **The twisting argument for one element** (Čebotarev's idea, with constant-field extensions in
place of cyclotomic ones). Let `F / K` be a finite Galois extension of global function fields of
characteristic `p` in which `X ^ (p ^ M) - X` has `p ^ M` roots `R`, and `h ∈ Gal(F/K)` act on `R`
as `x ↦ x ^ p ^ c`, with no nontrivial power of `h` fixing `R`. Then
`ord(h) ∑_{W : Frob_W = h} q_{W|_K}^{-s} - ∑_v q_v^{-s} = O(1)`, the first sum over the places `W`
of `F` over places unramified in `F` with Frobenius `h`.

Let `E` be the fixed field of `h`, so that `Gal(F/E) = ⟨h⟩` and `[F : E] = ord(h)`. Čebotarev over
`E` (`isBigO_orderOf_mul_tsum_frobenius_eq_sub`) counts the places `u` of `E` with
`Frob_u(F/E) = h`; up to `O(1)` (`tsum_two_le_inertiaDeg_le` and finitely many ramified places)
these have residue degree one over `K` (Deuring's reduction), and `W ↦ W|_E` maps the places `W`
with `Frob_W = h` bijectively onto them: `G_W = ⟨h⟩ = Gal(F/E)` fixes `E`, so `f(W|_E | v) = 1`
(`FinitePlace.localDegree_comap_eq_one_of_frobenius_mem_fixingSubgroup`) and
`Frob_W(F/E) = Frob_W` (`FinitePlace.restrictScalars_frobenius`); two such `W` over the same `u`
are conjugate under `Gal(F/E) = G_W`, hence equal. Finally `q_u = q_v` and
`∑_u q_u^{-s} - ∑_v q_v^{-s} = O(1)`. (Proof of NSW (9.1.3) for function fields; not in NSW.) -/
-- blueprint: thm:ff-twisting
theorem isBigO_orderOf_mul_tsum_frobenius_eq_sub_of_twist (p : ℕ) [Fact p.Prime] [CharP K p]
    {F : Type} [Field F] [Algebra K F] [IsGlobalField F] [FiniteDimensional K F] [IsGalois K F]
    {M : ℕ} (hM : 0 < M) (hR : Nat.card {x : F // x ^ p ^ M = x} = p ^ M)
    {h : Gal(F/K)} {c : ℕ} (hc : ∀ x : F, x ^ p ^ M = x → h x = x ^ p ^ c)
    (hgood : ∀ j : ℕ, (∀ x : F, x ^ p ^ M = x → (h ^ j) x = x) → h ^ j = 1) :
    (fun s : ℝ ↦ (orderOf h : ℝ) * ∑' W : {W : FinitePlace F | (W.comap K).IsUnramifiedIn F ∧
        W.frobenius K = h},
        (Nat.card (IsLocalRing.ResidueField (W.val.comap K).val) : ℝ) ^ (-s) -
      ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)) =O[𝓝[>] 1]
      (fun _ ↦ (1 : ℝ)) := by
  set E := IntermediateField.fixedField (Subgroup.zpowers h)
  have : IsGalois E F := IsGalois.tower_top_of_isGalois K E F
  have : IsGlobalField E := IsGlobalField.of_finiteDimensional K E
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have hfix : E.fixingSubgroup = Subgroup.zpowers h := IntermediateField.fixingSubgroup_fixedField _
  have hH (τ : Gal(F/E)) : τ.restrictScalars K ∈ Subgroup.zpowers h := by
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [AlgEquiv.restrictScalars_apply]
    exact τ.commutes ⟨x, hx⟩
  have hdeg : Module.finrank E F = orderOf h := by
    rw [← IsGalois.card_fixingSubgroup_eq_finrank, hfix, Nat.card_zpowers]
  have hCrel := isBigO_orderOf_mul_tsum_frobenius_eq_sub p hM hR hc hgood hH hdeg
  have hEK := isBigO_tsum_sub_tsum_of_finiteDimensional (K := K) p E
  set A : Set (FinitePlace F) := {W | (W.comap K).IsUnramifiedIn F ∧ W.frobenius K = h}
  set SE : Set (FinitePlace E) := {u | u.IsUnramifiedIn F ∧
    ∃ W : FinitePlace F, W.comap E = u ∧ (W.frobenius E).restrictScalars K = h}
  -- the places `W` with `Frob_W = h` have `f(W|_E | v) = 1` and Frobenius `h` over `E`
  have hA (W : FinitePlace F) (hW : W ∈ A) : (W.comap E).IsUnramifiedIn F ∧
      (W.comap E).inertiaDeg K = 1 ∧ (W.frobenius E).restrictScalars K = h := by
    obtain ⟨hv, hWh⟩ := hW
    obtain ⟨huF, hueK⟩ := FinitePlace.isUnramifiedIn_comap_of_isUnramifiedIn K (E := E) W hv
    have hloc := FinitePlace.localDegree_comap_eq_one_of_frobenius_mem_fixingSubgroup E W hv
      (by rw [hWh, hfix]; exact Subgroup.mem_zpowers h)
    have hf : (W.comap E).inertiaDeg K = 1 := by
      have h1 := FinitePlace.ramificationIdx_mul_inertiaDeg K (W.comap E)
      rw [hueK, one_mul] at h1
      rw [h1]
      exact hloc
    exact ⟨huF, hf, (FinitePlace.restrictScalars_frobenius K W hv huF hf).trans hWh⟩
  -- `W ↦ W|_E` is injective on them
  have hinj : Set.InjOn (FinitePlace.comap E) A := by
    intro W hW W' _ hWW'
    obtain ⟨σ, hσ⟩ := FinitePlace.exists_smul_eq_of_comap_eq (K := E) (L := F) hWW'
    have hD := FinitePlace.zpowers_frobenius K W (hW.1 W rfl)
    rw [hW.2] at hD
    have hσD : σ.restrictScalars K ∈ Place.decompositionGroup K (Sum.inl W) := hD ▸ hH σ
    have hval : (σ.restrictScalars K) • W.val = W.val :=
      congrArg Subtype.val (Sum.inl_injective (MulAction.mem_stabilizer_iff.1 hσD))
    have e : σ • W.val = (σ.restrictScalars K) • W.val := by
      ext x
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
        ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      rfl
    exact (Subtype.ext (hσ.symm.trans (e.trans hval))).symm
  -- its image consists of the places of `SE` unramified over `K` of residue degree one
  have himg : FinitePlace.comap E '' A ⊆ SE := by
    rintro _ ⟨W, hW, rfl⟩
    obtain ⟨huF, -, hWh⟩ := hA W hW
    exact ⟨huF, W, rfl, hWh⟩
  set D₂ : Set (FinitePlace E) := {u | ¬ (u.comap K).IsUnramifiedIn F}
  have hD₂ : D₂.Finite := by
    have hram : {v : FinitePlace K | ¬ v.IsUnramifiedIn F}.Finite :=
      FinitePlace.finite_setOf_not_isUnramifiedIn K
    refine (hram.biUnion fun v _ ↦ FinitePlace.finite_comap_eq (L := E) v).subset fun u hu ↦ ?_
    exact Set.mem_biUnion (x := u.comap K) hu rfl
  set SE' : Set (FinitePlace E) := SE \ D₂
  have himg' : FinitePlace.comap E '' A ⊆ SE' := by
    rintro _ ⟨W, hW, rfl⟩
    refine ⟨himg ⟨W, hW, rfl⟩, fun hD ↦ hD ?_⟩
    rw [FinitePlace.comap_comap]
    exact hW.1
  have hrest : SE' \ FinitePlace.comap E '' A ⊆ {u | 2 ≤ u.inertiaDeg K} := by
    rintro u ⟨⟨⟨huF, W, hWu, hWh⟩, hu2⟩, hu⟩
    by_contra hf
    have hf1 : u.inertiaDeg K = 1 := by
      have := FinitePlace.inertiaDeg_pos K u
      simp only [Set.mem_ofPred_eq, not_le] at hf
      omega
    have hv : (u.comap K).IsUnramifiedIn F := not_not.1 hu2
    have hWv : W.comap K = u.comap K := by rw [← hWu, FinitePlace.comap_comap]
    have hWv' : (W.comap K).IsUnramifiedIn F := by rw [hWv]; exact hv
    have hWE : (W.comap E).IsUnramifiedIn F := by rw [hWu]; exact huF
    have hWf : (W.comap E).inertiaDeg K = 1 := by rw [hWu]; exact hf1
    refine hu ⟨W, ⟨hWv', ?_⟩, hWu⟩
    rw [← FinitePlace.restrictScalars_frobenius K W hWv' hWE hWf]
    exact hWh
  -- the sums over `A` and over `SE` differ by `O(1)`
  have hfinrank : 0 ≤ (Module.finrank K E : ℝ) := Nat.cast_nonneg _
  have hD : (fun s : ℝ ↦ ∑' u : SE, (Nat.card (IsLocalRing.ResidueField u.val.val) : ℝ) ^ (-s) -
      ∑' W : A, (Nat.card (IsLocalRing.ResidueField (W.val.comap K).val) : ℝ) ^ (-s)) =O[𝓝[>] 1]
      (fun _ ↦ (1 : ℝ)) := by
    have h1 := isBigO_tsum_sub_tsum_of_finite (K := E) p (S := SE) (T := SE')
      (hD₂.subset fun u hu ↦ by_contra fun h ↦ hu.2 ⟨hu.1, h⟩)
      (by rw [Set.sdiff_eq_empty.2 Set.sdiff_subset]; exact Set.finite_empty)
    have h2 : (fun s : ℝ ↦ ∑' u : SE', (Nat.card (IsLocalRing.ResidueField u.val.val) : ℝ) ^ (-s) -
        ∑' W : A, (Nat.card (IsLocalRing.ResidueField (W.val.comap K).val) : ℝ) ^ (-s))
        =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound (Module.finrank K E * ∑' v : FinitePlace K,
        (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-(2 : ℝ))) ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs1 : 1 < s)
      rw [norm_one, mul_one, Real.norm_eq_abs]
      set g : FinitePlace E → ℝ := fun u ↦ (Nat.card (IsLocalRing.ResidueField u.val) : ℝ) ^ (-s)
      have hg := summable_natCard_residueField_rpow_neg (K := E) p hs1
      -- the sum over `A` is the sum over its image in `E`
      have e1 : ∑' W : A, (Nat.card (IsLocalRing.ResidueField (W.val.comap K).val) : ℝ) ^ (-s) =
          ∑' u : FinitePlace.comap E '' A, g u := by
        rw [tsum_image g hinj]
        refine tsum_congr fun W ↦ ?_
        have hres := FinitePlace.natCard_residueField_eq_pow_inertiaDeg K (W.val.comap E)
        rw [(hA W.val W.property).2.1, pow_one, FinitePlace.comap_comap] at hres
        simp only [g]
        rw [hres]
      have e2 (b : FinitePlace E) : SE'.indicator g b - (FinitePlace.comap E '' A).indicator g b =
          (SE' \ FinitePlace.comap E '' A).indicator g b := by
        rw [Set.indicator_sdiff himg', Pi.sub_apply]
      rw [e1, tsum_subtype SE' g, tsum_subtype (FinitePlace.comap E '' A) g,
        ← (hg.indicator _).tsum_sub (hg.indicator _), tsum_congr e2]
      have hnn : 0 ≤ ∑' u, (SE' \ FinitePlace.comap E '' A).indicator g u :=
        tsum_nonneg fun u ↦ Set.indicator_nonneg (fun u _ ↦ by positivity) u
      rw [abs_of_nonneg hnn]
      refine le_trans ?_ (tsum_two_le_inertiaDeg_le p E hs1)
      rw [tsum_subtype {u : FinitePlace E | 2 ≤ u.inertiaDeg K} g]
      exact (hg.indicator _).tsum_le_tsum
        (fun u ↦ Set.indicator_le_indicator_of_subset hrest (fun u ↦ by positivity) u)
        (hg.indicator _)
    exact (h1.add h2).congr_left fun s ↦ by ring
  refine (((hD.const_mul_left (orderOf h : ℝ)).neg_left.add hCrel).add hEK).congr_left fun s ↦ ?_
  ring

omit [IsGlobalField K] in
/-- **Summability over the places of an extension from the fibre sums**: a nonnegative function on
the finite places of `L` whose fibre sums over the places of `K` are summable is summable (its
finite partial sums are bounded by sums of fibre sums). (Not in NSW; standard.) -/
-- blueprint: thm:ff-twisting
theorem summable_of_summable_sum_comap {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    {f : FinitePlace L → ℝ} (hf : ∀ w, 0 ≤ f w)
    (hs : Summable fun v : FinitePlace K ↦
      ∑ w ∈ (FinitePlace.finite_comap_eq (L := L) v).toFinset, f w) : Summable f := by
  classical
  refine summable_of_sum_le (c := ∑' v : FinitePlace K,
    ∑ w ∈ (FinitePlace.finite_comap_eq (L := L) v).toFinset, f w) hf fun T ↦ ?_
  refine le_trans ?_ (hs.sum_le_tsum (T.image (FinitePlace.comap K))
    fun v _ ↦ Finset.sum_nonneg fun w _ ↦ hf w)
  rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := T.image (FinitePlace.comap K))
    (g := FinitePlace.comap K) fun w hw ↦ Finset.mem_image_of_mem _ hw]
  refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_)
    fun w _ _ ↦ hf w
  rw [Set.Finite.mem_toFinset]
  exact (Finset.mem_filter.1 hw).2

/-- **The twisting argument for a conjugation-stable set of elements**: in the situation of
`isBigO_orderOf_mul_tsum_frobenius_eq_sub_of_twist`, for a set `X ⊆ Gal(F/K)` stable under
conjugation whose elements act on `R` as powers of the `p`-Frobenius with no nontrivial power
fixing `R`, `#Gal(F/K) ∑_{Frob_v ∈ X} q_v^{-s} - #X ∑_v q_v^{-s} = O(1)`, the first sum over the
places `v` unramified in `F` with a Frobenius in `X`. Summing the twisting argument over `h ∈ X`
counts each place `W ∣ v` with weight `ord(Frob_W) = f(W|v)`
(`FinitePlace.orderOf_frobenius`), and `∑_{W ∣ v} f(W|v) = [F : K]` at an unramified `v`
(`FinitePlace.sum_finrank_completion_eq`); the Frobenius elements of the places over `v` are
conjugate (`FinitePlace.frobenius_smul`), so all or none of them lie in `X`. (Proof of NSW (9.1.3)
for function fields; not in NSW.) -/
-- blueprint: thm:ff-twisting
theorem isBigO_card_mul_tsum_frobenius_mem_sub (p : ℕ) [Fact p.Prime] [CharP K p]
    {F : Type} [Field F] [Algebra K F] [IsGlobalField F] [FiniteDimensional K F] [IsGalois K F]
    {M : ℕ} (hM : 0 < M) (hR : Nat.card {x : F // x ^ p ^ M = x} = p ^ M)
    (X : Finset Gal(F/K)) (hX : ∀ γ σ : Gal(F/K), σ ∈ X → γ * σ * γ⁻¹ ∈ X)
    (hgood : ∀ h ∈ X, (∃ c : ℕ, ∀ x : F, x ^ p ^ M = x → h x = x ^ p ^ c) ∧
      ∀ j : ℕ, (∀ x : F, x ^ p ^ M = x → (h ^ j) x = x) → h ^ j = 1) :
    (fun s : ℝ ↦ (Nat.card Gal(F/K) : ℝ) * ∑' v : {v : FinitePlace K | v.IsUnramifiedIn F ∧
        ∃ W : FinitePlace F, W.comap K = v ∧ W.frobenius K ∈ X},
        (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) -
      (X.card : ℝ) * ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s))
      =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ)) := by
  -- the twisting argument for each `h ∈ X`
  have hT : ∀ h ∈ X, (fun s : ℝ ↦ (orderOf h : ℝ) * ∑' W : {W : FinitePlace F |
      (W.comap K).IsUnramifiedIn F ∧ W.frobenius K = h},
        (Nat.card (IsLocalRing.ResidueField (W.val.comap K).val) : ℝ) ^ (-s) -
      ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)) =O[𝓝[>] 1]
      (fun _ ↦ (1 : ℝ)) := fun h hh ↦ by
    obtain ⟨⟨c, hc⟩, hg⟩ := hgood h hh
    exact isBigO_orderOf_mul_tsum_frobenius_eq_sub_of_twist p hM hR hc hg
  have hsum := Asymptotics.IsBigO.fun_sum hT
  refine hsum.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with s (hs1 : 1 < s)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- the weighted count of the places of `F`
  set S : Set (FinitePlace K) := {v | v.IsUnramifiedIn F ∧
    ∃ W : FinitePlace F, W.comap K = v ∧ W.frobenius K ∈ X}
  set A : Gal(F/K) → Set (FinitePlace F) :=
    fun h ↦ {W | (W.comap K).IsUnramifiedIn F ∧ W.frobenius K = h}
  set φ : FinitePlace F → ℝ :=
    fun W ↦ (Nat.card (IsLocalRing.ResidueField (W.comap K).val) : ℝ) ^ (-s)
  set ψ : FinitePlace F → ℝ := fun W ↦
    ∑ h ∈ X, (orderOf h : ℝ) * (A h).indicator φ W
  have hg := summable_natCard_residueField_rpow_neg (K := K) p hs1
  -- the fibre sums of `ψ`
  have hfib (v : FinitePlace K) :
      ∑ W ∈ (FinitePlace.finite_comap_eq (L := F) v).toFinset, ψ W =
        S.indicator (fun v ↦ (Nat.card Gal(F/K) : ℝ) *
          (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)) v := by
    have hT (W) (hW : W ∈ (FinitePlace.finite_comap_eq (L := F) v).toFinset) :
        W.comap K = v := by simpa using hW
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv]
      obtain ⟨hvu, W₀, hW₀, hW₀X⟩ := hv
      -- every place over `v` has its Frobenius in `X`, and weight `f(W|v)`
      have hψ (W) (hW : W ∈ (FinitePlace.finite_comap_eq (L := F) v).toFinset) :
          ψ W = (Module.finrank (W.comap K).completion W.completion : ℝ) *
            (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) := by
        have hWv := hT W hW
        obtain ⟨σ, hσ⟩ := FinitePlace.exists_smul_eq_of_comap_eq (L := F) (hW₀.trans hWv.symm)
        have hWX : W.frobenius K ∈ X := by
          rw [FinitePlace.frobenius_smul K hσ (hW₀ ▸ hvu)]
          exact hX σ _ hW₀X
        have hunr : (W.comap K).IsUnramifiedIn F := by rw [hWv]; exact hvu
        simp only [ψ]
        rw [Finset.sum_eq_single (W.frobenius K)]
        · rw [Set.indicator_of_mem (show W ∈ A (W.frobenius K) from ⟨hunr, rfl⟩),
            FinitePlace.orderOf_frobenius K W (hunr W rfl),
            ← FinitePlace.ramificationIdx_mul_inertiaDeg, hunr W rfl, one_mul]
          simp only [φ]
          rw [hWv]
        · intro h _ hne
          rw [Set.indicator_of_notMem fun hA ↦ hne (show (W.comap K).IsUnramifiedIn F ∧
            W.frobenius K = h from hA).2.symm, mul_zero]
        · intro hne
          exact absurd hWX hne
      rw [Finset.sum_congr rfl hψ, ← Finset.sum_mul]
      congr 1
      have e := FinitePlace.sum_finrank_completion_eq (L := F) v
      rw [← IsGalois.card_aut_eq_finrank] at e
      exact_mod_cast e
    · rw [Set.indicator_of_notMem hv]
      refine Finset.sum_eq_zero fun W hW ↦ Finset.sum_eq_zero fun h hh ↦ ?_
      rw [Set.indicator_of_notMem, mul_zero]
      rintro ⟨hunr, rfl⟩
      exact hv ⟨hT W hW ▸ hunr, W, hT W hW, hh⟩
  -- `ψ` is summable, with the fibre sums above
  have hψ0 (W : FinitePlace F) : 0 ≤ ψ W :=
    Finset.sum_nonneg fun h _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Set.indicator_nonneg (fun W _ ↦ by positivity) W)
  have hSs : Summable fun v : FinitePlace K ↦ S.indicator (fun v ↦ (Nat.card Gal(F/K) : ℝ) *
      (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)) v :=
    (hg.mul_left _).indicator S
  have hψs : Summable ψ := summable_of_summable_sum_comap hψ0 ((summable_congr hfib).2 hSs)
  have hψfib := FinitePlace.hasSum_sum_comap (K := K) hψs.hasSum
  -- conclusion
  have hAs : ∀ h ∈ X, Summable fun W ↦ (orderOf h : ℝ) * (A h).indicator φ W := fun h hh ↦
    Summable.of_nonneg_of_le (fun W ↦ mul_nonneg (Nat.cast_nonneg _)
      (Set.indicator_nonneg (fun W _ ↦ by positivity) W))
      (fun W ↦ Finset.single_le_sum (f := fun h ↦ (orderOf h : ℝ) * (A h).indicator φ W)
        (fun h _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (Set.indicator_nonneg (fun W _ ↦ by positivity) W)) hh) hψs
  calc ∑ h ∈ X, (orderOf h : ℝ) * ∑' W : A h, φ W
      = ∑ h ∈ X, ∑' W, (orderOf h : ℝ) * (A h).indicator φ W :=
        Finset.sum_congr rfl fun h _ ↦ by rw [tsum_subtype (A h) φ, tsum_mul_left]
    _ = ∑' W, ψ W := (Summable.tsum_finsetSum hAs).symm
    _ = ∑' v, S.indicator (fun v ↦ (Nat.card Gal(F/K) : ℝ) *
          (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)) v := by
        rw [← hψfib.tsum_eq]
        exact tsum_congr hfib
    _ = _ := by
        rw [tsum_subtype S (fun v ↦ (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)),
          ← tsum_mul_left]
        exact tsum_congr fun v ↦ Set.indicator_mul_right _ _ _

/-- **The places of degree highly divisible by the primes of `G₀`**: for a global function field
`K` with constant field of order `p ^ k`, `G₀, J ≥ 1`, the places `v` with `ℓ ^ J ∣ k deg v` for
some prime `ℓ ∣ G₀` satisfy
`∑_{v} q_v^{-s} ≤ (#{ℓ ∣ G₀} k / 2 ^ J) ∑_v q_v^{-s} + C` as `s → 1⁺`: `ℓ ^ J ∣ k deg v` iff
`m_ℓ = ℓ ^ J / gcd(ℓ ^ J, k)` divides `deg v` (`Nat.dvd_mul_iff_div_gcd_dvd`), a set of density
`1 / m_ℓ ≤ k / 2 ^ J` (`IsGlobalField.FinitePlace.isBigO_mul_tsum_degree_modEq_sub`). (Proof of
NSW (9.1.3) for function fields; not in NSW.) -/
-- blueprint: thm:ff-twisting
theorem exists_forall_tsum_pow_dvd_le (p : ℕ) [Fact p.Prime] [CharP K p] {k : ℕ}
    (hk : 0 < k) {G₀ J : ℕ} :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' v : {v : FinitePlace K | ∃ ℓ ∈ G₀.primeFactors,
        ℓ ^ J ∣ k * v.degree}, (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) ≤
      (G₀.primeFactors.card * k / 2 ^ J : ℝ) *
        ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) + C := by
  -- for each prime `ℓ ∣ G₀`, the places with `ℓ ^ J ∣ k deg v`
  have hℓ (ℓ : ℕ) (hℓ : ℓ ∈ G₀.primeFactors) : ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1,
      ∑' v : {v : FinitePlace K | ℓ ^ J ∣ k * v.degree},
        (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) ≤
      (k / 2 ^ J : ℝ) * ∑' v : FinitePlace K,
        (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) + C := by
    have hℓp := (Nat.mem_primeFactors.1 hℓ).1
    have hℓJ : 0 < ℓ ^ J := pow_pos hℓp.pos J
    set m := ℓ ^ J / Nat.gcd (ℓ ^ J) k
    have hg0 : 0 < Nat.gcd (ℓ ^ J) k := Nat.gcd_pos_of_pos_left _ hℓJ
    have hm : 0 < m := Nat.div_pos (Nat.gcd_le_left _ hℓJ) hg0
    have hset : {v : FinitePlace K | ℓ ^ J ∣ k * v.degree} =
        {v : FinitePlace K | v.degree ≡ 0 [MOD m]} := by
      ext v
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Nat.dvd_mul_iff_div_gcd_dvd hℓJ,
        Nat.modEq_zero_iff_dvd]
    obtain ⟨C, hC⟩ := (FinitePlace.isBigO_mul_tsum_degree_modEq_sub (K := K) p hm 0).bound
    have hP := FinitePlace.tendsto_tsum_rpow_neg_atTop (K := K) p
    refine ⟨C / m, ?_⟩
    filter_upwards [hC, hP.eventually_ge_atTop 0] with s hs hs0
    rw [tsum_subtype {v : FinitePlace K | ℓ ^ J ∣ k * v.degree}
      (fun v ↦ (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)), hset, ← tsum_subtype]
    rw [norm_one, mul_one, Real.norm_eq_abs] at hs
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    -- `1 / m ≤ k / 2 ^ J`
    have hmk : (1 : ℝ) / m ≤ k / 2 ^ J := by
      have h1 : (2 : ℝ) ^ J ≤ ℓ ^ J := by
        exact_mod_cast Nat.pow_le_pow_left hℓp.two_le J
      have h2 : (ℓ ^ J : ℝ) ≤ m * k := by
        have : ℓ ^ J = m * Nat.gcd (ℓ ^ J) k := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
        have h3 : Nat.gcd (ℓ ^ J) k ≤ k := Nat.gcd_le_right _ hk
        have : ℓ ^ J ≤ m * k := this ▸ Nat.mul_le_mul_left m h3
        exact_mod_cast this
      rw [div_le_div_iff₀ hm' (by positivity), one_mul]
      linarith
    have h1 := (abs_le.1 hs).2
    have h2 : ∑' v : {v : FinitePlace K | v.degree ≡ 0 [MOD m]},
        (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) ≤
          (1 / m : ℝ) * ∑' v : FinitePlace K,
            (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) + C / m := by
      rw [div_mul_eq_mul_div, one_mul, ← add_div, le_div_iff₀ hm']
      linarith
    exact h2.trans (add_le_add (mul_le_mul_of_nonneg_right hmk hs0) le_rfl)
  choose! C hC using hℓ
  refine ⟨∑ ℓ ∈ G₀.primeFactors, C ℓ, ?_⟩
  have hall : ∀ᶠ s : ℝ in 𝓝[>] 1, ∀ ℓ ∈ G₀.primeFactors,
      ∑' v : {v : FinitePlace K | ℓ ^ J ∣ k * v.degree},
        (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) ≤
      (k / 2 ^ J : ℝ) * ∑' v : FinitePlace K,
        (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) + C ℓ :=
    (Filter.eventually_all_finset _).2 hC
  filter_upwards [hall, self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
  set g : FinitePlace K → ℝ := fun v ↦ (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)
  have hg := summable_natCard_residueField_rpow_neg (K := K) p hs1
  -- the union bound
  have hunion : ∑' v : {v : FinitePlace K | ∃ ℓ ∈ G₀.primeFactors, ℓ ^ J ∣ k * v.degree}, g v ≤
      ∑ ℓ ∈ G₀.primeFactors, ∑' v : {v : FinitePlace K | ℓ ^ J ∣ k * v.degree}, g v := by
    rw [tsum_subtype _ g, Finset.sum_congr rfl fun ℓ _ ↦ tsum_subtype _ g,
      ← Summable.tsum_finsetSum fun ℓ _ ↦ hg.indicator _]
    refine (hg.indicator _).tsum_le_tsum (fun v ↦ ?_) (summable_sum fun ℓ _ ↦ hg.indicator _)
    by_cases hv : ∃ ℓ ∈ G₀.primeFactors, ℓ ^ J ∣ k * v.degree
    · obtain ⟨ℓ, hℓ, hℓv⟩ := hv
      rw [Set.indicator_of_mem (show v ∈ {v : FinitePlace K | ∃ ℓ ∈ G₀.primeFactors,
        ℓ ^ J ∣ k * v.degree} from ⟨ℓ, hℓ, hℓv⟩)]
      refine le_trans ?_ (Finset.single_le_sum (f := fun ℓ ↦
        ({v : FinitePlace K | ℓ ^ J ∣ k * v.degree} : Set _).indicator g v)
        (fun ℓ _ ↦ Set.indicator_nonneg (fun v _ ↦ by positivity) v) hℓ)
      rw [Set.indicator_of_mem (show v ∈ {v : FinitePlace K | ℓ ^ J ∣ k * v.degree} from hℓv)]
    · rw [Set.indicator_of_notMem hv]
      exact Finset.sum_nonneg fun ℓ _ ↦ Set.indicator_nonneg (fun v _ ↦ by positivity) v
  refine hunion.trans ((Finset.sum_le_sum hs).trans_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Monotonicity and subadditivity of the Dirichlet series of sets of places. (Not in NSW;
bookkeeping.) -/
-- blueprint: thm:ff-twisting
theorem tsum_union_le_and_mono (p : ℕ) [Fact p.Prime] [CharP K p] {s : ℝ} (hs : 1 < s)
    (S T : Set (FinitePlace K)) :
    (∑' v : ↑(S ∪ T), (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) ≤
      ∑' v : S, (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) +
        ∑' v : T, (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s)) ∧
    (S ⊆ T → ∑' v : S, (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) ≤
      ∑' v : T, (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s)) := by
  set g : FinitePlace K → ℝ := fun v ↦ (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)
  have hg := summable_natCard_residueField_rpow_neg (K := K) p hs
  have hg0 (v : FinitePlace K) : 0 ≤ g v := by positivity
  refine ⟨?_, fun hST ↦ ?_⟩
  · rw [tsum_subtype (S ∪ T) g, tsum_subtype S g, tsum_subtype T g,
      ← (hg.indicator S).tsum_add (hg.indicator T)]
    refine (hg.indicator _).tsum_le_tsum (fun v ↦ ?_) ((hg.indicator S).add (hg.indicator T))
    by_cases hS : v ∈ S
    · rw [Set.indicator_of_mem (Or.inl hS), Set.indicator_of_mem hS]
      linarith [Set.indicator_nonneg (fun v _ ↦ hg0 v) (s := T) v]
    · by_cases hT : v ∈ T
      · rw [Set.indicator_of_mem (Or.inr hT), Set.indicator_of_mem hT,
          Set.indicator_of_notMem hS, zero_add]
      · rw [Set.indicator_of_notMem (fun h ↦ (Set.mem_union v S T).1 h |>.elim hS hT),
          Set.indicator_of_notMem hS,
          Set.indicator_of_notMem hT, add_zero]
  · rw [tsum_subtype S g, tsum_subtype T g]
    exact (hg.indicator _).tsum_le_tsum
      (fun v ↦ Set.indicator_le_indicator_of_subset hST hg0 v) (hg.indicator _)

/-- If `a X(s) ≤ C` eventually as `s → 1⁺` and `X(s) → ∞`, then `a ≤ 0`. (Not in NSW;
bookkeeping.) -/
-- blueprint: thm:ff-twisting
theorem _root_.nonpos_of_eventually_mul_le_of_tendsto_atTop {a C : ℝ} {X : ℝ → ℝ}
    (hX : Tendsto X (𝓝[>] 1) atTop) (h : ∀ᶠ s in 𝓝[>] 1, a * X s ≤ C) : a ≤ 0 := by
  by_contra ha
  rw [not_le] at ha
  obtain ⟨s, hs1, hs2⟩ := (h.and (hX.eventually_gt_atTop (max (C / a) 0))).exists
  have hX0 : 0 < X s := lt_of_le_of_lt (le_max_right _ _) hs2
  have hs3 : C / a < X s := lt_of_le_of_lt (le_max_left _ _) hs2
  rw [div_lt_iff₀ ha] at hs3
  linarith

omit [IsGlobalField K] in
/-- The "good" predicate (a Frobenius-power law, plus: only the trivial power fixes the roots) is
invariant under conjugation in `Gal(F/K)`. Extracted from
`exists_forall_abs_tsum_frobenius_mem_sub_le` to keep that proof within the declaration-length
limit. -/
private theorem good_conj {F : Type} [Field F] [Algebra K F] (p M : ℕ) (γ h : Gal(F/K))
    (hh : (∃ c : ℕ, ∀ x : F, x ^ p ^ M = x → h x = x ^ p ^ c) ∧
      ∀ j : ℕ, (∀ x : F, x ^ p ^ M = x → (h ^ j) x = x) → h ^ j = 1) :
    (∃ c : ℕ, ∀ x : F, x ^ p ^ M = x → (γ * h * γ⁻¹) x = x ^ p ^ c) ∧
      ∀ j : ℕ, (∀ x : F, x ^ p ^ M = x → ((γ * h * γ⁻¹) ^ j) x = x) → (γ * h * γ⁻¹) ^ j = 1 := by
  have hRstab (δ : Gal(F/K)) (x : F) (hx : x ^ p ^ M = x) : (δ x) ^ p ^ M = δ x := by
    rw [← map_pow, hx]
  obtain ⟨⟨c, hc⟩, hg⟩ := hh
  refine ⟨⟨c, fun x hx ↦ ?_⟩, fun j hj ↦ ?_⟩
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hc _ (hRstab γ⁻¹ x hx), map_pow,
      ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  · have hj' : h ^ j = 1 := hg j fun x hx ↦ by
      have := hj (γ x) (hRstab γ x hx)
      rw [conj_pow, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply γ⁻¹ γ,
        inv_mul_cancel, AlgEquiv.one_apply] at this
      exact γ.injective this
    rw [conj_pow, hj', mul_one, mul_inv_cancel]

omit [IsGlobalField K] in
/-- Membership of `res h` in a conjugacy class is invariant under conjugating `h` in `Gal(F/K)`.
Extracted from `exists_forall_abs_tsum_frobenius_mem_sub_le`. -/
private theorem resC_conj {F : Type} [Field F] [Algebra K F] {G : Type*} [Group G]
    (res : Gal(F/K) →* G) (C : ConjClasses G) (γ h : Gal(F/K)) (hh : res h ∈ C.carrier) :
    res (γ * h * γ⁻¹) ∈ C.carrier := by
  rw [ConjClasses.mem_carrier_iff_mk_eq] at hh ⊢
  rw [← hh, ConjClasses.mk_eq_mk_iff_isConj, map_mul, map_mul, map_inv]
  exact (isConj_iff.2 ⟨res γ, rfl⟩).symm

/-- For a place `W` of `F` lying over a place unramified in `L`, its Frobenius restricts to the
Frobenius of `W|_L`, and — when no `ℓ ^ J` divides `k · deg(W|_K)` for the primes `ℓ ∣ [L : K]` — is
"good": it acts on the roots with the correct power, and no nontrivial power of it fixes them.
Extracted from `exists_forall_abs_tsum_frobenius_mem_sub_le`. -/
private theorem frobenius_res_and_good (p : ℕ) [Fact p.Prime] [CharP K p]
    {L F : Type} [Field L] [Field F] [Algebra K L] [Algebra L F] [Algebra K F]
    [IsScalarTower K L F] [IsGlobalField L] [IsGlobalField F] [FiniteDimensional K L]
    [FiniteDimensional L F] [IsGalois K L] [FiniteDimensional K F] [IsGalois K F]
    {k kL J : ℕ} (hk : constantFieldCard K = p ^ k) (hk0 : 0 < k) (hkL : 0 < kL) (hJ : 0 < J)
    (hR : Nat.card {x : F // x ^ p ^ (kL * Module.finrank K L ^ J) = x} =
      p ^ (kL * Module.finrank K L ^ J))
    (hfaith : ∀ σ : Gal(F/K), (∀ x : L, σ (algebraMap L F x) = algebraMap L F x) →
      (∀ x : F, x ^ p ^ (kL * Module.finrank K L ^ J) = x → σ x = x) → σ = 1)
    (hunr : ∀ v : FinitePlace K, v.IsUnramifiedIn L → v.IsUnramifiedIn F)
    (W : FinitePlace F) (hv : (W.comap K).IsUnramifiedIn L) :
    AlgEquiv.restrictNormalHom L (W.frobenius K) = (W.comap L).frobenius K ∧
    ((∀ ℓ ∈ (Module.finrank K L).primeFactors, ¬ ℓ ^ J ∣ k * (W.comap K).degree) →
      (∃ c : ℕ, ∀ x : F, x ^ p ^ (kL * Module.finrank K L ^ J) = x →
        W.frobenius K x = x ^ p ^ c) ∧
      ∀ j : ℕ, (∀ x : F, x ^ p ^ (kL * Module.finrank K L ^ J) = x →
        (W.frobenius K ^ j) x = x) → W.frobenius K ^ j = 1) := by
  have : IsGalois L F := IsGalois.tower_top_of_isGalois K L F
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  set G₀ := Module.finrank K L
  have hG₀ : 0 < G₀ := Module.finrank_pos
  set M := kL * G₀ ^ J
  have hM : 0 < M := by positivity
  set res : Gal(F/K) →* Gal(L/K) := AlgEquiv.restrictNormalHom L
  have hvF := hunr _ hv
  set c := k * (W.comap K).degree
  have hc (x : F) (hx : x ^ p ^ M = x) : W.frobenius K x = x ^ p ^ c := by
    rw [FinitePlace.frobenius_apply_of_pow_pow_eq_self K p W hvF hM hx,
      FinitePlace.natCard_residueField_eq_pow_degree K p, hk, ← pow_mul]
  have hres : res (W.frobenius K) = (W.comap L).frobenius K :=
    FinitePlace.restrictNormalHom_frobenius K W hvF hv
  have hcj (j : ℕ) (x : F) (hx : x ^ p ^ M = x) : (W.frobenius K ^ j) x = x ^ p ^ (c * j) := by
    induction j generalizing x with
    | zero => simp
    | succ j ih =>
      have hx' : (x ^ p ^ c) ^ p ^ M = x ^ p ^ c := by rw [← pow_mul, mul_comm, pow_mul, hx]
      rw [pow_succ, AlgEquiv.mul_apply, hc x hx, ih _ hx', ← pow_mul, ← pow_add, mul_add,
        mul_one, add_comm]
  refine ⟨hres, fun hB ↦ ⟨⟨c, hc⟩, fun j hj ↦ ?_⟩⟩
  have hMcj : M ∣ c * j := (forall_pow_pow_eq_self_iff_dvd hM hR _).1 fun x hx ↦ by
    rw [← hcj j x hx, hj x hx]
  have hc0 : c ≠ 0 := Nat.mul_ne_zero hk0.ne' (FinitePlace.degree_pos K p _).ne'
  have hG₀j : G₀ ∣ j := (Nat.dvd_div_gcd_of_forall_not_pow_dvd hG₀ hkL hJ hc0 hB).trans
    ((Nat.dvd_mul_iff_div_gcd_dvd hM j).1 hMcj)
  have hresj : res (W.frobenius K ^ j) = 1 := by
    rw [map_pow]
    refine orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_natCard _).trans ?_)
    rw [IsGalois.card_aut_eq_finrank]
    exact hG₀j
  refine hfaith _ (fun x ↦ ?_) hj
  have h1 := AlgEquiv.restrictNormal_commutes (W.frobenius K ^ j) L x
  have h2 : (W.frobenius K ^ j).restrictNormal L = 1 := hresj
  rw [h2, AlgEquiv.one_apply] at h1
  exact h1.symm

/-- **Čebotarev up to `ε`, from a constant-field twist.** Let `L / K` be a finite Galois extension
of global function fields of characteristic `p`, `q_K = p ^ k`, `G₀ = [L : K]`, and `F ⊇ L` finite
Galois over `K`, in which `X ^ (p ^ M) - X` has `p ^ M` roots `R` for `M = k_L G₀ ^ J`, with
`Gal(F/K)` acting faithfully on `L` and `R` together and every place unramified in `L` unramified in
`F`. Then for the conjugacy class `C` of `Gal(L/K)`,
`|∑_{Frob_v ∈ C} q_v^{-s} - (#C / G₀) ∑_v q_v^{-s}| ≤ (#{ℓ ∣ G₀} k / 2 ^ J) ∑_v q_v^{-s} + O(1)`.

The Frobenius `h = Frob_W(F/K)` of a place `W ∣ v` acts on `R` as `x ↦ x ^ p ^ (k deg v)`
(`FinitePlace.frobenius_apply_of_pow_pow_eq_self`) and restricts to `Frob_{W|_L}(L/K)`
(`FinitePlace.restrictNormalHom_frobenius`); if `ℓ ^ J ∤ k deg v` for the primes `ℓ ∣ G₀`, then
no nontrivial power of `h` fixes `R` (`Nat.dvd_div_gcd_of_forall_not_pow_dvd`, faithfulness). So
with `X` the set of such elements of `Gal(F/K)` ("good") and `X_C` those restricting into `C`, the
twisting argument (`isBigO_card_mul_tsum_frobenius_mem_sub`) gives the densities `#X_C / #Gal(F/K)`
and `#X / #Gal(F/K)` up to the places of highly divisible degree, of upper density
`≤ ε = #{ℓ ∣ G₀} k / 2 ^ J` (`exists_forall_tsum_pow_dvd_le`). Hence `#X / #Gal(F/K) ≥ 1 - ε`, and
`#X_C ≥ #X + #res⁻¹(C) - #Gal(F/K)` with `#res⁻¹(C) / #Gal(F/K) = #C / G₀`
(`MonoidHom.card_filter_mem_mul_card`). (Proof of NSW (9.1.3) for function fields; not in NSW.) -/
-- blueprint: thm:ff-twisting
theorem exists_forall_abs_tsum_frobenius_mem_sub_le (p : ℕ) [Fact p.Prime] [CharP K p]
    {L F : Type} [Field L] [Field F] [Algebra K L] [Algebra L F] [Algebra K F]
    [IsScalarTower K L F] [IsGlobalField L] [IsGlobalField F] [FiniteDimensional K L]
    [IsGalois K L] [FiniteDimensional K F] [IsGalois K F]
    {k kL J : ℕ} (hk : constantFieldCard K = p ^ k) (hk0 : 0 < k) (hkL : 0 < kL) (hJ : 0 < J)
    (hR : Nat.card {x : F // x ^ p ^ (kL * Module.finrank K L ^ J) = x} =
      p ^ (kL * Module.finrank K L ^ J))
    (hfaith : ∀ σ : Gal(F/K), (∀ x : L, σ (algebraMap L F x) = algebraMap L F x) →
      (∀ x : F, x ^ p ^ (kL * Module.finrank K L ^ J) = x → σ x = x) → σ = 1)
    (hunr : ∀ v : FinitePlace K, v.IsUnramifiedIn L → v.IsUnramifiedIn F)
    (C : ConjClasses Gal(L/K)) :
    ∃ C₁ : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1,
      |∑' v : {v : FinitePlace K | v.IsUnramifiedIn L ∧
          ∃ w : FinitePlace L, w.comap K = v ∧ w.frobenius K ∈ C.carrier},
          (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) -
        (Nat.card C.carrier / Module.finrank K L : ℝ) *
          ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)| ≤
      ((Module.finrank K L).primeFactors.card * k / 2 ^ J : ℝ) *
          ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) + C₁ := by
  classical
  have : FiniteDimensional L F := .right K L F
  have : IsGalois L F := IsGalois.tower_top_of_isGalois K L F
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  set G₀ := Module.finrank K L with hG₀def
  have hG₀ : 0 < G₀ := Module.finrank_pos
  set M := kL * G₀ ^ J with hMdef
  have hM : 0 < M := by positivity
  set res : Gal(F/K) →* Gal(L/K) := AlgEquiv.restrictNormalHom L
  have hres_surj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective F
  -- the good elements, and those restricting into `C`
  set Good : Gal(F/K) → Prop := fun h ↦ (∃ c : ℕ, ∀ x : F, x ^ p ^ M = x → h x = x ^ p ^ c) ∧
      ∀ j : ℕ, (∀ x : F, x ^ p ^ M = x → (h ^ j) x = x) → h ^ j = 1
  set Xall : Finset Gal(F/K) := Finset.univ.filter Good
  set XC : Finset Gal(F/K) := Finset.univ.filter fun h ↦ Good h ∧ res h ∈ C.carrier
  have hT2C := isBigO_card_mul_tsum_frobenius_mem_sub p hM hR XC
    (fun γ σ hσ ↦ by
      rw [Finset.mem_filter] at hσ ⊢
      exact ⟨Finset.mem_univ _, good_conj p M γ σ hσ.2.1, resC_conj res C γ σ hσ.2.2⟩)
    (fun h hh ↦ (Finset.mem_filter.1 hh).2.1)
  have hT2all := isBigO_card_mul_tsum_frobenius_mem_sub p hM hR Xall
    (fun γ σ hσ ↦ by
      rw [Finset.mem_filter] at hσ ⊢
      exact ⟨Finset.mem_univ _, good_conj p M γ σ hσ.2⟩)
    (fun h hh ↦ (Finset.mem_filter.1 hh).2)
  obtain ⟨CB, hCB⟩ := exists_forall_tsum_pow_dvd_le (K := K) p hk0 (G₀ := G₀) (J := J)
  -- the Frobenius elements of `F`
  have hunrL (v : FinitePlace K) (hv : v.IsUnramifiedIn F) : v.IsUnramifiedIn L := by
    intro w hw
    obtain ⟨W, hW⟩ := FinitePlace.exists_comap_eq (L := F) w
    have hWv : W.comap K = v := by rw [← FinitePlace.comap_comap K (M := L) W, hW, hw]
    have := (FinitePlace.isUnramifiedIn_comap_of_isUnramifiedIn K (E := L) W (hWv ▸ hv)).2
    rwa [hW] at this
  have hFrob (W : FinitePlace F) (hv : (W.comap K).IsUnramifiedIn L) :
      res (W.frobenius K) = (W.comap L).frobenius K ∧
      ((∀ ℓ ∈ G₀.primeFactors, ¬ ℓ ^ J ∣ k * (W.comap K).degree) → Good (W.frobenius K)) :=
    frobenius_res_and_good p hk hk0 hkL hJ hR hfaith hunr W hv
  -- the sets of places
  set SC : Set (FinitePlace K) := {v | v.IsUnramifiedIn L ∧
    ∃ w : FinitePlace L, w.comap K = v ∧ w.frobenius K ∈ C.carrier}
  set SXC : Set (FinitePlace K) := {v | v.IsUnramifiedIn F ∧
    ∃ W : FinitePlace F, W.comap K = v ∧ W.frobenius K ∈ XC}
  set Sall : Set (FinitePlace K) := {v | v.IsUnramifiedIn F ∧
    ∃ W : FinitePlace F, W.comap K = v ∧ W.frobenius K ∈ Xall}
  set B : Set (FinitePlace K) := {v | ∃ ℓ ∈ G₀.primeFactors, ℓ ^ J ∣ k * v.degree}
  set Ram : Set (FinitePlace K) := {v | ¬ v.IsUnramifiedIn F}
  have hRam : Ram.Finite := FinitePlace.finite_setOf_not_isUnramifiedIn K
  have hS1 : SXC ⊆ SC := by
    rintro v ⟨hvF, W, hWv, hWX⟩
    have hvL := hunrL v hvF
    have hWvL : (W.comap K).IsUnramifiedIn L := by rw [hWv]; exact hvL
    refine ⟨hvL, W.comap L, by rw [FinitePlace.comap_comap, hWv], ?_⟩
    rw [← (hFrob W hWvL).1]
    exact (Finset.mem_filter.1 hWX).2.2
  have hS2 : SC ⊆ SXC ∪ B := by
    rintro v ⟨hvL, w, hwv, hwC⟩
    by_cases hB : v ∈ B
    · exact Or.inr hB
    · left
      obtain ⟨W, hW⟩ := FinitePlace.exists_comap_eq (L := F) w
      have hWv : W.comap K = v := by rw [← FinitePlace.comap_comap K (M := L) W, hW, hwv]
      have hWvL : (W.comap K).IsUnramifiedIn L := by rw [hWv]; exact hvL
      obtain ⟨hres, hgood⟩ := hFrob W hWvL
      refine ⟨hunr v hvL, W, hWv, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgood ?_, ?_⟩⟩
      · intro ℓ hℓ hdvd
        exact hB ⟨ℓ, hℓ, hWv ▸ hdvd⟩
      · rw [hres, hW]
        exact hwC
  have hS3 : Set.univ ⊆ Sall ∪ (B ∪ Ram) := by
    intro v _
    by_cases hR' : v ∈ Ram
    · exact Or.inr (Or.inr hR')
    by_cases hB : v ∈ B
    · exact Or.inr (Or.inl hB)
    left
    have hvF : v.IsUnramifiedIn F := not_not.1 hR'
    obtain ⟨W, hWv⟩ := FinitePlace.exists_comap_eq (L := F) v
    have hWvL : (W.comap K).IsUnramifiedIn L := by rw [hWv]; exact hunrL v hvF
    refine ⟨hvF, W, hWv, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hFrob W hWvL).2 ?_⟩⟩
    intro ℓ hℓ hdvd
    exact hB ⟨ℓ, hℓ, hWv ▸ hdvd⟩
  -- the counting
  have hΓc0 : 0 < Fintype.card Gal(F/K) := Fintype.card_pos
  set Γc : ℝ := (Fintype.card Gal(F/K) : ℝ) with hΓcdef
  have hΓc : 0 < Γc := by rw [hΓcdef]; exact_mod_cast hΓc0
  set RC : Finset Gal(F/K) := Finset.univ.filter fun h ↦ res h ∈ C.carrier
  have hXC_eq : XC = Xall ∩ RC := by
    ext h
    simp only [XC, Xall, RC, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
  have hcard1 : Xall.card + RC.card ≤ XC.card + Fintype.card Gal(F/K) := by
    have h1 := Finset.card_union_add_card_inter Xall RC
    have h2 : (Xall ∪ RC).card ≤ Fintype.card Gal(F/K) := Finset.card_le_univ _
    rw [← hXC_eq] at h1
    omega
  have hcard2 : XC.card ≤ RC.card := by
    rw [hXC_eq]
    exact Finset.card_le_card Finset.inter_subset_right
  have hcard3 : (RC.card : ℝ) * G₀ = Nat.card C.carrier * Γc := by
    have h := MonoidHom.card_filter_mem_mul_card res hres_surj
      (Finset.univ.filter fun g ↦ g ∈ C.carrier)
    have e1 : (Finset.univ.filter fun g : Gal(F/K) ↦
        res g ∈ Finset.univ.filter fun g ↦ g ∈ C.carrier) = RC := by
      ext g
      simp only [RC, Finset.mem_filter, Finset.mem_univ, true_and]
    have e2 : (Finset.univ.filter fun g : Gal(L/K) ↦ g ∈ C.carrier).card = Nat.card C.carrier := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have e3 : Fintype.card Gal(L/K) = G₀ := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    rw [e1, e2, e3] at h
    rw [hΓcdef]
    exact_mod_cast h
  set γ : ℝ := (Nat.card C.carrier : ℝ) / G₀
  set ε : ℝ := (G₀.primeFactors.card * k / 2 ^ J : ℝ)
  have hG₀' : (0 : ℝ) < G₀ := by exact_mod_cast hG₀
  have hRC : (RC.card : ℝ) / Γc = γ := by
    rw [div_eq_div_iff hΓc.ne' hG₀'.ne', hcard3]
  have ha_le : (XC.card : ℝ) / Γc ≤ γ := by
    rw [← hRC]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard2) hΓc.le
  have ha_ge : (Xall.card : ℝ) / Γc + γ - 1 ≤ (XC.card : ℝ) / Γc := by
    rw [← hRC]
    have h1 : (Xall.card : ℝ) + RC.card ≤ XC.card + Γc := by rw [hΓcdef]; exact_mod_cast hcard1
    rw [← add_div, div_sub_one hΓc.ne', div_le_div_iff_of_pos_right hΓc]
    linarith
  -- the analytic estimates
  have hP := FinitePlace.tendsto_tsum_rpow_neg_atTop (K := K) p
  obtain ⟨D₁, hD₁⟩ := hT2C.bound
  obtain ⟨D₂, hD₂⟩ := hT2all.bound
  obtain ⟨D₃, hD₃⟩ := (isBigO_tsum_sub_tsum_of_finite (K := K) p (S := Ram) (T := ∅)
    (by rw [Set.sdiff_empty]; exact hRam) (by rw [Set.empty_sdiff]; exact Set.finite_empty)).bound
  have hNat : (Nat.card Gal(F/K) : ℝ) = Γc := by rw [Nat.card_eq_fintype_card]
  -- the good elements have density at least `1 - ε`
  have hb : 1 - ε - (Xall.card : ℝ) / Γc ≤ 0 := by
    refine nonpos_of_eventually_mul_le_of_tendsto_atTop hP
      (C := D₂ / Γc + CB + D₃) ?_
    filter_upwards [hD₂, hCB, hD₃, self_mem_nhdsWithin] with s h2 hB' h3 (hs1 : 1 < s)
    rw [norm_one, mul_one, Real.norm_eq_abs, hNat] at h2
    rw [norm_one, mul_one, Real.norm_eq_abs, show (∑' v : (∅ : Set (FinitePlace K)),
      (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s)) = 0 from tsum_empty,
      sub_zero] at h3
    obtain ⟨hU, -⟩ := tsum_union_le_and_mono (K := K) p hs1 Sall (B ∪ Ram)
    obtain ⟨hU', -⟩ := tsum_union_le_and_mono (K := K) p hs1 B Ram
    obtain ⟨-, hmono⟩ := tsum_union_le_and_mono (K := K) p hs1 Set.univ (Sall ∪ (B ∪ Ram))
    have hP' := hmono hS3
    rw [tsum_univ (f := fun w : FinitePlace K ↦
      (Nat.card (IsLocalRing.ResidueField w.val) : ℝ) ^ (-s))] at hP'
    have h2' := (abs_le.1 h2).2
    have hRam' := (abs_le.1 h3).2
    have e : ∑' v : Sall, (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) ≤
        ((Xall.card : ℝ) / Γc) * ∑' v : FinitePlace K,
          (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) + D₂ / Γc := by
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hΓc]
      linarith
    nlinarith
  have ha : γ - ε ≤ (XC.card : ℝ) / Γc := by linarith
  refine ⟨D₁ / Γc + max CB 0, ?_⟩
  filter_upwards [hD₁, hCB, hP.eventually_ge_atTop 0, self_mem_nhdsWithin] with s h1 hB' hP0
    (hs1 : 1 < s)
  rw [norm_one, mul_one, Real.norm_eq_abs, hNat] at h1
  obtain ⟨hU, -⟩ := tsum_union_le_and_mono (K := K) p hs1 SXC B
  obtain ⟨-, hmono⟩ := tsum_union_le_and_mono (K := K) p hs1 SXC SC
  have hlow := hmono hS1
  obtain ⟨-, hmono'⟩ := tsum_union_le_and_mono (K := K) p hs1 SC (SXC ∪ B)
  have hup := hmono' hS2
  set P := ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)
  set Z := ∑' v : SXC, (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s)
  have hZ1 : Z ≤ ((XC.card : ℝ) / Γc) * P + D₁ / Γc := by
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hΓc]
    linarith [(abs_le.1 h1).2]
  have hZ2 : ((XC.card : ℝ) / Γc) * P - D₁ / Γc ≤ Z := by
    rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ hΓc]
    linarith [(abs_le.1 h1).1]
  have hm1 : (γ - ε) * P ≤ ((XC.card : ℝ) / Γc) * P := mul_le_mul_of_nonneg_right ha hP0
  have hm2 : ((XC.card : ℝ) / Γc) * P ≤ γ * P := mul_le_mul_of_nonneg_right ha_le hP0
  rw [sub_mul] at hm1
  have hmax := le_max_left CB 0
  have hmax' := le_max_right CB 0
  rw [abs_le]
  constructor <;> linarith

/-- **Čebotarev up to `ε = #{ℓ ∣ [L : K]} k / 2 ^ J`**, for a global function field `K` with
constant field of order `p ^ k` and a finite Galois extension `L / K`: apply
`exists_forall_abs_tsum_frobenius_mem_sub_le` to the constant-field extension
`F = L 𝔽_{q_L ^ N}`, `N = [L : K] ^ J` (`FunctionField.constantFieldExtension`), which is Galois
over `K` (the splitting field of `T (X ^ {q_L ^ N} - X)` for a separable `T` with splitting field
`L`, `Polynomial.IsSplittingField.mul`), contains the `p ^ M = q_L ^ N` roots of `X ^ (p ^ M) - X`
(`FunctionField.natCard_setOf_pow_eq_self_constantFieldExtension`), is generated over `L` by them
(`FunctionField.algEquiv_ext_constantFieldExtension`) and is unramified over `L`
(`FunctionField.isUnramifiedIn_constantFieldExtension`). (Proof of NSW (9.1.3) for function fields;
not in NSW.) -/
-- blueprint: thm:ff-twisting
theorem exists_forall_abs_tsum_frobenius_mem_conjClass_sub_le (p : ℕ) [Fact p.Prime] [CharP K p]
    (L : Type) [Field L] [IsGlobalField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (C : ConjClasses Gal(L/K)) {k : ℕ} (hk : constantFieldCard K = p ^ k) (hk0 : 0 < k) {J : ℕ}
    (hJ : 0 < J) :
    ∃ C₁ : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1,
      |∑' v : {v : FinitePlace K | v.IsUnramifiedIn L ∧
          ∃ w : FinitePlace L, w.comap K = v ∧ w.frobenius K ∈ C.carrier},
          (Nat.card (IsLocalRing.ResidueField v.val.val) : ℝ) ^ (-s) -
        (Nat.card C.carrier / Module.finrank K L : ℝ) *
          ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s)| ≤
      ((Module.finrank K L).primeFactors.card * k / 2 ^ J : ℝ) *
          ∑' v : FinitePlace K, (Nat.card (IsLocalRing.ResidueField v.val) : ℝ) ^ (-s) + C₁ := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  set N := Module.finrank K L ^ J
  have hN : 0 < N := pow_pos Module.finrank_pos J
  set F := FunctionField.constantFieldExtension L N
  obtain ⟨hfd, hgal, -, -⟩ := FunctionField.isCyclic_constantFieldExtension L p N hN
  have : FiniteDimensional K F := FiniteDimensional.trans K L F
  have : IsGlobalField F := IsGlobalField.of_finiteDimensional L F
  -- `F / K` is Galois
  have : IsGalois K F := by
    obtain ⟨T, hTsep, hT⟩ := IsGalois.is_separable_splitting_field K L
    have hQ : (Polynomial.X ^ constantFieldCard L ^ N - Polynomial.X : K[X]).map (algebraMap K L) =
        Polynomial.X ^ constantFieldCard L ^ N - Polynomial.X := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
    have : IsSplittingField L F ((Polynomial.X ^ constantFieldCard L ^ N -
        Polynomial.X : K[X]).map (algebraMap K L)) := by
      rw [hQ]
      exact FunctionField.isSplittingField_constantFieldExtension L p hN
    have hq1 : 1 < constantFieldCard L ^ N :=
      Nat.one_lt_pow hN.ne' (one_lt_constantFieldCard (K := L) p)
    have := Polynomial.IsSplittingField.mul (F := K) (K := L) F T
      (Polynomial.X ^ constantFieldCard L ^ N - Polynomial.X) hTsep.ne_zero
      (X_pow_sub_X_ne_zero hq1)
    have : Normal K F := Normal.of_isSplittingField
      (T * (Polynomial.X ^ constantFieldCard L ^ N - Polynomial.X))
    have : Algebra.IsSeparable K F := Algebra.IsSeparable.trans K L F
    exact IsGalois.mk
  obtain ⟨kL, hkL, hqL⟩ := IsGlobalField.exists_constantFieldCard_eq_pow L p
  have hqN : constantFieldCard L ^ N = p ^ (kL * N) := by rw [hqL, ← pow_mul]
  have hR : Nat.card {x : F // x ^ p ^ (kL * Module.finrank K L ^ J) = x} =
      p ^ (kL * Module.finrank K L ^ J) := by
    have h := FunctionField.natCard_setOf_pow_eq_self_constantFieldExtension L p hN (dvd_refl N)
    rw [hqN] at h
    exact h
  have hfaith : ∀ σ : Gal(F/K), (∀ x : L, σ (algebraMap L F x) = algebraMap L F x) →
      (∀ x : F, x ^ p ^ (kL * Module.finrank K L ^ J) = x → σ x = x) → σ = 1 := by
    intro σ hL hσR
    let τ : Gal(F/L) := AlgEquiv.ofCommutes σ.toRingEquiv hL
    have hτ : τ = 1 := FunctionField.algEquiv_ext_constantFieldExtension L p hN fun x hx ↦ by
      rw [hqN] at hx
      exact hσR x hx
    refine AlgEquiv.ext fun x ↦ ?_
    have := congrArg (fun φ : Gal(F/L) ↦ φ x) hτ
    exact this
  have hunr : ∀ v : FinitePlace K, v.IsUnramifiedIn L → v.IsUnramifiedIn F := by
    intro v hv W hW
    rw [FinitePlace.ramificationIdx_eq_mul K (E := L) W,
      FunctionField.isUnramifiedIn_constantFieldExtension L p N hN (W.comap L) W rfl,
      hv (W.comap L) (by rw [FinitePlace.comap_comap, hW])]
  exact exists_forall_abs_tsum_frobenius_mem_sub_le p hk hk0 hkL hJ hR hfaith hunr C

end FunctionField
