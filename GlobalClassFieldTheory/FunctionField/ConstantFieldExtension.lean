/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.IdeleNorm
public import GlobalClassFieldTheory.Galois.PlacesOver
public import LocalClassFieldTheory.Foundations.Basic

import GlobalClassFieldTheory.Galois.DecompositionGroup

/-!
# Constant-field extensions of global function fields

For a global function field `K` with constant field `κ` of order `q` and `r ≥ 1`, the
constant-field extension `K 𝔽_{q^r} ⊆ Kˢᵉᵖ` is cyclic of degree `r`, unramified at every place, with
local degree `r / gcd(r, deg v)` at a place `v` of degree `deg v` (NSW VIII §1 before (8.1.9):
`k(μ)`, `G(k(μ)|k) ≅ Ẑ`).

## Main definitions

* `FunctionField.constantFieldExtension`: `K 𝔽_{q^r}`.

## Main statements

* `FunctionField.isCyclic_constantFieldExtension`,
  `FunctionField.isUnramifiedIn_constantFieldExtension`,
  `FunctionField.localDegree_constantFieldExtension`; the local statement behind the last two is
  `FunctionField.ramificationIdx_and_finrank_completion_constantFieldExtension` (`e(w|v) = 1` and
  `[L_w : K_v] = r / gcd(r, deg v)`).
* The constant field `κ = algebraicClosure (⊥ : Subfield K) K`:
  `IsGlobalField.finite_algebraicClosure`, `IsGlobalField.exists_constantFieldCard_eq_pow`
  (`q = p ^ k`, `k ≥ 1`), `IsGlobalField.pow_constantFieldCard_of_mem` (`c ^ q = c` on `κ`),
  `mem_algebraicClosure_bot_of_pow_eq_self`, and
  `IsGlobalField.FinitePlace.natCard_residueField_eq_pow_degree`,
  `IsGlobalField.FinitePlace.degree_pos` (`#κ(v) = q ^ deg v`, `deg v ≥ 1`). On the way
  `ValuationSubring.mem_of_isAlgebraic_bot` (in characteristic `p` every valuation subring
  contains `κ`) and `ValuationSubring.exists_natCard_residueField_eq_pow` (its residue field is a
  `κ`-vector space).
* Finite fields inside fields: `IsSepClosed.natCard_pow_eq_self` (`X ^ N - X` has `N` roots in a
  separably closed field of characteristic `p ∣ N`), `exists_apply_eq_of_pow_eq_self` (`N`
  distinct roots of `X ^ N - X` are all of them), `isIntegral_of_pow_eq_self`,
  `pow_pow_eq_self_of_dvd`, `Module.finrank_le_finrank_of_span_range_eq_top`.
* Local fields: `LocalField.mem_range_algebraMap_of_pow_eq_self` (the Teichmüller lifts: every
  root of `X ^ #𝓀[K] - X` in an extension of a local field `K` lies in `K`),
  `LocalField.exists_natCard_residueField_eq_pow` (a finite field embeds into the residue field);
  `IsGlobalField.FinitePlace.span_image_algebraMap_completion_eq_top` (`L_w = K_v · S` when `S`
  spans `L` over `K`).

## Implementation notes

This file formalises the node `def:ff-constant-extension` of blueprint chapter
`chap:ideal-theoretic`. It is imported by the reciprocity law (chapter `chap:invariant-map`).
`K 𝔽_{q^r}` is generated over `K` by the roots of `X^{q^r} - X` in `Kˢᵉᵖ`, with
`q = IsGlobalField.constantFieldCard K`; function fields are singled out by a positive
characteristic.

The proofs follow NSW, through the subfield `R = 𝔽_{q^r} = {x | x ^ q ^ r = x}` of
`L = K 𝔽_{q^r}`, realised as the fixed points of a power of the Frobenius
(`RingHom.eqLocusField` of `iterateFrobenius`, `q = p ^ k`). The constant field `κ` is the relative
algebraic closure `algebraicClosure (⊥ : Subfield K) K` (whose subalgebra is the
`integralClosure` of `constantFieldCard`); it lies in every valuation subring and embeds into
every residue field, so it is finite as soon as `K` has one finite place, and `#κ(v) = q ^ deg v`.

* *Cyclic of degree `r`.* `X^{q^r} - X` is separable and splits in `Kˢᵉᵖ`, so `L` is its
  splitting field over `K`, finite and Galois, and `#R = q ^ r`. `Gal(L/K)` acts faithfully on `R`
  (which generates `L`), with fixed points `R ∩ K = κ` (an element of `K` with `x ^ q ^ r = x` is
  algebraic over the prime field). Artin's theorem (`FixedPoints.finrank_eq_card`) gives
  `q ^ r = #R = #κ ^ [R : κ] = q ^ #Gal(L/K)`, so `[L : K] = #Gal(L/K) = r`, and
  `Gal(L/K) ≃ Gal(R/κ)` (`FixedPoints.toAlgAutMulEquiv`) is cyclic, as is every Galois group of a
  finite field. This is NSW's `G(k𝔽_{q^r}|k) ≅ G(𝔽_{q^r}|𝔽_q)`, the finite layers of
  `G(k(μ)|k) ≅ Ẑ`.
* *Local degree and ramification.* At `w ∣ v` put `d = deg v`, `g = gcd(r, d)`. The residue field of
  `L_w` contains a copy of `R` (`LocalField.exists_natCard_residueField_eq_pow`), so
  `q ^ (d f) = #𝓀[L_w]` is a power of `q ^ r` and `r / g ∣ f(w|v)`. Conversely `L_w` is spanned over
  `K_v` by `R` (`span_image_algebraMap_completion_eq_top`), `R` is spanned by `r / g` elements over
  `R_g = 𝔽_{q^g}`, and `R_g ⊆ K_v`: its elements are roots of `X ^ (q ^ d) - X`, and `K_v` contains
  all `q ^ d` of them (the Teichmüller lifts of `𝓀[K_v]`,
  `LocalField.mem_range_algebraMap_of_pow_eq_self`). So
  `e f = [L_w : K_v] ≤ r / g ≤ f` (`Module.finrank_le_finrank_of_span_range_eq_top`), whence
  `e = 1` and `[L_w : K_v] = f = r / g`. Deviation from NSW, which reads both off the residue field
  extension of the unramified `K_v(μ_{q^r - 1}) / K_v`: here unramifiedness is a consequence of the
  two inequalities rather than an input, and the intrinsic `e(w|v)` is local-cft's
  `LocalField.ramificationIdx` of `L_w / K_v` by `FinitePlace.ramificationIdx_eq_localField`
  (`GlobalClassFieldTheory.Galois.DecompositionGroup`, imported for the proofs).

The general helpers (finite fields in fields, the constants in valuation subrings, Teichmüller
lifts) are `dashboard/upstream-suggestions.md`, S60; the two `LocalField` lemmas are
dependency-change candidates for local-cft (next to `LocalField.IsUnramified.isSplittingField`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1,
  before (8.1.9)

## Tags

function field, constant field extension, unramified, cyclic
-/

@[expose] public noncomputable section

open IsDedekindDomain Polynomial ValuativeRel

section PowEqSelf

/-- A root of `X ^ N - X` (`N > 1`) is integral over any nontrivial base ring. (Not in NSW;
standard.) -/
-- blueprint: def:ff-constant-extension
theorem isIntegral_of_pow_eq_self {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Nontrivial R] {N : ℕ} (hN : 1 < N) {x : A} (hx : x ^ N = x) : IsIntegral R x :=
  ⟨X ^ N - X, monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hN), by simp [hx]⟩

/-- If `x ^ q ^ a = x` and `a ∣ b`, then `x ^ q ^ b = x`: a root of `X ^ (q ^ a) - X` is a root
of `X ^ (q ^ b) - X`. (Not in NSW; standard.) -/
-- blueprint: def:ff-constant-extension
theorem pow_pow_eq_self_of_dvd {M : Type*} [Monoid M] {x : M} {q a b : ℕ} (h : x ^ q ^ a = x)
    (hab : a ∣ b) : x ^ q ^ b = x := by
  obtain ⟨c, rfl⟩ := hab
  induction c with
  | zero => simp
  | succ c ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

/-- An injective family of `N` roots of `X ^ N - X` (`N > 1`) in a field contains every root:
`X ^ N - X` has at most `N` roots. (Not in NSW; standard.) -/
-- blueprint: def:ff-constant-extension
theorem exists_apply_eq_of_pow_eq_self {F ι : Type*} [Field F] [Fintype ι] {N : ℕ} (hN : 1 < N)
    {f : ι → F} (hf : Function.Injective f) (hcard : Fintype.card ι = N)
    (hroot : ∀ i, f i ^ N = f i) {x : F} (hx : x ^ N = x) : ∃ i, f i = x := by
  classical
  by_contra! hne
  have hP : (X ^ N - X : F[X]) ≠ 0 := X_pow_sub_X_ne_zero hN
  have hmem (y : F) (hy : y ^ N = y) : y ∈ (X ^ N - X : F[X]).roots := by
    rw [mem_roots hP, IsRoot.def]
    simp [hy]
  have := card_le_degree_of_subset_roots (p := (X ^ N - X : F[X]))
    (Z := insert x (Finset.univ.image f)) fun y hy ↦ by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hmem _ hx
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        exact hmem _ (hroot i)
  rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_image_of_injective _ hf,
    Finset.card_univ, hcard, natDegree_X_pow_sub_X hN] at this
  omega

/-- In a separably closed field of characteristic `p`, the polynomial `X ^ N - X` (`p ∣ N`,
`N > 1`) has exactly `N` roots: it is separable (its derivative is `-1`), so it splits with
distinct roots. (Not in NSW; standard.) -/
-- blueprint: def:ff-constant-extension
theorem IsSepClosed.natCard_pow_eq_self {F : Type*} [Field F] [IsSepClosed F] (p : ℕ)
    [CharP F p] {N : ℕ} (hpN : p ∣ N) (hN : 1 < N) : Nat.card {x : F // x ^ N = x} = N := by
  have hP : (X ^ N - X : F[X]).Separable := galois_poly_separable p N hpN
  have h := card_rootSet_eq_natDegree (K := F) hP
    (by simpa using IsSepClosed.splits_of_separable _ hP)
  rw [natDegree_X_pow_sub_X hN, ← Nat.card_eq_fintype_card] at h
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)).trans h
  rw [mem_rootSet_of_ne (X_pow_sub_X_ne_zero hN)]
  simp [sub_eq_zero]

/-- Let `ψ : R → B` be a ring map from a field `R` into an `A`-algebra `B` whose image spans `B`
over `A`, and let `F ⊆ R` be a subfield over which `R` is finite and whose image lies in `A`. Then
`[B : A] ≤ [R : F]`: the image of an `F`-basis of `R` spans `B` over `A`. (Not in NSW; standard
linear algebra.) -/
-- blueprint: def:ff-constant-extension
theorem Module.finrank_le_finrank_of_span_range_eq_top {A B R : Type*} [Field A] [Ring B]
    [Algebra A B] [Field R] (ψ : R →+* B) (F : Subfield R) [Module.Finite F R]
    (hF : ∀ x : F, ψ x ∈ Set.range (algebraMap A B))
    (hspan : Submodule.span A (Set.range ψ) = ⊤) :
    Module.finrank A B ≤ Module.finrank F R := by
  let b := Module.finBasis F R
  have hψ (x : R) : ψ x ∈ Submodule.span A (Set.range (ψ ∘ b)) := by
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    obtain ⟨a, ha⟩ := hF (b.repr x i)
    rw [Subfield.smul_def, smul_eq_mul, map_mul, ← ha, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have htop : Submodule.span A (Set.range (ψ ∘ b)) = ⊤ :=
    eq_top_iff.2 (hspan ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hψ))
  exact (finrank_le_of_span_eq_top htop).trans_eq (Fintype.card_fin _)

/-- A root of `X ^ N - X` (`N > 1`) in a field `K` is algebraic over the prime field: it lies in
the relative algebraic closure `algebraicClosure (⊥ : Subfield K) K`, the constant field when `K`
is a function field. (Not in NSW; standard.) -/
-- blueprint: def:ff-constant-extension
theorem mem_algebraicClosure_bot_of_pow_eq_self {K : Type*} [Field K] {N : ℕ} (hN : 1 < N)
    {x : K} (hx : x ^ N = x) : x ∈ algebraicClosure (⊥ : Subfield K) K :=
  (mem_algebraicClosure_iff ..).2 ((isIntegral_of_pow_eq_self (R := ℤ) hN hx).tower_top).isAlgebraic

end PowEqSelf

namespace ValuationSubring

variable {K : Type*} [Field K]

/-- In characteristic `p`, every valuation subring of `K` contains the elements of `K` algebraic
over the prime field: they are integral over the prime field, whose elements are roots of
`X ^ p - X`, hence integral over `ℤ`, and valuation subrings are integrally closed. (Not in NSW;
standard: the constants of a function field are integral at every place.) -/
-- blueprint: def:ff-constant-extension
theorem mem_of_isAlgebraic_bot (p : ℕ) [Fact p.Prime] [CharP K p] (A : ValuationSubring K)
    {x : K} (hx : IsAlgebraic (⊥ : Subfield K) x) : x ∈ A := by
  refine A.mem_of_isIntegral (S := (⊥ : Subfield K)) (fun s ↦ ?_) hx.isIntegral
  have hs : (s : K) ∈ (frobenius K p).eqLocusField (RingHom.id K) :=
    (bot_le : (⊥ : Subfield K) ≤ _) s.property
  rw [RingHom.mem_eqLocusField, frobenius_def, RingHom.id_apply] at hs
  exact A.mem_of_isIntegral (S := ℤ) (fun n ↦ by simp)
    (isIntegral_of_pow_eq_self (Fact.out : p.Prime).one_lt hs)

/-- In characteristic `p`, the residue field of a valuation subring `A` of `K`, if finite, has
order a power of the order of the constants `algebraicClosure (⊥ : Subfield K) K`: these lie in
`A` (`mem_of_isAlgebraic_bot`) and form a field, so they embed into the residue field, which is a
vector space over their image. (Not in NSW; standard.) -/
-- blueprint: def:ff-constant-extension
theorem exists_natCard_residueField_eq_pow (p : ℕ) [Fact p.Prime] [CharP K p]
    (A : ValuationSubring K) [Finite (IsLocalRing.ResidueField A)] :
    ∃ t, Nat.card (IsLocalRing.ResidueField A) =
      Nat.card (algebraicClosure (⊥ : Subfield K) K) ^ t := by
  let φ : algebraicClosure (⊥ : Subfield K) K →+* IsLocalRing.ResidueField A :=
    (IsLocalRing.residue A).comp
      (((algebraicClosure (⊥ : Subfield K) K).val : _ →+* K).codRestrict A fun x ↦
        A.mem_of_isAlgebraic_bot p ((mem_algebraicClosure_iff ..).1 x.property))
  refine ⟨Module.finrank φ.fieldRange (IsLocalRing.ResidueField A), ?_⟩
  have h : Nat.card φ.fieldRange = Nat.card (algebraicClosure (⊥ : Subfield K) K) := by
    rw [← SetLike.coe_sort_coe, RingHom.coe_fieldRange, Nat.card_range_of_injective φ.injective]
  rw [Module.natCard_eq_pow_finrank (K := φ.fieldRange), h]

end ValuationSubring

namespace LocalField

/-- **Teichmüller lifts.** In any field extension `L` of a nonarchimedean local field `K` with
residue field of order `Q`, every root of `X ^ Q - X` lies in `K`: the residue classes of `K` lift
to `Q` distinct roots of `X ^ Q - X` in `𝒪[K]` (`LocalField.exists_pow_eq_self_sub_mem`), and
`X ^ Q - X` has no other roots in the field `L`. (Not in NSW; standard. Dependency-change candidate:
belongs in local-cft next to `LocalField.IsUnramified.isSplittingField`.) -/
-- blueprint: def:ff-constant-extension
theorem mem_range_algebraMap_of_pow_eq_self (K L : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [Algebra K L] {x : L}
    (hx : x ^ Nat.card 𝓀[K] = x) : x ∈ Set.range (algebraMap K L) := by
  classical
  have := Fintype.ofFinite 𝓀[K]
  have hQ1 : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  have hQ : ((Nat.card 𝓀[K] : ℕ) : 𝒪[K]) ∈ 𝓂[K] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, Nat.card_eq_fintype_card]
    exact FiniteField.cast_card_eq_zero _
  have hlift (a : 𝓀[K]) :
      ∃ t : 𝒪[K], t ^ Nat.card 𝓀[K] = t ∧ IsLocalRing.residue 𝒪[K] t = a := by
    obtain ⟨a₀, rfl⟩ := IsLocalRing.residue_surjective a
    obtain ⟨t, ht, hta⟩ := exists_pow_eq_self_sub_mem K hQ a₀ (by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, Nat.card_eq_fintype_card,
        FiniteField.pow_card, sub_self])
    exact ⟨t, ht, by rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]; exact hta⟩
  choose T hT hTres using hlift
  obtain ⟨a, ha⟩ := exists_apply_eq_of_pow_eq_self hQ1 (f := fun a ↦ algebraMap K L (T a))
    (fun a b h ↦ by rw [← hTres a, ← hTres b, Subtype.ext ((algebraMap K L).injective h)])
    Nat.card_eq_fintype_card.symm (fun a ↦ by rw [← map_pow, ← SubmonoidClass.coe_pow, hT]) hx
  exact ⟨T a, ha⟩

/-- A finite field `F` mapping into a nonarchimedean local field `L` embeds into its residue
field, so `#𝓀[L]` is a power of `#F`: the elements of `F` are roots of `X ^ #F - X`, hence
integral (`LocalField.mem_integer_of_pow_eq_self`), and a ring map out of a field is injective.
(Not in NSW; standard. Dependency-change candidate for local-cft.) -/
-- blueprint: def:ff-constant-extension
theorem exists_natCard_residueField_eq_pow (L : Type) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] {F : Type*} [Field F] [Finite F]
    (φ : F →+* L) : ∃ t, Nat.card 𝓀[L] = Nat.card F ^ t := by
  have := Fintype.ofFinite F
  have hF : 1 < Nat.card F := Finite.one_lt_card
  have hint (x : F) : φ x ∈ 𝒪[L] :=
    mem_integer_of_pow_eq_self L hF (by
      rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card])
  let ψ : F →+* 𝓀[L] := (IsLocalRing.residue 𝒪[L]).comp (φ.codRestrict 𝒪[L] hint)
  have hψ : Nat.card ψ.fieldRange = Nat.card F := by
    rw [← SetLike.coe_sort_coe, RingHom.coe_fieldRange, Nat.card_range_of_injective ψ.injective]
  have : Module.Finite ψ.fieldRange 𝓀[L] := Module.Finite.of_finite
  exact ⟨Module.finrank ψ.fieldRange 𝓀[L], hψ ▸ Module.natCard_eq_pow_finrank⟩

end LocalField

namespace IsGlobalField

variable (K : Type) [Field K]

/-- A global field of characteristic `p` has a finite place: one over the `t`-adic place of
`𝔽_p(t)` (`FinitePlace.exists_comap_eq`). (NSW VIII §1, implicit.) -/
-- blueprint: def:ff-constant-extension
theorem FinitePlace.nonempty_of_charP [IsGlobalField K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    Nonempty (FinitePlace K) := by
  obtain _ | ⟨p', _, _, _⟩ := IsGlobalField.out (K := K)
  · -- number fields have characteristic zero
    exact absurd (CharP.cast_eq_zero K p) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨w, -⟩ := FinitePlace.exists_comap_eq (L := K)
    ((Polynomial.idealX (ZMod p')).toFinitePlace (RatFunc (ZMod p')))
  exact ⟨w⟩

/-- `q = constantFieldCard K` is the order of the relative algebraic closure
`algebraicClosure (⊥ : Subfield K) K` of the prime field, the constant field `κ` as a field (its
subalgebra is the `integralClosure` of the definition). -/
-- blueprint: def:ff-constant-extension
theorem constantFieldCard_eq_natCard_algebraicClosure :
    constantFieldCard K = Nat.card (algebraicClosure (⊥ : Subfield K) K) := by
  unfold constantFieldCard
  rw [← algebraicClosure_toSubalgebra]
  rfl

/-- The constant field `κ` of a global function field is finite: it embeds into the (finite)
residue field of any finite place (`ValuationSubring.exists_natCard_residueField_eq_pow`, with a
place from `FinitePlace.nonempty_of_charP`). (NSW VIII §1: "the constant field `𝔽_q`".) -/
-- blueprint: def:ff-constant-extension
theorem finite_algebraicClosure [IsGlobalField K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    Finite (algebraicClosure (⊥ : Subfield K) K) := by
  obtain ⟨u⟩ := FinitePlace.nonempty_of_charP K p
  have := u.finite_residueField
  obtain ⟨t, ht⟩ := u.val.exists_natCard_residueField_eq_pow p
  refine Nat.finite_of_card_ne_zero fun h ↦ ?_
  have h2 : 1 < Nat.card (IsLocalRing.ResidueField u.val) := Finite.one_lt_card
  rw [ht, h] at h2
  rcases t with _ | t <;> simp at h2

/-- The order of the constant field of a global function field of characteristic `p` is a power
`q = p ^ k`, `k ≥ 1`, of `p` (`FiniteField.card`). -/
-- blueprint: def:ff-constant-extension
theorem exists_constantFieldCard_eq_pow [IsGlobalField K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ k, 0 < k ∧ constantFieldCard K = p ^ k := by
  have := finite_algebraicClosure K p
  have := Fintype.ofFinite (algebraicClosure (⊥ : Subfield K) K)
  obtain ⟨n, -, hn⟩ := FiniteField.card (algebraicClosure (⊥ : Subfield K) K) p
  exact ⟨n, n.pos, by
    rw [constantFieldCard_eq_natCard_algebraicClosure, Nat.card_eq_fintype_card, hn]⟩

/-- The constants `c ∈ κ` of a global function field satisfy `c ^ q = c`, `q = #κ`
(`FiniteField.pow_card`). -/
-- blueprint: def:ff-constant-extension
theorem pow_constantFieldCard_of_mem [IsGlobalField K] (p : ℕ) [Fact p.Prime] [CharP K p] {x : K}
    (hx : x ∈ algebraicClosure (⊥ : Subfield K) K) : x ^ constantFieldCard K = x := by
  have := finite_algebraicClosure K p
  have := Fintype.ofFinite (algebraicClosure (⊥ : Subfield K) K)
  have h := FiniteField.pow_card (⟨x, hx⟩ : algebraicClosure (⊥ : Subfield K) K)
  rw [← Nat.card_eq_fintype_card, ← constantFieldCard_eq_natCard_algebraicClosure] at h
  exact congrArg Subtype.val h

/-- `#κ(v) = q ^ deg v` at a finite place `v` of a global function field: the residue field
`κ(v)` is a vector space over the constant field `κ`
(`ValuationSubring.exists_natCard_residueField_eq_pow`), and `deg v = log_q #κ(v)` by definition.
(NSW VIII §1: `deg 𝔭 = [κ(𝔭) : 𝔽_q]`.) -/
-- blueprint: def:ff-constant-extension
theorem FinitePlace.natCard_residueField_eq_pow_degree [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (v : FinitePlace K) :
    Nat.card (IsLocalRing.ResidueField v.val) = constantFieldCard K ^ v.degree := by
  have := v.finite_residueField
  obtain ⟨k, hk, hq⟩ := exists_constantFieldCard_eq_pow K p
  have hq1 : 1 < constantFieldCard K := hq ▸ Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
  obtain ⟨t, ht⟩ := v.val.exists_natCard_residueField_eq_pow p
  rw [← constantFieldCard_eq_natCard_algebraicClosure] at ht
  rw [FinitePlace.degree, ht, Nat.log_pow hq1]

/-- The degree `deg v = [κ(v) : κ]` of a finite place of a global function field is positive
(`#κ(v) > 1`). -/
-- blueprint: def:ff-constant-extension
theorem FinitePlace.degree_pos [IsGlobalField K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (v : FinitePlace K) : 0 < v.degree := by
  have := v.finite_residueField
  have h := v.natCard_residueField_eq_pow_degree K p
  have h2 : 1 < Nat.card (IsLocalRing.ResidueField v.val) := Finite.one_lt_card
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [h, h0, pow_zero] at h2
  exact lt_irrefl _ h2

variable {K}

/-- For `L / K` finite and a finite place `w` of `L` over `v = w|_K`, if `S` spans `L` over `K`,
then its image spans `L_w` over `K_v`: `L_w` is spanned by the image of a `K`-basis of `L`
(`HeightOneSpectrum.adicCompletion.span_range_algebraMap_eq_top`; NSW VIII §1:
`K_𝔓 = i_𝔓(K) k_𝔭`), which lies in the `K`-span of `S`. -/
-- blueprint: def:ff-constant-extension
theorem FinitePlace.span_image_algebraMap_completion_eq_top {L : Type} [Field L] [Algebra K L]
    [FiniteDimensional K L] (w : FinitePlace L) {S : Set L} (hS : Submodule.span K S = ⊤) :
    Submodule.span (w.comap K).completion (algebraMap L w.completion '' S) = ⊤ := by
  let := FinitePlace.algebraOfLiesOver (w.comap K) w
  have h := HeightOneSpectrum.adicCompletion.span_range_algebraMap_eq_top K L
    (w.comap K).toHeightOneSpectrum w.toHeightOneSpectrum (Module.finBasis K L)
  refine eq_top_iff.2 (h ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_))
  let f : L →ₗ[K] w.completion := (IsScalarTower.toAlgHom K L w.completion).toLinearMap
  have hmem : f (Module.finBasis K L i) ∈ (Submodule.span K S).map f :=
    Submodule.mem_map_of_mem (hS ▸ Submodule.mem_top)
  rw [Submodule.map_span] at hmem
  exact Submodule.span_le_restrictScalars K (w.comap K).completion _ hmem

end IsGlobalField

namespace FunctionField

variable (K : Type) [Field K]

/-- The **constant-field extension** `K 𝔽_{q^r} ⊆ Kˢᵉᵖ` of degree `r` of a global function field
with constant field of order `q`: generated by the roots of `X^{q^r} - X`. (NSW VIII §1 before
(8.1.9).) -/
-- blueprint: def:ff-constant-extension
def constantFieldExtension (r : ℕ) : IntermediateField K (SeparableClosure K) :=
  IntermediateField.adjoin K
    {x : SeparableClosure K | x ^ (IsGlobalField.constantFieldCard K ^ r) = x}

/-- `K 𝔽_{q^r}` is `K` adjoined the root set of `X^{q^r} - X` in `Kˢᵉᵖ` (for `q ^ r > 1`). -/
-- blueprint: def:ff-constant-extension
theorem constantFieldExtension_eq_adjoin_rootSet (r : ℕ)
    (h : 1 < IsGlobalField.constantFieldCard K ^ r) :
    constantFieldExtension K r = IntermediateField.adjoin K
      ((X ^ (IsGlobalField.constantFieldCard K ^ r) - X : K[X]).rootSet (SeparableClosure K)) := by
  unfold constantFieldExtension
  congr 1
  ext x
  rw [Set.mem_ofPred_eq, mem_rootSet_of_ne (X_pow_sub_X_ne_zero h)]
  simp [sub_eq_zero]

/-- For a global function field of characteristic `p` and `r ≥ 1`, `K 𝔽_{q^r}` is a splitting
field of `X^{q^r} - X` over `K`: the polynomial is separable (`p ∣ q ^ r`), hence splits in
`Kˢᵉᵖ`. (NSW VIII §1 before (8.1.9).) -/
-- blueprint: def:ff-constant-extension
theorem isSplittingField_constantFieldExtension [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {r : ℕ} (hr : 0 < r) :
    IsSplittingField K (constantFieldExtension K r)
      (X ^ (IsGlobalField.constantFieldCard K ^ r) - X : K[X]) := by
  obtain ⟨k, hk, hq⟩ := IsGlobalField.exists_constantFieldCard_eq_pow K p
  have hq1 : 1 < IsGlobalField.constantFieldCard K :=
    hq ▸ Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
  rw [constantFieldExtension_eq_adjoin_rootSet K r (Nat.one_lt_pow hr.ne' hq1)]
  exact IntermediateField.adjoin_rootSet_isSplittingField (IsSepClosed.splits_of_separable _
    (galois_poly_separable p _ (hq ▸ dvd_pow (dvd_pow_self p hk.ne') hr.ne')).map)

/-- For `0 < s ∣ r`, `K 𝔽_{q^r}` contains exactly `q ^ s` roots of `X^{q^s} - X` (the field
`𝔽_{q^s}`): all of those in `Kˢᵉᵖ` (`IsSepClosed.natCard_pow_eq_self`). -/
-- blueprint: def:ff-constant-extension
theorem natCard_setOf_pow_eq_self_constantFieldExtension [IsGlobalField K] (p : ℕ)
    [Fact p.Prime] [CharP K p] {r s : ℕ} (hs0 : 0 < s) (hs : s ∣ r) :
    Nat.card {x : constantFieldExtension K r // x ^ IsGlobalField.constantFieldCard K ^ s = x} =
      IsGlobalField.constantFieldCard K ^ s := by
  obtain ⟨k, hk, hq⟩ := IsGlobalField.exists_constantFieldCard_eq_pow K p
  have hq1 : 1 < IsGlobalField.constantFieldCard K :=
    hq ▸ Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
  refine Eq.trans ?_ (IsSepClosed.natCard_pow_eq_self (F := SeparableClosure K) p
    (hq ▸ dvd_pow (dvd_pow_self p hk.ne') hs0.ne') (Nat.one_lt_pow hs0.ne' hq1))
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨((x : constantFieldExtension K r) : SeparableClosure K), by
        rw [← IntermediateField.coe_pow, x.property]⟩
      invFun := fun y ↦ ⟨⟨y, IntermediateField.subset_adjoin _ _
          (pow_pow_eq_self_of_dvd y.property hs)⟩,
        Subtype.ext (by rw [IntermediateField.coe_pow]; exact y.property)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `K 𝔽_{q^r}` is spanned over `K` by `𝔽_{q^r} = {x | x ^ q ^ r = x}`: these roots generate it as
an algebra (`IsSplittingField.adjoin_rootSet`) and are closed under multiplication. -/
-- blueprint: def:ff-constant-extension
theorem span_setOf_pow_eq_self_constantFieldExtension [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {r : ℕ} (hr : 0 < r) :
    Submodule.span K
      {x : constantFieldExtension K r | x ^ IsGlobalField.constantFieldCard K ^ r = x} = ⊤ := by
  obtain ⟨k, hk, hq⟩ := IsGlobalField.exists_constantFieldCard_eq_pow K p
  have hq1 : 1 < IsGlobalField.constantFieldCard K :=
    hq ▸ Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
  have hN := Nat.one_lt_pow hr.ne' hq1
  let R : Subfield (constantFieldExtension K r) :=
    (iterateFrobenius (constantFieldExtension K r) p (k * r)).eqLocusField (RingHom.id _)
  have hR : (R : Set (constantFieldExtension K r)) =
      {x | x ^ IsGlobalField.constantFieldCard K ^ r = x} := Set.ext fun x ↦ by
    rw [SetLike.mem_coe, RingHom.mem_eqLocusField, iterateFrobenius_def, RingHom.id_apply,
      pow_mul, ← hq, Set.mem_ofPred_eq]
  have : Module.IsTorsionFree K (constantFieldExtension K r) :=
    DivisionSemiring.to_moduleIsTorsionFree
  have hroot : (X ^ (IsGlobalField.constantFieldCard K ^ r) - X : K[X]).rootSet
      (constantFieldExtension K r) = R := by
    rw [hR]
    ext x
    rw [mem_rootSet_of_ne (X_pow_sub_X_ne_zero hN), map_sub, map_pow, aeval_X, sub_eq_zero,
      Set.mem_ofPred_eq]
  have hadj := congrArg Subalgebra.toSubmodule
    (isSplittingField_constantFieldExtension K p hr).adjoin_rootSet
  rw [hroot, Algebra.adjoin_eq_span, Algebra.top_toSubmodule] at hadj
  rw [← hR, ← hadj]
  exact le_antisymm (Submodule.span_mono Submonoid.subset_closure)
    (Submodule.span_mono (Submonoid.closure_le.2 (le_refl R.toSubmonoid)))

/-- For a global function field and `r ≥ 1`, `K 𝔽_{q^r} / K` is cyclic of degree `r`.
(NSW VIII §1 before (8.1.9): `G(k(μ)|k) ≅ Ẑ`, whose quotient of order `r` is `Gal(𝔽_{q^r}/𝔽_q)`.)

`L = K 𝔽_{q^r}` is the splitting field of the separable `X^{q^r} - X`, so it is finite and
Galois. `Gal(L/K)` acts faithfully on `R = 𝔽_{q^r} ⊆ L` with fixed points `R ∩ K = κ`, so by
Artin's theorem `q ^ r = #R = q ^ [R : κ] = q ^ #Gal(L/K)`, and `Gal(L/K) ≃ Gal(R/κ)` is
cyclic. -/
-- blueprint: def:ff-constant-extension
theorem isCyclic_constantFieldExtension [IsGlobalField K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (r : ℕ) (hr : 0 < r) :
    FiniteDimensional K (constantFieldExtension K r) ∧ IsGalois K (constantFieldExtension K r) ∧
      IsCyclic Gal(constantFieldExtension K r/K) ∧
        Module.finrank K (constantFieldExtension K r) = r := by
  obtain ⟨k, hk, hq⟩ := IsGlobalField.exists_constantFieldCard_eq_pow K p
  set q := IsGlobalField.constantFieldCard K with hqdef
  set L := constantFieldExtension K r
  have hq1 : 1 < q := hq ▸ Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
  have hN : 1 < q ^ r := Nat.one_lt_pow hr.ne' hq1
  have hpN : p ∣ q ^ r := hq ▸ dvd_pow (dvd_pow_self p hk.ne') hr.ne'
  have hSF : IsSplittingField K L (X ^ (q ^ r) - X : K[X]) :=
    isSplittingField_constantFieldExtension K p hr
  have hfd : FiniteDimensional K L := IsSplittingField.finiteDimensional L (X ^ (q ^ r) - X : K[X])
  have hgal : IsGalois K L := IsGalois.of_separable_splitting_field (galois_poly_separable p _ hpN)
  -- the subfield `R = 𝔽_{q^r}` of `L`
  let R : Subfield L := (iterateFrobenius L p (k * r)).eqLocusField (RingHom.id L)
  have hmemR (x : L) : x ∈ R ↔ x ^ q ^ r = x := by
    rw [RingHom.mem_eqLocusField, iterateFrobenius_def, RingHom.id_apply, pow_mul, ← hq]
  have hcardR : Nat.card R = q ^ r :=
    (Nat.card_congr (Equiv.subtypeEquivRight hmemR)).trans
      (natCard_setOf_pow_eq_self_constantFieldExtension K p hr dvd_rfl)
  have : Finite R := Nat.finite_of_card_ne_zero (by rw [hcardR]; positivity)
  -- `Gal(L/K)` acts faithfully on `R`, which spans `L`
  have : IsInvariantSubfield Gal(L/K) R := ⟨fun σ x hx ↦ by
    rw [hmemR] at hx ⊢
    rw [AlgEquiv.smul_def, ← map_pow, hx]⟩
  have : FaithfulSMul Gal(L/K) R := ⟨fun {σ τ} h ↦ by
    have hspan : Submodule.span K (R : Set L) = ⊤ := by
      rw [← span_setOf_pow_eq_self_constantFieldExtension K p hr]
      exact congrArg _ (Set.ext hmemR)
    refine AlgEquiv.toLinearEquiv_injective (LinearEquiv.toLinearMap_injective
      (LinearMap.ext_on hspan fun x hx ↦ ?_))
    exact congrArg Subtype.val (h ⟨x, hx⟩)⟩
  -- the fixed points of `Gal(L/K)` on `R` are the constants `κ ⊆ K`
  have hcardF : Nat.card (FixedPoints.subfield Gal(L/K) R) = q := by
    rw [hqdef, IsGlobalField.constantFieldCard_eq_natCard_algebraicClosure]
    symm
    let f : algebraicClosure (⊥ : Subfield K) K → FixedPoints.subfield Gal(L/K) R :=
      fun c ↦ ⟨⟨algebraMap K L c, (hmemR _).2 (pow_pow_eq_self_of_dvd (a := 1) (by
        rw [pow_one, ← map_pow, IsGlobalField.pow_constantFieldCard_of_mem K p c.property])
        (one_dvd r))⟩, fun σ ↦ Subtype.ext (σ.commutes _)⟩
    refine Nat.card_eq_of_bijective f ⟨fun c d h ↦ Subtype.ext ((algebraMap K L).injective
      (congrArg (fun x : FixedPoints.subfield Gal(L/K) R ↦ ((x : R) : L)) h)), fun y ↦ ?_⟩
    obtain ⟨k, hk⟩ := IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed ((y : R) : L)).2
      fun σ ↦ congrArg Subtype.val (y.property σ))
    have hk' : k ^ q ^ r = k := (algebraMap K L).injective (by
      rw [map_pow, hk]
      exact (hmemR _).1 (y : R).property)
    exact ⟨⟨k, mem_algebraicClosure_bot_of_pow_eq_self hN hk'⟩, Subtype.ext (Subtype.ext hk)⟩
  -- Artin: `[R : R^G] = #G`
  have := Fintype.ofFinite Gal(L/K)
  have hArtin := FixedPoints.finrank_eq_card Gal(L/K) R
  have hcard : Nat.card R = Nat.card (FixedPoints.subfield Gal(L/K) R) ^
      Module.finrank (FixedPoints.subfield Gal(L/K) R) R := Module.natCard_eq_pow_finrank
  rw [hcardR, hcardF, hArtin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at hcard
  exact ⟨hfd, hgal, isCyclic_of_surjective (FixedPoints.toAlgAutMulEquiv Gal(L/K) R).symm
    (MulEquiv.surjective _), (Nat.pow_right_injective hq1 hcard).symm⟩

/-- At a finite place `w` of `L = K 𝔽_{q^r}` over `v = w|_K`, of degree `d`, the extension
`L_w / K_v` is unramified of degree `r / gcd(r, d)` (NSW VIII §1 before (8.1.9)).

With `g = gcd(r, d)`: the residue field of `L_w` contains `𝔽_{q^r}`, so `r / g ∣ f(w|v)`; and `L_w`
is spanned over `K_v` by `𝔽_{q^r}`, which has dimension `r / g` over `𝔽_{q^g} ⊆ K_v` (Teichmüller
lifts), so `e f = [L_w : K_v] ≤ r / g ≤ f`. -/
-- blueprint: def:ff-constant-extension
theorem ramificationIdx_and_finrank_completion_constantFieldExtension [IsGlobalField K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (r : ℕ) (hr : 0 < r)
    [FiniteDimensional K (constantFieldExtension K r)]
    (w : IsGlobalField.FinitePlace (constantFieldExtension K r)) :
    LocalField.ramificationIdx (w.comap K).completion w.completion = 1 ∧
      Module.finrank (w.comap K).completion w.completion = r / Nat.gcd r (w.comap K).degree := by
  obtain ⟨k, hk, hq⟩ := IsGlobalField.exists_constantFieldCard_eq_pow K p
  have : IsGlobalField (constantFieldExtension K r) := IsGlobalField.of_finiteDimensional K _
  have hq1 : 1 < IsGlobalField.constantFieldCard K :=
    hq ▸ Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
  have hg0 : 0 < Nat.gcd r (w.comap K).degree := Nat.gcd_pos_of_pos_left _ hr
  -- `#𝓀[K_v] = q ^ deg v`
  have hQ : Nat.card 𝓀[(w.comap K).completion] =
      IsGlobalField.constantFieldCard K ^ (w.comap K).degree := by
    rw [← (w.comap K).natCard_residueField_eq_pow_degree K p]
    exact (Nat.card_congr (HeightOneSpectrum.residueFieldEquivIntegerAdicCompletion K
      (w.comap K).toHeightOneSpectrum).toEquiv).symm
  -- the subfield `R = 𝔽_{q^r}` of `L`
  let R : Subfield (constantFieldExtension K r) :=
    (iterateFrobenius (constantFieldExtension K r) p (k * r)).eqLocusField (RingHom.id _)
  have hmemR (x : constantFieldExtension K r) :
      x ∈ R ↔ x ^ IsGlobalField.constantFieldCard K ^ r = x := by
    rw [RingHom.mem_eqLocusField, iterateFrobenius_def, RingHom.id_apply, pow_mul, ← hq]
  have hcardR : Nat.card R = IsGlobalField.constantFieldCard K ^ r :=
    (Nat.card_congr (Equiv.subtypeEquivRight hmemR)).trans
      (natCard_setOf_pow_eq_self_constantFieldExtension K p hr dvd_rfl)
  have : Finite R := Nat.finite_of_card_ne_zero (by rw [hcardR]; positivity)
  -- the residue field of `L_w` contains a copy of `R`, so `r / gcd(r, deg v) ∣ f(w|v)`
  have hf : r / Nat.gcd r (w.comap K).degree ∣
      LocalField.inertiaDeg (w.comap K).completion w.completion := by
    obtain ⟨t, ht⟩ := LocalField.exists_natCard_residueField_eq_pow w.completion
      ((algebraMap _ w.completion).comp R.subtype)
    have h := LocalField.natCard_residueField_eq_pow_inertiaDeg (w.comap K).completion w.completion
    have h3 : IsGlobalField.constantFieldCard K ^
        ((w.comap K).degree * LocalField.inertiaDeg (w.comap K).completion w.completion) =
        IsGlobalField.constantFieldCard K ^ (r * t) := by
      rw [pow_mul, pow_mul, ← hQ, ← hcardR, ← h, ← ht]
    have hdvd : r ∣ (w.comap K).degree *
        LocalField.inertiaDeg (w.comap K).completion w.completion :=
      ⟨t, Nat.pow_right_injective hq1 h3⟩
    refine (Nat.coprime_div_gcd_div_gcd hg0).dvd_of_dvd_mul_left ?_
    rw [← Nat.mul_dvd_mul_iff_left hg0, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact hdvd
  -- `L_w` is spanned over `K_v` by `R`, of dimension `r / gcd(r, deg v)` over
  -- `𝔽_{q^gcd(r, deg v)} ⊆ K_v`, so `[L_w : K_v] ≤ r / gcd(r, deg v)`
  have hn : Module.finrank (w.comap K).completion w.completion ≤
      r / Nat.gcd r (w.comap K).degree := by
    let Rg : Subfield R :=
      (iterateFrobenius R p (k * Nat.gcd r (w.comap K).degree)).eqLocusField (RingHom.id R)
    have hmemRg (x : R) : x ∈ Rg ↔ (x : constantFieldExtension K r) ^
        IsGlobalField.constantFieldCard K ^ Nat.gcd r (w.comap K).degree = x := by
      rw [RingHom.mem_eqLocusField, iterateFrobenius_def, RingHom.id_apply, pow_mul, ← hq,
        Subtype.ext_iff, SubmonoidClass.coe_pow]
    have hcardRg : Nat.card Rg =
        IsGlobalField.constantFieldCard K ^ Nat.gcd r (w.comap K).degree :=
      (Nat.card_congr
        { toFun := fun x ↦ ⟨((x : R) : constantFieldExtension K r), (hmemRg _).1 x.property⟩
          invFun := fun y ↦ ⟨⟨y, (hmemR _).2 (pow_pow_eq_self_of_dvd y.property
            (Nat.gcd_dvd_left _ _))⟩, (hmemRg _).2 y.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }).trans
        (natCard_setOf_pow_eq_self_constantFieldExtension K p hg0 (Nat.gcd_dvd_left _ _))
    have : Module.Finite Rg R := Module.Finite.of_finite
    have hdim : Module.finrank Rg R = r / Nat.gcd r (w.comap K).degree := by
      have h := Module.natCard_eq_pow_finrank (K := Rg) (V := R)
      rw [hcardR, hcardRg, ← pow_mul] at h
      exact (Nat.div_eq_of_eq_mul_right hg0 (Nat.pow_right_injective hq1 h)).symm
    have hspan : Submodule.span K (R : Set (constantFieldExtension K r)) = ⊤ := by
      rw [← span_setOf_pow_eq_self_constantFieldExtension K p hr]
      exact congrArg _ (Set.ext hmemR)
    refine (Module.finrank_le_finrank_of_span_range_eq_top
      ((algebraMap _ w.completion).comp R.subtype) Rg (fun x ↦ ?_) ?_).trans hdim.le
    · apply LocalField.mem_range_algebraMap_of_pow_eq_self
      rw [hQ, RingHom.comp_apply, ← map_pow]
      exact congrArg _ (pow_pow_eq_self_of_dvd ((hmemRg _).1 x.property) (Nat.gcd_dvd_right _ _))
    · rw [RingHom.coe_comp, Set.range_comp, Subfield.coe_subtype, Subtype.range_coe]
      exact IsGlobalField.FinitePlace.span_image_algebraMap_completion_eq_top w hspan
  -- `e f = [L_w : K_v] ≤ r / gcd(r, deg v) ≤ f`
  have hef := LocalField.ramificationIdx_mul_inertiaDeg (w.comap K).completion w.completion
  have hn0 : 0 < Module.finrank (w.comap K).completion w.completion := Module.finrank_pos
  have hf0 : 0 < LocalField.inertiaDeg (w.comap K).completion w.completion :=
    Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hef; omega
  have hmf := Nat.le_of_dvd hf0 hf
  have he1 : LocalField.ramificationIdx (w.comap K).completion w.completion ≤ 1 :=
    Nat.le_of_mul_le_mul_right (by rw [one_mul]; omega) hf0
  have he0 : LocalField.ramificationIdx (w.comap K).completion w.completion ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hef
    omega
  have he : LocalField.ramificationIdx (w.comap K).completion w.completion = 1 := by omega
  rw [he, one_mul] at hef
  exact ⟨he, by omega⟩

/-- Constant-field extensions are unramified at every place: `e(w|v) = 1` for every `w ∣ v`
(`ramificationIdx_and_finrank_completion_constantFieldExtension`, the intrinsic `e(w|v)` being that
of `L_w / K_v`). (NSW VIII §1 before (8.1.9).) -/
-- blueprint: def:ff-constant-extension
theorem isUnramifiedIn_constantFieldExtension [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (r : ℕ) (hr : 0 < r) [FiniteDimensional K (constantFieldExtension K r)]
    (v : IsGlobalField.FinitePlace K) : v.IsUnramifiedIn (constantFieldExtension K r) := by
  intro w _
  rw [IsGlobalField.FinitePlace.ramificationIdx_eq_localField]
  exact (ramificationIdx_and_finrank_completion_constantFieldExtension K p r hr w).1

/-- The local degree of `K 𝔽_{q^r} / K` at a place `w` over `v` is `r / gcd(r, deg v)`
(`ramificationIdx_and_finrank_completion_constantFieldExtension`). (NSW VIII §1 before
(8.1.9).) -/
-- blueprint: def:ff-constant-extension
theorem localDegree_constantFieldExtension [IsGlobalField K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (r : ℕ) (hr : 0 < r) [FiniteDimensional K (constantFieldExtension K r)]
    (w : IsGlobalField.FinitePlace (constantFieldExtension K r)) :
    IsGlobalField.Place.localDegree K
        (Sum.inl w : IsGlobalField.Place (constantFieldExtension K r)) =
      r / Nat.gcd r (w.comap K).degree :=
  (ramificationIdx_and_finrank_completion_constantFieldExtension K p r hr w).2

end FunctionField
