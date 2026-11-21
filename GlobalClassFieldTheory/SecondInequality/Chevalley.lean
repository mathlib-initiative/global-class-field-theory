/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.FirstInequality.Basic
public import GlobalClassFieldTheory.SecondInequality.LocalIndices
public import GlobalClassFieldTheory.Foundations.WeakApproximation

/-!
# Chevalley's algebraic proof of the second inequality (Kummer case)

Let `p ≠ char K` be prime with `μ_p ⊆ K`, and `S ⊇ S_∞` a finite nonempty set of places containing
the places above `p` with `J_K = Kˣ J_{K,S}`, `s = #S`. The full Kummer extension
`T = K((K_Sˣ)^{1/p})` has degree `p^s`. For `L ⊆ T` cyclic of degree `p`, Chevalley's choice of
`s - 1` auxiliary places `S'` (split in `L`, with Frobenius elements a basis of `Gal(T/L)`, obtained
from the fact that Frobenius elements generate abelian Galois groups rather than from Čebotarev)
and the subgroup `D = ∏_S K_vˣᵖ × ∏_{S'} K_vˣ × ∏ 𝒪_vˣ` give
`[C_K : N_{L/K} C_L] ≤ [J_K : Kˣ D] = p^{2s} / p^{2s-1} = p`.

## Main definitions

* `IsGlobalField.IsChevalleySet`: the standing hypotheses on `S`.
* `IsGlobalField.chevalleyField`: `T = K((K_Sˣ)^{1/p})`.
* `IsGlobalField.IsChevalleyPlaces`: the properties of Chevalley's auxiliary places `S'`.
* `IsGlobalField.IdeleGroup.chevalleySubgroup`: `E_S = ∏_S K_vˣᵖ × ∏_{v ∉ S} 𝒪_vˣ`.
* `IsGlobalField.IdeleGroup.chevalleyCoreSubgroup`: `D`.

## Main statements

* `IsGlobalField.closure_frobenius_eq_top`: Frobenius elements generate abelian Galois groups.
* `IsGlobalField.finrank_chevalleyField`, `IsGlobalField.exists_chevalley_places`.
* `IsGlobalField.IdeleGroup.index_chevalleySubgroup`, `IsGlobalField.sUnits_inf_chevalleySubgroup`,
  `IsGlobalField.IdeleClassGroup.index_le_of_kummer`.
* `IsGlobalField.IdeleGroup.chevalleyCoreSubgroup_le_range_norm`,
  `IsGlobalField.exists_mem_sUnits_forall_exists_pow_eq_mul`,
  `IsGlobalField.inf_chevalleyCoreSubgroup_eq_pow`.
* `IsGlobalField.IdeleClassGroup.index_norm_le_of_isCyclic_prime_of_hasEnoughRootsOfUnity`: the
  second inequality in the Kummer case.

## Implementation notes

This file formalises the Chevalley part of blueprint chapter `chap:second-inequality` (nodes
`thm:frobenius-generate`, `def:second-inequality-setup`, `thm:chevalley-places`,
`thm:s-ideles-pow-index`, `thm:chevalley-units-intersection`, `thm:kummer-norm-group`,
`thm:chevalley-intersection`, `thm:second-inequality-kummer`; hard node 5). The cyclic subextension
`L` of `T` is an intermediate field of `T / K`, so that `Gal(T/L)` is `L.fixingSubgroup`. The
predicates `IsChevalleySet` and `IsChevalleyPlaces` only bundle hypotheses.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.1); the proof
  is not in NSW

## Tags

second inequality, Chevalley, Kummer theory, Frobenius, `S`-units
-/

@[expose] public noncomputable section

namespace IsGlobalField

variable (K : Type) [Field K]

/-- **Frobenius elements generate abelian Galois groups**: for `M / L` finite abelian and a finite
set `T` of places of `L`, the Frobenius elements of the finite places `v ∉ T` of `L` unramified in
`M` generate `Gal(M/L)`. (Proof of NSW (8.1.1), not in NSW; this replaces Čebotarev in Chevalley's
argument.) -/
-- blueprint: thm:frobenius-generate
theorem closure_frobenius_eq_top {L M : Type} [Field L] [Field M] [Algebra L M] [IsGlobalField L]
    [IsGlobalField M] [FiniteDimensional L M] [IsGalois L M] [IsMulCommutative Gal(M/L)]
    (T : Set (Place L)) (hT : T.Finite) :
    Subgroup.closure {σ : Gal(M/L) | ∃ w : FinitePlace M, Sum.inl (w.comap L) ∉ T ∧
      (w.comap L).IsUnramifiedIn M ∧ σ = w.frobenius L} = ⊤ :=
  sorry

/-- The standing hypotheses on the finite set `S` of places in Chevalley's argument for the prime
`p`: `S ⊇ S_∞`, `S ≠ ∅`, `S` contains the places above `p`, and `J_K = Kˣ J_{K,S}`. -/
structure IsChevalleySet [IsGlobalField K] (S : Finset (Place K)) (p : ℕ) : Prop where
  /-- `S` contains the archimedean places. -/
  infinitePlaces_subset : infinitePlaces K ⊆ S
  /-- `S` is nonempty. -/
  nonempty : S.Nonempty
  /-- `S` contains the places above `p`. -/
  mem_of_valuation_lt_one : ∀ v : FinitePlace K, v.val.valuation (p : K) < 1 → Sum.inl v ∈ S
  /-- `J_K = Kˣ J_{K,S}`. -/
  sup_sIdeles_eq_top : IdeleGroup.principalSubgroup K ⊔ IdeleGroup.sIdeles K S = ⊤

/-- **The full Kummer extension of the `S`-units**, `T = K((K_Sˣ)^{1/p}) ⊆ Kˢᵉᵖ`. (Proof of NSW
(8.1.1); hard node 5.) -/
-- blueprint: def:second-inequality-setup
def chevalleyField (S : Finset (Place K)) (p : ℕ) : IntermediateField K (SeparableClosure K) :=
  Field.kummerExtension K (SeparableClosure K) (sUnits K S ⊔ (powMonoidHom p).range) p

/-- `[T : K] = p^s` (`[K_Sˣ : K_Sˣᵖ] = p^s` by the `S`-unit theorem; Kummer theory). -/
-- blueprint: def:second-inequality-setup
theorem finrank_chevalleyField [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) :
    Module.finrank K (chevalleyField K S p) = p ^ S.card :=
  sorry

/-- Chevalley's auxiliary places for a subextension `L ⊆ T` cyclic of degree `p`: a set `S'` of
exactly `s - 1` finite places outside `S`, each splitting completely in `L`, whose Frobenius
elements `Frob_v(T/K)` generate (hence form a basis of) `Gal(T/L) ≅ (ℤ/p)^{s-1}`. -/
structure IsChevalleyPlaces [IsGlobalField K] (S : Finset (Place K)) (p : ℕ)
    [FiniteDimensional K (chevalleyField K S p)] [IsGalois K (chevalleyField K S p)]
    [IsGlobalField (chevalleyField K S p)] (L : IntermediateField K (chevalleyField K S p))
    (S' : Finset (FinitePlace K)) : Prop where
  /-- `#S' = s - 1`. -/
  card_eq : S'.card = S.card - 1
  /-- The places of `S'` lie outside `S`. -/
  notMem : ∀ v ∈ S', Sum.inl v ∉ S
  /-- The places of `S'` split completely in `L`. -/
  splits : ∀ v ∈ S', ∀ w : FinitePlace L, w.comap K = v →
    w.ramificationIdx K = 1 ∧ w.inertiaDeg K = 1
  /-- The Frobenius elements of `S'` in `Gal(T/K)` generate `Gal(T/L)`. -/
  closure_frobenius : ∃ w : S' → FinitePlace (chevalleyField K S p),
    (∀ v, (w v).comap K = v) ∧
      Subgroup.closure (Set.range fun v => (w v).frobenius K) = L.fixingSubgroup

/-- **Chevalley's auxiliary places**: for `L ⊆ T` cyclic of degree `p` over `K` there is a set `S'`
of `s - 1` places as in `IsChevalleyPlaces`. (Proof of NSW (8.1.1), not in NSW; hard node 5.) -/
-- blueprint: thm:chevalley-places
theorem exists_chevalley_places [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) [FiniteDimensional K (chevalleyField K S p)]
    [IsGalois K (chevalleyField K S p)] [IsGlobalField (chevalleyField K S p)]
    (L : IntermediateField K (chevalleyField K S p)) [IsGalois K L] [IsCyclic Gal(L/K)]
    (hLp : Module.finrank K L = p) :
    ∃ S' : Finset (FinitePlace K), IsChevalleyPlaces K S p L S' :=
  sorry

/-- `E_S = ∏_{v ∈ S} K_vˣᵖ × ∏_{v ∉ S} 𝒪_vˣ ≤ J_{K,S}`. (Hard node 5 (b).) -/
-- blueprint: thm:s-ideles-pow-index
def IdeleGroup.chevalleySubgroup (S : Finset (Place K)) (p : ℕ) : Subgroup (IdeleGroup K) :=
  (⨅ (v : Place K) (_ : v ∈ S),
      (powMonoidHom p : (v.completion)ˣ →* (v.completion)ˣ).range.comap
        (IdeleGroup.component K v)) ⊓
    IdeleGroup.sIdeles K S

/-- `[J_{K,S} : E_S] = ∏_{v ∈ S} [K_vˣ : K_vˣᵖ] = p^{2s}` (local indices and the product formula,
`p` being an `S`-unit). (Hard node 5 (b).) -/
-- blueprint: thm:s-ideles-pow-index
theorem IdeleGroup.index_chevalleySubgroup [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) :
    ((IdeleGroup.chevalleySubgroup K S p).subgroupOf (IdeleGroup.sIdeles K S)).index =
      p ^ (2 * S.card) :=
  sorry

/-- `K_Sˣ ∩ E_S = (K_Sˣ)ᵖ`: an `S`-unit which is a `p`-th power at every place of `S` is a global
`p`-th power. (Hard node 5 (c).) -/
-- blueprint: thm:chevalley-units-intersection
theorem sUnits_inf_chevalleySubgroup [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) :
    sUnits K S ⊓ (IdeleGroup.chevalleySubgroup K S p).comap (IdeleGroup.unitEmbedding K) =
      (sUnits K S).map (powMonoidHom p) :=
  sorry

/-- **The norm index of the full Kummer extension**: `E_S ⊆ N_{T/K} J_T` and
`[C_K : N_{T/K} C_T] ≤ [J_K : Kˣ E_S] = p^s = [T : K]`. (Hard node 5 (a)–(c) assembled.) -/
-- blueprint: thm:kummer-norm-group
theorem IdeleClassGroup.index_le_of_kummer [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) [FiniteDimensional K (chevalleyField K S p)]
    [IsGalois K (chevalleyField K S p)] [IsGlobalField (chevalleyField K S p)] :
    IdeleGroup.chevalleySubgroup K S p ≤ (IdeleGroup.norm K (chevalleyField K S p)).range ∧
      (IdeleClassGroup.norm K (chevalleyField K S p)).range.index ≤ p ^ S.card :=
  sorry

open Classical in
/-- Chevalley's core subgroup
`D = ∏_{v ∈ S} K_vˣᵖ × ∏_{v ∈ S'} K_vˣ × ∏_{v ∉ S ∪ S'} 𝒪_vˣ ≤ J_{K,S ∪ S'}`. -/
-- blueprint: thm:chevalley-intersection
def IdeleGroup.chevalleyCoreSubgroup (S : Finset (Place K)) (S' : Finset (FinitePlace K))
    (p : ℕ) : Subgroup (IdeleGroup K) :=
  (⨅ (v : Place K) (_ : v ∈ S),
      (powMonoidHom p : (v.completion)ˣ →* (v.completion)ˣ).range.comap
        (IdeleGroup.component K v)) ⊓
    IdeleGroup.sIdeles K (S ∪ S'.map ⟨Sum.inl, Sum.inl_injective⟩)

/-- Chevalley (a), **local norms**: `D ⊆ N_{L/K} J_L`. -/
-- blueprint: thm:chevalley-intersection
theorem IdeleGroup.chevalleyCoreSubgroup_le_range_norm [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) [FiniteDimensional K (chevalleyField K S p)]
    [IsGalois K (chevalleyField K S p)] [IsGlobalField (chevalleyField K S p)]
    (L : IntermediateField K (chevalleyField K S p)) [IsGalois K L] [IsCyclic Gal(L/K)]
    (hLp : Module.finrank K L = p) (S' : Finset (FinitePlace K))
    (hS' : IsChevalleyPlaces K S p L S') :
    IdeleGroup.chevalleyCoreSubgroup K S S' p ≤ (IdeleGroup.norm K L).range :=
  sorry

/-- Chevalley (b), **Kummer duality with the Frobenius basis**: `K_Sˣ → ∏_{v ∈ S'} 𝒪_vˣ/𝒪_vˣᵖ` is
onto: for every family of units `u_v ∈ 𝒪_vˣ` there is `c ∈ K_Sˣ` with `c u_v ∈ 𝒪_vˣᵖ` for all
`v ∈ S'`. -/
-- blueprint: thm:chevalley-intersection
theorem exists_mem_sUnits_forall_exists_pow_eq_mul [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) [FiniteDimensional K (chevalleyField K S p)]
    [IsGalois K (chevalleyField K S p)] [IsGlobalField (chevalleyField K S p)]
    (L : IntermediateField K (chevalleyField K S p)) [IsGalois K L] [IsCyclic Gal(L/K)]
    (hLp : Module.finrank K L = p) (S' : Finset (FinitePlace K))
    (hS' : IsChevalleyPlaces K S p L S') (u : (v : S') → ((v : FinitePlace K).completion)ˣ)
    (hu : ∀ v : S', u v ∈ (v : FinitePlace K).integers.toSubring.toSubmonoid.units) :
    ∃ c ∈ sUnits K S, ∀ v : S', ∃ y ∈ (v : FinitePlace K).integers.toSubring.toSubmonoid.units,
      Units.map (algebraMap K (v : FinitePlace K).completion : K →* _) c * u v = y ^ p :=
  sorry

open Classical in
/-- Chevalley (c), **global elements of `D`**: `Kˣ ∩ D = (K_{S ∪ S'}ˣ)ᵖ`. -/
-- blueprint: thm:chevalley-intersection
theorem inf_chevalleyCoreSubgroup_eq_pow [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [HasEnoughRootsOfUnity K p] (hp : (p : K) ≠ 0) (S : Finset (Place K))
    (hS : IsChevalleySet K S p) [FiniteDimensional K (chevalleyField K S p)]
    [IsGalois K (chevalleyField K S p)] [IsGlobalField (chevalleyField K S p)]
    (L : IntermediateField K (chevalleyField K S p)) [IsGalois K L] [IsCyclic Gal(L/K)]
    (hLp : Module.finrank K L = p) (S' : Finset (FinitePlace K))
    (hS' : IsChevalleyPlaces K S p L S') :
    (IdeleGroup.chevalleyCoreSubgroup K S S' p).comap (IdeleGroup.unitEmbedding K) =
      (sUnits K ↑(S ∪ S'.map ⟨Sum.inl, Sum.inl_injective⟩)).map (powMonoidHom p) :=
  sorry

/-- **The second inequality, Kummer case**: for `L / K` cyclic of prime degree `p ≠ char K` with
`μ_p ⊆ K`, `[C_K : N_{L/K} C_L] ≤ p`. (NSW (8.1.1); proof not in NSW. Hard node 5 (d).) -/
-- blueprint: thm:second-inequality-kummer
theorem IdeleClassGroup.index_norm_le_of_isCyclic_prime_of_hasEnoughRootsOfUnity {L : Type}
    [Field L] [Algebra K L] [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] (p : ℕ) [Fact p.Prime] [HasEnoughRootsOfUnity K p]
    (hp : (p : K) ≠ 0) (hL : Module.finrank K L = p) :
    (IdeleClassGroup.norm K L).range.index ≤ p :=
  sorry

end IsGlobalField
