/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.InvariantMap.CyclotomicNormGroup
public import GlobalClassFieldTheory.InvariantMap.CyclotomicSplitting
public import GlobalClassFieldTheory.FunctionField.ConstantFieldExtension
public import LocalClassFieldTheory.Reciprocity
public import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# The reciprocity law `∑_v inv_v = 0`

For a finite Galois extension `L / K` of global fields, the composite
`H²(G, Lˣ) → H²(G, J_L) → (1/n)ℤ/ℤ` of the localisation and the idèlic invariant map is zero: the
sum of the local invariants of a global Brauer class vanishes (NSW (8.1.15)). For function fields
the proof reduces, through the cup-product formula `χ((α, L/K)) = inv_{L/K}(α ∪ δχ)` for the idèlic
norm residue symbol, to constant-field extensions (all local symbols unramified, the product
formula). For number fields it reduces, by corestriction, to `K = ℚ`, where it is proved without
evaluating any ramified local symbol: explicit correction classes split by fields unramified at `ℓ`
remove the invariant at `ℓ`, after which only the norm groups of `ℚ_ℓ(ζ_{ℓ^r})/ℚ_ℓ` are needed. The
reciprocity law for `ℚ(ζ_n)/ℚ` and the ramified local symbols of `ℚ_p(ζ_{p^r})/ℚ_p` follow as
corollaries.

## Main definitions

* `IsGlobalField.Place.localSymbol`: the local norm residue symbol at a place.
* `IsGlobalField.IdeleGroup.normResidueSymbol`: the idèlic norm residue symbol
  `(α, L/K) = ∏_v (α_v, L_w/K_v)`.

## Main statements

* `IsGlobalField.Place.localSymbol_eq_one_of_isUnramifiedIn`: the local symbol of a unit at a
  finite place unramified in `L` is trivial; hence
  `IsGlobalField.IdeleGroup.hasFiniteMulSupport_localSymbol`: the product defining the idèlic
  symbol is finite (NSW VIII §1 before (8.1.11)).
* `IsGlobalField.IdeleGroup.char_normResidueSymbol_eq_inv_cup`: NSW (8.1.11). On the way:
  `LocalField.char_normResidueMulEquiv_eq_inv_cup` and
  `IsGlobalField.Place.char_localSymbol_eq_inv_cup` (NSW (7.2.12) for local-cft's norm residue
  symbol, and at every place), `IsGlobalField.IdeleGroup.component_map` (the components of the image
  of `J_K` in `J_L`) and `IsGlobalField.IdeleGroup.localComponent_map_intHomOfInvariant_apply` (the
  local components of `a ∪ y`).
* `FunctionField.normResidueSymbol_eq_one_constantFieldExtension`: `(a, K 𝔽_{q^r}/K) = 1` for
  `a ∈ Kˣ`. On the way: `IsGlobalField.Place.map_restrictGalComap_localSymbolComap_inl` (at a
  finite place with `e(w|v) = 1` the local symbol of `x` is `Frob_w ^ v(x)`),
  `IsGlobalField.IdeleGroup.degree_unitEmbedding` (the degree of a principal idèle of a function
  field is `0`, NSW (8.1.26)), `FunctionField.frobenius_eq_pow_degree` (`Frob_w = τ ^ deg v` for
  the `q`-Frobenius `τ` of `K 𝔽_{q^r}/K`,
  `FunctionField.exists_algEquiv_apply_eq_pow_constantFieldCard`) and
  `finprod_zpow_eq_zpow_finsum`.
* `Padic.mem_range_norm_cyclotomic_iff`: `N(ℚ_p(ζ_{p^r})ˣ) = ⟨p⟩ × (1 + p^rℤ_p)`.
* `Rat.inv_map_units_eq_zero`: the reciprocity law over `ℚ`.
* `IsGlobalField.inv_map_units_eq_zero_of_isCyclic`, `IsGlobalField.inv_map_units_eq_zero`: the
  reciprocity law.
* `Rat.normResidueSymbol_eq_one_cyclotomic`, `Padic.normResidueMulEquiv_cyclotomic`: corollaries.

## Implementation notes

This file formalises the reciprocity-law part of blueprint chapter `chap:invariant-map` (nodes
`def:idele-norm-residue`, `thm:idele-norm-residue-cup`, `thm:reciprocity-constant-field`,
`thm:cyclotomic-norm-group`, `thm:sum-inv-zero-rat`, `thm:sum-inv-zero-cyclic`, `thm:sum-inv-zero`,
`thm:reciprocity-cyclotomic-rat`, `thm:local-symbol-cyclotomic`). **Hard node 6**
(`rem:lean-conventions`, F; route decided by task gcft-267): NSW evaluates the ramified local
symbols of `ℚ_ℓ(ζ_{ℓ^r})/ℚ_ℓ` (a Lubin–Tate computation that local-cft does not contain); the route
here deviates from NSW so that no ramified symbol is evaluated, and the explicit local symbols
become a corollary of the global law. The `p`-adic statements are made for the completion of `ℚ`
at the finite place above `p`, with `σ_{u⁻¹}` characterised by its action on `μ_{p^r}`; the norm
groups (`Padic.mem_range_norm_cyclotomic_iff`) are proved over Mathlib's `ℚ_[p]`, which is a
nonarchimedean local field in Mathlib, and transported to that completion
(`InvariantMap/CyclotomicNormGroup.lean`).

At a finite place the local symbol is evaluated through the unfolding lemmas
`IsGlobalField.Place.localSymbol_comap` (the `LiesOver` transport, at a variable place `w`) and
`IsGlobalField.Place.localSymbolComap_inl` (the definition at `.inl w`, unapplied), then
`IsGlobalField.Place.localSymbolComap_inl_apply`: the kernel checks each of these steps instantly,
whereas a single defeq between an applied `localSymbolComap K (.inl w) x` (or `localSymbol v w x`)
and an applied `LocalField.normResidueMulEquiv` makes it unfold the latter (seconds per check).
For the same reason the instances of the local computation are introduced by a term-mode `haveI`,
so that they appear in the proof term exactly as in these lemmas, and the unramifiedness of
`L_w / K_v` is stated with its type in the current context before it is passed to
`LocalField.normResidueMulEquiv_unramified`.

The cup-product formula NSW (8.1.11) is proved place by place, as in NSW: both sides are finite
sums over the places `v` (`IsGlobalField.IdeleGroup.hasFiniteMulSupport_localSymbol`,
`IsGlobalField.IdeleGroup.coe_inv_apply`) and agree term by term. The restriction of characters to
`Gal(L_w/K_v)` and the connecting map `H¹(-, ℚ/ℤ) ≅ H²(-, ℤ)` are natural in the group
(CFT_clean's `TateCohomology.hOneQModZIsoHom_naturality`,
`TateCohomology.hTwoZIsoHOneQModZ_naturality`); the local component of `α ∪ δχ` is computed by
functoriality of `groupCohomology.map`; and the local formula NSW (7.2.12) is CFT_clean's
reciprocity homomorphism against characters, through
`ClassFieldTheory.hOneQModZIsoHom_unitsNormResidueMulEquiv_mk` (local-cft's
`LocalField.normResidueMulEquiv` is, by definition, `ClassFieldTheory.unitsNormResidueMulEquiv` at
local-cft's fundamental class) at finite places and
`NumberField.InfinitePlace.char_normResidueMulEquiv_eq_inv_cup` at infinite places.

Reciprocity for constant-field extensions follows NSW's proof of (8.1.15) for function fields: every
place is unramified in `M = K 𝔽_{q^r}`, so the local symbol of `a` at `v` is `Frob_w ^ v(a)`. The
action of `Frob_w` on the constants `𝔽_{q^r} = {x | x ^ q ^ r = x}` is read off the arithmetic
Frobenius congruence `Frob_w x ≡ x ^ #κ(v) (mod 𝔪_w)`
(`IsGlobalField.FinitePlace.isArithFrobAt_frobenius`; two roots of `X ^ q ^ r - X` congruent
modulo `𝔪_w` are equal), so `Frob_w = τ ^ deg v` for the `q`-Frobenius `τ` of `M / K`, and
`(a, M/K) = τ ^ (∑_v v(a) deg v) = 1` by the product formula. Deviation from NSW, which reads the
local symbol off its action on roots of unity: the product is computed in the cyclic group
generated by `τ`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (7.2.12),
  (7.2.17), (8.1.11), (8.1.15), (8.1.26)

## Tags

reciprocity law, norm residue symbol, Brauer group, invariant map, cyclotomic
-/

@[expose] public noncomputable section

open CategoryTheory ClassFieldTheory TateCohomology NumberField

namespace IsGlobalField.Place

variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]

/-- The local norm residue symbol at a place `w` of `L` over `w|_K`: local-cft's
`LocalField.normResidueMulEquiv` at finite places and
`NumberField.InfinitePlace.normResidueMulEquiv` at infinite places. (NSW (7.2.11), (7.2.17): the
local symbols `( , L_w/K_v)` whose product is the idèlic symbol of NSW VIII §1 before (8.1.11).) -/
-- blueprint: def:idele-norm-residue
def localSymbolComap [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] :
    (w : Place L) →
      ((w.comap K).completion)ˣ →* Group.Abelianization Gal(w.completion/(w.comap K).completion)
  | .inl w =>
    haveI := FinitePlace.isGalois_completion K w
    (LocalField.normResidueMulEquiv (w.comap K).completion w.completion).toMonoidHom.comp
      (QuotientGroup.mk' (Units.map
        (Algebra.norm (w.comap K).completion : w.completion →* (w.comap K).completion)).range)
  | .inr w =>
    letI := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    Group.Abelianization.of.comp
      ((NumberField.InfinitePlace.normResidueMulEquiv (w.comap (algebraMap K L)) w).toMonoidHom.comp
        (QuotientGroup.mk' (Units.map (Algebra.norm (w.comap (algebraMap K L)).Completion :
          w.Completion →* (w.comap (algebraMap K L)).Completion)).range))

/-- At a finite place `w`, `localSymbolComap K w` is local-cft's norm residue isomorphism of
`L_w / K_v`, `v = w|_K`, precomposed with `K_vˣ → K_vˣ / N(L_wˣ)` (the unfolding lemma of the
definition, by `rfl`). (NSW (7.2.11).) -/
-- blueprint: def:idele-norm-residue
theorem localSymbolComap_inl [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) :
    haveI := FinitePlace.isGalois_completion K w
    localSymbolComap K (.inl w) =
      (LocalField.normResidueMulEquiv (w.comap K).completion w.completion).toMonoidHom.comp
        (QuotientGroup.mk' (Units.map
          (Algebra.norm (w.comap K).completion : w.completion →* (w.comap K).completion)).range) :=
  rfl

/-- At a finite place `w`, the local symbol of `x ∈ K_vˣ`, `v = w|_K`, is local-cft's
`LocalField.normResidueMulEquiv` of `L_w / K_v` at the class of `x` modulo norms. (NSW
(7.2.11).) -/
-- blueprint: def:idele-norm-residue
theorem localSymbolComap_inl_apply [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (w : FinitePlace L) (x : ((w.comap K).completion)ˣ) :
    haveI := FinitePlace.isGalois_completion K w
    localSymbolComap K (.inl w) x =
      LocalField.normResidueMulEquiv (w.comap K).completion w.completion (QuotientGroup.mk x) :=
  (DFunLike.congr_fun (localSymbolComap_inl K w) x).trans rfl

open scoped ValuativeRel in
/-- **Unramified local symbols of units are trivial.** At a finite place `w` of `L` with
`e(w|v) = 1`, `v = w|_K`, the local symbol of a unit `x ∈ 𝒪_vˣ` is `1`: `L_w / K_v` is unramified
(`FinitePlace.isUnramified_completion_iff`), so local-cft's
`LocalField.normResidueMulEquiv_unramified` gives `(x, L_w/K_v) = Frob^{v(x)}`, and `v(x) = 0`
(`LocalField.ker_addVal`). (NSW VIII §1 before (8.1.11): "`(α_𝔭, K_𝔭|k_𝔭) = 1` for all primes `𝔭`
such that `α_𝔭 ∈ U_𝔭` and `𝔭` is unramified".) -/
-- blueprint: def:idele-norm-residue
theorem localSymbolComap_inl_eq_one_of_ramificationIdx_eq_one [IsGlobalField K]
    [FiniteDimensional K L] [IsGalois K L] (w : FinitePlace L) (hw : w.ramificationIdx K = 1)
    (x : ((w.comap K).completion)ˣ) (hx : (x : (w.comap K).completion) ∈ (w.comap K).integers)
    (hx' : ((x⁻¹ : ((w.comap K).completion)ˣ) : (w.comap K).completion) ∈ (w.comap K).integers) :
    localSymbolComap K (.inl w) x = 1 :=
  -- `L_w / K_v` is unramified
  have hunr : LocalField.IsUnramified (w.comap K).completion w.completion :=
    (FinitePlace.isUnramified_completion_iff K w).1 hw
  -- `x` is a unit of `𝒪[K_v]`, so `v(x) = 0`
  have h0 : LocalField.addVal (w.comap K).completion (Additive.ofMul x) = 0 := by
    have hint (y : (w.comap K).completion) (hy : y ∈ (w.comap K).integers) :
        y ∈ 𝒪[(w.comap K).completion] :=
      (ValuativeRel.mem_integer_iff_le_one
        (IsDedekindDomain.HeightOneSpectrum.adicCompletion.valuation K
          (w.comap K).toHeightOneSpectrum) y).2 hy
    rw [← AddMonoidHom.mem_ker, LocalField.ker_addVal]
    exact ⟨⟨⟨x, hint _ hx⟩, ⟨_, hint _ hx'⟩, Subtype.ext x.mul_inv, Subtype.ext x.inv_mul⟩,
      Units.ext rfl⟩
  -- `haveI`, not `have`: inlined, the instances agree syntactically with those of
  -- `localSymbolComap_inl_apply`; `have`-bound, they make the kernel unfold
  -- `LocalField.normResidueMulEquiv` at the `trans` below (6 s instead of 0.1 s)
  haveI := IsGlobalField.of_finiteDimensional K L
  haveI := FinitePlace.isGalois_completion K w
  (localSymbolComap_inl_apply K w x).trans
    ((LocalField.normResidueMulEquiv_unramified _ _ hunr x).trans (by
      rw [h0, zpow_zero]
      exact map_one _))

variable {K}

/-- The local norm residue symbol `K_vˣ → Gal(L_w/K_v)ᵃᵇ` at a place `w` over `v` (local-cft's
`LocalField.normResidueMulEquiv` at finite places, the archimedean sign map at infinite places),
transported from `localSymbolComap` along `w|_K = v`. (NSW (7.2.11), (7.2.17).) -/
-- blueprint: def:idele-norm-residue
def localSymbol [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] (v : Place K)
    (w : Place L) [h : w.LiesOver v] :
    (v.completion)ˣ →* Group.Abelianization Gal(w.completion/v.completion) := by
  obtain rfl := h.comap_eq
  exact localSymbolComap K w

/-- At the canonical `w|_K`, the transported local symbol `localSymbol` is `localSymbolComap` (the
unfolding lemma of the `LiesOver` transport, by `rfl`). -/
-- blueprint: def:idele-norm-residue
theorem localSymbol_comap [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (w : Place L) : localSymbol (w.comap K) w = localSymbolComap K w :=
  rfl

/-- **Unramified local symbols of units are trivial**: for a place `w` of `L` over a finite place
`v = v'` of `K` which is unramified in `L`, the local symbol of a unit `x ∈ 𝒪_vˣ` is `1`
(`localSymbolComap_inl_eq_one_of_ramificationIdx_eq_one`; `w` is finite, as `v` is). (NSW VIII §1
before (8.1.11).) -/
-- blueprint: def:idele-norm-residue
theorem localSymbol_eq_one_of_isUnramifiedIn [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (v : Place K) (w : Place L) [h : w.LiesOver v] {v' : FinitePlace K}
    (hv : v = .inl v') (hunr : v'.IsUnramifiedIn L) (x : (v.completion)ˣ)
    (hx : (x : v.completion) ∈ v.integers)
    (hx' : ((x⁻¹ : (v.completion)ˣ) : v.completion) ∈ v.integers) :
    localSymbol v w x = 1 := by
  obtain ⟨rfl⟩ := h
  rw [localSymbol_comap]
  rcases w with w | w
  · obtain rfl : w.comap K = v' := Sum.inl_injective hv
    exact localSymbolComap_inl_eq_one_of_ramificationIdx_eq_one K w (hunr w rfl) x hx hx'
  · exact (Sum.inr_ne_inl hv).elim

end IsGlobalField.Place

namespace IsGlobalField.IdeleGroup

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The local symbols `(α_v, L_w/K_v)` of an idèle `α`, mapped into `Gal(L/K)ᵃᵇ`, are `1` at almost
all places `v`: `α` is an `S`-idèle for a finite set `S ⊇ S_∞` (`exists_mem_sIdeles`), finitely many
finite places ramify in `L` (`FinitePlace.finite_setOf_not_isUnramifiedIn`), and outside these
`v` is finite, unramified in `L` and `α_v ∈ 𝒪_vˣ`, so `(α_v, L_w/K_v) = 1`
(`Place.localSymbol_eq_one_of_isUnramifiedIn`). (NSW VIII §1 before (8.1.11): "The product on the
right is finite".) -/
-- blueprint: def:idele-norm-residue
theorem hasFiniteMulSupport_localSymbol [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (α : IdeleGroup K) :
    (fun v : Place K ↦ Group.Abelianization.map (Place.restrictGal v (Place.over L v))
      (Place.localSymbol v (Place.over L v) (component K v α))).HasFiniteMulSupport := by
  obtain ⟨S, hS, hα⟩ := exists_mem_sIdeles K α
  refine (S.finite_toSet.union ((FinitePlace.finite_setOf_not_isUnramifiedIn K (L := L)).image
    Sum.inl)).subset (Function.mulSupport_subset_iff'.2 fun v hv ↦ ?_)
  have hvS : v ∉ S := fun h ↦ hv (Set.mem_union_left _ h)
  -- `v` is a finite place (`S` contains the infinite ones), unramified in `L`, and `α_v ∈ 𝒪_vˣ`
  obtain ⟨v', hv'⟩ : ∃ v' : FinitePlace K, v = .inl v' := by
    rcases v with v | v
    · exact ⟨v, rfl⟩
    · exact (hvS (hS ⟨v, rfl⟩)).elim
  have hunr : v'.IsUnramifiedIn L :=
    not_not.1 fun h ↦ hv (Set.mem_union_right _ ⟨v', h, hv'.symm⟩)
  obtain ⟨h1, h2⟩ := mem_sIdeles.1 hα v hvS
  rw [Place.localSymbol_eq_one_of_isUnramifiedIn v (Place.over L v) hv' hunr _ h1 h2, map_one]

/-- The **idèlic norm residue symbol** `(α, L/K) = ∏_v (α_v, L_w/K_v) ∈ Gal(L/K)ᵃᵇ` (local symbols
mapped through `Gal(L_w/K_v) ≅ G_w ↪ G`; almost all factors are `1`,
`hasFiniteMulSupport_localSymbol`, so the finite product is multiplicative). (NSW VIII §1 before
(8.1.11).) -/
-- blueprint: def:idele-norm-residue
def normResidueSymbol [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] :
    IdeleGroup K →* Group.Abelianization Gal(L/K) where
  toFun α := ∏ᶠ v : Place K, Group.Abelianization.map (Place.restrictGal v (Place.over L v))
    (Place.localSymbol v (Place.over L v) (IdeleGroup.component K v α))
  map_one' := by simp only [map_one, finprod_one]
  map_mul' α β := by
    simp only [map_mul]
    exact finprod_mul_distrib (hasFiniteMulSupport_localSymbol K L α)
      (hasFiniteMulSupport_localSymbol K L β)

/-- **The cup-product formula for local-cft's norm residue symbol** (NSW (7.2.12)): for a finite
Galois extension `E / F` of a nonarchimedean local field, `x ∈ Fˣ` read as
`a ∈ (Eˣ)^{Gal(E/F)}` and a character `χ ∈ H¹(Gal(E/F), ℚ/ℤ)`,
`χ((x, E/F)) = inv_{E/F}(a ∪ δχ)`, where `a ∪ δχ` is the image of `δχ ∈ H²(Gal(E/F), ℤ)` under
`ℤ → Eˣ`, `m ↦ aᵐ`. Local-cft's `LocalField.normResidueMulEquiv` is, by definition,
`ClassFieldTheory.unitsNormResidueMulEquiv` at the fundamental class
`u_{E/F} = inv⁻¹(1/[E:F])` (`LocalField.fundamentalClass`), so this is
`ClassFieldTheory.hOneQModZIsoHom_unitsNormResidueMulEquiv_mk` for `I = inv_{E/F}`, normalised by
`inv(u_{E/F}) = 1/[E:F] = 1/#Gal(E/F)`. (The finite-place form of
`NumberField.InfinitePlace.char_normResidueMulEquiv_eq_inv_cup`. Dependency-change candidate for
local-cft, next to `LocalField.normResidueMulEquiv_unramified`, whose proof contains it.) -/
-- blueprint: thm:idele-norm-residue-cup
theorem _root_.LocalField.char_normResidueMulEquiv_eq_inv_cup (F E : Type) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (x : Fˣ)
    (a : (Rep.ofAlgebraAutOnUnits F E).ρ.invariants)
    (ha : (a : Rep.ofAlgebraAutOnUnits F E) =
      Additive.ofMul (Units.map (algebraMap F E : F →* E) x))
    (χ : groupCohomology (QZMod (G := Gal(E/F))) 1) :
    (hOneQModZIsoHom Gal(E/F)).hom.hom χ
        (Additive.ofMul (LocalField.normResidueMulEquiv F E (QuotientGroup.mk x))) =
      (QuotientAddGroup.quotientAddEquivOfEq
          (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))).symm
        (LocalField.inv F E ((groupCohomology.map (MonoidHom.id _)
          (Rep.intHomOfInvariant _ a) 2).hom ((hTwoZIsoHOneQModZ _).inv.hom χ)) : QModZ) := by
  let E' := QuotientAddGroup.quotientAddEquivOfEq
    (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))
  -- `I = inv_{E/F}`, read in `ℚ ⧸ span ℤ {1}`
  let I : groupCohomology (Rep.ofAlgebraAutOnUnits F E) 2 →+ ℚ ⧸ Submodule.span ℤ {(1 : ℚ)} :=
    E'.symm.toAddMonoidHom.comp ((cyclicTarget _).subtype.comp (LocalField.inv F E).toAddMonoidHom)
  have hIapp (z) : I z = E'.symm (LocalField.inv F E z : QModZ) := rfl
  -- `I` is normalised at the fundamental class: `inv(u_{E/F}) = 1/[E:F] = 1/#Gal(E/F)`
  have hI : I (LocalField.fundamentalClass F E) =
      Submodule.Quotient.mk ((1 : ℚ) / Nat.card Gal(E/F)) := by
    rw [hIapp, LocalField.fundamentalClass, AddEquiv.apply_symm_apply,
      IsGalois.card_aut_eq_finrank]
    rfl
  -- `normResidueMulEquiv F E = unitsNormResidueMulEquiv F E _ u_{E/F} _`, by definition
  exact hOneQModZIsoHom_unitsNormResidueMulEquiv_mk F E (LocalField.isClassModule_units F E)
    (LocalField.fundamentalClass F E) (LocalField.isFundamentalClass_fundamentalClass F E) I hI
    x a ha χ

variable {K L} in
/-- **The cup-product formula at a place** (NSW (7.2.12), (7.2.17)): for a finite Galois extension
`L / K` of global fields, a place `w ∣ v`, `x ∈ K_vˣ` read as `a ∈ (L_wˣ)^{Gal(L_w/K_v)}` and a
character `χ ∈ H¹(Gal(L_w/K_v), ℚ/ℤ)`, `χ((x, L_w/K_v)) = inv_v(a ∪ δχ)`. After substituting
`v := w|_K`, a case split: at a finite place the local symbol is local-cft's norm residue symbol
(`localSymbolComap_inl_apply`) and `inv_v` is `LocalField.inv`, so
`LocalField.char_normResidueMulEquiv_eq_inv_cup` applies; at an infinite place both are the
archimedean ones and `NumberField.InfinitePlace.char_normResidueMulEquiv_eq_inv_cup` applies. -/
-- blueprint: thm:idele-norm-residue-cup
theorem _root_.IsGlobalField.Place.char_localSymbol_eq_inv_cup [IsGlobalField K]
    [FiniteDimensional K L] [IsGalois K L] (v : Place K) (w : Place L) [h : w.LiesOver v]
    (x : (v.completion)ˣ) (a : (Rep.ofAlgebraAutOnUnits v.completion w.completion).ρ.invariants)
    (ha : (a : Rep.ofAlgebraAutOnUnits v.completion w.completion) =
      Additive.ofMul (Units.map (algebraMap v.completion w.completion :
        v.completion →* w.completion) x))
    (χ : groupCohomology (QZMod (G := Gal(w.completion/v.completion))) 1) :
    (hOneQModZIsoHom Gal(w.completion/v.completion)).hom.hom χ
        (Additive.ofMul (Place.localSymbol v w x)) =
      (QuotientAddGroup.quotientAddEquivOfEq
          (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))).symm
        (Place.inv v w ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom
          ((hTwoZIsoHOneQModZ _).inv.hom χ)) : QModZ) := by
  obtain ⟨rfl⟩ := h
  rw [Place.localSymbol_comap, Place.inv_comap]
  rcases w with w | w
  · -- term-mode `haveI`: inlined, the instance agrees syntactically with that of
    -- `localSymbolComap_inl_apply` (`have`-bound, it makes the kernel unfold
    -- `LocalField.normResidueMulEquiv`: 6 s instead of 0.2 s); the local-field instances of `K_v`
    -- are synthesized before `x` (over `Place.completion`) is passed
    exact haveI := FinitePlace.isGalois_completion K w
      (congrArg (fun s ↦ (hOneQModZIsoHom _).hom.hom χ (Additive.ofMul s))
        (Place.localSymbolComap_inl_apply K w x)).trans
        ((LocalField.char_normResidueMulEquiv_eq_inv_cup (w.comap K).completion w.completion :)
          x a ha χ)
  · have := NumberField.InfinitePlace.finiteDimensional_completion_of_liesOver
      (w.comap (algebraMap K L)) w
    exact NumberField.InfinitePlace.char_normResidueMulEquiv_eq_inv_cup
      (w.comap (algebraMap K L)) w x a ha χ

variable {K L} in
/-- The component at a place `w ∣ v` of the image of an idèle `α ∈ J_K` in `J_L` is
`α_v ∈ K_vˣ`, embedded in `L_wˣ` (`AdeleRing.map_apply`, after substituting `v := w|_K`). (NSW
VIII §1: `I_k ⊆ I_K`.) -/
-- blueprint: thm:idele-norm-residue-cup
theorem component_map [FiniteDimensional K L] (v : Place K) (w : Place L) [h : w.LiesOver v]
    (α : IdeleGroup K) :
    component L w (IdeleGroup.map K L α) =
      Units.map (algebraMap v.completion w.completion : v.completion →* w.completion)
        (component K v α) := by
  obtain ⟨rfl⟩ := h
  rfl

variable {K L} in
/-- **The local components of `a ∪ y`**: for `a ∈ J_L^G`, `y ∈ H²(G, ℤ)` and a place `w ∣ v`,
the local component (`localComponent`) of `a ∪ y`, the image of `y` under `ℤ → J_L`, `m ↦ aᵐ`, is
`a_w ∪ res(y)`, the image of the restriction of `y` to `Gal(L_w/K_v)`
(`TateCohomology.hTwoZInduced`) under `ℤ → L_wˣ`, `m ↦ a_wᵐ`: both are `groupCohomology.map` along
`Place.restrictGal v w` of the coefficient map `m ↦ (aᵐ)_w = a_wᵐ` (`groupCohomology.map_comp`,
`groupCohomology.map_congr`). (NSW (8.1.11) proof: the local component of `α ∪ δχ` is
`α_𝔭 ∪ δχ_𝔭`.) -/
-- blueprint: thm:idele-norm-residue-cup
theorem localComponent_map_intHomOfInvariant_apply [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (v : Place K) (w : Place L) [w.LiesOver v] (a : (galRep K L).ρ.invariants)
    (b : (Rep.ofAlgebraAutOnUnits v.completion w.completion).ρ.invariants)
    (hab : (b : Rep.ofAlgebraAutOnUnits v.completion w.completion) =
      Additive.ofMul (component L w (Additive.toMul (a : galRep K L))))
    (y : groupCohomology (Rep.trivial ℤ Gal(L/K) ℤ) 2) :
    (localComponent K L v w).hom
        ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom y) =
      (groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ b) 2).hom
        ((hTwoZInduced (Place.restrictGal v w)).hom y) := by
  have key : groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2 ≫
      localComponent K L v w = hTwoZInduced (Place.restrictGal v w) ≫
        groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ b) 2 := by
    rw [hTwoZInduced, ← groupCohomology.map_comp]
    refine (groupCohomology.map_comp (MonoidHom.id _) (Place.restrictGal v w) _ _ 2).symm.trans
      (groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl) (LinearMap.ext_ring ?_) 2)
    -- both coefficient maps send `1 ∈ ℤ` to `(a¹)_w = a_w = b`
    exact ((congrArg (fun x ↦ Additive.ofMul (component L w (Additive.toMul x)))
      (one_smul ℤ (a : galRep K L))).trans hab.symm).trans (one_smul ℤ _).symm
  exact congrArg (fun f ↦ f.hom y) key

/-- **The cup-product formula for the idèlic symbol**: for a character `χ ∈ H¹(G, ℚ/ℤ)` and
`α ∈ J_K = H⁰(G, J_L)`, `χ((α, L/K)) = inv_{L/K}(α ∪ δχ)`, where `α ∪ δχ` is the image of
`δχ ∈ H²(G, ℤ)` under `ℤ → J_L`, `m ↦ αᵐ`. (NSW (8.1.11).)

Both sides are finite sums over the places `v` (the idèlic symbol is a finite product,
`hasFiniteMulSupport_localSymbol`; `inv_{L/K}` is the sum of the local invariants,
`coe_inv_apply`), and they agree term by term, `w = Place.over L v`: `χ` evaluated on the image of
`(α_v, L_w/K_v)` in `Gal(L/K)ᵃᵇ` is the restriction `χ_v` of `χ` to `Gal(L_w/K_v)` evaluated on
`(α_v, L_w/K_v)` (CFT_clean's `TateCohomology.hOneQModZIsoHom_naturality`); the local component of
`α ∪ δχ` is `α_v ∪ res(δχ)` (`localComponent_map_intHomOfInvariant_apply`, `component_map`) and
`res(δχ) = δχ_v` (CFT_clean's `TateCohomology.hTwoZIsoHOneQModZ_naturality`); and
`χ_v((α_v, L_w/K_v)) = inv_v(α_v ∪ δχ_v)` (`Place.char_localSymbol_eq_inv_cup`, NSW (7.2.12) for
local-cft's norm residue symbol at finite places and the archimedean one at infinite places). -/
-- blueprint: thm:idele-norm-residue-cup
theorem char_normResidueSymbol_eq_inv_cup [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (α : IdeleGroup K) (a : Representation.invariants (galRep K L).ρ)
    (ha : (a : ↑(galRep K L)) = Additive.ofMul (IdeleGroup.map K L α))
    (χ : groupCohomology (QZMod (G := Gal(L/K))) 1) :
    (hOneQModZIsoHom Gal(L/K)).hom.hom χ (Additive.ofMul (normResidueSymbol K L α)) =
      (QuotientAddGroup.quotientAddEquivOfEq
          (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))).symm
        (inv K L ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant (galRep K L) a)
          2).hom ((hTwoZIsoHOneQModZ Gal(L/K)).inv.hom χ)) : QModZ) := by
  set E := QuotientAddGroup.quotientAddEquivOfEq
    (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))
  set c := (groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant (galRep K L) a) 2).hom
    ((hTwoZIsoHOneQModZ Gal(L/K)).inv.hom χ)
  -- the local symbols `(α_v, L_w/K_v) ∈ Gal(L/K)ᵃᵇ`, `1` at almost all `v`
  set s : Place K → Group.Abelianization Gal(L/K) := fun v ↦
    Group.Abelianization.map (Place.restrictGal v (Place.over L v))
      (Place.localSymbol v (Place.over L v) (component K v α))
  have hs : (Function.mulSupport s).Finite := hasFiniteMulSupport_localSymbol K L α
  -- the local formula, place by place
  have hterm (v : Place K) : (hOneQModZIsoHom Gal(L/K)).hom.hom χ (Additive.ofMul (s v)) =
      E.symm (Place.inv v (Place.over L v)
        ((localComponent K L v (Place.over L v)).hom c) : QModZ) := by
    set w := Place.over L v
    set φ := Place.restrictGal v w
    -- `α_v ∈ K_vˣ`, read in `(L_wˣ)^{Gal(L_w/K_v)}`
    let b : (Rep.ofAlgebraAutOnUnits v.completion w.completion).ρ.invariants :=
      ⟨Additive.ofMul (Units.map (algebraMap v.completion w.completion :
          v.completion →* w.completion) (component K v α)),
        fun σ ↦ Additive.toMul.injective <| Units.ext <| σ.commutes _⟩
    have hab : (b : Rep.ofAlgebraAutOnUnits v.completion w.completion) =
        Additive.ofMul (component L w (Additive.toMul (a : galRep K L))) := by
      rw [ha, toMul_ofMul, component_map v w]
      rfl
    -- `χ` on the image of `Gal(L_w/K_v)ᵃᵇ` is its restriction `χ_v`
    have hres := congrArg (fun f ↦ f.hom χ (Additive.ofMul (Place.localSymbol v w
      (component K v α)))) (hOneQModZIsoHom_naturality φ)
    -- `res(δχ) = δ(χ_v)`
    have hδ : (hTwoZIsoHOneQModZ Gal(L/K)).inv ≫ hTwoZInduced φ =
        hOneQZInduced φ ≫ (hTwoZIsoHOneQModZ _).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact (hTwoZIsoHOneQModZ_naturality φ).symm
    have hδχ : (hTwoZInduced φ).hom ((hTwoZIsoHOneQModZ Gal(L/K)).inv.hom χ) =
        (hTwoZIsoHOneQModZ _).inv.hom ((hOneQZInduced φ).hom χ) :=
      congrArg (fun f ↦ f.hom χ) hδ
    refine hres.trans ((Place.char_localSymbol_eq_inv_cup v w _ b rfl _).trans ?_)
    rw [localComponent_map_intHomOfInvariant_apply v w a b hab, hδχ]
    rfl
  -- sum over the places
  have hsupp : Function.support (fun v ↦ (hOneQModZIsoHom Gal(L/K)).hom.hom χ
      (Additive.ofMul (s v))) ⊆ hs.toFinset := fun v hv ↦ by
    rw [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    exact fun h ↦ Function.mem_support.1 hv (by simp only [h, ofMul_one, map_zero])
  rw [show normResidueSymbol K L α = ∏ᶠ v, s v from rfl,
    finprod_eq_prod_of_mulSupport_subset s hs.coe_toFinset.symm.subset, ofMul_prod, map_sum,
    ← finsum_eq_sum_of_support_subset _ hsupp, finsum_congr hterm, coe_inv_apply,
    AddEquiv.map_finsum]
  rfl

end IsGlobalField.IdeleGroup

/-! ### Reciprocity for constant-field extensions -/

/-- `∏ᶠ i, a ^ f i = a ^ ∑ᶠ i, f i` for a finitely supported `f : ι → ℤ` in a commutative group
(the `finprod` analogue of `Finset.prod_pow_eq_pow_sum`, with integer exponents). (Not in NSW;
standard.) -/
-- blueprint: thm:reciprocity-constant-field
theorem finprod_zpow_eq_zpow_finsum {G ι : Type*} [CommGroup G] (a : G) {f : ι → ℤ}
    (hf : f.HasFiniteSupport) : ∏ᶠ i, a ^ f i = a ^ ∑ᶠ i, f i := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ι, Function.support f ⊆ s :=
    ⟨hf.toFinset, fun i hi ↦ hf.mem_toFinset.2 hi⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := s)
      (fun i hi ↦ hs fun h ↦ hi (by rw [h, zpow_zero])),
    finsum_eq_sum_of_support_subset _ hs]
  have h := map_prod (zpowersHom G a) (fun i ↦ Multiplicative.ofAdd (f i)) s
  rw [← ofAdd_sum, zpowersHom_apply, toAdd_ofAdd] at h
  rw [h]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [zpowersHom_apply, toAdd_ofAdd]

namespace IsGlobalField

open scoped NNReal

variable {K : Type} [Field K]

/-- For a global function field with constant field of order `q`, the normalised absolute value at
a finite place `v` is `|x|_v = q ^ (-v(x) deg v)` on `K_vˣ`: `|x|_v = #κ(v) ^ (-v(x))` and
`#κ(v) = q ^ deg v` (`FinitePlace.natCard_residueField_eq_pow_degree`). (NSW VIII §1 before
(8.1.26): `|α| = q^{-deg α}`, place by place.) -/
-- blueprint: thm:reciprocity-constant-field
theorem FinitePlace.normalizedAbs_eq_constantFieldCard_zpow [IsGlobalField K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (v : FinitePlace K) (x : (v.completion)ˣ) :
    v.normalizedAbs x = (constantFieldCard K : ℝ≥0) ^ (-(v.ord x * v.degree)) := by
  rw [normalizedAbs, WithZeroMulInt.toNNReal_neg_apply _ ((Valued.v.ne_zero_iff).2 x.ne_zero),
    natCard_residueField_eq_pow_degree K p, Nat.cast_pow, ← zpow_natCast, ← zpow_mul,
    ord_eq_neg_log]
  congr 1
  ring

variable (K) in
/-- **The product formula for the degree**: for a global function field `K` and `a ∈ Kˣ`,
`deg a = ∑_v v(a) deg v = 0`. By the product formula `∏_v |a|_v = 1`
(`IdeleGroup.absValue_unitEmbedding`), with `|a|_v = q ^ (-v(a) deg v)`
(`FinitePlace.normalizedAbs_eq_constantFieldCard_zpow`; `K` has no archimedean place), so
`q ^ (-deg a) = 1` and `q > 1`. (NSW VIII §1 before (8.1.26): `|α| = q^{-deg α}` and `|·|` is
trivial on `k^×`, so that the degree is defined on `C_k`.) -/
-- blueprint: thm:reciprocity-constant-field
theorem IdeleGroup.degree_unitEmbedding [IsGlobalField K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : Kˣ) : IdeleGroup.degree K (IdeleGroup.unitEmbedding K a) = 1 := by
  have := InfinitePlace.isEmpty_of_charP K p
  obtain ⟨k, hk, hq⟩ := exists_constantFieldCard_eq_pow K p
  have hq1 : 1 < constantFieldCard K := hq ▸ Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
  have hq0 : (constantFieldCard K : ℝ≥0) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq1).ne'
  have hqi : (constantFieldCard K : ℝ≥0)⁻¹ ≠ 1 := by
    rw [ne_eq, inv_eq_one]
    exact_mod_cast hq1.ne'
  -- `1 = |a| = ∏_v |a|_v`, a product over the finite places
  have h := congrArg Units.val (absValue_unitEmbedding K a)
  rw [coe_absValue_apply, Units.val_one] at h
  have h' := (finprod_sum_type (α := FinitePlace K) (β := InfinitePlace K)
    (hasFiniteMulSupport_normalizedAbs (unitEmbedding K a))).symm.trans h
  rw [finprod_of_isEmpty (α := InfinitePlace K), mul_one] at h'
  -- `|a|_v = (q⁻¹) ^ (v(a) deg v)`, so `∏_v |a|_v = (q⁻¹) ^ deg a`
  have hv (v : FinitePlace K) :
      Place.normalizedAbs (Sum.inl v) ((unitEmbedding K a : AdeleRing K) (Sum.inl v)) =
        (((Units.mk0 _ hq0)⁻¹ ^ (v.ord (component K (Sum.inl v) (unitEmbedding K a)) *
          v.degree) : ℝ≥0ˣ) : ℝ≥0) := by
    refine (FinitePlace.normalizedAbs_eq_constantFieldCard_zpow p v
      (component K (Sum.inl v) (unitEmbedding K a))).trans ?_
    rw [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_zpow']
  have hc : ((∏ᶠ v : FinitePlace K, (Units.mk0 _ hq0)⁻¹ ^
      (v.ord (component K (Sum.inl v) (unitEmbedding K a)) * v.degree) : ℝ≥0ˣ) : ℝ≥0) =
      ∏ᶠ v : FinitePlace K, (((Units.mk0 _ hq0)⁻¹ ^
        (v.ord (component K (Sum.inl v) (unitEmbedding K a)) * v.degree) : ℝ≥0ˣ) : ℝ≥0) :=
    (Units.coeHom ℝ≥0).map_finprod_of_injective Units.val_injective _
  rw [finprod_congr hv, ← hc,
    finprod_zpow_eq_zpow_finsum _ (hasFiniteSupport_ord_mul_degree _), ← toAdd_degree_apply,
    Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, Units.val_mk0,
    zpow_eq_one_iff_right₀ (by positivity) hqi] at h'
  rw [← ofAdd_toAdd (degree K _), h', ofAdd_zero]

/-- The normalised valuation `LocalField.addVal` of local-cft on the completion `K_v` at a finite
place is the order `v(x)` of `FinitePlace.ord`: both are `-log` of the valuation of `K_v`
(`LocalField.addVal_eq_neg_log`, `FinitePlace.ord_eq_neg_log`). (Not in NSW; bookkeeping.) -/
-- blueprint: thm:reciprocity-constant-field
theorem FinitePlace.addVal_eq_ord [IsGlobalField K] (v : FinitePlace K) (x : (v.completion)ˣ) :
    LocalField.addVal v.completion (Additive.ofMul x) = v.ord x := by
  rw [LocalField.addVal_eq_neg_log
    (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective K v.toHeightOneSpectrum),
    ord_eq_neg_log]

namespace Place

variable (K) {L : Type} [Field L] [Algebra K L]

/-- At a finite place `w`, the Frobenius `Frob_w ∈ Gal(L/K)` is the restriction of local-cft's
Frobenius of `L_w / K_v`, `v = w|_K` (the unfolding of `FinitePlace.frobenius`, by `rfl`). (NSW,
the paragraph before (9.1.3): `Frob_𝔭`.) -/
-- blueprint: thm:reciprocity-constant-field
theorem restrictGalComap_inl_frobenius [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] (w : FinitePlace L) :
    haveI := FinitePlace.isGalois_completion K w
    restrictGalComap K (.inl w) (LocalField.frobenius (w.comap K).completion w.completion) =
      FinitePlace.frobenius K w :=
  rfl

/-- **Unramified local symbols are powers of the Frobenius.** At a finite place `w` of `L` with
`e(w|v) = 1`, `v = w|_K`, the local symbol `(x, L_w/K_v)` of `x ∈ K_vˣ`, mapped into
`Gal(L/K)ᵃᵇ`, is `Frob_w ^ v(x)`: `L_w / K_v` is unramified
(`FinitePlace.isUnramified_completion_iff`), so local-cft's
`LocalField.normResidueMulEquiv_unramified` gives `(x, L_w/K_v) = Frob_{L_w/K_v} ^ v(x)`, which
restricts to `Frob_w ^ v(x)` (`restrictGalComap_inl_frobenius`, `FinitePlace.addVal_eq_ord`). (NSW
VIII §1 before (8.1.11), where the unramified local symbols of units are trivial, and the proof of
(8.1.15), function-field case, where `(a, k_𝔭) ζ_n = ζ_n^{#k(𝔭)^{v_𝔭(a)}}`.)

The proof is a term: the unramifiedness is stated with its type in the current context (a
`have`), so that the instances of `LocalField.normResidueMulEquiv_unramified` agree syntactically
with those of `localSymbolComap_inl_apply`; passed inline, those of
`FinitePlace.isUnramified_completion_iff` make the kernel unfold `LocalField.normResidueMulEquiv`
(17 s instead of 0.1 s). -/
-- blueprint: thm:reciprocity-constant-field
theorem map_restrictGalComap_localSymbolComap_inl [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] (w : FinitePlace L) (hw : w.ramificationIdx K = 1)
    (x : ((w.comap K).completion)ˣ) :
    Group.Abelianization.map (restrictGalComap K (.inl w)) (localSymbolComap K (.inl w) x) =
      Group.Abelianization.of (FinitePlace.frobenius K w ^ (w.comap K).ord x) :=
  have hunr : LocalField.IsUnramified (w.comap K).completion w.completion :=
    (FinitePlace.isUnramified_completion_iff K w).1 hw
  haveI := FinitePlace.isGalois_completion K w
  (congrArg (Group.Abelianization.map (restrictGalComap K (.inl w)))
    ((localSymbolComap_inl_apply K w x).trans
      (LocalField.normResidueMulEquiv_unramified _ _ hunr x))).trans
    ((Group.Abelianization.map_of _ _).trans (congrArg Group.Abelianization.of
      ((map_zpow _ _ _).trans (congrArg₂ (· ^ ·) (restrictGalComap_inl_frobenius K w)
        (FinitePlace.addVal_eq_ord _ x)))))

end Place

end IsGlobalField

namespace FunctionField

open IsGlobalField

variable (K : Type) [Field K]

/-- **The `q`-Frobenius of a constant-field extension**: for a global function field `K` with
constant field of order `q` and `r ≥ 1`, there is `τ ∈ Gal(K 𝔽_{q^r}/K)` acting on
`𝔽_{q^r} = {x | x ^ q ^ r = x}` as `x ↦ x ^ q`. `Gal(L/K)` acts on the finite field `R = 𝔽_{q^r}`
with fixed points in `K`, hence in the constant field `κ`, where `c ^ q = c`; so `x ↦ x ^ q` is an
automorphism of `R` over the fixed points, which comes from `Gal(L/K)` (Artin,
`FixedPoints.toAlgAut_surjective`). (NSW VIII §1 before (8.1.9) and before (8.1.26): the
constant-field extension `k(μ)` has `G(k(μ)|k) ≅ Ẑ`, generated by the Frobenius `x ↦ x^q`; here
its finite layer `K 𝔽_{q^r}`.) -/
-- blueprint: thm:reciprocity-constant-field
theorem exists_algEquiv_apply_eq_pow_constantFieldCard [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (r : ℕ) (hr : 0 < r) [FiniteDimensional K (constantFieldExtension K r)]
    [IsGalois K (constantFieldExtension K r)] :
    ∃ τ : Gal(constantFieldExtension K r/K), ∀ x : constantFieldExtension K r,
      x ^ constantFieldCard K ^ r = x → τ x = x ^ constantFieldCard K := by
  obtain ⟨k, hk, hq⟩ := exists_constantFieldCard_eq_pow K p
  set q := constantFieldCard K
  set L := constantFieldExtension K r
  have hq1 : 1 < q := hq ▸ Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
  have hN : 1 < q ^ r := Nat.one_lt_pow hr.ne' hq1
  -- the subfield `R = 𝔽_{q^r}` of `L`, stable under `Gal(L/K)`
  let R : Subfield L := (iterateFrobenius L p (k * r)).eqLocusField (RingHom.id L)
  have hmemR (x : L) : x ∈ R ↔ x ^ q ^ r = x := by
    rw [RingHom.mem_eqLocusField, iterateFrobenius_def, RingHom.id_apply, pow_mul, ← hq]
  have hcardR : Nat.card R = q ^ r :=
    (Nat.card_congr (Equiv.subtypeEquivRight hmemR)).trans
      (natCard_setOf_pow_eq_self_constantFieldExtension K p hr dvd_rfl)
  have : Finite R := Nat.finite_of_card_ne_zero (by rw [hcardR]; positivity)
  have : IsInvariantSubfield Gal(L/K) R := ⟨fun σ x hx ↦ by
    rw [hmemR] at hx ⊢
    rw [AlgEquiv.smul_def, ← map_pow, hx]⟩
  -- the `q`-power map of `R` fixes the fixed points of `Gal(L/K)`, which lie in `κ ⊆ K`
  have hfix (c : FixedPoints.subfield Gal(L/K) R) : ((c : R) : L) ^ q = c := by
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed ((c : R) : L)).2
      fun σ ↦ congrArg Subtype.val (c.property σ))
    have ha' : a ^ q ^ r = a := (algebraMap K L).injective (by
      rw [map_pow, ha]
      exact (hmemR _).1 (c : R).property)
    rw [← ha, ← map_pow,
      pow_constantFieldCard_of_mem K p (mem_algebraicClosure_bot_of_pow_eq_self hN ha')]
  let φ : R →ₐ[FixedPoints.subfield Gal(L/K) R] R :=
    { iterateFrobenius R p k with
      commutes' := fun c ↦ Subtype.ext (by
        rw [RingHom.toFun_eq_coe, iterateFrobenius_def]
        exact (congrArg (fun n ↦ ((c : R) : L) ^ n) hq.symm).trans (hfix c)) }
  have hφ : Function.Bijective φ :=
    ⟨φ.toRingHom.injective, Finite.surjective_of_injective φ.toRingHom.injective⟩
  obtain ⟨τ, hτ⟩ := FixedPoints.toAlgAut_surjective Gal(L/K) R (AlgEquiv.ofBijective φ hφ)
  refine ⟨τ, fun x hx ↦ ?_⟩
  have h := congrArg Subtype.val (DFunLike.congr_fun hτ ⟨x, (hmemR x).2 hx⟩)
  rw [hq]
  exact h

/-- Two automorphisms of `K 𝔽_{q^r} / K` agreeing on the constants `𝔽_{q^r} = {x | x ^ q ^ r = x}`
are equal: these span `K 𝔽_{q^r}` over `K` (`span_setOf_pow_eq_self_constantFieldExtension`).
(NSW VIII §1 before (8.1.9): the constant-field extension is generated by the constants.) -/
-- blueprint: thm:reciprocity-constant-field
theorem algEquiv_ext_constantFieldExtension [IsGlobalField K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {r : ℕ} (hr : 0 < r) {σ σ' : Gal(constantFieldExtension K r/K)}
    (h : ∀ x : constantFieldExtension K r, x ^ constantFieldCard K ^ r = x → σ x = σ' x) :
    σ = σ' :=
  AlgEquiv.toLinearEquiv_injective (LinearEquiv.toLinearMap_injective
    (LinearMap.ext_on (span_setOf_pow_eq_self_constantFieldExtension K p hr) h))

/-- **The Frobenius on the constants**: at a finite place `w` of `L = K 𝔽_{q^r}` over `v`, the
Frobenius `Frob_w` acts on `𝔽_{q^r}` as `x ↦ x ^ q ^ deg v`. The congruence
`Frob_w x ≡ x ^ #κ(v) (mod 𝔪_w)` (`FinitePlace.isArithFrobAt_frobenius`) holds with
`#κ(v) = q ^ deg v` (`FinitePlace.natCard_residueField_eq_pow_degree`), and the difference
`d = Frob_w x - x ^ q ^ deg v` is a root of `X ^ q ^ r - X` (characteristic `p`), so `d = 0` or
`d ^ (q ^ r - 1) = 1`, i.e. `d` is a unit of `w`, against `d ∈ 𝔪_w`. (NSW (8.1.15) proof,
function-field case: `(a, k_𝔭) ζ_n = ζ_n^{#k(𝔭)^{v_𝔭(a)}}`, the Frobenius at `𝔭` raising the
constants to the power `#κ(𝔭)`.) -/
-- blueprint: thm:reciprocity-constant-field
theorem frobenius_apply_of_pow_eq_self [IsGlobalField K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (r : ℕ) (hr : 0 < r) [FiniteDimensional K (constantFieldExtension K r)]
    [IsGalois K (constantFieldExtension K r)] [IsGlobalField (constantFieldExtension K r)]
    (w : FinitePlace (constantFieldExtension K r)) {x : constantFieldExtension K r}
    (hx : x ^ constantFieldCard K ^ r = x) :
    FinitePlace.frobenius K w x = x ^ constantFieldCard K ^ (w.comap K).degree := by
  obtain ⟨k, hk, hq⟩ := exists_constantFieldCard_eq_pow K p
  have hq1 : 1 < constantFieldCard K := hq ▸ Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
  have hN : 1 < constantFieldCard K ^ r := Nat.one_lt_pow hr.ne' hq1
  -- `x` is integral over `ℤ`, so it lies in the valuation ring `w`
  have hxw : x ∈ w.val :=
    w.val.mem_of_isIntegral (S := ℤ) (fun n ↦ by simp) (isIntegral_of_pow_eq_self hN hx)
  have h := FinitePlace.isArithFrobAt_frobenius K w
    (isUnramifiedIn_constantFieldExtension K p r hr (w.comap K)) x hxw
  rw [FinitePlace.natCard_residueField_eq_pow_degree K p] at h
  -- `d = Frob_w x - x ^ q ^ deg v` is a root of `X ^ q ^ r - X`
  set d := FinitePlace.frobenius K w x - x ^ constantFieldCard K ^ (w.comap K).degree
  have hd : d ^ constantFieldCard K ^ r = d := by
    have e : constantFieldCard K ^ r = p ^ (k * r) := by rw [hq, ← pow_mul]
    rw [e, sub_pow_expChar_pow, ← e, ← map_pow, hx, ← pow_mul, mul_comm, pow_mul, hx]
  by_contra hne
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have h1 : d ^ (constantFieldCard K ^ r - 1) = 1 := by
    refine mul_right_cancel₀ hd0 ?_
    rw [← pow_succ, Nat.sub_add_cancel hN.le, hd, one_mul]
  have h2 := congrArg w.val.valuation h1
  rw [map_pow, map_one] at h2
  exact (pow_lt_one₀ zero_le h (by omega)).ne h2

/-- At a finite place `w` of `K 𝔽_{q^r}` over `v`, `Frob_w = τ ^ deg v` for the `q`-Frobenius `τ`
of `exists_algEquiv_apply_eq_pow_constantFieldCard`: both act on the constants as
`x ↦ x ^ q ^ deg v` (`frobenius_apply_of_pow_eq_self`), which determines them
(`algEquiv_ext_constantFieldExtension`). (NSW (8.1.15) proof, function-field case.) -/
-- blueprint: thm:reciprocity-constant-field
theorem frobenius_eq_pow_degree [IsGlobalField K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (r : ℕ) (hr : 0 < r) [FiniteDimensional K (constantFieldExtension K r)]
    [IsGalois K (constantFieldExtension K r)] [IsGlobalField (constantFieldExtension K r)]
    {τ : Gal(constantFieldExtension K r/K)}
    (hτ : ∀ x : constantFieldExtension K r, x ^ constantFieldCard K ^ r = x →
      τ x = x ^ constantFieldCard K)
    (w : FinitePlace (constantFieldExtension K r)) :
    FinitePlace.frobenius K w = τ ^ (w.comap K).degree := by
  have hpow (n : ℕ) (x : constantFieldExtension K r) (hx : x ^ constantFieldCard K ^ r = x) :
      (τ ^ n) x = x ^ constantFieldCard K ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, hτ _ (by rw [← pow_mul, mul_comm, pow_mul, hx]),
        ← pow_mul, ← pow_succ]
  exact algEquiv_ext_constantFieldExtension K p hr fun x hx ↦ by
    rw [frobenius_apply_of_pow_eq_self K p r hr w hx, hpow _ x hx]

/-- **The local symbols of a constant-field extension**: at a place `w` of `K 𝔽_{q^r}` over a
(finite) place `v`, the local symbol of `x ∈ K_vˣ`, mapped into `Gal(K 𝔽_{q^r}/K)ᵃᵇ`, is
`τ ^ (v(x) deg v)` for the `q`-Frobenius `τ`: `w` is unramified over `v`
(`isUnramifiedIn_constantFieldExtension`), so the symbol is `Frob_w ^ v(x)`
(`Place.map_restrictGalComap_localSymbolComap_inl`), and `Frob_w = τ ^ deg v`
(`frobenius_eq_pow_degree`). (NSW (8.1.15) proof, function-field case:
`(a, k_𝔭) ζ_n = ζ_n^{#k(𝔭)^{v_𝔭(a)}}`.) -/
-- blueprint: thm:reciprocity-constant-field
theorem map_restrictGal_localSymbol_constantFieldExtension [IsGlobalField K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (r : ℕ) (hr : 0 < r)
    [FiniteDimensional K (constantFieldExtension K r)]
    [IsGalois K (constantFieldExtension K r)] [IsGlobalField (constantFieldExtension K r)]
    {τ : Gal(constantFieldExtension K r/K)}
    (hτ : ∀ x : constantFieldExtension K r, x ^ constantFieldCard K ^ r = x →
      τ x = x ^ constantFieldCard K)
    (v : FinitePlace K) (w : Place (constantFieldExtension K r)) [h : w.LiesOver (.inl v)]
    (x : (v.completion)ˣ) :
    Group.Abelianization.map (Place.restrictGal (.inl v) w) (Place.localSymbol (.inl v) w x) =
      Group.Abelianization.of (τ ^ (v.ord x * v.degree)) := by
  have hw := h.comap_eq
  rcases w with w | w
  · obtain rfl : w.comap K = v := Sum.inl_injective hw
    refine (Place.map_restrictGalComap_localSymbolComap_inl K w
      (isUnramifiedIn_constantFieldExtension K p r hr _ w rfl) x).trans ?_
    rw [frobenius_eq_pow_degree K p r hr hτ, ← zpow_natCast, ← zpow_mul, mul_comm]
  · exact (Sum.inr_ne_inl hw).elim

end FunctionField

/-- **Reciprocity for constant-field extensions**: for a global function field `K`, a constant-field
extension `M = K 𝔽_{q^r}` and `a ∈ Kˣ`, `(a, M/K) = 1` (every local symbol is `Frob_v^{v(a)}`, and
`∑_v v(a) deg v = 0`). (NSW (8.1.15) proof, function-field case.)

`K` has no archimedean place, and at a place `v` the local symbol of `a` is `τ ^ (v(a) deg v)`
for the `q`-Frobenius `τ` of `M / K`
(`FunctionField.map_restrictGal_localSymbol_constantFieldExtension`), so
`(a, M/K) = τ ^ (∑_v v(a) deg v) = τ ^ deg a`, and `deg a = 0`
(`IsGlobalField.IdeleGroup.degree_unitEmbedding`, the product formula). -/
-- blueprint: thm:reciprocity-constant-field
theorem FunctionField.normResidueSymbol_eq_one_constantFieldExtension (K : Type) [Field K]
    [IsGlobalField K] (p : ℕ) [Fact p.Prime] [CharP K p] (r : ℕ) (hr : 0 < r)
    [FiniteDimensional K (FunctionField.constantFieldExtension K r)]
    [IsGalois K (FunctionField.constantFieldExtension K r)] (a : Kˣ) :
    IsGlobalField.IdeleGroup.normResidueSymbol K (FunctionField.constantFieldExtension K r)
      (IsGlobalField.IdeleGroup.unitEmbedding K a) = 1 := by
  have := IsGlobalField.of_finiteDimensional K (FunctionField.constantFieldExtension K r)
  have := NumberField.InfinitePlace.isEmpty_of_charP K p
  obtain ⟨τ, hτ⟩ := FunctionField.exists_algEquiv_apply_eq_pow_constantFieldCard K p r hr
  -- the product over the places is a product over the finite places
  refine (finprod_sum_type (α := IsGlobalField.FinitePlace K) (β := NumberField.InfinitePlace K)
    (IsGlobalField.IdeleGroup.hasFiniteMulSupport_localSymbol K _
      (IsGlobalField.IdeleGroup.unitEmbedding K a))).trans ?_
  rw [finprod_of_isEmpty (α := NumberField.InfinitePlace K), mul_one]
  -- `∏_v τ ^ (v(a) deg v) = τ ^ deg a = 1`
  refine (finprod_congr fun v ↦
    (FunctionField.map_restrictGal_localSymbol_constantFieldExtension K p r hr hτ v
      (IsGlobalField.Place.over _ (Sum.inl v)) (h := IsGlobalField.Place.liesOver_over (Sum.inl v))
      (IsGlobalField.IdeleGroup.component K (Sum.inl v)
        (IsGlobalField.IdeleGroup.unitEmbedding K a))).trans
      (map_zpow Group.Abelianization.of τ _)).trans ?_
  rw [finprod_zpow_eq_zpow_finsum _ (IsGlobalField.IdeleGroup.hasFiniteSupport_ord_mul_degree _),
    ← IsGlobalField.IdeleGroup.toAdd_degree_apply,
    IsGlobalField.IdeleGroup.degree_unitEmbedding K p, toAdd_one, zpow_zero]

/-- **Norm groups of the cyclotomic extensions of `ℚ_p`**: let `v` be the finite place of `ℚ` above
the prime `p` and `L = ℚ_p(ζ_{p^r})`. A unit `x` of `ℚ_p` is a norm from `L` iff `x = p^k u` with
`k ∈ ℤ` and `u ∈ ℤ_pˣ`, `u ≡ 1 mod p^r`: `N_{L/ℚ_p}(Lˣ) = ⟨p⟩ × (1 + p^rℤ_p)`. (Elementary given
local-cft's finite reciprocity `LocalField.normResidueMulEquiv`: `p = N(ζ - 1)`; `1 + p^rℤ_p` lies
in `N(Lˣ)`, its elements being `[L : ℚ_p]`-th powers of principal units (for `p = 2`, `r ≥ 2`,
together with `5^{2^{r-2}} = N(2 + i)`); equality by `[ℚ_pˣ : N(Lˣ)] = [L : ℚ_p] = φ(p^r)`. Not an
NSW statement: it is the only ramified input of the route to NSW (8.1.15) chosen by task gcft-267,
which never evaluates a ramified local symbol.)

The proof transports `IsCyclotomicExtension.Padic.mem_range_norm_iff`, the same statement over
Mathlib's `ℚ_[p]`, along a ring isomorphism `K_v ≃+* ℚ_[p]` comparing the valuations
(`IsGlobalField.FinitePlace.exists_padic_ringEquiv`): `L` is a cyclotomic extension of `ℚ_[p]`
through it, with the same norms (`Algebra.norm_eq_of_equiv_equiv`). In particular it does not
depend on the local-field instance of `K_v`. -/
-- blueprint: thm:cyclotomic-norm-group
theorem Padic.mem_range_norm_cyclotomic_iff (p : ℕ) [Fact p.Prime] (r : ℕ)
    (v : IsGlobalField.FinitePlace ℚ) (hv : v.val.valuation (p : ℚ) < 1) (L : Type) [Field L]
    [Algebra v.completion L] [IsCyclotomicExtension {p ^ r} v.completion L]
    [FiniteDimensional v.completion L] (x : (v.completion)ˣ) :
    x ∈ (Units.map (Algebra.norm v.completion : L →* v.completion)).range ↔
      ∃ (k : ℤ) (u : (v.completion)ˣ), u ∈ v.integers.toSubring.toSubmonoid.units ∧
        Valued.v ((u : v.completion) - 1) ≤ Valued.v ((p : v.completion) ^ r) ∧
          (x : v.completion) = (p : v.completion) ^ k * u := by
  obtain ⟨e, he⟩ := IsGlobalField.FinitePlace.exists_padic_ringEquiv p v hv
  -- `L` as a `ℚ_p`-algebra through `e`
  let : Algebra ℚ_[p] L := ((algebraMap v.completion L).comp e.symm.toRingHom).toAlgebra
  have hcomp (a : v.completion) : algebraMap ℚ_[p] L (e a) = algebraMap v.completion L a := by
    simp [RingHom.algebraMap_toAlgebra]
  have hrange : Set.range (algebraMap ℚ_[p] L) = Set.range (algebraMap v.completion L) := by
    ext y
    exact ⟨fun ⟨a, ha⟩ => ⟨e.symm a, by rw [← ha, ← hcomp, e.apply_symm_apply]⟩,
      fun ⟨a, ha⟩ => ⟨e a, by rw [hcomp, ha]⟩⟩
  have : IsCyclotomicExtension {p ^ r} ℚ_[p] L := by
    obtain ⟨h1, h2⟩ := (IsCyclotomicExtension.iff_adjoin_eq_top {p ^ r} v.completion L).1
      inferInstance
    refine (IsCyclotomicExtension.iff_adjoin_eq_top {p ^ r} ℚ_[p] L).2 ⟨h1, ?_⟩
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ (Algebra.adjoin v.completion
        {b : L | ∃ n ∈ ({p ^ r} : Set ℕ), n ≠ 0 ∧ b ^ n = 1}).toSubsemiring := by
      rw [h2]; trivial
    rw [Algebra.adjoin_toSubsemiring, ← hrange, ← Algebra.adjoin_toSubsemiring] at hy
    exact hy
  -- the norm from `L` to `K_v` is the norm to `ℚ_p`, transported by `e`
  have hnorm (y : L) : Algebra.norm v.completion y = e.symm (Algebra.norm ℚ_[p] y) :=
    Algebra.norm_eq_of_equiv_equiv e (RingEquiv.refl L) (RingHom.ext fun a => hcomp a) y
  have hN : x ∈ (Units.map (Algebra.norm v.completion : L →* v.completion)).range ↔
      Units.map e.toMonoidHom x ∈ (Units.map (Algebra.norm ℚ_[p] : L →* ℚ_[p])).range := by
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, Units.ext (by simp [hnorm])⟩
    · rintro ⟨y, hy⟩
      refine ⟨y, Units.ext ?_⟩
      have : Algebra.norm ℚ_[p] (y : L) = e x := congrArg Units.val hy
      simp [hnorm, this]
  -- the valuation of `K_v` read through `e`
  have h1 : ‖e 1‖ = 1 := by simp
  have hunit (u : (v.completion)ˣ) :
      u ∈ v.integers.toSubring.toSubmonoid.units ↔ ‖e u‖ = 1 := by
    rw [Submonoid.mem_units_iff, Subring.mem_toSubmonoid, Subring.mem_toSubmonoid,
      ValuationSubring.mem_toSubring, ValuationSubring.mem_toSubring,
      IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
      IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
    have hv1 : Valued.v (1 : v.completion) = 1 := Valuation.map_one _
    rw [← hv1, he, he, h1]
    have hmul : ‖e u‖ * ‖e ((u⁻¹ : (v.completion)ˣ) : v.completion)‖ = 1 := by
      rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    constructor
    · rintro ⟨ha, hb⟩
      nlinarith [norm_nonneg (e u), norm_nonneg (e ((u⁻¹ : (v.completion)ˣ) : v.completion))]
    · intro h
      rw [h, one_mul] at hmul
      exact ⟨h.le, hmul.le⟩
  rw [hN, IsCyclotomicExtension.Padic.mem_range_norm_iff p r L]
  constructor
  · rintro ⟨k, u, hu1, hu, hx⟩
    have hu0 : e.symm u ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ e.symm.injective]
      rintro rfl
      simp at hu1
    refine ⟨k, Units.mk0 _ hu0, (hunit _).2 (by simpa using hu1), ?_, ?_⟩
    · rw [he]
      simpa using hu
    · apply e.injective
      rw [map_mul, map_zpow₀, map_natCast, Units.val_mk0, e.apply_symm_apply]
      exact hx
  · rintro ⟨k, u, hu1, hu, hx⟩
    refine ⟨k, e u, (hunit u).1 hu1, ?_, ?_⟩
    · rw [he] at hu
      simpa using hu
    · simp [hx]

/-- **The reciprocity law over `ℚ`**: for every finite Galois `L / ℚ`, `∑_v inv_v(x) = 0` for every
`x ∈ H²(Gal(L/ℚ), Lˣ)`. (NSW (8.1.15) proof, after its reduction to `k = ℚ`. Deviation from NSW
(task gcft-267): no ramified local symbol is evaluated. An `ℓ`-primary class is first corrected by
an explicit class `ā ∪ δχ'` of an `ℓ`-power cyclic subfield of `ℚ(ζ_q)`, `q ∣ Φ_{ℓ^K}(ℓ)`, which
is unramified at `ℓ` and whose invariants are all computed by Frobenius (`a = ℓ b ≡ 1 mod q`); the
corrected class has invariant `0` at `ℓ`, is split by `ℚ(ζ_{ℓ^r})` (for `ℓ = 2` by `ℚ(ζ_{2^r})⁺`,
after the Hamilton quaternions remove the archimedean invariant), and there
`Padic.mem_range_norm_cyclotomic_iff` replaces the ramified symbol.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.inv_map_units_eq_zero (L : Type) [Field L] [Algebra ℚ L] [IsGlobalField L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] (x : groupCohomology (Rep.ofAlgebraAutOnUnits ℚ L) 2) :
    IsGlobalField.IdeleGroup.inv ℚ L
      (((groupCohomology.functor ℤ Gal(L/ℚ) 2).map
        (IsGlobalField.IdeleClassGroup.shortComplex ℚ L).f).hom x) = 0 :=
  sorry

/-- **Reciprocity for cyclotomic extensions of `ℚ`**: for `n ≥ 1` and `a ∈ ℚˣ`,
`(a, ℚ(ζ_n)/ℚ) = 1`. (NSW (8.1.15) proof, case `k = ℚ`, where it is the input. Here, following task
gcft-267, it is a corollary of `Rat.inv_map_units_eq_zero` through the cup-product formula
`IsGlobalField.IdeleGroup.char_normResidueSymbol_eq_inv_cup`: `χ((a, ℚ(ζ_n)/ℚ)) = inv(ā ∪ δχ) = 0`
for every character `χ`, `ā ∪ δχ` being a global class.) -/
-- blueprint: thm:reciprocity-cyclotomic-rat
theorem Rat.normResidueSymbol_eq_one_cyclotomic (n : ℕ) [NeZero n] (L : Type) [Field L]
    [Algebra ℚ L] [IsCyclotomicExtension {n} ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (a : ℚˣ) :
    IsGlobalField.IdeleGroup.normResidueSymbol ℚ L (IsGlobalField.IdeleGroup.unitEmbedding ℚ a) =
      1 :=
  sorry

/-- **Ramified cyclotomic local symbols**: let `v` be the finite place of `ℚ` above the prime `p`
and `L = ℚ_p(ζ_{p^r})`. The local norm residue isomorphism of `L / ℚ_p` sends a unit `u ∈ ℤ_pˣ` to
`σ_{u⁻¹}` (`σ_{u⁻¹} ζ = ζ^k` on `μ_{p^r}` for `k u ≡ 1 mod p^r`) and `p` to `1`. (An input of NSW
(8.1.15) for `k = ℚ`, deferred there to a Lubin–Tate computation that local-cft does not contain.
Here, following task gcft-267, it is a corollary of the global law: for `u ∈ ℤ_pˣ` take a positive
integer `a ≡ u mod p^r`; `Padic.mem_range_norm_cyclotomic_iff` gives `(u, ·) = (a, ·)` and
`p = N(1 - ζ)`, and `Rat.normResidueSymbol_eq_one_cyclotomic` gives
`(a, ·) = (∏_{ℓ ≠ p} σ_ℓ^{v_ℓ(a)})⁻¹ = σ_{a⁻¹}`.) -/
-- blueprint: thm:local-symbol-cyclotomic
theorem Padic.normResidueMulEquiv_cyclotomic (p : ℕ) [Fact p.Prime] (r : ℕ)
    (v : IsGlobalField.FinitePlace ℚ) (hv : v.val.valuation (p : ℚ) < 1) (L : Type) [Field L]
    [Algebra v.completion L] [IsCyclotomicExtension {p ^ r} v.completion L]
    [FiniteDimensional v.completion L] [IsGalois v.completion L] :
    (∀ u : (v.completion)ˣ, u ∈ v.integers.toSubring.toSubmonoid.units → ∀ k : ℕ,
      Valued.v ((k : v.completion) * u - 1) ≤ Valued.v ((p : v.completion) ^ r) →
        ∀ σ : Gal(L/v.completion), (∀ ζ : L, ζ ^ (p ^ r) = 1 → σ ζ = ζ ^ k) →
          LocalField.normResidueMulEquiv v.completion L (QuotientGroup.mk u) =
            Group.Abelianization.of σ) ∧
      ∀ π : (v.completion)ˣ, (π : v.completion) = p →
        LocalField.normResidueMulEquiv v.completion L (QuotientGroup.mk π) = 1 :=
  sorry

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- **The reciprocity law for cyclic extensions** (hard node 6): for `L / K` cyclic,
`H²(G, Lˣ) → H²(G, J_L) → (1/n)ℤ/ℤ` is zero. Function fields: the class comes from a constant-field
extension, `FunctionField.normResidueSymbol_eq_one_constantFieldExtension`; number fields: inflation
and corestriction to `ℚ` as in NSW, then `Rat.inv_map_units_eq_zero` (route of task gcft-267, no
ramified local symbol; `rem:lean-conventions`, F). (NSW (8.1.15), second part.) -/
-- blueprint: thm:sum-inv-zero-cyclic
theorem inv_map_units_eq_zero_of_isCyclic [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    IdeleGroup.inv K L
      (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom x) =
      0 :=
  sorry

/-- **The reciprocity law**: for every finite Galois `L / K`, `∑_v inv_v(x) = 0` for every global
Brauer class `x ∈ H²(G, Lˣ)`. (NSW (8.1.15) proof: "without the assumption of `K|k` being
cyclic".) -/
-- blueprint: thm:sum-inv-zero
theorem inv_map_units_eq_zero [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    IdeleGroup.inv K L
      (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom x) =
      0 :=
  sorry

end IsGlobalField
