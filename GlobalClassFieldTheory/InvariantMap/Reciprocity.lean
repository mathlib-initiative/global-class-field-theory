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
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
public import Mathlib.RingTheory.ZMod.UnitsCyclic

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
* `groupCohomology.galoisUnitsCor`: the corestriction `Hⁿ(Gal(L/K'), Lˣ) → Hⁿ(Gal(L/K), Lˣ)`.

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
* `Rat.inv_map_units_eq_zero`: the reciprocity law over `ℚ`. On the way:
  `groupCohomology.exists_forall_eq_map_intHomOfInvariant_of_isCyclic` (explicit periodicity:
  every class is `a ∪ δχ` for a faithful `χ`), `IsCyclotomicExtension.Rat.galEquivZMod_frobenius`
  (the Frobenius of `ℚ(ζ_m)` at `p ∤ m` is `σ_p`), `IsCyclotomicExtension.completion`,
  `IsCyclotomicExtension.Rat.normResidueSymbol_natCast` (`(n, ℚ(ζ_{ℓ^r})/ℚ) = σ_n` up to the symbol
  at `ℓ`), `Rat.exists_correction` (Step 1), `Rat.inv_eq_zero_of_odd` and
  `Rat.inv_eq_zero_of_isCyclotomicExtension` (Step 2 for `ℓ` odd), `Rat.inv_eq_zero_of_two`
  (Step 2 for `ℓ = 2`: `Rat.inv_eq_zero_of_forall_ne_eq_zero`, the law for a class with a single
  local invariant; `Rat.exists_correction_inf`, the quaternion algebra `(-1, -3)`;
  `Rat.inv_eq_zero_of_two_of_inf` and `Rat.inv_eq_zero_of_galoisRestrictHom_eq_one_iff`, the
  descent to `ℚ(ζ_{2^r})⁺` and the computation there) and `Rat.inv_eq_zero_of_nsmul` (the
  reduction to `ℓ`-primary local invariants).
* `IsGlobalField.inv_map_units_eq_zero_of_isCyclic`, `IsGlobalField.inv_map_units_eq_zero`: the
  reciprocity law. On the way: `FunctionField.inv_map_units_eq_zero` (function fields, through a
  constant-field extension and
  `IsGlobalField.inv_map_units_eq_zero_of_forall_normResidueSymbol_eq_one`) and
  `NumberField.inv_map_units_eq_zero` (number fields, by corestriction to `ℚ`:
  `IsGlobalField.inv_galoisUnitsCor`, from
  `IsGlobalField.IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_cor`), both for
  every finite Galois `L / K`; the general law from the cyclic case by a cyclic splitting field
  (`IsGlobalField.exists_isCyclic_mem_range_inflation`) and inflation.
* `Rat.normResidueSymbol_eq_one_cyclotomic`, `Padic.normResidueMulEquiv_cyclotomic`: corollaries.
  The first is read off `Rat.inv_map_units_eq_zero` through
  `IsGlobalField.char_normResidueSymbol_eq_inv_units` (`χ((a, L/ℚ)) = inv(ā ∪ δχ)`), the
  characters separating the points of `Gal(L/ℚ)ᵃᵇ`. The second is read off the first for
  `ℚ(ζ_{p^r})` at a place `w ∣ p`: `IsCyclotomicExtension.Rat.map_restrictGal_localSymbol_natCast`
  (the local symbol of `n` prime to `p` is `σ_n⁻¹`),
  `IsGlobalField.Place.map_restrictGal_localSymbol_inl` (at a finite place `w ∣ v` it is
  local-cft's symbol of `L_w / K_v`) and
  `LocalField.map_galoisRestrictHom_normResidueMulEquiv` (norm residue symbols in towers, NSW
  (3.1.8) Remark 5), which carries it to an abstract `ℚ_p(ζ_{p^r}) ≅ ℚ(ζ_{p^r})_w`.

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

The reciprocity law over `ℚ` follows the route of task gcft-267 (blueprint `thm:sum-inv-zero-rat`):
a class with `ℓ`-primary local invariants is corrected by a class of `ℚ(ζ_q)` whose sum of
invariants is computed by Frobenius values only (`q ∣ Φ_{ℓ^k}(ℓ)`, the correction `(ℓb)‾ ∪ δχ`,
`ℓb ≡ 1 mod q`); the corrected class (no invariant at `ℓ`) descends to `ℚ(ζ_{ℓ^{k+1}})` through a
common extension, and there `ā ∪ δχ` with `a > 0`, `a ∈ N(ℚ_ℓ(ζ)ˣ)` has
`(a, ℚ(ζ)/ℚ) = σ_n σ_d⁻¹ = 1` for `a = ℓ^j n/d`, `n ≡ d mod ℓ^{k+1}`
(`Padic.mem_range_norm_cyclotomic_iff`). The fields are abstract types
(`Rat.exists_isCyclotomicExtension_compositum` packages intermediate fields of `ℚˢᵉᵖ`): instance
search on coerced intermediate fields exhausts the heartbeat budget of these proofs.

For `ℓ = 2` (`Rat.inv_eq_zero_of_two`) the archimedean invariant is first removed by the class
`(-1)‾ ∪ δχ` of `ℚ(ζ_3)` (`Rat.exists_correction_inf`: the quaternion algebra `(-1, -3)`, ramified
at `3` and `∞` only, so that the invariant at `2` stays `0`; the Hamilton quaternions of the
sketch of gcft-267 are ramified at `2`). The corrected class descends to the real cyclic field
`M = ℚ(ζ_{2^{k+1}})⁺`, the fixed field of `σ_{±1}` (cyclic by Mathlib's
`ZMod.isCyclic_units_two_pow_quotient_neg_one`), where it is `ā ∪ δχ`; its inflation to
`F = ℚ(ζ_{2^{k+1}})` is `ā ∪ δψ` with `ker ψ = ⟨σ_{-1}⟩`. Instead of the norm group of
`ℚ_2(ζ_{2^{k+1}})⁺`, the local symbol `(-1)₂` of `-1` at `2` is read off the global law for a class
with a single local invariant (`Rat.inv_eq_zero_of_forall_ne_eq_zero`, by descent to some
`ℚ(ζ_q)`, `q ∣ Φ_{p^{e+1}}(p)`, and the odd case there): `ψ((-1)₂) = 0` and `(-1)₂ ≠ 1`, so
`(-1)₂ = σ_{-1}`, and `inv_2 = 0` forces `a` or `-a` to be a local norm at `2`.

At a finite place the local symbol is evaluated through the unfolding lemmas
`IsGlobalField.Place.localSymbol_comap` (the `LiesOver` transport, at a variable place `w`) and
`IsGlobalField.Place.localSymbolComap_inl` (the definition at `.inl w`, unapplied), then
`IsGlobalField.Place.localSymbolComap_inl_apply`: the kernel checks each of these steps instantly,
whereas a single defeq between an applied `localSymbolComap K (.inl w) x` (or `localSymbol v w x`)
and an applied `LocalField.normResidueMulEquiv` makes it unfold the latter (seconds per check).
For the same reason the instances of the local computation are introduced by a term-mode `haveI`,
so that they appear in the proof term exactly as in these lemmas, and the unramifiedness of
`L_w / K_v` is stated with its type in the current context before it is passed to
`LocalField.normResidueMulEquiv_unramified`. The ramified symbols of `ℚ_p(ζ_{p^r})/ℚ_p` are computed
at a variable place `v` of `ℚ`, with `ℚ(ζ_{p^r})_w` an extension of `K_v` through `w ∣ v`
(`IsGlobalField.Place.map_restrictGal_localSymbol_inl`), and never at `w|_ℚ`: built in the
concrete context `K = ℚ`, the restriction `w|_ℚ` carries another algebraicity proof (through
`Rat.nontrivial`) than in the generic unfolding lemmas, and the kernel compares the two inside
every instance argument of `LocalField.normResidueMulEquiv` (about 12 s for one equation).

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

The reciprocity law for cyclic extensions (blueprint `thm:sum-inv-zero-cyclic`, task gcft-273)
follows NSW's proof of (8.1.15), by a case split on the global field. For a function field the
class is split by a constant-field extension `M = K 𝔽_{q^r}`, `r = [L : K] ∏_{v ∈ S} deg v` over
the finite support `S` of its local invariants, as in the function-field case of
`thm:cyclotomic-local-degrees` but with `M` explicit, so that `M / K` is cyclic with trivial norm
residue symbol on `Kˣ` (`FunctionField.normResidueSymbol_eq_one_constantFieldExtension`); there
every class is `ā ∪ δχ` with invariant `χ((a, M/K)) = 0`. For a number field the class is inflated
to the normal closure `N` of `L / ℚ` and corestricted to `ℚ`, where `Rat.inv_map_units_eq_zero`
applies: the corestriction of units `groupCohomology.galoisUnitsCor` is CFT_clean's
`TateCohomology.cor` after the same relabelling of `Gal(L/K') ≤ Gal(L/K)` as the idèlic
`IsGlobalField.IdeleGroup.cor`, so the two commute with `Lˣ → J_L` by CFT_clean's
`TateCohomology.cor_naturality` and `IsGlobalField.IdeleGroup.inv_cor` transfers. Neither case uses
that `L / K` is cyclic; both are stated for every finite Galois `L / K`. The identity between the
two corestrictions is an `Eq.trans` chain of `groupCohomology.map_comp`, `groupCohomology.map_congr`
and `CategoryTheory.Category.assoc`, not a rewrite: in the composite of
`(groupCohomology.functor ℤ _ 2).map (IdeleClassGroup.shortComplex K L).f` with the unfolded
`IdeleGroup.cor`, the middle object `X₂` of the short complex is `IdeleGroup.galRep K L` only after
unfolding `IdeleClassGroup.shortComplex`, so the goal of a rewrite is not type-correct under the
`implicit` transparency level.

The reciprocity law for every finite Galois `L / K` (blueprint `thm:sum-inv-zero`, task gcft-274)
follows NSW's reduction to the cyclic case: the class is split by a cyclic extension
(`IsGlobalField.exists_isCyclic_mem_range_inflation`, NSW (8.1.14)(i)), and the idèlic invariant
is compatible with inflation (`IsGlobalField.inv_galoisUnitsMap_inf`).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., I §5, (1.5.3),
  (3.1.8), (7.2.11), (7.2.12), (7.2.17), (8.1.10), (8.1.11), (8.1.14), (8.1.15), (8.1.26)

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

/-! ### The reciprocity law over `ℚ` -/

open IsDedekindDomain

/-- **Periodicity for cyclic groups, explicitly.** For a finite cyclic group `G` there is a faithful
character `χ ∈ H¹(G, ℚ/ℤ)` such that, for every `A : Rep ℤ G`, every class of `H²(G, A)` is `a ∪ δχ
= f_a*(δχ)` for an invariant `a ∈ Aᴳ`, `f_a : ℤ → A`, `m ↦ m • a`: cup product with the generator
`χ₀ = c₀ ∪ 1` of `Ĥ²(G, ℤ)` is an isomorphism `Ĥ⁰(G, A) ≅ Ĥ²(G, A)` (CFT_clean's
`groupCohomology.cyclic_periodicity`, natural in `A` by `cupWithChi_naturality`), the class of `a`
in `Ĥ⁰` is the image of `1` under `f_a`, and `χ = δ⁻¹χ₀` generates `H¹(G, ℚ/ℤ) = Hom(Gᵃᵇ, ℚ/ℤ)`, so
it is injective (characters separate points). (NSW (1.7.1) for cyclic groups, used in NSW (8.1.15)
to write a class of `Br(K|k)` as `ā ∪ δχ`.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem groupCohomology.exists_forall_eq_map_intHomOfInvariant_of_isCyclic
    (G : Type) [Group G] [Finite G] [IsCyclic G] :
    ∃ χ : groupCohomology (TateCohomology.QZMod (G := G)) 1,
      Function.Injective ((TateCohomology.hOneQModZIsoHom G).hom.hom χ) ∧
      ∀ (A : Rep ℤ G) (z : groupCohomology A 2), ∃ a : A.ρ.invariants,
        z = (groupCohomology.map (MonoidHom.id G) (Rep.intHomOfInvariant A a) 2).hom
          ((TateCohomology.hTwoZIsoHOneQModZ G).inv.hom χ) := by
  let : CommGroup G := IsCyclic.commGroup
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := G)
  set c₀ := groupCohomology.chi0 σ hσ
  have hc₀ := groupCohomology.span_chi0 σ hσ
  have hper (A : Rep ℤ G) := groupCohomology.cyclic_periodicity c₀ σ hσ hc₀ A 0
  -- `χ₀ = c₀ ∪ 1 ∈ Ĥ²(G, ℤ)`, a generator
  set χ₀ := (groupCohomology.cupWithChi c₀ (Rep.trivial ℤ G ℤ) 0).hom groupCohomology.tateOne
  -- the class of an invariant `a` in `Ĥ⁰(G, A)` is the image of `1` under `f_a : ℤ → A`
  have hcls (A : Rep ℤ G) (a : A.ρ.invariants) :
      (tateH0ToTateZero A).hom ((groupCohomology.H0Iso A).inv.hom a) =
        ((tateCohomologyFunctor 0).map (Rep.intHomOfInvariant A a)).hom
          groupCohomology.tateOne := by
    set f := Rep.intHomOfInvariant A a
    let one1 : (Rep.trivial ℤ G ℤ).ρ.invariants :=
      ⟨(1 : ℤ), by rw [Representation.mem_invariants]; intro g; simp⟩
    have hnat := congrArg
      (fun φ => φ.hom ((groupCohomology.H0Iso (Rep.trivial ℤ G ℤ)).inv.hom one1))
      (tateH0ToTateZero_naturality f)
    have h0 : (groupCohomology.map (MonoidHom.id G) f 0).hom
        ((groupCohomology.H0Iso (Rep.trivial ℤ G ℤ)).inv.hom one1) =
        (groupCohomology.H0Iso A).inv.hom a := by
      apply (ModuleCat.mono_iff_injective (groupCohomology.H0Iso A).hom).1 inferInstance
      rw [← ModuleCat.comp_apply, groupCohomology.map_id_comp_H0Iso_hom, ModuleCat.comp_apply,
        Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
      apply Subtype.ext
      simp only [Rep.invariantsFunctor, f, Rep.intHomOfInvariant, one1]
      exact @one_smul _ _ _ A.hV2.toMulAction _
    rw [← h0]
    exact hnat
  -- every class of `Ĥ²(G, A)` is `f_a*(χ₀)`
  have htate (A : Rep ℤ G) (z : tateCohomology A (0 + 2)) : ∃ a : A.ρ.invariants,
      z = ((tateCohomologyFunctor (0 + 2)).map (Rep.intHomOfInvariant A a)).hom χ₀ := by
    obtain ⟨y, rfl⟩ : ∃ y, (groupCohomology.cupWithChi c₀ A 0).hom y = z :=
      ⟨(inv (groupCohomology.cupWithChi c₀ A 0)).hom z, by
        rw [← ModuleCat.comp_apply, IsIso.inv_hom_id, ModuleCat.id_apply]⟩
    obtain ⟨h, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 (TateCohomology.tateTyingExactRight A).2 y
    refine ⟨(groupCohomology.H0Iso A).hom.hom h, ?_⟩
    have hnat := congrArg (fun φ => φ.hom groupCohomology.tateOne)
      (groupCohomology.cupWithChi_naturality c₀ (Rep.intHomOfInvariant A
        ((groupCohomology.H0Iso A).hom.hom h)) 0)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    rw [hnat, ← hcls, Iso.hom_inv_id_apply]
  -- transport to `H²`
  let e (A : Rep ℤ G) := (TateCohomology.isoGroupCohomology (R := ℤ) (G := G) 2).app A
  set χ₀' := (e (Rep.trivial ℤ G ℤ)).hom.hom χ₀
  refine ⟨(TateCohomology.hTwoZIsoHOneQModZ G).hom.hom χ₀', ?_, fun A z ↦ ?_⟩
  · -- `χ₀` generates `Ĥ²(G, ℤ)`, so the character `χ` generates `Hom(Gᵃᵇ, ℚ/ℤ)`
    have hspan₀ : Submodule.span ℤ {χ₀} = ⊤ := by
      have hsurj : Function.Surjective (groupCohomology.cupWithChi c₀ (Rep.trivial ℤ G ℤ) 0).hom :=
        (ModuleCat.epi_iff_surjective _).1 inferInstance
      rw [← Set.image_singleton, ← Submodule.map_span, groupCohomology.span_tateOne,
        Submodule.map_top, LinearMap.range_eq_top.2 hsurj]
    have hspan : Submodule.span ℤ {(TateCohomology.hTwoZIsoHOneQModZ G).hom.hom χ₀'} = ⊤ := by
      have hsurj : Function.Surjective ((e (Rep.trivial ℤ G ℤ)).hom ≫
          (TateCohomology.hTwoZIsoHOneQModZ G).hom).hom :=
        (ModuleCat.epi_iff_surjective _).1 inferInstance
      rw [show (TateCohomology.hTwoZIsoHOneQModZ G).hom.hom χ₀' =
          ((e (Rep.trivial ℤ G ℤ)).hom ≫ (TateCohomology.hTwoZIsoHOneQModZ G).hom).hom χ₀ from rfl,
        ← Set.image_singleton, ← Submodule.map_span, hspan₀, Submodule.map_top,
        LinearMap.range_eq_top.2 hsurj]
    refine (injective_iff_map_eq_zero _).2 fun g hg ↦ ?_
    refine TateCohomology.eq_of_hOneQModZIsoHom_apply_eq fun χ' ↦ ?_
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 (hspan ▸ Submodule.mem_top (x := χ'))
    rw [LinearMap.map_smul, LinearMap.smul_apply, hg, smul_zero, map_zero]
  · obtain ⟨a, ha⟩ := htate A ((e A).inv.hom z)
    refine ⟨a, ?_⟩
    rw [Iso.hom_inv_id_apply]
    have hnat := congrArg (fun φ => φ.hom χ₀)
      ((TateCohomology.isoGroupCohomology (R := ℤ) (G := G) 2).hom.naturality
        (Rep.intHomOfInvariant A a))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    have hz : z = (e A).hom.hom ((e A).inv.hom z) := (Iso.inv_hom_id_apply _ _).symm
    rw [hz, ha]
    exact hnat

/-- **The map `m ↦ m • a` is natural in the coefficients**: for a morphism `φ : C ⟶ D` in
`Rep ℤ G` and `a ∈ Cᴳ`, the composite of `ℤ → C`, `m ↦ m • a`, with `φ` is `ℤ → D`,
`m ↦ m • φ(a)` (both are determined by the image of `1`). (Not in NSW; standard.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rep.intHomOfInvariant_comp {G : Type} [Group G] {C D : Rep ℤ G} (a : C.ρ.invariants)
    (φ : C ⟶ D) (b : D.ρ.invariants) (h : (b : D) = φ.hom (a : C)) :
    Rep.intHomOfInvariant C a ≫ φ = Rep.intHomOfInvariant D b := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext_ring ?_))
  rw [Rep.hom_comp_toLinearMap, LinearMap.comp_apply]
  dsimp only [Rep.intHomOfInvariant, Rep.hom_ofHom]
  rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, LinearMap.map_smul,
    Representation.IntertwiningMap.toLinearMap_apply, h]


namespace IsGlobalField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- The image in `H²(G, J_L)` of the cup class `a ∪ y ∈ H²(G, Lˣ)` of an invariant `a ∈ (Lˣ)ᴳ` is
the cup class `b ∪ y` of the principal idèle `b` of `a`: functoriality of `groupCohomology.map`.
(NSW (8.1.15) proof: `ā ∪ δχ ↦ ā ∪ δχ` under `H²(G, Lˣ) → H²(G, J_L)`.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem IdeleClassGroup.map_shortComplex_f_map_intHomOfInvariant [IsGlobalField L]
    (a : (Rep.ofAlgebraAutOnUnits K L).ρ.invariants) (b : (IdeleGroup.galRep K L).ρ.invariants)
    (hab : (b : IdeleGroup.galRep K L) =
      Additive.ofMul (IdeleGroup.unitEmbedding L
        (Additive.toMul (a : Rep.ofAlgebraAutOnUnits K L))))
    (y : groupCohomology (Rep.trivial ℤ Gal(L/K) ℤ) 2) :
    ((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom
        ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom y) =
      (groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ b) 2).hom y := by
  have key : (Rep.intHomOfInvariant _ b : Rep.trivial ℤ Gal(L/K) ℤ ⟶
      (IdeleClassGroup.shortComplex K L).X₂) =
      Rep.intHomOfInvariant (IdeleClassGroup.shortComplex K L).X₁ a ≫
        (IdeleClassGroup.shortComplex K L).f :=
    (Rep.intHomOfInvariant_comp a _ b hab).symm
  have := congrArg (fun f ↦ ((groupCohomology.functor ℤ Gal(L/K) 2).map f).hom y) key
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this.symm

end IsGlobalField

namespace IsGlobalField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- **The cup-product formula, place by place**: for an idèle `α ∈ J_K = J_Lᴳ`, a character `χ` and
a place `w ∣ v`, `χ((α_v, L_w/K_v)) = inv_v((α ∪ δχ)_v)`, the term at `v` of NSW (8.1.11)
(`IdeleGroup.char_normResidueSymbol_eq_inv_cup`, whose proof it repeats at an arbitrary `w ∣ v`). -/
-- blueprint: thm:sum-inv-zero-rat
theorem IdeleGroup.char_localSymbol_eq_inv_localComponent [IsGlobalField K]
    [FiniteDimensional K L] [IsGalois K L] (α : IdeleGroup K)
    (a : (IdeleGroup.galRep K L).ρ.invariants)
    (ha : (a : IdeleGroup.galRep K L) = Additive.ofMul (IdeleGroup.map K L α))
    (χ : groupCohomology (QZMod (G := Gal(L/K))) 1) (v : Place K) (w : Place L) [w.LiesOver v] :
    (hOneQModZIsoHom Gal(L/K)).hom.hom χ (Additive.ofMul (Group.Abelianization.map
        (Place.restrictGal v w)
        (Place.localSymbol v w (IdeleGroup.component K v α)))) =
      (QuotientAddGroup.quotientAddEquivOfEq
          (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))).symm
        (Place.inv v w ((IdeleGroup.localComponent K L v w).hom
          ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant (IdeleGroup.galRep K L) a)
            2).hom ((hTwoZIsoHOneQModZ Gal(L/K)).inv.hom χ))) : QModZ) := by
  set φ := Place.restrictGal v w
  -- `α_v ∈ K_vˣ`, read in `(L_wˣ)^{Gal(L_w/K_v)}`
  let b : (Rep.ofAlgebraAutOnUnits v.completion w.completion).ρ.invariants :=
    ⟨Additive.ofMul (Units.map (algebraMap v.completion w.completion :
        v.completion →* w.completion) (IdeleGroup.component K v α)),
      fun σ ↦ Additive.toMul.injective <| Units.ext <| σ.commutes _⟩
  have hab : (b : Rep.ofAlgebraAutOnUnits v.completion w.completion) =
      Additive.ofMul (IdeleGroup.component L w (Additive.toMul (a : IdeleGroup.galRep K L))) := by
    rw [ha, toMul_ofMul, IdeleGroup.component_map v w]
    rfl
  -- `χ` on the image of `Gal(L_w/K_v)ᵃᵇ` is its restriction `χ_v`
  have hres := congrArg (fun f ↦ f.hom χ (Additive.ofMul (Place.localSymbol v w
    (IdeleGroup.component K v α)))) (hOneQModZIsoHom_naturality φ)
  -- `res(δχ) = δ(χ_v)`
  have hδ : (hTwoZIsoHOneQModZ Gal(L/K)).inv ≫ hTwoZInduced φ =
      hOneQZInduced φ ≫ (hTwoZIsoHOneQModZ _).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (hTwoZIsoHOneQModZ_naturality φ).symm
  have hδχ : (hTwoZInduced φ).hom ((hTwoZIsoHOneQModZ Gal(L/K)).inv.hom χ) =
      (hTwoZIsoHOneQModZ _).inv.hom ((hOneQZInduced φ).hom χ) :=
    congrArg (fun f ↦ f.hom χ) hδ
  refine hres.trans ((Place.char_localSymbol_eq_inv_cup v w _ b rfl _).trans ?_)
  rw [IdeleGroup.localComponent_map_intHomOfInvariant_apply v w a b hab, hδχ]
  rfl

end IsGlobalField


namespace IsGlobalField.IdeleGroup

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- Inflation preserves the local invariant at every place: the termwise form of `inv_inf`
(`localComponent_inf`, `Place.inv_inf`, `inv_localComponent_eq`). (NSW (8.1.10).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem inv_localComponent_inf {L' : Type} [Field L'] [Algebra L L'] [Algebra K L']
    [IsScalarTower K L L'] [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional K L'] [IsGalois K L'] [FiniteDimensional L L'] (v : Place K)
    (c : groupCohomology (galRep K L) 2) :
    (Place.inv v (Place.over L' v) ((localComponent K L' v (Place.over L' v)).hom
        ((galoisMap K K L L' 2).hom c)) : QModZ) =
      Place.inv v (Place.over L v) ((localComponent K L v (Place.over L v)).hom c) := by
  let w := (Place.over L' v).comap L
  have : w.LiesOver v := ⟨(Place.comap_comap _).trans Place.LiesOver.comap_eq⟩
  rw [localComponent_inf K L v w (Place.over L' v) c, Place.inv_inf v w (Place.over L' v)]
  exact inv_localComponent_eq v (Place.over L v) w c

/-- Restriction to `K'` multiplies the local invariant by the local degree `[K'_{v'} : K_v]`: the
termwise form of `inv_res`. (NSW (8.1.10).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem inv_localComponent_res {K' : Type} [Field K'] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] [IsGlobalField K] [IsGlobalField K'] [FiniteDimensional K K']
    [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K' L] [IsGalois K' L]
    (v' : Place K') (c : groupCohomology (galRep K L) 2) :
    (Place.inv v' (Place.over L v') ((localComponent K' L v' (Place.over L v')).hom
        ((galoisMap K K' L L 2).hom c)) : QModZ) =
      v'.localDegree K • (Place.inv (v'.comap K) (Place.over L (v'.comap K))
        ((localComponent K L (v'.comap K) (Place.over L (v'.comap K))).hom c) : QModZ) := by
  have : (Place.over L v').LiesOver (v'.comap K) :=
    ⟨(Place.comap_comap (L := K') _).symm.trans (congrArg _ Place.LiesOver.comap_eq)⟩
  rw [localComponent_res K L (v'.comap K) v' (Place.over L v') c,
    Place.inv_res (v'.comap K) v' (Place.over L v'),
    inv_localComponent_eq (v'.comap K) (Place.over L (v'.comap K)) (Place.over L v') c,
    Place.localDegree_eq_finrank v' (v'.comap K)]

end IsGlobalField.IdeleGroup

namespace IsGlobalField

/-- **The Hasse principle via the local invariants**: a class of `H²(G, Lˣ)` all of whose local
invariants vanish is zero (`groupCohomologyTwo_units_injective_localization`, the local invariant
maps being isomorphisms). (NSW (8.1.17).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem eq_zero_of_forall_inv_localComponent_eq_zero (K L : Type) [Field K] [Field L]
    [Algebra K L] [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2)
    (h : ∀ v : Place K, (Place.inv v (Place.over L v)
      ((IdeleGroup.localComponent K L v (Place.over L v)).hom
        (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom x)) :
          QModZ) = 0) : x = 0 := by
  refine groupCohomologyTwo_units_injective_localization K L (funext fun v ↦ ?_)
  have h1 := h v
  rw [ZeroMemClass.coe_eq_zero, AddEquivClass.map_eq_zero_iff] at h1
  exact h1.trans (map_zero _).symm |>.trans (congrArg _ (map_zero _).symm)

end IsGlobalField


namespace IsDedekindDomain.HeightOneSpectrum

/-- A height-one prime of `ℤ` containing the prime `p` is `(p)`. (Not in NSW; bookkeeping for the
places of `ℚ`.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.asIdeal_eq_span_of_mem (𝔭 : HeightOneSpectrum ℤ) {p : ℕ} (hp : p.Prime)
    (h : (p : ℤ) ∈ 𝔭.asIdeal) : 𝔭.asIdeal = Ideal.span {(p : ℤ)} := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hp'.ne_zero).2 hp').isMaximal
      (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hp'.ne_zero)
  exact (hmax.eq_of_le 𝔭.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 h)).symm

/-- The valuation of the completion of `ℚ` at `𝔭` restricts to the `𝔭`-adic valuation of `ℚ`.
(Not in NSW; bookkeeping.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.valued_algebraMap_toFinitePlace (𝔭 : HeightOneSpectrum ℤ) (x : ℚ) :
    Valued.v (algebraMap ℚ (𝔭.toFinitePlace ℚ).completion x) = 𝔭.valuation ℚ x := by
  rw [← HeightOneSpectrum.valuation_toHeightOneSpectrum_toFinitePlace ℚ 𝔭]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ x

/-- The residue field of `ℚ` at the place of `𝔭 ∋ p` has `p` elements. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.natCard_residueField_toFinitePlace (𝔭 : HeightOneSpectrum ℤ) {p : ℕ}
    (hp : p.Prime) (h : (p : ℤ) ∈ 𝔭.asIdeal) :
    Nat.card (IsLocalRing.ResidueField (𝔭.toFinitePlace ℚ).val) = p := by
  have e := HeightOneSpectrum.natCard_residueField_valuationSubringAtPrime ℚ 𝔭
  rw [Rat.asIdeal_eq_span_of_mem 𝔭 hp h,
    @Ideal.absNorm_span_singleton ℤ _ _ (Module.Finite.self ℤ) (Module.Free.self ℤ),
    Algebra.norm_self,
    MonoidHom.id_apply, Int.natAbs_natCast] at e
  rw [← e, HeightOneSpectrum.coe_toFinitePlace]

/-- Two height-one primes of `ℤ` containing the same prime are equal. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.eq_of_mem (𝔭 𝔮 : HeightOneSpectrum ℤ) {p : ℕ} (hp : p.Prime)
    (h𝔭 : (p : ℤ) ∈ 𝔭.asIdeal) (h𝔮 : (p : ℤ) ∈ 𝔮.asIdeal) : 𝔭 = 𝔮 :=
  HeightOneSpectrum.ext ((Rat.asIdeal_eq_span_of_mem 𝔭 hp h𝔭).trans
    (Rat.asIdeal_eq_span_of_mem 𝔮 hp h𝔮).symm)

/-- A height-one prime of `ℤ` contains a prime number (its natural generator). (Not in NSW.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.exists_prime_mem (𝔭 : HeightOneSpectrum ℤ) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∈ 𝔭.asIdeal := by
  refine ⟨Rat.HeightOneSpectrum.natGenerator 𝔭, Rat.HeightOneSpectrum.prime_natGenerator 𝔭, ?_⟩
  have h := (Rat.HeightOneSpectrum.natGenerator_dvd_iff 𝔭
    (n := Rat.HeightOneSpectrum.natGenerator 𝔭)).1 dvd_rfl
  obtain ⟨y, hy, hye⟩ := (Ideal.mem_map_of_equiv _ _).1 h
  have he : (Rat.IsIntegralClosure.intEquiv ℤ : ℤ →+* ℤ) y = y := by
    rw [Subsingleton.elim (Rat.IsIntegralClosure.intEquiv ℤ : ℤ →+* ℤ) (RingHom.id ℤ)]; rfl
  rw [← hye]
  exact (he.symm ▸ hy : _)

/-- Every prime number lies in a height-one prime of `ℤ`. (Not in NSW.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.exists_mem_of_prime {p : ℕ} (hp : p.Prime) :
    ∃ 𝔭 : HeightOneSpectrum ℤ, (p : ℤ) ∈ 𝔭.asIdeal := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  exact ⟨⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime hp'.ne_zero).2 hp',
    by rw [Ne, Ideal.span_singleton_eq_bot]; exact hp'.ne_zero⟩, Ideal.mem_span_singleton_self _⟩

end IsDedekindDomain.HeightOneSpectrum

namespace IsCyclotomicExtension.Rat

variable {m : ℕ} [NeZero m] (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {m} ℚ F]

/-- The places of `ℚ(ζ_m)` over a prime `p ∤ m` are unramified (Mathlib's
`IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd`, compared with the intrinsic ramification
index by `HeightOneSpectrum.ramificationIdx_toFinitePlace`). (NSW VIII §1, used in (8.1.15).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem isUnramifiedIn_toFinitePlace (𝔭 : HeightOneSpectrum ℤ) (p : ℕ) [hp : Fact p.Prime]
    (h : (p : ℤ) ∈ 𝔭.asIdeal) (hpm : ¬ p ∣ m) : (𝔭.toFinitePlace ℚ).IsUnramifiedIn F := by
  intro w hw
  obtain ⟨Q, hQ⟩ := HeightOneSpectrum.exists_toFinitePlace_eq (R := 𝓞 F) w
    (RingOfIntegers.algebraMap_mem_valuationSubring w.val)
  have hQ𝔭 : Q.under ℤ = 𝔭 := by
    refine HeightOneSpectrum.toFinitePlace_injective ℚ ?_
    rw [← HeightOneSpectrum.comap_toFinitePlace ℚ F Q, hQ, hw]
  have : Q.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    ⟨by rw [← HeightOneSpectrum.Rat.asIdeal_eq_span_of_mem 𝔭 hp.out h, ← hQ𝔭]; rfl⟩
  rw [← hQ, ← HeightOneSpectrum.ramificationIdx_toFinitePlace (A := ℤ) ℚ F Q]
  exact IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p F Q.asIdeal hpm

open ValuativeRel in
/-- **The Frobenius of `ℚ(ζ_m)` at `p ∤ m` is `σ_p : ζ ↦ ζ ^ p`**: `Frob_w ζ ≡ ζ ^ p (mod 𝔪_w)`
(`FinitePlace.isArithFrobAt_frobenius`, `#κ(p) = p`) and distinct `m`-th roots of unity stay
distinct modulo `𝔪_w`, `ζ ^ a - ζ ^ p = ζ ^ p (η - 1)` with `η - 1 ∣ m` a unit at `w`. (NSW (8.1.15)
proof: `(a, k_𝔭) ζ = ζ^{N𝔭^{v_𝔭(a)}}` at unramified `𝔭`.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem galEquivZMod_frobenius [IsGalois ℚ F] (w : IsGlobalField.FinitePlace F)
    (𝔭 : HeightOneSpectrum ℤ) (hw : w.comap ℚ = 𝔭.toFinitePlace ℚ) (p : ℕ) [hp : Fact p.Prime]
    (h : (p : ℤ) ∈ 𝔭.asIdeal) (hpm : p.Coprime m) :
    galEquivZMod m F (IsGlobalField.FinitePlace.frobenius ℚ w) = ZMod.unitOfCoprime p hpm := by
  set ζ := IsCyclotomicExtension.zeta m ℚ F
  have hζ : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m ℚ F
  have hunr : (w.comap ℚ).IsUnramifiedIn F := by
    rw [hw]
    exact isUnramifiedIn_toFinitePlace F 𝔭 p h ((Nat.Prime.coprime_iff_not_dvd hp.out).1 hpm)
  -- `ζ` lies in `w`
  have hζw : ζ ∈ w.val := w.val.mem_of_isIntegral (S := ℤ) (fun n ↦ by simp)
    (hζ.isIntegral (NeZero.pos m))
  -- the Frobenius congruence `Frob_w ζ ≡ ζ ^ p`
  have hcong := IsGlobalField.FinitePlace.isArithFrobAt_frobenius ℚ w hunr ζ hζw
  rw [hw, HeightOneSpectrum.Rat.natCard_residueField_toFinitePlace 𝔭 hp.out h] at hcong
  -- `Frob_w ζ = ζ ^ a`
  set σ := IsGlobalField.FinitePlace.frobenius ℚ w
  set a := (galEquivZMod m F σ).val.val
  have hσ : σ ζ = ζ ^ a := galEquivZMod_apply_of_pow_eq m F σ hζ.pow_eq_one
  rw [hσ] at hcong
  -- `m` is a unit at `w`
  have hm : ((m : F))⁻¹ ∈ w.val := by
    have hm𝔭 : (m : ℤ) ∉ 𝔭.asIdeal := by
      rw [HeightOneSpectrum.Rat.asIdeal_eq_span_of_mem 𝔭 hp.out h, Ideal.mem_span_singleton,
        Int.natCast_dvd_natCast]
      exact (Nat.Prime.coprime_iff_not_dvd hp.out).1 hpm
    have h1 := HeightOneSpectrum.inv_algebraMap_mem_valuationSubringAtPrime (K := ℚ) 𝔭 hm𝔭
    rw [← HeightOneSpectrum.coe_toFinitePlace, ← hw] at h1
    have h2 : algebraMap ℚ F ((algebraMap ℤ ℚ m)⁻¹) ∈ w.val := h1
    rwa [map_inv₀, eq_intCast, map_intCast, Int.cast_natCast] at h2
  -- the valuation of `w` is `1` on the units of `w`
  have hunit (x : F) (hx0 : x ≠ 0) (hx : x ∈ w.val) (hx' : x⁻¹ ∈ w.val) :
      w.val.valuation x = 1 := by
    have h1 := w.val.valuation_le_one ⟨x, hx⟩
    have h2 := w.val.valuation_le_one ⟨x⁻¹, hx'⟩
    have h3 : w.val.valuation x * w.val.valuation x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    refine le_antisymm h1 (le_of_not_gt fun hlt ↦ ?_)
    have := mul_lt_one_of_lt_of_le hlt h2
    rw [h3] at this
    exact lt_irrefl _ this
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne m)
  have hζinv : ζ⁻¹ ∈ w.val := by
    have : ζ⁻¹ = ζ ^ (m - 1) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_succ', Nat.sub_add_cancel NeZero.one_le, hζ.pow_eq_one]
    rw [this]
    exact pow_mem hζw _
  -- `ζ ^ a = ζ ^ p`
  have heq : ζ ^ a = ζ ^ p := by
    by_contra hne
    set η := ζ ^ (a + (m - 1) * p)
    have hηw : η ∈ w.val := pow_mem hζw _
    have hmp : ζ ^ p * η = ζ ^ a := by
      have hm1 : 1 ≤ m := NeZero.one_le
      rw [← pow_add, show p + (a + (m - 1) * p) = a + m * p by
        rw [Nat.sub_mul, one_mul]
        have : p ≤ m * p := Nat.le_mul_of_pos_left p (NeZero.pos m)
        omega, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
    have hη1 : η ≠ 1 := fun h1 ↦ hne (by rw [← hmp, h1, mul_one])
    have hηm : η ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    -- `η - 1 ∣ m` in the valuation ring `w`
    obtain ⟨c, hc⟩ := sub_one_dvd_natCast_of_pow_eq_one (A := w.val) (ζ := ⟨η, hηw⟩)
      (Subtype.ext (by simpa using hηm)) (fun h1 ↦ hη1 (congrArg Subtype.val h1))
    have hc' : (m : F) = (η - 1) * c := by simpa using congrArg Subtype.val hc
    have hmv : w.val.valuation (m : F) = 1 := hunit _ (Nat.cast_ne_zero.2 (NeZero.ne m))
      (by simp) hm
    have hcv := w.val.valuation_le_one c
    have hηv1 : w.val.valuation (η - 1) ≤ 1 :=
      w.val.valuation_le_one ⟨η - 1, sub_mem hηw (one_mem _)⟩
    have hηv : w.val.valuation (η - 1) = 1 := by
      refine le_antisymm hηv1 ?_
      have : w.val.valuation (m : F) = w.val.valuation (η - 1) * w.val.valuation (c : F) := by
        rw [hc', map_mul]
      rw [hmv] at this
      calc (1 : _) = w.val.valuation (η - 1) * w.val.valuation (c : F) := this
        _ ≤ w.val.valuation (η - 1) := mul_le_of_le_one_right' hcv
    have hζv : w.val.valuation ζ = 1 := hunit ζ hζ0 hζw hζinv
    have : w.val.valuation (ζ ^ a - ζ ^ p) = 1 := by
      rw [← hmp, ← mul_sub_one, map_mul, map_pow, hζv, one_pow, one_mul, hηv]
    exact (lt_irrefl _ (this ▸ hcong))
  -- so `a ≡ p mod m`
  rw [(hζ.isOfFinOrder (NeZero.ne _)).pow_inj_mod, ← hζ.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_val, ZMod.cast_id] at heq
  exact Units.ext (heq.trans (ZMod.coe_unitOfCoprime p hpm).symm)

end IsCyclotomicExtension.Rat


namespace IsGlobalField.Place

/-- At an infinite place `w`, `localSymbolComap K w` is the archimedean norm residue isomorphism
(the unfolding lemma of the definition, by `rfl`). (NSW (7.2.17).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem localSymbolComap_inr_apply (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]
    [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (w : InfinitePlace L) (x : ((Place.comap K (.inr w : Place L)).completion)ˣ) :
    letI := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    localSymbolComap K (.inr w) x = Group.Abelianization.of
      (InfinitePlace.normResidueMulEquiv (w.comap (algebraMap K L)) w (QuotientGroup.mk x)) :=
  rfl

variable {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]

/-- At an infinite place, the local symbol of a positive rational is trivial: it is a norm from
`ℝ` or `ℂ` (`IsRamified.normResidueMulEquiv_mk_eq_one_iff`; at an unramified place the local Galois
group is trivial). (NSW (7.2.17).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem localSymbol_eq_one_of_pos (v : Place ℚ) (hv : ¬ v.IsFinite) (w : Place L)
    [h : w.LiesOver v] (x : ℚˣ) (hx : 0 < (x : ℚ)) :
    localSymbol v w (IdeleGroup.component ℚ v (IdeleGroup.unitEmbedding ℚ x)) = 1 := by
  obtain ⟨rfl⟩ := h
  rw [localSymbol_comap]
  rcases w with w | w
  · exact (hv rfl).elim
  · rw [localSymbolComap_inr_apply]
    let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap ℚ L)).val w.val
    set y : ((w.comap (algebraMap ℚ L)).Completion)ˣ :=
      IdeleGroup.component ℚ (Place.comap ℚ (.inr w)) (IdeleGroup.unitEmbedding ℚ x)
    have key : InfinitePlace.normResidueMulEquiv (w.comap (algebraMap ℚ L)) w
        (QuotientGroup.mk y) = 1 := by
      by_cases hram : w.IsRamified ℚ
      · refine (InfinitePlace.IsRamified.normResidueMulEquiv_mk_eq_one_iff hram y).2 ?_
        have hy : (y : (w.comap (algebraMap ℚ L)).Completion) = ((x : ℚ) : _) :=
          (congrArg Units.val (IdeleGroup.component_unitEmbedding (Place.comap ℚ (.inr w)) x)).trans
            ((Units.coe_map _ x).trans (eq_ratCast (algebraMap ℚ _) _))
        rw [hy, map_ratCast]
        exact_mod_cast hx
      · have := InfinitePlace.IsUnramified.subsingleton_algEquiv (w.comap (algebraMap ℚ L))
          (not_not.1 hram)
        exact Subsingleton.elim _ _
    exact (congrArg Group.Abelianization.of key).trans (map_one _)
end IsGlobalField.Place


namespace IsGlobalField.Place

variable {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]

/-- At a finite place unramified in `L`, the local symbol of a unit of `ℚ` is trivial
(`localSymbol_eq_one_of_isUnramifiedIn`). (NSW VIII §1 before (8.1.11).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem localSymbol_eq_one_of_mem (v' : FinitePlace ℚ) (hunr : v'.IsUnramifiedIn L)
    (w : Place L) [h : w.LiesOver (.inl v')] (x : ℚˣ) (hx : (x : ℚ) ∈ v'.val)
    (hx' : ((x⁻¹ : ℚˣ) : ℚ) ∈ v'.val) :
    localSymbol (.inl v') w (IdeleGroup.component ℚ (.inl v') (IdeleGroup.unitEmbedding ℚ x)) =
      1 := by
  refine localSymbol_eq_one_of_isUnramifiedIn (.inl v') w rfl hunr _ ?_ ?_
  · exact (FinitePlace.algebraMap_mem_integers_iff v' _).2 hx
  · rw [← map_inv, ← map_inv]
    exact (FinitePlace.algebraMap_mem_integers_iff v' _).2 hx'

/-- At a finite place the local symbol of `y` is trivial iff `y` is a local norm: local-cft's
`LocalField.normResidueMulEquiv` is an isomorphism out of `K_vˣ / N(L_wˣ)`. (NSW (7.2.11).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem localSymbol_eq_one_iff_mem_range_norm (v : Place ℚ) (hv : v.IsFinite) (w : Place L)
    [h : w.LiesOver v] (y : (v.completion)ˣ) :
    localSymbol v w y = 1 ↔
      y ∈ (Units.map (Algebra.norm v.completion : w.completion →* v.completion)).range := by
  obtain ⟨rfl⟩ := h
  rw [localSymbol_comap]
  rcases w with w | w
  · exact haveI := FinitePlace.isGalois_completion ℚ w
      (Iff.of_eq (congrArg (· = 1) (localSymbolComap_inl_apply ℚ w y))).trans
        ((MulEquiv.map_eq_one_iff _).trans (QuotientGroup.eq_one_iff _))
  · exact absurd hv (by simp [IsFinite, comap])

end IsGlobalField.Place

namespace IsGlobalField.Place

/-- At a place over `p ∤ m` of `ℚ(ζ_m)`, the local symbol of `x ∈ ℚˣ` is `σ_p ^ v_p(x)`
(`Place.map_restrictGalComap_localSymbolComap_inl` and `galEquivZMod_frobenius`). (NSW (8.1.15)
proof.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem map_restrictGal_localSymbol_cyclotomic {m : ℕ} [NeZero m] {F : Type} [Field F]
    [NumberField F] [IsCyclotomicExtension {m} ℚ F] [IsGalois ℚ F] (𝔭 : HeightOneSpectrum ℤ)
    (p : ℕ) [Fact p.Prime] (hp : (p : ℤ) ∈ 𝔭.asIdeal) (hpm : p.Coprime m) (v' : FinitePlace ℚ)
    (hv' : v' = 𝔭.toFinitePlace ℚ) (w : Place F) [h : w.LiesOver (.inl v')] (x : ℚˣ) :
    Group.Abelianization.map (restrictGal (.inl v') w)
        (localSymbol (.inl v') w
          (IdeleGroup.component ℚ (.inl v') (IdeleGroup.unitEmbedding ℚ x))) =
      Group.Abelianization.of (((IsCyclotomicExtension.Rat.galEquivZMod m F).symm
        (ZMod.unitOfCoprime p hpm)) ^ v'.ord
          (IdeleGroup.component ℚ (.inl v') (IdeleGroup.unitEmbedding ℚ x))) := by
  have hw := h.comap_eq
  rcases w with w | w
  · obtain rfl : w.comap ℚ = v' := Sum.inl_injective hw
    have hunr : (w.comap ℚ).IsUnramifiedIn F := by
      rw [hv']
      exact IsCyclotomicExtension.Rat.isUnramifiedIn_toFinitePlace F 𝔭 p hp
        ((Nat.Prime.coprime_iff_not_dvd Fact.out).1 hpm)
    refine (map_restrictGalComap_localSymbolComap_inl ℚ w (hunr w rfl) _).trans ?_
    rw [← IsCyclotomicExtension.Rat.galEquivZMod_frobenius F w 𝔭 hv' p hp hpm,
      MulEquiv.symm_apply_apply]
  · exact (Sum.inr_ne_inl hw).elim

end IsGlobalField.Place

namespace IsDedekindDomain.HeightOneSpectrum

/-- An integer outside `𝔭` is a unit of the valuation ring of `ℚ` at `𝔭`. (Not in NSW.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.mem_toFinitePlace_of_not_mem (𝔭 : HeightOneSpectrum ℤ) {n : ℤ}
    (hn : n ∉ 𝔭.asIdeal) :
    (n : ℚ) ∈ (𝔭.toFinitePlace ℚ).val ∧ (n : ℚ)⁻¹ ∈ (𝔭.toFinitePlace ℚ).val := by
  rw [HeightOneSpectrum.coe_toFinitePlace]
  refine ⟨?_, ?_⟩
  · exact intCast_mem _ n
  · have := HeightOneSpectrum.inv_algebraMap_mem_valuationSubringAtPrime (K := ℚ) 𝔭 hn
    simpa using this

/-- The normalised order at `𝔭` of `x ∈ ℚˣ` is `-log v_𝔭(x)`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.ord_toFinitePlace (𝔭 : HeightOneSpectrum ℤ) (x : ℚˣ) :
    (𝔭.toFinitePlace ℚ).ord (Units.map (algebraMap ℚ (𝔭.toFinitePlace ℚ).completion : ℚ →* _) x) =
      -WithZero.log (𝔭.valuation ℚ x) := by
  rw [IsGlobalField.FinitePlace.ord_eq_neg_log, Units.coe_map, MonoidHom.coe_ofClass,
    Rat.valued_algebraMap_toFinitePlace]

/-- A prime `p ∈ 𝔭` has order one at `𝔭`: `𝔭 = (p)`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.ord_toFinitePlace_prime (𝔭 : HeightOneSpectrum ℤ) {p : ℕ} (hp : p.Prime)
    (h : (p : ℤ) ∈ 𝔭.asIdeal) (hp0 : (p : ℚ) ≠ 0) :
    (𝔭.toFinitePlace ℚ).ord (Units.map (algebraMap ℚ (𝔭.toFinitePlace ℚ).completion : ℚ →* _)
      (Units.mk0 (p : ℚ) hp0)) = 1 := by
  have hv : 𝔭.valuation ℚ (p : ℚ) = WithZero.exp (-1) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) 𝔭 (p : ℤ)
    rw [HeightOneSpectrum.intValuation_singleton 𝔭 (by exact_mod_cast hp.ne_zero)
      (Rat.asIdeal_eq_span_of_mem 𝔭 hp h)] at this
    exact_mod_cast this
  rw [Rat.ord_toFinitePlace, Units.val_mk0, hv, WithZero.log_exp, neg_neg]

end IsDedekindDomain.HeightOneSpectrum

namespace IsCyclotomicExtension.Rat

open IsGlobalField

variable {ℓ₀ r : ℕ} [hℓ₀ : Fact ℓ₀.Prime] (F : Type) [Field F] [NumberField F]
  [hF : IsCyclotomicExtension {ℓ₀ ^ r} ℚ F] [IsGalois ℚ F]

include hF

/-- For `F = ℚ(ζ_{ℓ₀^r})` and a prime `p`, the local symbols of `p` at the places other than `p`
and `ℓ₀` are trivial: `p` is a positive unit there and those places are unramified. (NSW (8.1.15)
proof.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem map_restrictGal_localSymbol_prime_eq_one (𝔭₀ : HeightOneSpectrum ℤ)
    (h𝔭₀ : (ℓ₀ : ℤ) ∈ 𝔭₀.asIdeal) {p : ℕ} (hp : p.Prime) (𝔭 : HeightOneSpectrum ℤ)
    (h𝔭 : (p : ℤ) ∈ 𝔭.asIdeal) (hp0 : (p : ℚ) ≠ 0) (v : Place ℚ)
    (hv : v ≠ .inl (𝔭.toFinitePlace ℚ)) (hv₀ : v ≠ .inl (𝔭₀.toFinitePlace ℚ)) :
    Group.Abelianization.map (Place.restrictGal v (Place.over F v))
      (Place.localSymbol v (Place.over F v) (IdeleGroup.component ℚ v
        (IdeleGroup.unitEmbedding ℚ (Units.mk0 (p : ℚ) hp0)))) = 1 := by
  rcases v with v | v
  · obtain ⟨𝔮, rfl⟩ := HeightOneSpectrum.exists_toFinitePlace_eq (R := ℤ) v (fun r ↦ by simp)
    obtain ⟨p', hp', h𝔮⟩ := HeightOneSpectrum.Rat.exists_prime_mem 𝔮
    have hp'ℓ : ¬ p' ∣ ℓ₀ ^ r := by
      intro hd
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp' hℓ₀.out).1 (hp'.dvd_of_dvd_pow hd)
      exact hv₀ (congrArg _ (congrArg _ (HeightOneSpectrum.Rat.eq_of_mem 𝔮 𝔭₀ hp' h𝔮 h𝔭₀)))
    have hp𝔮 : ((p : ℕ) : ℤ) ∉ 𝔮.asIdeal := fun hm ↦
      hv (congrArg _ (congrArg _ (HeightOneSpectrum.Rat.eq_of_mem 𝔮 𝔭 hp hm h𝔭)))
    have := Fact.mk hp'
    have hunr := isUnramifiedIn_toFinitePlace F 𝔮 p' h𝔮 hp'ℓ
    obtain ⟨-, h2⟩ := HeightOneSpectrum.Rat.mem_toFinitePlace_of_not_mem 𝔮 hp𝔮
    rw [Place.localSymbol_eq_one_of_mem _ hunr _ (h := Place.liesOver_over _) _ (by simp)
      (by simpa using h2), map_one]
  · rw [Place.localSymbol_eq_one_of_pos (.inr v) (fun h ↦ by simp [Place.IsFinite] at h) _
      (h := Place.liesOver_over _) _ (by rw [Units.val_mk0]; positivity), map_one]


/-- For `F = ℚ(ζ_{ℓ₀^r})` and a prime `p ≠ ℓ₀`, the idèlic symbol of `p` is `σ_p` times its local
symbol at `ℓ₀`. (NSW (8.1.15) proof; the ramified symbol at `ℓ₀` is not evaluated.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem normResidueSymbol_prime (𝔭₀ : HeightOneSpectrum ℤ) (h𝔭₀ : (ℓ₀ : ℤ) ∈ 𝔭₀.asIdeal)
    (v₀ : Place ℚ) (hv₀ : v₀ = .inl (𝔭₀.toFinitePlace ℚ)) (p : ℕ) [hp : Fact p.Prime]
    (hpℓ₀ : p ≠ ℓ₀) (hpℓ : p.Coprime (ℓ₀ ^ r)) (hp0 : (p : ℚ) ≠ 0) :
    IdeleGroup.normResidueSymbol ℚ F (IdeleGroup.unitEmbedding ℚ (Units.mk0 (p : ℚ) hp0)) =
      Group.Abelianization.of ((galEquivZMod (ℓ₀ ^ r) F).symm (ZMod.unitOfCoprime p hpℓ)) *
        Group.Abelianization.map (Place.restrictGal v₀ (Place.over F v₀))
          (Place.localSymbol v₀ (Place.over F v₀) (IdeleGroup.component ℚ v₀
            (IdeleGroup.unitEmbedding ℚ (Units.mk0 (p : ℚ) hp0)))) := by
  classical
  obtain ⟨𝔭, h𝔭⟩ := HeightOneSpectrum.Rat.exists_mem_of_prime hp.out
  have hne : v₀ ≠ Sum.inl (𝔭.toFinitePlace ℚ) := by
    rw [hv₀]
    intro h
    replace h := h.symm
    obtain rfl := HeightOneSpectrum.toFinitePlace_injective ℚ (Sum.inl_injective h)
    have h1 : p ∣ ℓ₀ := by
      have := (HeightOneSpectrum.Rat.asIdeal_eq_span_of_mem 𝔭 hp.out h𝔭) ▸ h𝔭₀
      rw [Ideal.mem_span_singleton] at this
      exact_mod_cast this
    exact hpℓ₀ ((Nat.prime_dvd_prime_iff_eq hp.out hℓ₀.out).1 h1)
  rw [show IdeleGroup.normResidueSymbol ℚ F (IdeleGroup.unitEmbedding ℚ (Units.mk0 (p : ℚ) hp0)) =
      ∏ᶠ v : Place ℚ, Group.Abelianization.map (Place.restrictGal v (Place.over F v))
        (Place.localSymbol v (Place.over F v) (IdeleGroup.component ℚ v
          (IdeleGroup.unitEmbedding ℚ (Units.mk0 (p : ℚ) hp0)))) from rfl,
    finprod_eq_prod_of_mulSupport_subset (s := ({v₀, Sum.inl (𝔭.toFinitePlace ℚ)} :
      Finset (Place ℚ))) _ ?_]
  · refine (Finset.prod_pair hne).trans ?_
    rw [mul_comm]
    congr 1
    refine (Place.map_restrictGal_localSymbol_cyclotomic 𝔭 p h𝔭 hpℓ (𝔭.toFinitePlace ℚ) rfl
      (Place.over F (.inl (𝔭.toFinitePlace ℚ))) (h := Place.liesOver_over _) _).trans ?_
    rw [show (𝔭.toFinitePlace ℚ).ord (IdeleGroup.component ℚ (.inl (𝔭.toFinitePlace ℚ))
        (IdeleGroup.unitEmbedding ℚ (Units.mk0 (p : ℚ) hp0))) = 1 from
      HeightOneSpectrum.Rat.ord_toFinitePlace_prime 𝔭 hp.out h𝔭 hp0, zpow_one]
  · refine Function.mulSupport_subset_iff'.2 fun v hv ↦ ?_
    have hv₁ : v ≠ v₀ := fun h ↦ hv (h ▸ Finset.mem_insert_self _ _)
    have hv₂ : v ≠ Sum.inl (𝔭.toFinitePlace ℚ) := fun h ↦
      hv (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact map_restrictGal_localSymbol_prime_eq_one (r := r) F 𝔭₀ h𝔭₀ hp.out 𝔭 h𝔭 hp0 v hv₂
      (hv₀ ▸ hv₁)

/-- For `F = ℚ(ζ_{ℓ₀^r})`, the idèlic symbol of `ℓ₀` is its local symbol at `ℓ₀`. (NSW (8.1.15)
proof.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem normResidueSymbol_eq_localSymbol (𝔭₀ : HeightOneSpectrum ℤ)
    (h𝔭₀ : (ℓ₀ : ℤ) ∈ 𝔭₀.asIdeal) (v₀ : Place ℚ) (hv₀ : v₀ = .inl (𝔭₀.toFinitePlace ℚ))
    (hℓ0 : (ℓ₀ : ℚ) ≠ 0) :
    IdeleGroup.normResidueSymbol ℚ F (IdeleGroup.unitEmbedding ℚ (Units.mk0 (ℓ₀ : ℚ) hℓ0)) =
      Group.Abelianization.map (Place.restrictGal v₀ (Place.over F v₀))
        (Place.localSymbol v₀ (Place.over F v₀) (IdeleGroup.component ℚ v₀
          (IdeleGroup.unitEmbedding ℚ (Units.mk0 (ℓ₀ : ℚ) hℓ0)))) :=
  finprod_eq_single _ v₀ fun v hv ↦ map_restrictGal_localSymbol_prime_eq_one (r := r) F 𝔭₀ h𝔭₀
    hℓ₀.out 𝔭₀ h𝔭₀ hℓ0 v (hv₀ ▸ hv) (hv₀ ▸ hv)

/-- For `F = ℚ(ζ_{ℓ₀^r})` and a positive integer `n` prime to `ℓ₀`, `(n, F/ℚ) = σ_n (n,
F_w/ℚ_{ℓ₀})`: induction on the prime factorisation of `n` (`normResidueSymbol_prime`). (NSW (8.1.15)
proof.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem normResidueSymbol_natCast (𝔭₀ : HeightOneSpectrum ℤ) (h𝔭₀ : (ℓ₀ : ℤ) ∈ 𝔭₀.asIdeal)
    (v₀ : Place ℚ) (hv₀ : v₀ = .inl (𝔭₀.toFinitePlace ℚ)) (n : ℕ) (hn : n.Coprime ℓ₀)
    (hn0 : (n : ℚ) ≠ 0) :
    IdeleGroup.normResidueSymbol ℚ F (IdeleGroup.unitEmbedding ℚ (Units.mk0 (n : ℚ) hn0)) =
      Group.Abelianization.of ((galEquivZMod (ℓ₀ ^ r) F).symm
        (ZMod.unitOfCoprime n (Nat.Coprime.pow_right r hn))) *
        Group.Abelianization.map (Place.restrictGal v₀ (Place.over F v₀))
          (Place.localSymbol v₀ (Place.over F v₀) (IdeleGroup.component ℚ v₀
            (IdeleGroup.unitEmbedding ℚ (Units.mk0 (n : ℚ) hn0)))) := by
  induction n using Nat.recOnMul with
  | zero => exact absurd Nat.cast_zero hn0
  | one =>
    have h1 : Units.mk0 ((1 : ℕ) : ℚ) hn0 = 1 := Units.ext (by simp)
    have h2 : ZMod.unitOfCoprime 1 (Nat.Coprime.pow_right r hn) = (1 : (ZMod (ℓ₀ ^ r))ˣ) :=
      Units.ext (by simp)
    rw [h1, h2]
    simp only [map_one, mul_one]
  | prime p hp =>
    have := Fact.mk hp
    have hpℓ : p ≠ ℓ₀ := fun h ↦ by
      rw [h, Nat.coprime_self] at hn
      exact hℓ₀.out.one_lt.ne' hn
    exact normResidueSymbol_prime F 𝔭₀ h𝔭₀ v₀ hv₀ p hpℓ _ hn0
  | mul a b iha ihb =>
    have ha0 : (a : ℚ) ≠ 0 := fun h ↦ hn0 (by rw [Nat.cast_mul, h, zero_mul])
    have hb0 : (b : ℚ) ≠ 0 := fun h ↦ hn0 (by rw [Nat.cast_mul, h, mul_zero])
    have hab : Units.mk0 ((a * b : ℕ) : ℚ) hn0 = Units.mk0 (a : ℚ) ha0 * Units.mk0 (b : ℚ) hb0 :=
      Units.ext (by simp)
    have hσ : ZMod.unitOfCoprime (a * b) (Nat.Coprime.pow_right r hn) =
        ZMod.unitOfCoprime a (Nat.Coprime.pow_right r (Nat.Coprime.coprime_mul_right hn)) *
          ZMod.unitOfCoprime b (Nat.Coprime.pow_right r (Nat.Coprime.coprime_mul_left hn)) :=
      Units.ext (by simp)
    rw [hab, hσ, map_mul, map_mul, iha (Nat.Coprime.coprime_mul_right hn) ha0,
      ihb (Nat.Coprime.coprime_mul_left hn) hb0]
    simp only [map_mul]
    ac_rfl

end IsCyclotomicExtension.Rat

namespace IsCyclotomicExtension

open IsGlobalField

/-- The completion of `ℚ(ζ_n)` at a finite place is the cyclotomic extension `ℚ_v(ζ_n)` of `ℚ_v`:
it is spanned by the image of a `ℚ`-basis of `ℚ(ζ_n)`
(`HeightOneSpectrum.adicCompletion.span_range_algebraMap_eq_top`). (NSW VIII §1.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem completion {n : ℕ} [NeZero n] {M : Type} [Field M] [NumberField M]
    [IsCyclotomicExtension {n} ℚ M] (v : IsGlobalField.FinitePlace ℚ)
    (w : IsGlobalField.FinitePlace M) [w.LiesOver v] :
    IsCyclotomicExtension {n} v.completion w.completion := by
  let := IsGlobalField.FinitePlace.algebraOfLiesOver v w
  set ζ := IsCyclotomicExtension.zeta n ℚ M
  have hζ : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n ℚ M
  have hζ' : IsPrimitiveRoot (algebraMap M w.completion ζ) n :=
    hζ.map_of_injective (algebraMap M w.completion).injective
  rw [IsCyclotomicExtension.iff_adjoin_eq_top]
  refine ⟨fun m hm _ ↦ ⟨_, (Set.mem_singleton_iff.1 hm) ▸ hζ'⟩, ?_⟩
  set pb := hζ.powerBasis ℚ
  have hspan : Submodule.span v.completion
      (Set.range fun i ↦ algebraMap M w.completion (pb.basis i)) = ⊤ :=
    HeightOneSpectrum.adicCompletion.span_range_algebraMap_eq_top ℚ M v.toHeightOneSpectrum
      w.toHeightOneSpectrum pb.basis
  refine eq_top_iff.2 fun x _ ↦ ?_
  have hx : x ∈ Submodule.span v.completion
      (Set.range fun i ↦ algebraMap M w.completion (pb.basis i)) := hspan ▸ Submodule.mem_top
  refine (Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin v.completion
    {b : w.completion | ∃ m ∈ ({n} : Set ℕ), m ≠ 0 ∧ b ^ m = 1}))).2 ?_ hx
  rintro _ ⟨i, rfl⟩
  have h1 : algebraMap M w.completion (pb.basis i) = (algebraMap M w.completion ζ) ^ (i : ℕ) := by
    rw [pb.basis_eq_pow, IsPrimitiveRoot.powerBasis_gen, map_pow]
  simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule, h1]
  refine pow_mem (Algebra.subset_adjoin ?_) _
  exact ⟨n, rfl, NeZero.ne n, hζ'.pow_eq_one⟩

end IsCyclotomicExtension

namespace IsCyclotomicExtension.Rat

open IsGlobalField

variable {ℓ₀ r : ℕ} [hℓ₀ : Fact ℓ₀.Prime] (F : Type) [Field F] [NumberField F]
  [hF : IsCyclotomicExtension {ℓ₀ ^ r} ℚ F] [IsGalois ℚ F]

include hF in
/-- For `F = ℚ(ζ_{ℓ₀^r})` and `a = ℓ₀^j n / d`, `n, d` positive and prime to `ℓ₀`,
`(a, F/ℚ) = σ_n σ_d⁻¹ (a, F_w/ℚ_{ℓ₀})`. (NSW (8.1.15) proof.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem normResidueSymbol_zpow_mul_div (𝔭₀ : HeightOneSpectrum ℤ)
    (h𝔭₀ : (ℓ₀ : ℤ) ∈ 𝔭₀.asIdeal) (v₀ : Place ℚ) (hv₀ : v₀ = .inl (𝔭₀.toFinitePlace ℚ))
    (j : ℤ) (n d : ℕ) (hn : n.Coprime ℓ₀) (hd : d.Coprime ℓ₀) (hℓ0 : (ℓ₀ : ℚ) ≠ 0)
    (hn0 : (n : ℚ) ≠ 0) (hd0 : (d : ℚ) ≠ 0) (a : ℚˣ)
    (ha : a = Units.mk0 (ℓ₀ : ℚ) hℓ0 ^ j * Units.mk0 (n : ℚ) hn0 * (Units.mk0 (d : ℚ) hd0)⁻¹) :
    IdeleGroup.normResidueSymbol ℚ F (IdeleGroup.unitEmbedding ℚ a) =
      Group.Abelianization.of ((galEquivZMod (ℓ₀ ^ r) F).symm
        (ZMod.unitOfCoprime n (Nat.Coprime.pow_right r hn))) *
      (Group.Abelianization.of ((galEquivZMod (ℓ₀ ^ r) F).symm
        (ZMod.unitOfCoprime d (Nat.Coprime.pow_right r hd))))⁻¹ *
        Group.Abelianization.map (Place.restrictGal v₀ (Place.over F v₀))
          (Place.localSymbol v₀ (Place.over F v₀) (IdeleGroup.component ℚ v₀
            (IdeleGroup.unitEmbedding ℚ a))) := by
  subst ha
  simp only [map_mul, map_zpow, map_inv]
  rw [normResidueSymbol_eq_localSymbol (r := r) F 𝔭₀ h𝔭₀ v₀ hv₀ hℓ0,
    normResidueSymbol_natCast (r := r) F 𝔭₀ h𝔭₀ v₀ hv₀ n hn hn0,
    normResidueSymbol_natCast (r := r) F 𝔭₀ h𝔭₀ v₀ hv₀ d hd hd0]
  have key {G : Type} [CommGroup G] (A B X Y Z : G) (j : ℤ) :
      X ^ j * (A * Y) * (B * Z)⁻¹ = A * B⁻¹ * (X ^ j * Y * Z⁻¹) := by
    rw [mul_inv]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  exact key _ _ _ _ _ _

end IsCyclotomicExtension.Rat

namespace IsCyclotomicExtension.Rat

open IsGlobalField

/-- A local norm `ℓ^j n / d` from `ℚ_ℓ(ζ_{ℓ^s})` has `n ≡ d mod ℓ^s`
(`Padic.mem_range_norm_cyclotomic_iff`, comparing valuations). (`thm:cyclotomic-norm-group`; the
only ramified input of the route of gcft-267.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem dvd_sub_of_mem_range_norm {ℓ s : ℕ} [hℓ : Fact ℓ.Prime] {M : Type} [Field M]
    [NumberField M] [IsCyclotomicExtension {ℓ ^ s} ℚ M] (𝔭 : HeightOneSpectrum ℤ)
    (h𝔭 : (ℓ : ℤ) ∈ 𝔭.asIdeal) (v : IsGlobalField.FinitePlace ℚ) (hv : v = 𝔭.toFinitePlace ℚ)
    (w : IsGlobalField.FinitePlace M) [w.LiesOver v] (j : ℤ) (n d : ℕ) (hn : n.Coprime ℓ)
    (hd : d.Coprime ℓ) (hℓ0 : (ℓ : ℚ) ≠ 0) (hn0 : (n : ℚ) ≠ 0) (hd0 : (d : ℚ) ≠ 0)
    (h : Units.map (algebraMap ℚ v.completion : ℚ →* v.completion)
        (Units.mk0 (ℓ : ℚ) hℓ0 ^ j * Units.mk0 (n : ℚ) hn0 * (Units.mk0 (d : ℚ) hd0)⁻¹) ∈
      (Units.map (Algebra.norm v.completion : w.completion →* v.completion)).range) :
    (ℓ : ℤ) ^ s ∣ (n : ℤ) - d := by
  subst hv
  have := IsCyclotomicExtension.completion (n := ℓ ^ s) (𝔭.toFinitePlace ℚ) w
  set V := 𝔭.valuation ℚ
  have hval (q : ℚ) : Valued.v (algebraMap ℚ (𝔭.toFinitePlace ℚ).completion q) = V q :=
    HeightOneSpectrum.Rat.valued_algebraMap_toFinitePlace 𝔭 q
  -- the valuations of `ℓ`, `n`, `d`
  have hVℓ : V (ℓ : ℚ) = WithZero.exp (-1) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) 𝔭 (ℓ : ℤ)
    rw [HeightOneSpectrum.intValuation_singleton 𝔭 (by exact_mod_cast hℓ.out.ne_zero)
      (HeightOneSpectrum.Rat.asIdeal_eq_span_of_mem 𝔭 hℓ.out h𝔭)] at this
    exact_mod_cast this
  have hVnat (m : ℕ) (hm : m.Coprime ℓ) : V (m : ℚ) = 1 := by
    have h1 := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) 𝔭 (m : ℤ)
    have h2 : (m : ℤ) ∉ 𝔭.asIdeal := by
      rw [HeightOneSpectrum.Rat.asIdeal_eq_span_of_mem 𝔭 hℓ.out h𝔭, Ideal.mem_span_singleton,
        Int.natCast_dvd_natCast]
      exact fun h ↦ (Nat.Prime.coprime_iff_not_dvd hℓ.out).1 hm.symm h
    rw [HeightOneSpectrum.intValuation_eq_one_iff.2 h2] at h1
    exact_mod_cast h1
  have hvℓ : (𝔭.toFinitePlace ℚ).val.valuation (ℓ : ℚ) < 1 := by
    rw [HeightOneSpectrum.coe_toFinitePlace,
      HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    refine ((Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one).1 ?_
    rw [hVℓ]
    exact WithZero.exp_lt_exp.2 (by norm_num)
  obtain ⟨k, u, hu, hu1, hx⟩ :=
    (Padic.mem_range_norm_cyclotomic_iff ℓ s _ hvℓ w.completion _).1 h
  -- `x = ℓ^j (n/d)` in `K_v`
  have hx' : algebraMap ℚ (𝔭.toFinitePlace ℚ).completion ((ℓ : ℚ) ^ j * n * (d : ℚ)⁻¹) =
      (algebraMap ℚ (𝔭.toFinitePlace ℚ).completion ℓ) ^ k * u := by
    have e : ((Units.map (algebraMap ℚ (𝔭.toFinitePlace ℚ).completion : ℚ →* _)
        (Units.mk0 (ℓ : ℚ) hℓ0 ^ j * Units.mk0 (n : ℚ) hn0 * (Units.mk0 (d : ℚ) hd0)⁻¹) :
          (𝔭.toFinitePlace ℚ).completionˣ) : (𝔭.toFinitePlace ℚ).completion) =
        algebraMap ℚ (𝔭.toFinitePlace ℚ).completion ((ℓ : ℚ) ^ j * n * (d : ℚ)⁻¹) := by
      simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul, Units.val_zpow_eq_zpow_val,
        Units.val_mk0, Units.val_inv_eq_inv_val]
    rw [← e, hx, map_natCast]
  have hu0 : Valued.v (u : (𝔭.toFinitePlace ℚ).completion) = 1 :=
    (𝔭.toFinitePlace ℚ).valued_eq_one_of_mem_integers u
      ((Submonoid.mem_units_iff _ _).1 hu).1 ((Submonoid.mem_units_iff _ _).1 hu).2
  -- `k = j`, comparing valuations
  have hkj : k = j := by
    have e1 : Valued.v (algebraMap ℚ (𝔭.toFinitePlace ℚ).completion
        ((ℓ : ℚ) ^ j * n * (d : ℚ)⁻¹)) = WithZero.exp (j • (-1 : ℤ)) := by
      rw [hval, map_mul, map_mul, map_zpow₀, map_inv₀, hVℓ, hVnat n hn, hVnat d hd, inv_one,
        mul_one, mul_one, WithZero.exp_zsmul]
    have e2 : Valued.v ((algebraMap ℚ (𝔭.toFinitePlace ℚ).completion ℓ) ^ k *
        (u : (𝔭.toFinitePlace ℚ).completion)) = WithZero.exp (k • (-1 : ℤ)) := by
      rw [map_mul, map_zpow₀, hu0, mul_one, hval, hVℓ, WithZero.exp_zsmul]
    have := WithZero.exp_injective (e1.symm.trans ((congrArg Valued.v hx').trans e2))
    simp only [smul_neg, zsmul_eq_mul, mul_one, neg_inj] at this
    exact this.symm
  subst hkj
  -- `u = n/d`
  have hu' : (u : (𝔭.toFinitePlace ℚ).completion) =
      algebraMap ℚ (𝔭.toFinitePlace ℚ).completion ((n : ℚ) * (d : ℚ)⁻¹) := by
    have hℓk : (algebraMap ℚ (𝔭.toFinitePlace ℚ).completion ℓ) ^ k ≠ 0 :=
      zpow_ne_zero _ ((map_ne_zero _).2 hℓ0)
    refine mul_left_cancel₀ hℓk (hx'.symm.trans ?_)
    simp only [map_mul, map_zpow₀, mul_assoc]
  -- `v(n/d - 1) ≤ v(ℓ^s)`, i.e. `ℓ^s ∣ n - d`
  rw [hu', ← map_one (algebraMap ℚ _), ← map_sub, ← map_natCast (algebraMap ℚ _) ℓ, ← map_pow,
    hval, hval] at hu1
  have hnd : (n : ℚ) * (d : ℚ)⁻¹ - 1 = (((n : ℤ) - d : ℤ) : ℚ) * (d : ℚ)⁻¹ := by
    push_cast
    field_simp
  rw [hnd, map_mul, map_inv₀, hVnat d hd, inv_one, mul_one, map_pow, hVℓ] at hu1
  have h3 : 𝔭.intValuation ((n : ℤ) - d) ≤ WithZero.exp (-(s : ℤ)) := by
    rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one] at hu1
    rwa [← HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) 𝔭 ((n : ℤ) - d)]
  have h2 := (HeightOneSpectrum.intValuation_le_pow_iff_dvd 𝔭 _ s).1 h3
  rwa [HeightOneSpectrum.Rat.asIdeal_eq_span_of_mem 𝔭 hℓ.out h𝔭, Ideal.span_singleton_pow,
    Ideal.span_singleton_dvd_span_singleton_iff_dvd] at h2

end IsCyclotomicExtension.Rat

namespace IsGlobalField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- **The local invariants of `ā ∪ δχ`** for `a ∈ Kˣ`: `χ((a, L_w/K_v)) = inv_v(ā ∪ δχ)` at every
place `w ∣ v` (NSW (7.2.12), (8.1.11)). -/
-- blueprint: thm:sum-inv-zero-rat
theorem char_localSymbol_eq_inv_localComponent_units [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] (a₀ : Kˣ)
    (a : (Rep.ofAlgebraAutOnUnits K L).ρ.invariants)
    (ha : (a : Rep.ofAlgebraAutOnUnits K L) =
      Additive.ofMul (Units.map (algebraMap K L : K →* L) a₀))
    (χ : groupCohomology (QZMod (G := Gal(L/K))) 1) (v : Place K) (w : Place L)
    [hw : w.LiesOver v] :
    (hOneQModZIsoHom Gal(L/K)).hom.hom χ (Additive.ofMul (Group.Abelianization.map
        (Place.restrictGal v w)
        (Place.localSymbol v w (IdeleGroup.component K v (IdeleGroup.unitEmbedding K a₀))))) =
      (QuotientAddGroup.quotientAddEquivOfEq
          (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))).symm
        (Place.inv v w ((IdeleGroup.localComponent K L v w).hom
          (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom
            ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom
              ((hTwoZIsoHOneQModZ Gal(L/K)).inv.hom χ)))) : QModZ) := by
  set b := (IdeleGroup.galRepInvariantsEquiv K L).symm
    (Additive.ofMul (IdeleGroup.unitEmbedding K a₀))
  have hb : (b : IdeleGroup.galRep K L) =
      Additive.ofMul (IdeleGroup.map K L (IdeleGroup.unitEmbedding K a₀)) :=
    IdeleGroup.galRepInvariantsEquiv_symm_apply K L _
  have hab : (b : IdeleGroup.galRep K L) = Additive.ofMul
      (IdeleGroup.unitEmbedding L (Additive.toMul (a : Rep.ofAlgebraAutOnUnits K L))) := by
    rw [hb, ha, toMul_ofMul, IdeleGroup.map_unitEmbedding]
  rw [IdeleClassGroup.map_shortComplex_f_map_intHomOfInvariant a b hab]
  exact IdeleGroup.char_localSymbol_eq_inv_localComponent _ b hb χ v w

/-- **The global invariant of `ā ∪ δχ`** for `a ∈ Kˣ`: `χ((a, L/K)) = inv_{L/K}(ā ∪ δχ)`.
(NSW (8.1.11), used in (8.1.15).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem char_normResidueSymbol_eq_inv_units [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] (a₀ : Kˣ)
    (a : (Rep.ofAlgebraAutOnUnits K L).ρ.invariants)
    (ha : (a : Rep.ofAlgebraAutOnUnits K L) =
      Additive.ofMul (Units.map (algebraMap K L : K →* L) a₀))
    (χ : groupCohomology (QZMod (G := Gal(L/K))) 1) :
    (hOneQModZIsoHom Gal(L/K)).hom.hom χ (Additive.ofMul
        (IdeleGroup.normResidueSymbol K L (IdeleGroup.unitEmbedding K a₀))) =
      (QuotientAddGroup.quotientAddEquivOfEq
          (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))).symm
        (IdeleGroup.inv K L
          (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom
            ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom
              ((hTwoZIsoHOneQModZ Gal(L/K)).inv.hom χ))) : QModZ) := by
  set b := (IdeleGroup.galRepInvariantsEquiv K L).symm
    (Additive.ofMul (IdeleGroup.unitEmbedding K a₀))
  have hb : (b : IdeleGroup.galRep K L) =
      Additive.ofMul (IdeleGroup.map K L (IdeleGroup.unitEmbedding K a₀)) :=
    IdeleGroup.galRepInvariantsEquiv_symm_apply K L _
  have hab : (b : IdeleGroup.galRep K L) = Additive.ofMul
      (IdeleGroup.unitEmbedding L (Additive.toMul (a : Rep.ofAlgebraAutOnUnits K L))) := by
    rw [hb, ha, toMul_ofMul, IdeleGroup.map_unitEmbedding]
  rw [IdeleClassGroup.map_shortComplex_f_map_intHomOfInvariant a b hab]
  exact IdeleGroup.char_normResidueSymbol_eq_inv_cup K L _ b hb χ

/-- The abelianisation of an injective homomorphism into a commutative group is injective. (Not in
NSW; standard.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem _root_.Group.Abelianization.map_injective_of_injective {H G : Type*} [Group H] [Group G]
    [IsMulCommutative G] (f : H →* G) (hf : Function.Injective f) :
    Function.Injective (Group.Abelianization.map f) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  have e : (Group.Abelianization.equivOfIsMulCommutative (H := G)) (f a) =
      Group.Abelianization.equivOfIsMulCommutative (f b) := hxy
  rw [hf (Group.Abelianization.equivOfIsMulCommutative.injective e)]

end IsGlobalField

namespace ClassFieldTheory

/-- Every element of `(1/n)ℤ/ℤ` is killed by `n`. (Not in NSW; standard.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem nsmul_eq_zero_of_mem_cyclicTarget {n : ℕ} {x : QModZ} (hx : x ∈ cyclicTarget n) :
    n • x = 0 := by
  obtain ⟨k, rfl⟩ := hx
  rw [smul_comm, cyclicGen, qmod, ← map_nsmul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : qmodHom 1 = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples 1)
    rw [nsmul_eq_mul, mul_one_div_cancel (by exact_mod_cast hn), h1, smul_zero]

/-- An element killed by two coprime integers is zero. (Not in NSW; standard.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem eq_zero_of_nsmul_eq_zero_of_coprime {G : Type*} [AddMonoid G] {x : G} {m n : ℕ}
    (hmn : m.Coprime n) (hm : m • x = 0) (hn : n • x = 0) : x = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.1 (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left
    (addOrderOf_dvd_of_nsmul_eq_zero hm) hmn) (addOrderOf_dvd_of_nsmul_eq_zero hn))

end ClassFieldTheory

/-- A positive rational is `ℓ ^ j n / d` with `n, d` positive integers prime to the prime `ℓ`. (Not
in NSW; elementary.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.exists_eq_zpow_mul_div {ℓ : ℕ} (hℓ : ℓ.Prime) (a : ℚˣ) (ha : 0 < (a : ℚ)) :
    ∃ (j : ℤ) (n d : ℕ), n.Coprime ℓ ∧ d.Coprime ℓ ∧ ∃ (hn0 : (n : ℚ) ≠ 0)
      (hd0 : (d : ℚ) ≠ 0),
      a = Units.mk0 (ℓ : ℚ) (by exact_mod_cast hℓ.ne_zero) ^ j * Units.mk0 (n : ℚ) hn0 *
        (Units.mk0 (d : ℚ) hd0)⁻¹ := by
  have hnum : 0 < (a : ℚ).num := Rat.num_pos.2 ha
  obtain ⟨e₁, n, hn, hnum'⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Int.natAbs_pos.2 hnum.ne').ne' ℓ hℓ.ne_one
  obtain ⟨e₂, d, hd, hden'⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (a : ℚ).den_nz ℓ hℓ.ne_one
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by
    rintro rfl
    rw [mul_zero, Int.natAbs_eq_zero] at hnum'
    exact hnum.ne' hnum')
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by
    rintro rfl
    rw [mul_zero] at hden'
    exact (a : ℚ).den_nz hden')
  refine ⟨(e₁ : ℤ) - e₂, n, d, (Nat.Prime.coprime_iff_not_dvd hℓ).2 hn |>.symm,
    (Nat.Prime.coprime_iff_not_dvd hℓ).2 hd |>.symm, hn0, hd0, Units.ext ?_⟩
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_inv_eq_inv_val]
  rw [← Rat.num_div_den (a : ℚ), zpow_sub₀ hℓ0, zpow_natCast, zpow_natCast]
  have h1 : ((a : ℚ).num : ℚ) = ((ℓ ^ e₁ * n : ℕ) : ℚ) := by
    rw [← hnum']
    have : ((a : ℚ).num.natAbs : ℤ) = (a : ℚ).num := Int.natAbs_of_nonneg hnum.le
    exact (congrArg (Int.cast : ℤ → ℚ) this).symm.trans (Int.cast_natCast _)
  have h2 : ((a : ℚ).den : ℚ) = ((ℓ ^ e₂ * d : ℕ) : ℚ) := by
    rw [← hden']
  rw [h1, h2]
  push_cast
  field_simp

namespace IsGlobalField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- For `χ` faithful, a vanishing local invariant of `ā ∪ δχ` forces a trivial local symbol of `a`
at every place over `v` (`char_localSymbol_eq_inv_localComponent_units`, and `Gal(L_w/K_v)ᵃᵇ` embeds
into `Gal(L/K)ᵃᵇ` for abelian `L / K`). (NSW (8.1.15) proof.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem localSymbol_eq_one_of_inv_eq_zero [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsMulCommutative Gal(L/K)]
    (χ : groupCohomology (QZMod (G := Gal(L/K))) 1)
    (hχ : Function.Injective ((hOneQModZIsoHom Gal(L/K)).hom.hom χ)) (a₀ : Kˣ)
    (a : (Rep.ofAlgebraAutOnUnits K L).ρ.invariants)
    (ha : (a : Rep.ofAlgebraAutOnUnits K L) =
      Additive.ofMul (Units.map (algebraMap K L : K →* L) a₀))
    (v : Place K) (w : Place L) [w.LiesOver v]
    (h : (Place.inv v (Place.over L v) ((IdeleGroup.localComponent K L v (Place.over L v)).hom
          (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom
            ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom
              ((hTwoZIsoHOneQModZ Gal(L/K)).inv.hom χ)))) : QModZ) = 0) :
    Place.localSymbol v w (IdeleGroup.component K v (IdeleGroup.unitEmbedding K a₀)) = 1 := by
  have h' := (IdeleGroup.inv_localComponent_eq v (Place.over L v) w _).trans h
  have hc := char_localSymbol_eq_inv_localComponent_units a₀ a ha χ v w
  rw [h', map_zero] at hc
  have h1 := hχ (hc.trans (map_zero _).symm)
  have h2 : Group.Abelianization.map (Place.restrictGal v w)
      (Place.localSymbol v w (IdeleGroup.component K v (IdeleGroup.unitEmbedding K a₀))) = 1 :=
    congrArg Additive.toMul h1
  exact Group.Abelianization.map_injective_of_injective _ (Place.restrictGal_injective v w)
    (h2.trans (map_one _).symm)

end IsGlobalField

namespace IsGlobalField.Place

/-- At an infinite place of a totally complex `M / ℚ`, a trivial local symbol of `a ∈ ℚˣ` forces
`a > 0`. (NSW (7.2.17).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem pos_of_localSymbol_eq_one {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
    [NumberField.IsTotallyComplex M] (v : Place ℚ) (hv : ¬ v.IsFinite) (w : Place M)
    [h : w.LiesOver v] (a₀ : ℚˣ)
    (h1 : localSymbol v w (IdeleGroup.component ℚ v (IdeleGroup.unitEmbedding ℚ a₀)) = 1) :
    0 < (a₀ : ℚ) := by
  obtain ⟨rfl⟩ := h
  rw [localSymbol_comap] at h1
  rcases w with w | w
  · exact (hv rfl).elim
  · rw [localSymbolComap_inr_apply] at h1
    let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap ℚ M)).val w.val
    have hram : w.IsRamified ℚ := InfinitePlace.isRamified_iff.2
      ⟨NumberField.IsTotallyComplex.isComplex w,
        Subsingleton.elim Rat.infinitePlace (w.comap (algebraMap ℚ M)) ▸ Rat.isReal_infinitePlace⟩
    set y : ((w.comap (algebraMap ℚ M)).Completion)ˣ :=
      IdeleGroup.component ℚ (Place.comap ℚ (.inr w)) (IdeleGroup.unitEmbedding ℚ a₀)
    have := InfinitePlace.finiteDimensional_completion_of_liesOver (w.comap (algebraMap ℚ M)) w
    have := isMulCommutative_of_natCard_le_two
      (InfinitePlace.natCard_algEquiv_completion_le_two (w.comap (algebraMap ℚ M)) w)
    have h2 : InfinitePlace.normResidueMulEquiv (w.comap (algebraMap ℚ M)) w
        (QuotientGroup.mk y) = 1 :=
      Group.Abelianization.equivOfIsMulCommutative.injective (h1.trans (map_one _).symm)
    have h3 := (InfinitePlace.IsRamified.normResidueMulEquiv_mk_eq_one_iff hram y).1 h2
    have hy : (y : (w.comap (algebraMap ℚ M)).Completion) = ((a₀ : ℚ) : _) :=
      (congrArg Units.val (IdeleGroup.component_unitEmbedding (Place.comap ℚ (.inr w)) a₀)).trans
        ((Units.coe_map _ a₀).trans (eq_ratCast (algebraMap ℚ _) _))
    rw [hy, map_ratCast] at h3
    exact_mod_cast h3

end IsGlobalField.Place

open IsGlobalField in
/-- **The reciprocity law for a cyclic `ℚ(ζ_{ℓ^s})`, for classes with trivial invariants at `ℓ` and
`∞`** (Step 2 of the route of gcft-267): `γ = ā ∪ δχ` (periodicity), the vanishing invariants at `∞`
and `ℓ` give `a > 0` and `a ∈ N(ℚ_ℓ(ζ_{ℓ^s})ˣ)`, i.e. `a = ℓ^j n/d` with `n ≡ d mod ℓ^s`
(`thm:cyclotomic-norm-group`), so `(a, M/ℚ) = σ_n σ_d⁻¹ = 1` and `inv(γ) = χ((a, M/ℚ)) = 0`. (NSW
(8.1.15) proof, case `k = ℚ`; deviation: the ramified local symbol at `ℓ` is never evaluated.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.inv_eq_zero_of_isCyclotomicExtension {ℓ s : ℕ} [hℓp : Fact ℓ.Prime] (hs : 2 < ℓ ^ s)
    (M : Type) [Field M] [NumberField M] [IsCyclotomicExtension {ℓ ^ s} ℚ M] [IsGalois ℚ M]
    [IsCyclic Gal(M/ℚ)] (𝔭 : HeightOneSpectrum ℤ) (h𝔭 : (ℓ : ℤ) ∈ 𝔭.asIdeal) (v₀ : Place ℚ)
    (hv₀ : v₀ = .inl (𝔭.toFinitePlace ℚ)) (vinf : Place ℚ) (hvinf : ¬ vinf.IsFinite)
    (γ : groupCohomology (Rep.ofAlgebraAutOnUnits ℚ M) 2)
    (h₀ : (Place.inv v₀ (Place.over M v₀) ((IdeleGroup.localComponent ℚ M v₀ (Place.over M v₀)).hom
      (((groupCohomology.functor ℤ Gal(M/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ M).f).hom
        γ)) : QModZ) = 0)
    (hinf : (Place.inv vinf (Place.over M vinf) ((IdeleGroup.localComponent ℚ M vinf
      (Place.over M vinf)).hom (((groupCohomology.functor ℤ Gal(M/ℚ) 2).map
        (IdeleClassGroup.shortComplex ℚ M).f).hom γ)) : QModZ) = 0) :
    (IdeleGroup.inv ℚ M (((groupCohomology.functor ℤ Gal(M/ℚ) 2).map
      (IdeleClassGroup.shortComplex ℚ M).f).hom γ) : QModZ) = 0 := by
  have : NeZero (ℓ ^ s) := ⟨pow_ne_zero _ hℓp.out.ne_zero⟩
  have : IsMulCommutative Gal(M/ℚ) := ⟨⟨fun a b ↦
    (IsCyclotomicExtension.Rat.galEquivZMod (ℓ ^ s) M).injective (by
      rw [map_mul, map_mul, mul_comm])⟩⟩
  have : NumberField.IsTotallyComplex M := IsCyclotomicExtension.Rat.isTotallyComplex M hs
  -- periodicity: `γ = a ∪ δχ` with `χ` faithful and `a ∈ ℚˣ`
  obtain ⟨χ, hχ, hper⟩ := groupCohomology.exists_forall_eq_map_intHomOfInvariant_of_isCyclic
    Gal(M/ℚ)
  obtain ⟨a, rfl⟩ := hper _ γ
  obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
    ((Additive.toMul (a : Rep.ofAlgebraAutOnUnits ℚ M) : Mˣ) : M)).2 fun σ ↦
      congrArg (fun u : Additive Mˣ ↦ ((Additive.toMul u : Mˣ) : M)) (a.property σ)
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hb
    exact (Additive.toMul (a : Rep.ofAlgebraAutOnUnits ℚ M)).ne_zero hb.symm
  set a₀ := Units.mk0 b hb0
  have ha : (a : Rep.ofAlgebraAutOnUnits ℚ M) =
      Additive.ofMul (Units.map (algebraMap ℚ M : ℚ →* M) a₀) :=
    Additive.toMul.injective (Units.ext hb.symm)
  -- the local symbols of `a₀` at `ℓ` and at `∞` are trivial
  have hs₀ (w : Place M) [hw : w.LiesOver v₀] :
      Place.localSymbol v₀ w (IdeleGroup.component ℚ v₀ (IdeleGroup.unitEmbedding ℚ a₀)) = 1 :=
    localSymbol_eq_one_of_inv_eq_zero χ hχ a₀ a ha v₀ w h₀
  have hsinf (w : Place M) [w.LiesOver vinf] :
      Place.localSymbol vinf w (IdeleGroup.component ℚ vinf (IdeleGroup.unitEmbedding ℚ a₀)) = 1 :=
    localSymbol_eq_one_of_inv_eq_zero χ hχ a₀ a ha vinf w hinf
  -- so `a₀ > 0`, `a₀ = ℓ ^ j n / d`
  have hpos := Place.pos_of_localSymbol_eq_one vinf hvinf (Place.over M vinf) a₀ (hsinf _)
  obtain ⟨j, n, d, hn, hd, hn0, hd0, hdecomp⟩ := Rat.exists_eq_zpow_mul_div hℓp.out a₀ hpos
  -- the local norm condition at a place over `ℓ`: `n ≡ d mod ℓ ^ s`
  have hdvd : (ℓ : ℤ) ^ s ∣ (n : ℤ) - d := by
    obtain ⟨u, hu⟩ := FinitePlace.exists_comap_eq (L := M) (𝔭.toFinitePlace ℚ)
    have hv : v₀ = Place.comap ℚ (Sum.inl u : Place M) := by rw [hv₀, ← hu]; rfl
    subst hv
    have h1 := (Place.localSymbol_eq_one_iff_mem_range_norm (Place.comap ℚ (Sum.inl u : Place M))
      rfl (Sum.inl u) (h := Place.liesOver_comap _) _).1
      (hs₀ (Sum.inl u) (hw := Place.liesOver_comap _))
    rw [hdecomp] at h1
    exact IsCyclotomicExtension.Rat.dvd_sub_of_mem_range_norm 𝔭 h𝔭 (u.comap ℚ) hu u j n d hn hd
      (by exact_mod_cast hℓp.out.ne_zero) hn0 hd0 h1
  -- the idèlic symbol of `a₀`: `σ_n σ_d⁻¹ = 1`
  have hσ : ZMod.unitOfCoprime n (Nat.Coprime.pow_right s hn) =
      ZMod.unitOfCoprime d (Nat.Coprime.pow_right s hd) := by
    refine Units.ext ?_
    rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
    have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub (n : ℤ) (d : ℤ) (ℓ ^ s)).2
      (by exact_mod_cast dvd_sub_comm.1 hdvd)
    exact_mod_cast h1
  have hN : IdeleGroup.normResidueSymbol ℚ M (IdeleGroup.unitEmbedding ℚ a₀) = 1 := by
    rw [IsCyclotomicExtension.Rat.normResidueSymbol_zpow_mul_div (r := s) M 𝔭 h𝔭 v₀ hv₀ j n d hn
      hd (by exact_mod_cast hℓp.out.ne_zero) hn0 hd0 a₀ hdecomp, hσ, mul_inv_cancel, one_mul,
      hs₀ (Place.over M v₀), map_one]
  -- the global invariant
  have hg := char_normResidueSymbol_eq_inv_units a₀ a ha χ
  rw [hN, ofMul_one, map_zero] at hg
  exact (AddEquiv.map_eq_zero_iff _).1 hg.symm

namespace IsGlobalField

/-- Inflation preserves the local invariants of a global class. (NSW (8.1.10).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem inv_localComponent_galoisUnitsMap_inf (K L L' : Type) [Field K] [Field L] [Field L']
    [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L'] [IsGlobalField K]
    [IsGlobalField L] [IsGlobalField L'] [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional K L'] [IsGalois K L'] [FiniteDimensional L L']
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) (v : Place K) :
    (Place.inv v (Place.over L' v) ((IdeleGroup.localComponent K L' v (Place.over L' v)).hom
        (((groupCohomology.functor ℤ Gal(L'/K) 2).map (IdeleClassGroup.shortComplex K L').f).hom
          ((groupCohomology.galoisUnitsMap K K L L' 2).hom x))) : QModZ) =
      Place.inv v (Place.over L v) ((IdeleGroup.localComponent K L v (Place.over L v)).hom
        (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom
          x)) := by
  rw [← IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_galoisMap_apply K K L L' 2
    x]
  exact IdeleGroup.inv_localComponent_inf K L v _

/-- Inflation preserves the idèlic invariant of a global class. (NSW (8.1.10).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem inv_galoisUnitsMap_inf (K L L' : Type) [Field K] [Field L] [Field L']
    [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L'] [IsGlobalField K]
    [IsGlobalField L] [IsGlobalField L'] [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional K L'] [IsGalois K L'] [FiniteDimensional L L']
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    (IdeleGroup.inv K L' (((groupCohomology.functor ℤ Gal(L'/K) 2).map
        (IdeleClassGroup.shortComplex K L').f).hom
          ((groupCohomology.galoisUnitsMap K K L L' 2).hom x)) : QModZ) =
      IdeleGroup.inv K L (((groupCohomology.functor ℤ Gal(L/K) 2).map
        (IdeleClassGroup.shortComplex K L).f).hom x) := by
  rw [← IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_galoisMap_apply K K L L' 2
    x]
  exact IdeleGroup.inv_inf K L _

/-- Restriction multiplies the local invariants of a global class by the local degrees. (NSW
(8.1.10).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem inv_localComponent_galoisUnitsMap_res (K K' L : Type) [Field K] [Field K'] [Field L]
    [Algebra K K'] [Algebra K' L] [Algebra K L] [IsScalarTower K K' L] [IsGlobalField K]
    [IsGlobalField K'] [IsGlobalField L] [FiniteDimensional K K'] [FiniteDimensional K L]
    [IsGalois K L] [FiniteDimensional K' L] [IsGalois K' L]
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) (v' : Place K') :
    (Place.inv v' (Place.over L v') ((IdeleGroup.localComponent K' L v' (Place.over L v')).hom
        (((groupCohomology.functor ℤ Gal(L/K') 2).map (IdeleClassGroup.shortComplex K' L).f).hom
          ((groupCohomology.galoisUnitsMap K K' L L 2).hom x))) : QModZ) =
      v'.localDegree K • (Place.inv (v'.comap K) (Place.over L (v'.comap K))
        ((IdeleGroup.localComponent K L (v'.comap K) (Place.over L (v'.comap K))).hom
          (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom
            x)) : QModZ) := by
  rw [← IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_galoisMap_apply K K' L L 2
    x]
  exact IdeleGroup.inv_localComponent_res K L v' _

end IsGlobalField

namespace IsGlobalField

/-- A class of `Br(L|K)` whose restriction to `M` has trivial local invariants comes from
`Br(M|K)`: the restriction vanishes by the Hasse principle, and degree-two inflation-restriction
for units (local-cft's `groupCohomology.range_galoisUnitsMap_two_eq_ker`). (NSW (8.1.14)(i).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem exists_galoisUnitsMap_eq_of_smul_inv_eq_zero (K M L : Type) [Field K] [Field M]
    [Field L] [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L] [IsGlobalField K]
    [IsGlobalField M] [IsGlobalField L] [FiniteDimensional K M] [IsGalois K M]
    [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional M L] [IsGalois M L]
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2)
    (h : ∀ v' : Place M, v'.localDegree K • (Place.inv (v'.comap K) (Place.over L (v'.comap K))
      ((IdeleGroup.localComponent K L (v'.comap K) (Place.over L (v'.comap K))).hom
        (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom
          x)) : QModZ) = 0) :
    ∃ y : groupCohomology (Rep.ofAlgebraAutOnUnits K M) 2,
      (groupCohomology.galoisUnitsMap K K M L 2).hom y = x := by
  have hres : (groupCohomology.galoisUnitsMap K M L L 2).hom x = 0 :=
    eq_zero_of_forall_inv_localComponent_eq_zero M L _ fun v' ↦
      (inv_localComponent_galoisUnitsMap_res K M L x v').trans (h v')
  have hmem : x ∈ LinearMap.ker (groupCohomology.galoisUnitsMap K M L L 2).hom := hres
  rw [← groupCohomology.range_galoisUnitsMap_two_eq_ker K M L] at hmem
  exact hmem

end IsGlobalField

namespace IsGlobalField

/-- An `ℓ`-primary local invariant at an infinite place vanishes for `ℓ` odd: it is also
`2`-torsion. (NSW (8.1.15) proof.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem inv_localComponent_eq_zero_of_not_isFinite {K L : Type} [Field K] [Field L]
    [Algebra K L] [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L] {ℓ e : ℕ}
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (c : groupCohomology (IdeleGroup.galRep K L) 2) (v : Place K)
    (hv : ¬ v.IsFinite)
    (htor : ℓ ^ e • (Place.inv v (Place.over L v)
      ((IdeleGroup.localComponent K L v (Place.over L v)).hom c) : QModZ) = 0) :
    (Place.inv v (Place.over L v) ((IdeleGroup.localComponent K L v (Place.over L v)).hom c) :
      QModZ) = 0 := by
  have hw : Place.over L v ∈ infinitePlaces L := by
    have h := (Place.liesOver_over (L := L) v).comap_eq
    rcases hov : Place.over L v with w | w
    · rw [hov] at h
      exact (hv (h ▸ (show (Place.comap K (Sum.inl w : Place L)).isLeft = true from rfl))).elim
    · exact ⟨w, rfl⟩
  have hle := Place.finrank_completion_le_two_of_mem_infinitePlaces v (Place.over L v) hw
  have hpos : 0 < Module.finrank v.completion (Place.over L v).completion := Module.finrank_pos
  have h2 (n : ℕ) (h1 : n ≤ 2) (h0 : 0 < n) : n ∣ 2 := by
    interval_cases n <;> norm_num
  have hdvd := h2 _ hle hpos
  have key {n : ℕ} (x : cyclicTarget n) (hn : n ∣ 2) (hx : ℓ ^ e • (x : QModZ) = 0) :
      (x : QModZ) = 0 := by
    obtain ⟨c, hc⟩ := hn
    refine ClassFieldTheory.eq_zero_of_nsmul_eq_zero_of_coprime (Nat.Coprime.pow_right e
      ((Nat.coprime_primes Nat.prime_two hℓ).2 hℓ2.symm)) ?_ hx
    rw [hc, mul_nsmul, ClassFieldTheory.nsmul_eq_zero_of_mem_cyclicTarget x.property, smul_zero]
  exact key _ hdvd htor

end IsGlobalField

namespace IsGlobalField

/-- Descent of a class to a subfield `M` of a common extension, with the same local and global
invariants, when the local degrees of `M` kill its invariants. (NSW (8.1.14)(i), (8.1.10).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem exists_inv_eq_of_smul_inv_eq_zero (K N M N' : Type) [Field K] [Field N] [Field M]
    [Field N'] [Algebra K N] [Algebra K M] [Algebra K N'] [Algebra N N'] [Algebra M N']
    [IsScalarTower K N N'] [IsScalarTower K M N'] [IsGlobalField K] [IsGlobalField N]
    [IsGlobalField M] [IsGlobalField N'] [FiniteDimensional K N] [IsGalois K N]
    [FiniteDimensional K M] [IsGalois K M] [FiniteDimensional K N'] [IsGalois K N']
    [FiniteDimensional N N'] [FiniteDimensional M N'] [IsGalois M N']
    (α : groupCohomology (Rep.ofAlgebraAutOnUnits K N) 2)
    (hdeg : ∀ u : Place M, u.localDegree K • (Place.inv (u.comap K) (Place.over N (u.comap K))
      ((IdeleGroup.localComponent K N (u.comap K) (Place.over N (u.comap K))).hom
        (((groupCohomology.functor ℤ Gal(N/K) 2).map (IdeleClassGroup.shortComplex K N).f).hom
          α)) : QModZ) = 0) :
    ∃ γ : groupCohomology (Rep.ofAlgebraAutOnUnits K M) 2,
      (∀ v : Place K, (Place.inv v (Place.over M v) ((IdeleGroup.localComponent K M v
        (Place.over M v)).hom (((groupCohomology.functor ℤ Gal(M/K) 2).map
          (IdeleClassGroup.shortComplex K M).f).hom γ)) : QModZ) =
        Place.inv v (Place.over N v) ((IdeleGroup.localComponent K N v (Place.over N v)).hom
          (((groupCohomology.functor ℤ Gal(N/K) 2).map (IdeleClassGroup.shortComplex K N).f).hom
            α))) ∧
      (IdeleGroup.inv K M (((groupCohomology.functor ℤ Gal(M/K) 2).map
        (IdeleClassGroup.shortComplex K M).f).hom γ) : QModZ) =
        IdeleGroup.inv K N (((groupCohomology.functor ℤ Gal(N/K) 2).map
          (IdeleClassGroup.shortComplex K N).f).hom α) := by
  obtain ⟨γ, hγ⟩ := exists_galoisUnitsMap_eq_of_smul_inv_eq_zero K M N'
    ((groupCohomology.galoisUnitsMap K K N N' 2).hom α) fun u ↦ by
      rw [inv_localComponent_galoisUnitsMap_inf K N N' α (u.comap K)]
      exact hdeg u
  refine ⟨γ, fun v ↦ ?_, ?_⟩
  · rw [← inv_localComponent_galoisUnitsMap_inf K M N' γ v, hγ,
      inv_localComponent_galoisUnitsMap_inf K N N' α v]
  · rw [← inv_galoisUnitsMap_inf K M N' γ, hγ, inv_galoisUnitsMap_inf K N N' α]

end IsGlobalField

/-- A compositum of a finite Galois `L / ℚ` with a cyclotomic field `ℚ(ζ_m)`, as abstract fields
(intermediate fields of `ℚˢᵉᵖ`). (Not in NSW; bookkeeping.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.exists_isCyclotomicExtension_compositum (L : Type) [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] (m : ℕ) [NeZero m] :
    ∃ (M N : Type) (_ : Field M) (_ : Field N) (_ : Algebra ℚ M) (_ : Algebra ℚ N)
      (_ : Algebra L N) (_ : Algebra M N) (_ : IsScalarTower ℚ L N) (_ : IsScalarTower ℚ M N)
      (_ : FiniteDimensional ℚ N) (_ : IsGalois ℚ N), IsCyclotomicExtension {m} ℚ M := by
  let ι : L →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure ℚ) m
  let e : L ≃ₐ[ℚ] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have : IsGalois ℚ ι.fieldRange := IsGalois.of_algEquiv e
  have : FiniteDimensional ℚ ι.fieldRange := e.toLinearEquiv.finiteDimensional
  have : IsCyclotomicExtension {m} ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    IsCyclotomicExtension.finiteDimensional {m} ℚ _
  have : IsGalois ℚ (IntermediateField.adjoin ℚ {ζ}) := IsCyclotomicExtension.isGalois {m} ℚ _
  let N := ι.fieldRange ⊔ IntermediateField.adjoin ℚ {ζ}
  let iL : Algebra L N := ((IntermediateField.inclusion le_sup_left).toRingHom.comp
    e.toRingHom).toAlgebra
  let iM : Algebra (IntermediateField.adjoin ℚ {ζ}) N :=
    (IntermediateField.inclusion le_sup_right).toAlgebra
  exact ⟨IntermediateField.adjoin ℚ {ζ}, N, inferInstance, inferInstance, inferInstance,
    inferInstance, iL, iM, .of_algebraMap_eq fun x ↦ Subtype.ext (ι.commutes x).symm,
    .of_algebraMap_eq fun _ ↦ rfl, IntermediateField.finiteDimensional_sup _ _, inferInstance,
    inferInstance⟩

open IsGlobalField in
/-- A uniform bound `#κ(v) ^ ℓ ^ e ≤ ℓ ^ (k + 1)`, `k ≥ e + 1`, at the finite places of a finite
set. (Not in NSW; bookkeeping for `NumberField.pow_dvd_localDegree_of_isPrimitiveRoot`.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.exists_card_pow_le (S : Set (Place ℚ)) (hS : S.Finite) (ℓ e : ℕ) (hℓ : 1 < ℓ) :
    ∃ k : ℕ, e + 1 ≤ k ∧ ∀ v : IsGlobalField.FinitePlace ℚ, Sum.inl v ∈ S →
      Nat.card (IsLocalRing.ResidueField v.val) ^ ℓ ^ e ≤ ℓ ^ (k + 1) := by
  classical
  let g : Place ℚ → ℕ := Sum.elim (fun v : IsGlobalField.FinitePlace ℚ ↦
    Nat.card (IsLocalRing.ResidueField v.val) ^ ℓ ^ e) (fun _ ↦ 0)
  refine ⟨e + 1 + ∑ v ∈ hS.toFinset, g v + 2, by omega, fun v hv ↦ ?_⟩
  have h : g (Sum.inl v) ≤ ∑ v ∈ hS.toFinset, g v :=
    Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) (hS.mem_toFinset.2 hv)
  have h' : e + 1 + ∑ v ∈ hS.toFinset, g v + 2 + 1 <
      ℓ ^ (e + 1 + ∑ v ∈ hS.toFinset, g v + 2 + 1) := Nat.lt_pow_self hℓ
  have h'' : g (Sum.inl v) = Nat.card (IsLocalRing.ResidueField v.val) ^ ℓ ^ e := rfl
  omega

open IsGlobalField in
/-- The local degrees of `ℚ(ζ_{ℓ^{k+1}})` kill the `ℓ ^ e`-primary invariants of a class at the
places of its support, for `k` large (`NumberField.pow_dvd_localDegree_of_isPrimitiveRoot`).
(NSW (8.1.9).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.localDegree_smul_inv_eq_zero (N : Type) [Field N] [Algebra ℚ N]
    [FiniteDimensional ℚ N] [IsGalois ℚ N] {ℓ e k : ℕ} [hℓp : Fact ℓ.Prime]
    (M : Type) [Field M] [NumberField M] [IsCyclotomicExtension {ℓ ^ (k + 1)} ℚ M]
    (c : groupCohomology (IdeleGroup.galRep ℚ N) 2)
    (htor : ∀ v : Place ℚ, ℓ ^ e • (Place.inv v (Place.over N v)
      ((IdeleGroup.localComponent ℚ N v (Place.over N v)).hom c) : QModZ) = 0)
    (hinf : ∀ v : Place ℚ, ¬ v.IsFinite → (Place.inv v (Place.over N v)
      ((IdeleGroup.localComponent ℚ N v (Place.over N v)).hom c) : QModZ) = 0)
    (hk : e + 1 ≤ k)
    (hq : ∀ (v : Place ℚ) (v' : IsGlobalField.FinitePlace ℚ), v = .inl v' →
      (Place.inv v (Place.over N v) ((IdeleGroup.localComponent ℚ N v (Place.over N v)).hom c) :
        QModZ) ≠ 0 → Nat.card (IsLocalRing.ResidueField v'.val) ^ ℓ ^ e ≤ ℓ ^ (k + 1))
    (u : Place M) :
    u.localDegree ℚ • (Place.inv (u.comap ℚ) (Place.over N (u.comap ℚ))
      ((IdeleGroup.localComponent ℚ N (u.comap ℚ) (Place.over N (u.comap ℚ))).hom c) :
        QModZ) = 0 := by
  have : NeZero (ℓ ^ (k + 1)) := ⟨pow_ne_zero _ hℓp.out.ne_zero⟩
  by_cases h0 : (Place.inv (u.comap ℚ) (Place.over N (u.comap ℚ))
      ((IdeleGroup.localComponent ℚ N (u.comap ℚ) (Place.over N (u.comap ℚ))).hom c) :
        QModZ) = 0
  · rw [h0, smul_zero]
  rcases u with u | u
  · obtain ⟨d, hd⟩ := NumberField.pow_dvd_localDegree_of_isPrimitiveRoot (K := ℚ)
      (IsCyclotomicExtension.zeta_spec (ℓ ^ (k + 1)) ℚ M) u
      (by rw [Module.finrank_self]; omega) (hq _ (u.comap ℚ) rfl h0)
    rw [hd, mul_nsmul, htor, smul_zero]
  · exact (h0 (hinf _ fun h ↦ by simp [Place.IsFinite, Place.comap] at h)).elim

open IsGlobalField in
/-- **Step 2, `ℓ` odd** (route of gcft-267): an `ℓ`-primary class with no invariant at `ℓ` is split
by `ℚ(ζ_{ℓ^{k+1}})` for `k` large, descends to it, and `Rat.inv_eq_zero_of_isCyclotomicExtension`
applies. (NSW (8.1.15) proof, after its reduction to `k = ℚ`.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.inv_eq_zero_of_odd (N : Type) [Field N] [Algebra ℚ N] [IsGlobalField N]
    [FiniteDimensional ℚ N] [IsGalois ℚ N] {ℓ e : ℕ} [hℓp : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (𝔭 : HeightOneSpectrum ℤ) (h𝔭 : (ℓ : ℤ) ∈ 𝔭.asIdeal) (v₀ : Place ℚ)
    (hv₀ : v₀ = .inl (𝔭.toFinitePlace ℚ)) (α : groupCohomology (Rep.ofAlgebraAutOnUnits ℚ N) 2)
    (htor : ∀ v : Place ℚ, ℓ ^ e • (Place.inv v (Place.over N v)
      ((IdeleGroup.localComponent ℚ N v (Place.over N v)).hom
        (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ N).f).hom
          α)) : QModZ) = 0)
    (hv₀0 : (Place.inv v₀ (Place.over N v₀)
      ((IdeleGroup.localComponent ℚ N v₀ (Place.over N v₀)).hom
        (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ N).f).hom
          α)) : QModZ) = 0) :
    (IdeleGroup.inv ℚ N (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map
      (IdeleClassGroup.shortComplex ℚ N).f).hom α) : QModZ) = 0 := by
  have hinf (v : Place ℚ) (hv : ¬ v.IsFinite) := inv_localComponent_eq_zero_of_not_isFinite
    hℓp.out hℓ2 _ v hv (htor v)
  -- a bound `k` for the residue fields at the support of the invariants
  obtain ⟨k, hk, hq⟩ := Rat.exists_card_pow_le {v : Place ℚ | (Place.inv v (Place.over N v)
      ((IdeleGroup.localComponent ℚ N v (Place.over N v)).hom
        (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ N).f).hom
          α)) : QModZ) ≠ 0} ((IdeleGroup.finite_setOf_localComponent_ne_zero
    ℚ N (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ N).f).hom
      α)).subset fun v hv h ↦ hv (by rw [h, map_zero, ZeroMemClass.coe_zero])) ℓ e
    hℓp.out.one_lt
  -- `M = ℚ(ζ_{ℓ ^ (k + 1)})`, cyclic over `ℚ`, and a compositum `N'` of `N` and `M`
  have : NeZero (ℓ ^ (k + 1)) := ⟨pow_ne_zero _ hℓp.out.ne_zero⟩
  obtain ⟨M, N', _, _, iM, _, _, _, _, _, _, _, _⟩ :=
    Rat.exists_isCyclotomicExtension_compositum N (ℓ ^ (k + 1))
  obtain ⟨hcz⟩ : Nonempty (CharZero M) := ⟨charZero_of_injective_algebraMap
    (algebraMap ℚ M).injective⟩
  obtain rfl : iM = @DivisionRing.toRatAlgebra M _ hcz := Subsingleton.elim _ _
  have : FiniteDimensional ℚ M := IsCyclotomicExtension.finiteDimensional {ℓ ^ (k + 1)} ℚ M
  have : IsGalois ℚ M := IsCyclotomicExtension.isGalois {ℓ ^ (k + 1)} ℚ M
  have : NumberField M := NumberField.of_module_finite ℚ M
  have : NumberField N' := NumberField.of_module_finite ℚ N'
  have : FiniteDimensional N N' := Module.Finite.of_restrictScalars_finite ℚ N N'
  have : FiniteDimensional M N' := Module.Finite.of_restrictScalars_finite ℚ M N'
  have : IsGalois M N' := IsGalois.tower_top_of_isGalois ℚ M N'
  have := ZMod.isCyclic_units_of_prime_pow ℓ hℓp.out hℓ2 (k + 1)
  have : IsCyclic Gal(M/ℚ) := isCyclic_of_injective _
    ((IsCyclotomicExtension.zeta_spec (ℓ ^ (k + 1)) ℚ M).autToPow_injective ℚ)
  -- `α` descends to `M`, with the same invariants
  obtain ⟨γ, hγloc, hγ⟩ := exists_inv_eq_of_smul_inv_eq_zero ℚ N M N' α
    (Rat.localDegree_smul_inv_eq_zero N M _ htor hinf hk fun v v' hv h ↦ hq v' (hv ▸ h))
  -- the reciprocity law for the cyclic `M`
  have hℓ3 : 2 < ℓ ^ (k + 1) := by
    have h3 : 3 ≤ ℓ := by have := hℓp.out.two_le; omega
    calc 2 < 3 := by norm_num
      _ ≤ ℓ := h3
      _ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ (k + 1) := Nat.pow_le_pow_right hℓp.out.pos (by omega)
  rw [← hγ]
  exact Rat.inv_eq_zero_of_isCyclotomicExtension hℓ3 M 𝔭 h𝔭 v₀ hv₀ (.inr Rat.infinitePlace)
    (fun h ↦ by simp [Place.IsFinite] at h) γ ((hγloc v₀).trans hv₀0)
    ((hγloc _).trans (hinf _ fun h ↦ by simp [Place.IsFinite] at h))

/-- A prime `q` modulo which the prime `ℓ` has order exactly `ℓ ^ k`, `k ≥ 1`: a prime factor of
`Φ_{ℓ^k}(ℓ)` (`q ≠ ℓ` as `Φ_{ℓ^k}(ℓ) ≡ 1 mod ℓ`). (Not in NSW; elementary.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Nat.exists_prime_orderOf_eq_pow {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℕ} (hk : 0 < k) :
    ∃ q : ℕ, q.Prime ∧ ∃ h : ℓ.Coprime q, orderOf (ZMod.unitOfCoprime ℓ h) = ℓ ^ k := by
  have h1 : 1 < ℓ ^ k := Nat.one_lt_pow hk.ne' hℓ.one_lt
  have hlt := Polynomial.sub_one_lt_natAbs_cyclotomic_eval (q := ℓ) h1 hℓ.ne_one
  have hne : ((Polynomial.cyclotomic (ℓ ^ k) ℤ).eval (ℓ : ℤ)).natAbs ≠ 1 := by
    have := hℓ.two_le
    omega
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact q.Prime := ⟨hq⟩
  -- `ℓ` is a root of `Φ_{ℓ^k}` modulo `q`
  have hroot : (Polynomial.cyclotomic (ℓ ^ k) (ZMod q)).IsRoot (ℓ : ZMod q) := by
    set z : ℤ := (Polynomial.cyclotomic (ℓ ^ k) ℤ).eval (ℓ : ℤ) with hz
    have h2 : (z : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 (Int.natCast_dvd.2 hqd)
    have h3 := Polynomial.cyclotomic.eval_apply (ℓ : ℤ) (ℓ ^ k) (Int.castRingHom (ZMod q))
    rw [eq_intCast, Int.cast_natCast] at h3
    rw [Polynomial.IsRoot.def, h3]
    exact h2
  -- `q ≠ ℓ`: `Φ_{ℓ^k}(ℓ) ≡ Φ_{ℓ^k}(0) = 1 mod ℓ`
  have hqℓ : ¬ q ∣ ℓ := by
    intro hd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hℓ).1 hd
    have h0 : (q : ZMod q) = 0 := ZMod.natCast_self q
    rw [Polynomial.IsRoot.def, h0, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.cyclotomic_coeff_zero _ h1] at hroot
    exact one_ne_zero hroot
  have hcop : ℓ.Coprime q := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqℓ))
  have : NeZero ((ℓ ^ k : ℕ) : ZMod q) := ⟨by
    rw [Nat.cast_pow, ne_eq, pow_eq_zero_iff hk.ne', ZMod.natCast_eq_zero_iff]
    exact hqℓ⟩
  have hprim := (Polynomial.isRoot_cyclotomic_iff (R := ZMod q)).1 hroot
  refine ⟨q, hq, hcop, ?_⟩
  rw [← orderOf_units, ZMod.coe_unitOfCoprime, ← hprim.eq_orderOf]

/-- A positive `b` prime to `ℓ` with `ℓ b ≡ 1 mod q`. (Not in NSW; elementary.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Nat.exists_mul_modEq_one {ℓ q : ℕ} (hℓ : ℓ.Prime) (hq : q.Prime) (h : ℓ.Coprime q) :
    ∃ b : ℕ, 0 < b ∧ ¬ ℓ ∣ b ∧ (q : ℤ) ∣ (ℓ * b : ℤ) - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  set b₀ := ((ZMod.unitOfCoprime ℓ h)⁻¹ : (ZMod q)ˣ).val.val with hb₀
  have hb₀q : ((ℓ * b₀ : ℕ) : ZMod q) = 1 := by
    rw [Nat.cast_mul, hb₀, ZMod.natCast_val, ZMod.cast_id', id, ← ZMod.coe_unitOfCoprime ℓ h,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hdvd (b : ℕ) (hb : (b : ZMod q) = b₀) : (q : ℤ) ∣ (ℓ * b : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hb, ← Nat.cast_mul, hb₀q, sub_self]
  by_cases hℓb : ℓ ∣ b₀
  · refine ⟨b₀ + q, by have := hq.pos; omega, fun hd ↦ ?_, hdvd _ (by simp)⟩
    exact (Nat.Prime.coprime_iff_not_dvd hℓ).1 h ((Nat.dvd_add_right hℓb).1 hd)
  · have hb0 : b₀ ≠ 0 := by
      rintro h0
      rw [h0, mul_zero, Nat.cast_zero] at hb₀q
      exact zero_ne_one hb₀q
    exact ⟨b₀, Nat.pos_of_ne_zero hb0, hℓb, hdvd _ rfl⟩

namespace IsCyclotomicExtension.Rat

open IsGlobalField

/-- A positive integer `A ≡ 1 mod q ^ s` is a local norm from `ℚ_q(ζ_{q^s})`
(`Padic.mem_range_norm_cyclotomic_iff`). (`thm:cyclotomic-norm-group`.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem mem_range_norm_of_dvd_sub_one {q s : ℕ} [hq : Fact q.Prime] {M : Type} [Field M]
    [NumberField M] [IsCyclotomicExtension {q ^ s} ℚ M] (𝔭 : HeightOneSpectrum ℤ)
    (h𝔭 : (q : ℤ) ∈ 𝔭.asIdeal) (v : IsGlobalField.FinitePlace ℚ) (hv : v = 𝔭.toFinitePlace ℚ)
    (w : IsGlobalField.FinitePlace M) [w.LiesOver v] (hs : s ≠ 0) (A : ℕ) (hA0 : (A : ℚ) ≠ 0)
    (hA : (q : ℤ) ^ s ∣ (A : ℤ) - 1) :
    Units.map (algebraMap ℚ v.completion : ℚ →* v.completion) (Units.mk0 (A : ℚ) hA0) ∈
      (Units.map (Algebra.norm v.completion : w.completion →* v.completion)).range := by
  subst hv
  have := IsCyclotomicExtension.completion (n := q ^ s) (𝔭.toFinitePlace ℚ) w
  set V := 𝔭.valuation ℚ
  have hval (x : ℚ) : Valued.v (algebraMap ℚ (𝔭.toFinitePlace ℚ).completion x) = V x :=
    HeightOneSpectrum.Rat.valued_algebraMap_toFinitePlace 𝔭 x
  have hVq : V (q : ℚ) = WithZero.exp (-1) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) 𝔭 (q : ℤ)
    rw [HeightOneSpectrum.intValuation_singleton 𝔭 (by exact_mod_cast hq.out.ne_zero)
      (HeightOneSpectrum.Rat.asIdeal_eq_span_of_mem 𝔭 hq.out h𝔭)] at this
    exact_mod_cast this
  have hvq : (𝔭.toFinitePlace ℚ).val.valuation (q : ℚ) < 1 := by
    rw [HeightOneSpectrum.coe_toFinitePlace,
      HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    refine ((Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one).1 ?_
    rw [hVq]
    exact WithZero.exp_lt_exp.2 (by norm_num)
  -- `A` is a unit at `q`: `q ∤ A`
  have hAq : (A : ℤ) ∉ 𝔭.asIdeal := by
    rw [HeightOneSpectrum.Rat.asIdeal_eq_span_of_mem 𝔭 hq.out h𝔭, Ideal.mem_span_singleton]
    intro hd
    have h1 : (q : ℤ) ∣ (A : ℤ) - 1 := (dvd_pow_self _ hs).trans hA
    have h2 : (q : ℤ) ∣ 1 := by
      have := dvd_sub hd h1
      rwa [sub_sub_cancel] at this
    exact hq.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h2)
  obtain ⟨h1, h2⟩ := HeightOneSpectrum.Rat.mem_toFinitePlace_of_not_mem 𝔭 hAq
  refine (Padic.mem_range_norm_cyclotomic_iff q s _ hvq w.completion _).2
    ⟨0, Units.map (algebraMap ℚ (𝔭.toFinitePlace ℚ).completion : ℚ →* _) (Units.mk0 (A : ℚ) hA0),
      ?_, ?_, by simp⟩
  · rw [Submonoid.mem_units_iff]
    refine ⟨(IsGlobalField.FinitePlace.algebraMap_mem_integers_iff _ _).2 (by simp), ?_⟩
    rw [← map_inv, Units.coe_map, MonoidHom.coe_ofClass, Units.val_inv_eq_inv_val,
      Units.val_mk0]
    exact (IsGlobalField.FinitePlace.algebraMap_mem_integers_iff _ _).2 (by simpa using h2)
  · rw [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mk0, ← map_one (algebraMap ℚ _),
      ← map_sub, ← map_natCast (algebraMap ℚ _) q, ← map_pow, hval, hval, map_pow, hVq,
      show (A : ℚ) - 1 = (((A : ℤ) - 1 : ℤ) : ℚ) by push_cast; ring]
    have h3 : 𝔭.intValuation ((A : ℤ) - 1) ≤ WithZero.exp (-(s : ℤ)) := by
      rw [HeightOneSpectrum.intValuation_le_pow_iff_dvd,
        HeightOneSpectrum.Rat.asIdeal_eq_span_of_mem 𝔭 hq.out h𝔭, Ideal.span_singleton_pow,
        Ideal.span_singleton_dvd_span_singleton_iff_dvd]
      exact hA
    rw [← HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) 𝔭 ((A : ℤ) - 1)] at h3
    rwa [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]

end IsCyclotomicExtension.Rat

namespace IsGlobalField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- The local symbol of a global unit, read in `Gal(L/K)ᵃᵇ`, does not depend on the place `w ∣ v`:
characters see it through the local invariants (`inv_localComponent_eq`). (NSW VIII §1.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem map_restrictGal_localSymbol_eq [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] (a₀ : Kˣ) (v : Place K) (w w' : Place L)
    [hw : w.LiesOver v] [hw' : w'.LiesOver v] :
    Group.Abelianization.map (Place.restrictGal v w)
        (Place.localSymbol v w (IdeleGroup.component K v (IdeleGroup.unitEmbedding K a₀))) =
      Group.Abelianization.map (Place.restrictGal v w')
        (Place.localSymbol v w' (IdeleGroup.component K v (IdeleGroup.unitEmbedding K a₀))) := by
  let a : (Rep.ofAlgebraAutOnUnits K L).ρ.invariants :=
    ⟨Additive.ofMul (Units.map (algebraMap K L : K →* L) a₀),
      fun σ ↦ Additive.toMul.injective <| Units.ext <| σ.commutes _⟩
  refine Additive.ofMul.injective (TateCohomology.eq_of_hOneQModZIsoHom_apply_eq fun χ ↦ ?_)
  rw [char_localSymbol_eq_inv_localComponent_units a₀ a rfl χ v w,
    char_localSymbol_eq_inv_localComponent_units a₀ a rfl χ v w']
  exact congrArg _ (IdeleGroup.inv_localComponent_eq v w' w _)

end IsGlobalField

namespace IsCyclotomicExtension.Rat

open IsGlobalField

/-- For `F = ℚ(ζ_q)` and a positive integer `A ≡ 1 mod q`, `(A, F/ℚ) = σ_A = 1`: the local symbol at
`q` is trivial, `A` being a local norm. (NSW (8.1.15) proof.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem normResidueSymbol_eq_one_of_dvd_sub_one {q : ℕ} [hq : Fact q.Prime] (F : Type)
    [Field F] [NumberField F] [IsCyclotomicExtension {q ^ 1} ℚ F] [IsGalois ℚ F]
    (𝔭 : HeightOneSpectrum ℤ) (h𝔭 : (q : ℤ) ∈ 𝔭.asIdeal) (A : ℕ) (hA0 : (A : ℚ) ≠ 0)
    (hA : (q : ℤ) ∣ (A : ℤ) - 1) :
    IdeleGroup.normResidueSymbol ℚ F (IdeleGroup.unitEmbedding ℚ (Units.mk0 (A : ℚ) hA0)) =
      1 := by
  have hAq : A.Coprime q := by
    refine (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hq.out).2 fun hd ↦ ?_))
    have h1 : (q : ℤ) ∣ 1 := by
      have := dvd_sub (Int.natCast_dvd_natCast.2 hd) hA
      rwa [sub_sub_cancel] at this
    exact hq.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Place ℚ, v₀ = .inl (𝔭.toFinitePlace ℚ) := ⟨_, rfl⟩
  rw [normResidueSymbol_natCast (r := 1) F 𝔭 h𝔭 v₀ hv₀ A hAq hA0]
  -- `σ_A = 1`
  have hσ : ZMod.unitOfCoprime A (Nat.Coprime.pow_right 1 hAq) = 1 := by
    refine Units.ext ?_
    rw [ZMod.coe_unitOfCoprime, Units.val_one, ← Int.cast_natCast (R := ZMod (q ^ 1)),
      ← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [pow_one] using hA
  -- the local symbol at `q` is trivial: `A` is a local norm
  obtain ⟨u, hu⟩ := FinitePlace.exists_comap_eq (L := F) (𝔭.toFinitePlace ℚ)
  have hv : v₀ = Place.comap ℚ (Sum.inl u : Place F) := by rw [hv₀, ← hu]; rfl
  subst hv
  have h1 := (Place.localSymbol_eq_one_iff_mem_range_norm (Place.comap ℚ (Sum.inl u : Place F))
    rfl (Sum.inl u) (h := Place.liesOver_comap _) _).2
    (mem_range_norm_of_dvd_sub_one 𝔭 h𝔭 (u.comap ℚ) hu u one_ne_zero A hA0
      (by simpa only [pow_one] using hA))
  rw [hσ, map_one, map_one, one_mul, map_restrictGal_localSymbol_eq _ _ _ (Sum.inl u)
    (hw' := Place.liesOver_comap _)]
  exact (congrArg _ h1).trans (map_one _)

end IsCyclotomicExtension.Rat

namespace ClassFieldTheory

/-- An element of `ℚ/ℤ` killed by `n ≠ 0` lies in `(1/n)ℤ/ℤ`. (Not in NSW; standard.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem mem_cyclicTarget_of_nsmul_eq_zero {n : ℕ} (hn : n ≠ 0) {x : QModZ}
    (hx : n • x = 0) : x ∈ cyclicTarget n := by
  induction x using QuotientAddGroup.induction_on with
  | H q =>
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at hx
  obtain ⟨k, hk⟩ := hx
  rw [cyclicTarget, AddSubgroup.mem_zmultiples_iff]
  refine ⟨k, ?_⟩
  rw [cyclicGen, qmod, qmodHom, QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_zsmul]
  congr 1
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hk
  rw [zsmul_eq_mul, hk]
  field_simp

/-- An element of order `n` of `ℚ/ℤ` generates its `n`-torsion `(1/n)ℤ/ℤ`. (Not in NSW.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem exists_zsmul_eq_of_addOrderOf_eq {t s : QModZ} {n : ℕ} (hn : n ≠ 0)
    (ht : addOrderOf t = n) (hs : n • s = 0) : ∃ c : ℤ, c • t = s := by
  have htn : t ∈ cyclicTarget n :=
    mem_cyclicTarget_of_nsmul_eq_zero hn (ht ▸ addOrderOf_nsmul_eq_zero t)
  have hle : AddSubgroup.zmultiples t ≤ cyclicTarget n :=
    (AddSubgroup.zmultiples_le_of_mem htn)
  have hcard : Nat.card (cyclicTarget n) = n :=
    (Nat.card_congr (cyclicTargetAddEquivZMod hn).toEquiv).trans (Nat.card_zmod n)
  have : Finite (cyclicTarget n) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hn)
  have heq : AddSubgroup.zmultiples t = cyclicTarget n :=
    AddSubgroup.eq_of_le_of_card_ge hle (by rw [hcard, Nat.card_zmultiples, ht])
  exact AddSubgroup.mem_zmultiples_iff.1 (heq ▸ mem_cyclicTarget_of_nsmul_eq_zero hn hs)

end ClassFieldTheory

namespace IsDedekindDomain.HeightOneSpectrum

/-- The `𝔭`-adic valuation of a prime `p ∈ 𝔭` is `exp (-1)`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.valuation_natCast_prime (𝔭 : HeightOneSpectrum ℤ) {p : ℕ} (hp : p.Prime)
    (h : (p : ℤ) ∈ 𝔭.asIdeal) : 𝔭.valuation ℚ (p : ℚ) = WithZero.exp (-1) := by
  have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) 𝔭 (p : ℤ)
  rw [HeightOneSpectrum.intValuation_singleton 𝔭 (by exact_mod_cast hp.ne_zero)
    (Rat.asIdeal_eq_span_of_mem 𝔭 hp h)] at this
  exact_mod_cast this

/-- The `𝔭`-adic valuation of an integer prime to `p ∈ 𝔭` is `1`. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.valuation_natCast_of_coprime (𝔭 : HeightOneSpectrum ℤ) {p : ℕ} (hp : p.Prime)
    (h : (p : ℤ) ∈ 𝔭.asIdeal) {m : ℕ} (hm : m.Coprime p) : 𝔭.valuation ℚ (m : ℚ) = 1 := by
  have h1 := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) 𝔭 (m : ℤ)
  have h2 : (m : ℤ) ∉ 𝔭.asIdeal := by
    rw [Rat.asIdeal_eq_span_of_mem 𝔭 hp h, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
    exact fun h ↦ (Nat.Prime.coprime_iff_not_dvd hp).1 hm.symm h
  rw [HeightOneSpectrum.intValuation_eq_one_iff.2 h2] at h1
  exact_mod_cast h1

end IsDedekindDomain.HeightOneSpectrum

open IsGlobalField in
/-- **The correction class** (Step 1 of the route of gcft-267): for `F = ℚ(ζ_q)` with `ℓ` of order
`ℓ ^ k` modulo `q` and `ℓ b ≡ 1 mod q`, the class `β = (ℓb)‾ ∪ δχ` has `∑_v inv_v(β) = 0` (all its
local symbols are Frobenius values or trivial, `normResidueSymbol_eq_one_of_dvd_sub_one`) and an
invariant `χ(σ_ℓ)` of order `ℓ ^ k` at the unramified `ℓ`. (NSW (8.1.15) proof; deviation of
gcft-267.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.exists_inv_eq_zero_addOrderOf_eq {ℓ q k : ℕ} [hℓp : Fact ℓ.Prime] [hqp : Fact q.Prime]
    (hcop : ℓ.Coprime q) (hord : orderOf (ZMod.unitOfCoprime ℓ hcop) = ℓ ^ k) (b : ℕ)
    (hb0 : 0 < b) (hℓb : ¬ ℓ ∣ b) (hqb : (q : ℤ) ∣ (ℓ * b : ℤ) - 1) (F : Type) [Field F]
    [NumberField F] [IsCyclotomicExtension {q ^ 1} ℚ F] [IsGalois ℚ F] [IsCyclic Gal(F/ℚ)]
    (𝔭 : HeightOneSpectrum ℤ) (h𝔭 : (ℓ : ℤ) ∈ 𝔭.asIdeal) (v₀ : Place ℚ)
    (hv₀ : v₀ = .inl (𝔭.toFinitePlace ℚ)) :
    ∃ y : groupCohomology (Rep.ofAlgebraAutOnUnits ℚ F) 2,
      (IdeleGroup.inv ℚ F (((groupCohomology.functor ℤ Gal(F/ℚ) 2).map
        (IdeleClassGroup.shortComplex ℚ F).f).hom y) : QModZ) = 0 ∧
      addOrderOf (Place.inv v₀ (Place.over F v₀) ((IdeleGroup.localComponent ℚ F v₀
        (Place.over F v₀)).hom (((groupCohomology.functor ℤ Gal(F/ℚ) 2).map
          (IdeleClassGroup.shortComplex ℚ F).f).hom y)) : QModZ) = ℓ ^ k := by
  have : IsMulCommutative Gal(F/ℚ) := ⟨⟨fun a b ↦
    (IsCyclotomicExtension.Rat.galEquivZMod (q ^ 1) F).injective (by
      rw [map_mul, map_mul, mul_comm])⟩⟩
  obtain ⟨χ, hχ, -⟩ := groupCohomology.exists_forall_eq_map_intHomOfInvariant_of_isCyclic
    Gal(F/ℚ)
  have hA0 : ((ℓ * b : ℕ) : ℚ) ≠ 0 := by
    have := hℓp.out.pos
    positivity
  let a : (Rep.ofAlgebraAutOnUnits ℚ F).ρ.invariants :=
    ⟨Additive.ofMul (Units.map (algebraMap ℚ F : ℚ →* F) (Units.mk0 _ hA0)),
      fun σ ↦ Additive.toMul.injective <| Units.ext <| σ.commutes _⟩
  refine ⟨(groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom
    ((TateCohomology.hTwoZIsoHOneQModZ _).inv.hom χ), ?_, ?_⟩
  · -- `∑_v inv_v = χ((ℓb, F/ℚ)) = 0`, as `ℓb ≡ 1 mod q`
    obtain ⟨𝔮, h𝔮⟩ := HeightOneSpectrum.Rat.exists_mem_of_prime hqp.out
    have hg := char_normResidueSymbol_eq_inv_units (Units.mk0 _ hA0) a rfl χ
    rw [IsCyclotomicExtension.Rat.normResidueSymbol_eq_one_of_dvd_sub_one F 𝔮 h𝔮 _ hA0
      (by push_cast; exact hqb), ofMul_one, map_zero] at hg
    exact (AddEquiv.map_eq_zero_iff _).1 hg.symm
  · -- `inv_ℓ = χ(σ_ℓ)`, the local symbol at the unramified `ℓ` being the Frobenius
    subst hv₀
    have hcop' : ℓ.Coprime (q ^ 1) := by rw [pow_one]; exact hcop
    have hloc := char_localSymbol_eq_inv_localComponent_units (Units.mk0 _ hA0) a rfl χ
      (.inl (𝔭.toFinitePlace ℚ)) (Place.over F (.inl (𝔭.toFinitePlace ℚ)))
      (hw := Place.liesOver_over _)
    rw [Place.map_restrictGal_localSymbol_cyclotomic 𝔭 ℓ h𝔭 hcop' (𝔭.toFinitePlace ℚ) rfl
      _ (h := Place.liesOver_over _)] at hloc
    -- `v_ℓ(ℓ b) = 1`
    have hord1 : (𝔭.toFinitePlace ℚ).ord (IdeleGroup.component ℚ (.inl (𝔭.toFinitePlace ℚ))
        (IdeleGroup.unitEmbedding ℚ (Units.mk0 _ hA0))) = 1 := by
      have h1 := HeightOneSpectrum.Rat.ord_toFinitePlace 𝔭 (Units.mk0 _ hA0)
      have hV : 𝔭.valuation ℚ ((ℓ * b : ℕ) : ℚ) = WithZero.exp (-1) := by
        rw [Nat.cast_mul, map_mul, HeightOneSpectrum.Rat.valuation_natCast_prime 𝔭 hℓp.out h𝔭,
          HeightOneSpectrum.Rat.valuation_natCast_of_coprime 𝔭 hℓp.out h𝔭
            ((Nat.Prime.coprime_iff_not_dvd hℓp.out).2 hℓb).symm, mul_one]
      rw [Units.val_mk0, hV, WithZero.log_exp, neg_neg] at h1
      exact h1
    rw [hord1, zpow_one] at hloc
    -- the order of `χ(σ_ℓ)` is the order `ℓ ^ k` of `ℓ` modulo `q`
    have hord' : ∀ (m : ℕ) (_ : m = q) (h : ℓ.Coprime m),
        orderOf (ZMod.unitOfCoprime ℓ h : (ZMod m)ˣ) = ℓ ^ k := by
      rintro m rfl h
      exact hord
    refine (AddEquiv.addOrderOf_eq (QuotientAddGroup.quotientAddEquivOfEq
      (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))).symm _).symm.trans
        ((congrArg addOrderOf hloc.symm).trans ?_)
    refine (addOrderOf_injective ((TateCohomology.hOneQModZIsoHom Gal(F/ℚ)).hom.hom
      χ).toAddMonoidHom hχ _).trans ?_
    rw [addOrderOf_ofMul_eq_orderOf]
    refine (MulEquiv.orderOf_eq (Group.Abelianization.equivOfIsMulCommutative (H := Gal(F/ℚ)))
      _).trans ?_
    rw [MulEquiv.orderOf_eq, hord' _ (pow_one q) hcop']

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L] [IsGlobalField K] [IsGlobalField L]
  [FiniteDimensional K L] [IsGalois K L]

/-- The local invariants are additive in the class. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem inv_localComponent_zsmul (c : ℤ) (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2)
    (v : Place K) :
    (Place.inv v (Place.over L v) ((IdeleGroup.localComponent K L v (Place.over L v)).hom
      (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom
        (c • x))) : QModZ) =
      c • (Place.inv v (Place.over L v) ((IdeleGroup.localComponent K L v (Place.over L v)).hom
        (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom
          x)) : QModZ) := by
  have key (z : groupCohomology (IdeleGroup.galRep K L) 2) :
      (Place.inv v (Place.over L v) ((IdeleGroup.localComponent K L v (Place.over L v)).hom
        (c • z)) : QModZ) = c • (Place.inv v (Place.over L v)
          ((IdeleGroup.localComponent K L v (Place.over L v)).hom z) : QModZ) := by
    rw [map_zsmul, map_zsmul, AddSubgroup.coe_zsmul]
  exact (congrArg (fun z : groupCohomology (IdeleGroup.galRep K L) 2 ↦
    (Place.inv v (Place.over L v) ((IdeleGroup.localComponent K L v (Place.over L v)).hom z) :
      QModZ)) (map_zsmul ((groupCohomology.functor ℤ Gal(L/K) 2).map
        (IdeleClassGroup.shortComplex K L).f).hom c x)).trans (key _)

/-- The idèlic invariant is additive in the class. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem inv_zsmul (c : ℤ) (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    (IdeleGroup.inv K L (((groupCohomology.functor ℤ Gal(L/K) 2).map
      (IdeleClassGroup.shortComplex K L).f).hom (c • x)) : QModZ) =
      c • (IdeleGroup.inv K L (((groupCohomology.functor ℤ Gal(L/K) 2).map
        (IdeleClassGroup.shortComplex K L).f).hom x) : QModZ) := by
  have key (z : groupCohomology (IdeleGroup.galRep K L) 2) :
      (IdeleGroup.inv K L (c • z) : QModZ) = c • (IdeleGroup.inv K L z : QModZ) := by
    rw [map_zsmul, AddSubgroup.coe_zsmul]
  exact (congrArg (fun z : groupCohomology (IdeleGroup.galRep K L) 2 ↦
    (IdeleGroup.inv K L z : QModZ)) (map_zsmul ((groupCohomology.functor ℤ Gal(L/K) 2).map
        (IdeleClassGroup.shortComplex K L).f).hom c x)).trans (key _)

/-- The local invariants are additive in the class. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem inv_localComponent_add (x y : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2)
    (v : Place K) :
    (Place.inv v (Place.over L v) ((IdeleGroup.localComponent K L v (Place.over L v)).hom
      (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom
        (x + y))) : QModZ) =
      (Place.inv v (Place.over L v) ((IdeleGroup.localComponent K L v (Place.over L v)).hom
        (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom
          x)) : QModZ) +
      (Place.inv v (Place.over L v) ((IdeleGroup.localComponent K L v (Place.over L v)).hom
        (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom
          y)) : QModZ) := by
  have key (z z' : groupCohomology (IdeleGroup.galRep K L) 2) :
      (Place.inv v (Place.over L v) ((IdeleGroup.localComponent K L v (Place.over L v)).hom
        (z + z')) : QModZ) = (Place.inv v (Place.over L v)
          ((IdeleGroup.localComponent K L v (Place.over L v)).hom z) : QModZ) +
        (Place.inv v (Place.over L v)
          ((IdeleGroup.localComponent K L v (Place.over L v)).hom z') : QModZ) := by
    rw [map_add, map_add, AddSubgroup.coe_add]
  exact (congrArg (fun z : groupCohomology (IdeleGroup.galRep K L) 2 ↦
    (Place.inv v (Place.over L v) ((IdeleGroup.localComponent K L v (Place.over L v)).hom z) :
      QModZ)) (map_add ((groupCohomology.functor ℤ Gal(L/K) 2).map
        (IdeleClassGroup.shortComplex K L).f).hom x y)).trans (key _ _)

/-- The idèlic invariant is additive in the class. (Not in NSW; bookkeeping.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem inv_add (x y : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    (IdeleGroup.inv K L (((groupCohomology.functor ℤ Gal(L/K) 2).map
      (IdeleClassGroup.shortComplex K L).f).hom (x + y)) : QModZ) =
      (IdeleGroup.inv K L (((groupCohomology.functor ℤ Gal(L/K) 2).map
        (IdeleClassGroup.shortComplex K L).f).hom x) : QModZ) +
      (IdeleGroup.inv K L (((groupCohomology.functor ℤ Gal(L/K) 2).map
        (IdeleClassGroup.shortComplex K L).f).hom y) : QModZ) := by
  have key (z z' : groupCohomology (IdeleGroup.galRep K L) 2) :
      (IdeleGroup.inv K L (z + z') : QModZ) =
        (IdeleGroup.inv K L z : QModZ) + (IdeleGroup.inv K L z' : QModZ) := by
    rw [map_add, AddSubgroup.coe_add]
  exact (congrArg (fun z : groupCohomology (IdeleGroup.galRep K L) 2 ↦
    (IdeleGroup.inv K L z : QModZ)) (map_add ((groupCohomology.functor ℤ Gal(L/K) 2).map
        (IdeleClassGroup.shortComplex K L).f).hom x y)).trans (key _ _)

omit [IsGlobalField L] in
/-- The local invariants of `H²(G, J_L)` are killed by `[L : K]` (`[L_w : K_v] ∣ [L : K]`). (NSW
VIII §1 before (8.1.10).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem finrank_nsmul_inv_localComponent (c : groupCohomology (IdeleGroup.galRep K L) 2)
    (v : Place K) :
    Module.finrank K L • (Place.inv v (Place.over L v)
      ((IdeleGroup.localComponent K L v (Place.over L v)).hom c) : QModZ) = 0 := by
  obtain ⟨d, hd⟩ := Place.finrank_completion_dvd_finrank v (Place.over L v)
  have key {n : ℕ} (x : cyclicTarget n) (m : ℕ) (hm : m = n * d) : m • (x : QModZ) = 0 := by
    rw [hm, mul_nsmul, ClassFieldTheory.nsmul_eq_zero_of_mem_cyclicTarget x.property, smul_zero]
  exact key _ _ hd

end IsGlobalField

/-- If `n • t = 0` and `m` is prime to `n`, then `t` is a multiple of `m • t` (Bézout). (Not in
NSW.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem ClassFieldTheory.exists_zsmul_natCast_zsmul_eq {t : QModZ} {m n : ℕ} (hn : n • t = 0)
    (hmn : m.Coprime n) : ∃ u : ℤ, u • ((m : ℤ) • t) = t := by
  refine ⟨m.gcdA n, ?_⟩
  have h := Nat.gcd_eq_gcd_ab m n
  rw [hmn.gcd_eq_one, Nat.cast_one] at h
  have h2 : ((n : ℤ) * m.gcdB n) • t = 0 := by
    rw [mul_comm, ← smul_smul, natCast_zsmul, hn, zsmul_zero]
  calc m.gcdA n • ((m : ℤ) • t) = (m.gcdA n * m) • t := smul_smul _ _ _
    _ = ((m : ℤ) * m.gcdA n) • t + ((n : ℤ) * m.gcdB n) • t := by rw [h2, add_zero, mul_comm]
    _ = t := by rw [← add_zsmul, ← h, one_zsmul]

open IsGlobalField in
/-- **Step 1** (route of gcft-267): an `ℓ`-primary correction class `y` of a field `F = ℚ(ζ_q)` with
`∑_v inv_v(y) = 0` whose invariant at `ℓ` generates `(1/ℓ^k)ℤ/ℤ`, with a common extension `N` of
`L` and `F`: `m' β` for the class `β` of `Rat.exists_inv_eq_zero_addOrderOf_eq`, `m'` the
prime-to-`ℓ` part of `[F : ℚ]`. (NSW (8.1.15) proof; deviation of gcft-267.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.exists_correction (L : Type) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    [IsGalois ℚ L] {ℓ k : ℕ} [hℓp : Fact ℓ.Prime] (hk : 0 < k) (𝔭 : HeightOneSpectrum ℤ)
    (h𝔭 : (ℓ : ℤ) ∈ 𝔭.asIdeal) (v₀ : Place ℚ) (hv₀ : v₀ = .inl (𝔭.toFinitePlace ℚ)) :
    ∃ (F N : Type) (_ : Field F) (_ : Field N) (_ : NumberField F) (_ : Algebra ℚ N)
      (_ : Algebra L N) (_ : Algebra F N) (_ : IsScalarTower ℚ L N) (_ : IsScalarTower ℚ F N)
      (_ : FiniteDimensional ℚ N) (_ : IsGalois ℚ N) (_ : IsGalois ℚ F)
      (y : groupCohomology (Rep.ofAlgebraAutOnUnits ℚ F) 2) (e' : ℕ),
      (IdeleGroup.inv ℚ F (((groupCohomology.functor ℤ Gal(F/ℚ) 2).map
        (IdeleClassGroup.shortComplex ℚ F).f).hom y) : QModZ) = 0 ∧
      (∀ v : Place ℚ, ℓ ^ e' • (Place.inv v (Place.over F v) ((IdeleGroup.localComponent ℚ F v
        (Place.over F v)).hom (((groupCohomology.functor ℤ Gal(F/ℚ) 2).map
          (IdeleClassGroup.shortComplex ℚ F).f).hom y)) : QModZ) = 0) ∧
      ∀ s : QModZ, ℓ ^ k • s = 0 → ∃ c : ℤ, c • (Place.inv v₀ (Place.over F v₀)
        ((IdeleGroup.localComponent ℚ F v₀ (Place.over F v₀)).hom
          (((groupCohomology.functor ℤ Gal(F/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ F).f).hom
            y)) : QModZ) = s := by
  obtain ⟨q, hq, hcop, hord⟩ := Nat.exists_prime_orderOf_eq_pow hℓp.out hk
  have hqp : Fact q.Prime := ⟨hq⟩
  obtain ⟨b, hb0, hℓb, hqb⟩ := Nat.exists_mul_modEq_one hℓp.out hq hcop
  have : NeZero (q ^ 1) := ⟨pow_ne_zero _ hq.ne_zero⟩
  obtain ⟨F, N, _, _, iF, _, _, _, _, _, _, _, _⟩ :=
    Rat.exists_isCyclotomicExtension_compositum L (q ^ 1)
  obtain ⟨hcz⟩ : Nonempty (CharZero F) := ⟨charZero_of_injective_algebraMap
    (algebraMap ℚ F).injective⟩
  obtain rfl : iF = @DivisionRing.toRatAlgebra F _ hcz := Subsingleton.elim _ _
  have : FiniteDimensional ℚ F := IsCyclotomicExtension.finiteDimensional {q ^ 1} ℚ F
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {q ^ 1} ℚ F
  have : NumberField F := NumberField.of_module_finite ℚ F
  have : IsCyclic (ZMod (q ^ 1))ˣ := by rw [pow_one]; infer_instance
  have : IsCyclic Gal(F/ℚ) := isCyclic_of_injective _
    ((IsCyclotomicExtension.zeta_spec (q ^ 1) ℚ F).autToPow_injective ℚ)
  obtain ⟨y₀, hI, hord0⟩ :=
    Rat.exists_inv_eq_zero_addOrderOf_eq hcop hord b hb0 hℓb hqb F 𝔭 h𝔭 v₀ hv₀
  -- `y = m' y₀`, `m'` the prime-to-`ℓ` part of `[F : ℚ]`
  have hd0 : Module.finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have hm' := Nat.coprime_ordCompl hℓp.out hd0
  refine ⟨F, N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ((Module.finrank ℚ F / ℓ ^ (Module.finrank ℚ F).factorization ℓ : ℕ) : ℤ) • y₀,
    (Module.finrank ℚ F).factorization ℓ, ?_, fun v ↦ ?_, fun s hs ↦ ?_⟩
  · rw [inv_zsmul, hI, zsmul_zero]
  · rw [inv_localComponent_zsmul, natCast_zsmul, smul_smul,
      Nat.ordProj_mul_ordCompl_eq_self]
    exact finrank_nsmul_inv_localComponent ℚ F _ v
  · obtain ⟨c₀, hc₀⟩ := ClassFieldTheory.exists_zsmul_eq_of_addOrderOf_eq
      (pow_ne_zero _ hℓp.out.ne_zero) hord0 hs
    obtain ⟨u, hu⟩ := ClassFieldTheory.exists_zsmul_natCast_zsmul_eq
      (hord0 ▸ addOrderOf_nsmul_eq_zero _) (hm'.symm.pow_right k)
    refine ⟨c₀ * u, ?_⟩
    rw [inv_localComponent_zsmul, mul_zsmul, hu, hc₀]

namespace IsCyclotomicExtension.Rat

open IsGlobalField

/-- A local norm `-ℓ^j n / d` from `ℚ_ℓ(ζ_{ℓ^s})` has `n ≡ -d mod ℓ^s`
(`Padic.mem_range_norm_cyclotomic_iff`, comparing valuations; the negative companion of
`dvd_sub_of_mem_range_norm`). (`thm:cyclotomic-norm-group`.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem dvd_add_of_neg_mem_range_norm {ℓ s : ℕ} [hℓ : Fact ℓ.Prime] {M : Type} [Field M]
    [NumberField M] [IsCyclotomicExtension {ℓ ^ s} ℚ M] (𝔭 : HeightOneSpectrum ℤ)
    (h𝔭 : (ℓ : ℤ) ∈ 𝔭.asIdeal) (v : IsGlobalField.FinitePlace ℚ) (hv : v = 𝔭.toFinitePlace ℚ)
    (w : IsGlobalField.FinitePlace M) [w.LiesOver v] (j : ℤ) (n d : ℕ) (hn : n.Coprime ℓ)
    (hd : d.Coprime ℓ) (hℓ0 : (ℓ : ℚ) ≠ 0) (hn0 : (n : ℚ) ≠ 0) (hd0 : (d : ℚ) ≠ 0)
    (h : Units.map (algebraMap ℚ v.completion : ℚ →* v.completion)
        (-(Units.mk0 (ℓ : ℚ) hℓ0 ^ j * Units.mk0 (n : ℚ) hn0 * (Units.mk0 (d : ℚ) hd0)⁻¹)) ∈
      (Units.map (Algebra.norm v.completion : w.completion →* v.completion)).range) :
    (ℓ : ℤ) ^ s ∣ (n : ℤ) + d := by
  subst hv
  have := IsCyclotomicExtension.completion (n := ℓ ^ s) (𝔭.toFinitePlace ℚ) w
  set V := 𝔭.valuation ℚ
  have hval (q : ℚ) : Valued.v (algebraMap ℚ (𝔭.toFinitePlace ℚ).completion q) = V q :=
    HeightOneSpectrum.Rat.valued_algebraMap_toFinitePlace 𝔭 q
  have hVℓ : V (ℓ : ℚ) = WithZero.exp (-1) :=
    HeightOneSpectrum.Rat.valuation_natCast_prime 𝔭 hℓ.out h𝔭
  have hVnat (m : ℕ) (hm : m.Coprime ℓ) : V (m : ℚ) = 1 :=
    HeightOneSpectrum.Rat.valuation_natCast_of_coprime 𝔭 hℓ.out h𝔭 hm
  have hvℓ : (𝔭.toFinitePlace ℚ).val.valuation (ℓ : ℚ) < 1 := by
    rw [HeightOneSpectrum.coe_toFinitePlace,
      HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    refine ((Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one).1 ?_
    rw [hVℓ]
    exact WithZero.exp_lt_exp.2 (by norm_num)
  obtain ⟨k, u, hu, hu1, hx⟩ :=
    (Padic.mem_range_norm_cyclotomic_iff ℓ s _ hvℓ w.completion _).1 h
  -- `x = -ℓ^j (n/d)` in `K_v`
  have hx' : algebraMap ℚ (𝔭.toFinitePlace ℚ).completion (-((ℓ : ℚ) ^ j * n * (d : ℚ)⁻¹)) =
      (algebraMap ℚ (𝔭.toFinitePlace ℚ).completion ℓ) ^ k * u := by
    have e : ((Units.map (algebraMap ℚ (𝔭.toFinitePlace ℚ).completion : ℚ →* _)
        (-(Units.mk0 (ℓ : ℚ) hℓ0 ^ j * Units.mk0 (n : ℚ) hn0 * (Units.mk0 (d : ℚ) hd0)⁻¹)) :
          (𝔭.toFinitePlace ℚ).completionˣ) : (𝔭.toFinitePlace ℚ).completion) =
        algebraMap ℚ (𝔭.toFinitePlace ℚ).completion (-((ℓ : ℚ) ^ j * n * (d : ℚ)⁻¹)) := by
      simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_neg, Units.val_mul,
        Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_inv_eq_inv_val]
    rw [← e, hx, map_natCast]
  have hu0 : Valued.v (u : (𝔭.toFinitePlace ℚ).completion) = 1 :=
    (𝔭.toFinitePlace ℚ).valued_eq_one_of_mem_integers u
      ((Submonoid.mem_units_iff _ _).1 hu).1 ((Submonoid.mem_units_iff _ _).1 hu).2
  -- `k = j`, comparing valuations
  have hkj : k = j := by
    have e1 : Valued.v (algebraMap ℚ (𝔭.toFinitePlace ℚ).completion
        (-((ℓ : ℚ) ^ j * n * (d : ℚ)⁻¹))) = WithZero.exp (j • (-1 : ℤ)) := by
      rw [hval, Valuation.map_neg, map_mul, map_mul, map_zpow₀, map_inv₀, hVℓ, hVnat n hn,
        hVnat d hd, inv_one, mul_one, mul_one, WithZero.exp_zsmul]
    have e2 : Valued.v ((algebraMap ℚ (𝔭.toFinitePlace ℚ).completion ℓ) ^ k *
        (u : (𝔭.toFinitePlace ℚ).completion)) = WithZero.exp (k • (-1 : ℤ)) := by
      rw [map_mul, map_zpow₀, hu0, mul_one, hval, hVℓ, WithZero.exp_zsmul]
    have := WithZero.exp_injective (e1.symm.trans ((congrArg Valued.v hx').trans e2))
    simp only [smul_neg, zsmul_eq_mul, mul_one, neg_inj] at this
    exact this.symm
  subst hkj
  -- `u = -n/d`
  have hu' : (u : (𝔭.toFinitePlace ℚ).completion) =
      algebraMap ℚ (𝔭.toFinitePlace ℚ).completion (-((n : ℚ) * (d : ℚ)⁻¹)) := by
    have hℓk : (algebraMap ℚ (𝔭.toFinitePlace ℚ).completion ℓ) ^ k ≠ 0 :=
      zpow_ne_zero _ ((map_ne_zero _).2 hℓ0)
    refine mul_left_cancel₀ hℓk (hx'.symm.trans ?_)
    simp only [map_neg, map_mul, map_zpow₀, mul_assoc, mul_neg]
  -- `v(-n/d - 1) ≤ v(ℓ^s)`, i.e. `ℓ^s ∣ n + d`
  rw [hu', ← map_one (algebraMap ℚ _), ← map_sub, ← map_natCast (algebraMap ℚ _) ℓ, ← map_pow,
    hval, hval] at hu1
  have hnd : -((n : ℚ) * (d : ℚ)⁻¹) - 1 = (((-((n : ℤ) + d)) : ℤ) : ℚ) * (d : ℚ)⁻¹ := by
    push_cast
    field_simp
    ring
  rw [hnd, map_mul, map_inv₀, hVnat d hd, inv_one, mul_one, map_pow, hVℓ] at hu1
  have h3 : 𝔭.intValuation (-((n : ℤ) + d)) ≤ WithZero.exp (-(s : ℤ)) := by
    rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one] at hu1
    rwa [← HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) 𝔭 (-((n : ℤ) + d))]
  have h2 := (HeightOneSpectrum.intValuation_le_pow_iff_dvd 𝔭 _ s).1 h3
  rw [HeightOneSpectrum.Rat.asIdeal_eq_span_of_mem 𝔭 hℓ.out h𝔭, Ideal.span_singleton_pow,
    Ideal.span_singleton_dvd_span_singleton_iff_dvd] at h2
  exact (dvd_neg.1 h2)

end IsCyclotomicExtension.Rat


namespace IsCyclotomicExtension.Rat

open IsGlobalField

variable {ℓ₀ r : ℕ} [hℓ₀ : Fact ℓ₀.Prime] (F : Type) [Field F] [NumberField F]
  [hF : IsCyclotomicExtension {ℓ₀ ^ r} ℚ F] [IsGalois ℚ F]

include hF

/-- For `F = ℚ(ζ_{ℓ₀^r})`, the local symbol of `-1` at a finite place other than `ℓ₀` is trivial:
`-1` is a unit there and the place is unramified. (NSW (8.1.15) proof.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem map_restrictGal_localSymbol_neg_one_eq_one (𝔭₀ : HeightOneSpectrum ℤ)
    (h𝔭₀ : (ℓ₀ : ℤ) ∈ 𝔭₀.asIdeal) (v : Place ℚ) (hv : v.IsFinite)
    (hv₀ : v ≠ .inl (𝔭₀.toFinitePlace ℚ)) :
    Group.Abelianization.map (Place.restrictGal v (Place.over F v))
      (Place.localSymbol v (Place.over F v) (IdeleGroup.component ℚ v
        (IdeleGroup.unitEmbedding ℚ (-1)))) = 1 := by
  rcases v with v | v
  · obtain ⟨𝔮, rfl⟩ := HeightOneSpectrum.exists_toFinitePlace_eq (R := ℤ) v (fun r ↦ by simp)
    obtain ⟨p', hp', h𝔮⟩ := HeightOneSpectrum.Rat.exists_prime_mem 𝔮
    have hp'ℓ : ¬ p' ∣ ℓ₀ ^ r := by
      intro hd
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp' hℓ₀.out).1 (hp'.dvd_of_dvd_pow hd)
      exact hv₀ (congrArg _ (congrArg _ (HeightOneSpectrum.Rat.eq_of_mem 𝔮 𝔭₀ hp' h𝔮 h𝔭₀)))
    have := Fact.mk hp'
    have hunr := isUnramifiedIn_toFinitePlace F 𝔮 p' h𝔮 hp'ℓ
    rw [Place.localSymbol_eq_one_of_mem _ hunr _ (h := Place.liesOver_over _) _ (by simp)
      (by simp), map_one]
  · exact absurd hv (by simp [Place.IsFinite])

/-- For `F = ℚ(ζ_{ℓ₀^r})`, `ℓ₀ ^ r > 2`, the local symbol of `-1` at the place `ℓ₀` is
nontrivial: `-1` is not a local norm, as `ℓ₀ ^ r ∤ 2` (`dvd_add_of_neg_mem_range_norm`). (NSW
(8.1.15) proof; `thm:cyclotomic-norm-group`.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem map_restrictGal_localSymbol_neg_one_ne_one (hr : 2 < ℓ₀ ^ r) (𝔭₀ : HeightOneSpectrum ℤ)
    (h𝔭₀ : (ℓ₀ : ℤ) ∈ 𝔭₀.asIdeal) (v₀ : Place ℚ) (hv₀ : v₀ = .inl (𝔭₀.toFinitePlace ℚ))
    (w : Place F) [w.LiesOver v₀] :
    Group.Abelianization.map (Place.restrictGal v₀ w)
      (Place.localSymbol v₀ w (IdeleGroup.component ℚ v₀ (IdeleGroup.unitEmbedding ℚ (-1)))) ≠
        1 := by
  have : NeZero (ℓ₀ ^ r) := ⟨pow_ne_zero _ hℓ₀.out.ne_zero⟩
  have : IsMulCommutative Gal(F/ℚ) := ⟨⟨fun a b ↦
    (galEquivZMod (ℓ₀ ^ r) F).injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  intro h1
  obtain ⟨u, hu⟩ := FinitePlace.exists_comap_eq (L := F) (𝔭₀.toFinitePlace ℚ)
  have hv : v₀ = Place.comap ℚ (Sum.inl u : Place F) := by rw [hv₀, ← hu]; rfl
  subst hv
  have h2 := (map_restrictGal_localSymbol_eq (-1) _ w (Sum.inl u)
    (hw' := Place.liesOver_comap _)).symm.trans h1
  have h3 := Group.Abelianization.map_injective_of_injective _
    (Place.restrictGal_injective (h := Place.liesOver_comap _) _ (Sum.inl u))
    (h2.trans (map_one _).symm)
  have h4 := (Place.localSymbol_eq_one_iff_mem_range_norm (Place.comap ℚ (Sum.inl u : Place F))
    rfl (Sum.inl u) (h := Place.liesOver_comap _) _).1 h3
  have hℓ0 : (ℓ₀ : ℚ) ≠ 0 := by exact_mod_cast hℓ₀.out.ne_zero
  have e : -(Units.mk0 (ℓ₀ : ℚ) hℓ0 ^ (0 : ℤ) * Units.mk0 ((1 : ℕ) : ℚ) one_ne_zero *
      (Units.mk0 ((1 : ℕ) : ℚ) one_ne_zero)⁻¹) = (-1 : ℚˣ) := Units.ext (by simp)
  have h5 := dvd_add_of_neg_mem_range_norm (s := r) 𝔭₀ h𝔭₀ (u.comap ℚ) hu u 0 1 1
    (Nat.coprime_one_left _) (Nat.coprime_one_left _) hℓ0 one_ne_zero one_ne_zero
    (by rw [e]; exact h4)
  have h6 : ((ℓ₀ ^ r : ℕ) : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) (by exact_mod_cast h5)
  omega

end IsCyclotomicExtension.Rat

open IsGlobalField in
/-- **The correction at `∞`** (Step 2 for `ℓ = 2` of the route of gcft-267): the class
`β = (-1)‾ ∪ δχ` of `F = ℚ(ζ_3)` (the quaternion algebra `(-1, -3)`) has `∑_v inv_v(β) = 0`,
local invariants killed by `2`, no invariant at `2`, and an invariant of order `2` at `∞`; with a
common extension `N` of `L` and `F`. `-1` is not a norm from `ℂ` (`Place.pos_of_localSymbol_eq_one`)
nor from `ℚ_3(ζ_3)` (`map_restrictGal_localSymbol_neg_one_ne_one`), and its other local symbols are
trivial (`map_restrictGal_localSymbol_neg_one_eq_one`), so `(-1, F/ℚ)` is the product of the two
nontrivial elements of `Gal(F/ℚ) ≅ (ℤ/3)ˣ`, i.e. `1`. (NSW (8.1.15) proof; deviation from the
sketch of gcft-267: `(-1, -3)`, ramified at `3` and `∞`, replaces the Hamilton quaternions
`(-1, -1)`, ramified at `2` and `∞`, so that the invariant at `2` stays `0`.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.exists_correction_inf (L : Type) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    [IsGalois ℚ L] (𝔭 : HeightOneSpectrum ℤ) (h𝔭 : (2 : ℤ) ∈ 𝔭.asIdeal) (v₀ : Place ℚ)
    (hv₀ : v₀ = .inl (𝔭.toFinitePlace ℚ)) (vinf : Place ℚ) (hvinf : ¬ vinf.IsFinite) :
    ∃ (F N : Type) (_ : Field F) (_ : Field N) (_ : NumberField F) (_ : Algebra ℚ N)
      (_ : Algebra L N) (_ : Algebra F N) (_ : IsScalarTower ℚ L N) (_ : IsScalarTower ℚ F N)
      (_ : FiniteDimensional ℚ N) (_ : IsGalois ℚ N) (_ : IsGalois ℚ F)
      (y : groupCohomology (Rep.ofAlgebraAutOnUnits ℚ F) 2),
      (IdeleGroup.inv ℚ F (((groupCohomology.functor ℤ Gal(F/ℚ) 2).map
        (IdeleClassGroup.shortComplex ℚ F).f).hom y) : QModZ) = 0 ∧
      (∀ v : Place ℚ, 2 • (Place.inv v (Place.over F v) ((IdeleGroup.localComponent ℚ F v
        (Place.over F v)).hom (((groupCohomology.functor ℤ Gal(F/ℚ) 2).map
          (IdeleClassGroup.shortComplex ℚ F).f).hom y)) : QModZ) = 0) ∧
      (Place.inv v₀ (Place.over F v₀) ((IdeleGroup.localComponent ℚ F v₀
        (Place.over F v₀)).hom (((groupCohomology.functor ℤ Gal(F/ℚ) 2).map
          (IdeleClassGroup.shortComplex ℚ F).f).hom y)) : QModZ) = 0 ∧
      addOrderOf (Place.inv vinf (Place.over F vinf) ((IdeleGroup.localComponent ℚ F vinf
        (Place.over F vinf)).hom (((groupCohomology.functor ℤ Gal(F/ℚ) 2).map
          (IdeleClassGroup.shortComplex ℚ F).f).hom y)) : QModZ) = 2 := by
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : NeZero (3 ^ 1) := ⟨by norm_num⟩
  obtain ⟨F, N, _, _, iF, _, _, _, _, _, _, _, _⟩ :=
    Rat.exists_isCyclotomicExtension_compositum L (3 ^ 1)
  obtain ⟨hcz⟩ : Nonempty (CharZero F) := ⟨charZero_of_injective_algebraMap
    (algebraMap ℚ F).injective⟩
  obtain rfl : iF = @DivisionRing.toRatAlgebra F _ hcz := Subsingleton.elim _ _
  have : FiniteDimensional ℚ F := IsCyclotomicExtension.finiteDimensional {3 ^ 1} ℚ F
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {3 ^ 1} ℚ F
  have : NumberField F := NumberField.of_module_finite ℚ F
  have : IsCyclic (ZMod (3 ^ 1))ˣ := ZMod.isCyclic_units_prime Nat.prime_three
  have : IsCyclic Gal(F/ℚ) := isCyclic_of_injective _
    ((IsCyclotomicExtension.zeta_spec (3 ^ 1) ℚ F).autToPow_injective ℚ)
  have : IsMulCommutative Gal(F/ℚ) := ⟨⟨fun a b ↦
    (IsCyclotomicExtension.Rat.galEquivZMod (3 ^ 1) F).injective (by
      rw [map_mul, map_mul, mul_comm])⟩⟩
  have : NumberField.IsTotallyComplex F :=
    IsCyclotomicExtension.Rat.isTotallyComplex F (by norm_num : 2 < 3 ^ 1)
  have hfin : Module.finrank ℚ F = 2 := by
    rw [IsCyclotomicExtension.Rat.finrank (3 ^ 1) F, pow_one, Nat.totient_prime Nat.prime_three]
  have hcard : Nat.card (Group.Abelianization Gal(F/ℚ)) = 2 := by
    rw [← Nat.card_congr (Group.Abelianization.equivOfIsMulCommutative (H := Gal(F/ℚ))).toEquiv,
      IsGalois.card_aut_eq_finrank, hfin]
  obtain ⟨χ, hχ, -⟩ := groupCohomology.exists_forall_eq_map_intHomOfInvariant_of_isCyclic
    Gal(F/ℚ)
  let a : (Rep.ofAlgebraAutOnUnits ℚ F).ρ.invariants :=
    ⟨Additive.ofMul (Units.map (algebraMap ℚ F : ℚ →* F) (-1)),
      fun σ ↦ Additive.toMul.injective <| Units.ext <| σ.commutes _⟩
  obtain ⟨𝔮, h𝔮⟩ := HeightOneSpectrum.Rat.exists_mem_of_prime Nat.prime_three
  obtain ⟨v₃, hv₃⟩ : ∃ v : Place ℚ, v = .inl (𝔮.toFinitePlace ℚ) := ⟨_, rfl⟩
  -- the local symbols of `-1`: nontrivial at `3` and `∞`, trivial elsewhere
  have hs3 := IsCyclotomicExtension.Rat.map_restrictGal_localSymbol_neg_one_ne_one (r := 1) F
    (by norm_num) 𝔮 h𝔮 v₃ hv₃ (Place.over F v₃)
  have hsinf : Group.Abelianization.map (Place.restrictGal vinf (Place.over F vinf))
      (Place.localSymbol vinf (Place.over F vinf) (IdeleGroup.component ℚ vinf
        (IdeleGroup.unitEmbedding ℚ (-1)))) ≠ 1 := by
    intro h1
    have h2 := Group.Abelianization.map_injective_of_injective _
      (Place.restrictGal_injective vinf (Place.over F vinf)) (h1.trans (map_one _).symm)
    have := Place.pos_of_localSymbol_eq_one vinf hvinf (Place.over F vinf) (-1) h2
    norm_num at this
  have h1s (v : Place ℚ) (hv : v ≠ v₃) (hvf : v.IsFinite) :=
    IsCyclotomicExtension.Rat.map_restrictGal_localSymbol_neg_one_eq_one (r := 1) F 𝔮 h𝔮 v hvf
      (hv₃ ▸ hv)
  -- in a group of order `2`, the product of two nontrivial elements is `1`
  have huniq := (Nat.card_eq_two_iff' (1 : Group.Abelianization Gal(F/ℚ))).1 hcard
  have hsq (x : Group.Abelianization Gal(F/ℚ)) : x * x = 1 := by
    rw [← pow_two, ← hcard]
    exact pow_card_eq_one'
  have hN : IdeleGroup.normResidueSymbol ℚ F (IdeleGroup.unitEmbedding ℚ (-1)) = 1 := by
    classical
    have hne : v₃ ≠ vinf := fun h ↦ hvinf (h ▸ hv₃ ▸ rfl)
    rw [show IdeleGroup.normResidueSymbol ℚ F (IdeleGroup.unitEmbedding ℚ (-1)) =
        ∏ᶠ v : Place ℚ, Group.Abelianization.map (Place.restrictGal v (Place.over F v))
          (Place.localSymbol v (Place.over F v) (IdeleGroup.component ℚ v
            (IdeleGroup.unitEmbedding ℚ (-1)))) from rfl,
      finprod_eq_prod_of_mulSupport_subset (s := ({v₃, vinf} : Finset (Place ℚ))) _ ?_,
      Finset.prod_pair hne, huniq.unique hs3 hsinf, hsq]
    refine Function.mulSupport_subset_iff'.2 fun v hv ↦ ?_
    have hv₁ : v ≠ v₃ := fun h ↦ hv (h ▸ Finset.mem_insert_self _ _)
    have hv₂ : v ≠ vinf := fun h ↦ hv (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    refine h1s v hv₁ ?_
    rcases v with v | v
    · rfl
    · rcases vinf with w | w
      · exact (hvinf rfl).elim
      · exact (hv₂ (congrArg Sum.inr (Subsingleton.elim v w))).elim
  refine ⟨F, N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom
      ((TateCohomology.hTwoZIsoHOneQModZ _).inv.hom χ), ?_, fun v ↦ ?_, ?_, ?_⟩
  · -- `∑_v inv_v = χ((-1, F/ℚ)) = 0`
    have hg := char_normResidueSymbol_eq_inv_units (-1) a rfl χ
    rw [hN, ofMul_one, map_zero] at hg
    exact (AddEquiv.map_eq_zero_iff _).1 hg.symm
  · -- `[F : ℚ] = 2` kills the local invariants
    have h := finrank_nsmul_inv_localComponent ℚ F (((groupCohomology.functor ℤ Gal(F/ℚ) 2).map
      (IdeleClassGroup.shortComplex ℚ F).f).hom ((groupCohomology.map (MonoidHom.id _)
        (Rep.intHomOfInvariant _ a) 2).hom ((TateCohomology.hTwoZIsoHOneQModZ _).inv.hom χ))) v
    rwa [hfin] at h
  · -- no invariant at `2`: `-1` is a unit and `2` is unramified
    have hv₀3 : v₀ ≠ v₃ := by
      rw [hv₀, hv₃]
      intro h
      obtain rfl := HeightOneSpectrum.toFinitePlace_injective ℚ (Sum.inl_injective h)
      have h1 := (HeightOneSpectrum.Rat.asIdeal_eq_span_of_mem 𝔭 Nat.prime_three h𝔮) ▸ h𝔭
      rw [Ideal.mem_span_singleton] at h1
      norm_num at h1
    have hloc := char_localSymbol_eq_inv_localComponent_units (-1) a rfl χ v₀ (Place.over F v₀)
    rw [h1s v₀ hv₀3 (by rw [hv₀]; rfl), ofMul_one, map_zero] at hloc
    exact (AddEquiv.map_eq_zero_iff _).1 hloc.symm
  · -- the invariant at `∞` is `χ` of the nontrivial local symbol, of order `2`
    have hloc := char_localSymbol_eq_inv_localComponent_units (-1) a rfl χ vinf
      (Place.over F vinf)
    refine (AddEquiv.addOrderOf_eq (QuotientAddGroup.quotientAddEquivOfEq
      (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))).symm _).symm.trans
        ((congrArg addOrderOf hloc.symm).trans ?_)
    refine (addOrderOf_injective ((TateCohomology.hOneQModZIsoHom Gal(F/ℚ)).hom.hom
      χ).toAddMonoidHom hχ _).trans ?_
    rw [addOrderOf_ofMul_eq_orderOf]
    exact orderOf_eq_prime (by rw [pow_two]; exact hsq _) hsinf


open IsGlobalField in
/-- **A class with a single local invariant** (route of gcft-267): if the local invariants of
`x ∈ H²(Gal(L/ℚ), Lˣ)` vanish away from the place above the prime `ℓ`, where it is killed by
`ℓ ^ e`, then `∑_v inv_v(x) = 0`. For a prime `q` modulo which `ℓ` has order `ℓ ^ (e + 1)`
(`Nat.exists_prime_orderOf_eq_pow`), the local degrees of `ℚ(ζ_q)` above `ℓ` are divisible by
`ℓ ^ (e + 1)` (`FinitePlace.natCast_card_residueField_pow_localDegree_eq_one`), so `x` descends to
`ℚ(ζ_q)` (`exists_inv_eq_of_smul_inv_eq_zero`), where its invariants at `q` and at `∞` vanish and
`Rat.inv_eq_zero_of_isCyclotomicExtension` applies. (NSW (8.1.15) proof; deviation of gcft-267.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.inv_eq_zero_of_forall_ne_eq_zero (L : Type) [Field L] [Algebra ℚ L] [IsGlobalField L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] {ℓ e : ℕ} [hℓp : Fact ℓ.Prime]
    (𝔭 : HeightOneSpectrum ℤ) (h𝔭 : (ℓ : ℤ) ∈ 𝔭.asIdeal) (v₀ : Place ℚ)
    (hv₀ : v₀ = .inl (𝔭.toFinitePlace ℚ)) (x : groupCohomology (Rep.ofAlgebraAutOnUnits ℚ L) 2)
    (htor : ℓ ^ e • (Place.inv v₀ (Place.over L v₀)
      ((IdeleGroup.localComponent ℚ L v₀ (Place.over L v₀)).hom
        (((groupCohomology.functor ℤ Gal(L/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ L).f).hom
          x)) : QModZ) = 0)
    (h : ∀ v : Place ℚ, v ≠ v₀ → (Place.inv v (Place.over L v)
      ((IdeleGroup.localComponent ℚ L v (Place.over L v)).hom
        (((groupCohomology.functor ℤ Gal(L/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ L).f).hom
          x)) : QModZ) = 0) :
    (IdeleGroup.inv ℚ L (((groupCohomology.functor ℤ Gal(L/ℚ) 2).map
      (IdeleClassGroup.shortComplex ℚ L).f).hom x) : QModZ) = 0 := by
  -- a prime `q` modulo which `ℓ` has order `ℓ ^ (e + 1)`; then `q > 2`
  obtain ⟨q, hq, hcop, hord⟩ := Nat.exists_prime_orderOf_eq_pow hℓp.out (k := e + 1) (by omega)
  have hqp : Fact q.Prime := ⟨hq⟩
  have hq2 : 2 < q ^ 1 := by
    have h1 := orderOf_le_card_univ (x := ZMod.unitOfCoprime ℓ hcop)
    rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hq] at h1
    have h2 : 2 ≤ ℓ ^ (e + 1) := le_trans hℓp.out.two_le (Nat.le_self_pow (by omega) ℓ)
    rw [pow_one]
    omega
  have hord' : ∀ (m : ℕ) (_ : m = q) (h : ℓ.Coprime m),
      orderOf (ZMod.unitOfCoprime ℓ h : (ZMod m)ˣ) = ℓ ^ (e + 1) := by
    rintro m rfl h
    exact hord
  obtain ⟨𝔮, h𝔮⟩ := HeightOneSpectrum.Rat.exists_mem_of_prime hq
  -- `F = ℚ(ζ_q)` and a compositum `N` of `L` and `F`
  have : NeZero (q ^ 1) := ⟨pow_ne_zero _ hq.ne_zero⟩
  obtain ⟨F, N, _, _, iF, _, _, _, _, _, _, _, _⟩ :=
    Rat.exists_isCyclotomicExtension_compositum L (q ^ 1)
  obtain ⟨hcz⟩ : Nonempty (CharZero F) := ⟨charZero_of_injective_algebraMap
    (algebraMap ℚ F).injective⟩
  obtain rfl : iF = @DivisionRing.toRatAlgebra F _ hcz := Subsingleton.elim _ _
  have : FiniteDimensional ℚ F := IsCyclotomicExtension.finiteDimensional {q ^ 1} ℚ F
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {q ^ 1} ℚ F
  have : NumberField F := NumberField.of_module_finite ℚ F
  have : IsGlobalField N := IsGlobalField.of_finiteDimensional ℚ N
  have : FiniteDimensional L N := Module.Finite.of_restrictScalars_finite ℚ L N
  have : FiniteDimensional F N := Module.Finite.of_restrictScalars_finite ℚ F N
  have : IsGalois F N := IsGalois.tower_top_of_isGalois ℚ F N
  have : IsCyclic (ZMod (q ^ 1))ˣ := by rw [pow_one]; infer_instance
  have : IsCyclic Gal(F/ℚ) := isCyclic_of_injective _
    ((IsCyclotomicExtension.zeta_spec (q ^ 1) ℚ F).autToPow_injective ℚ)
  -- `q` is a unit at the places above `ℓ`
  have hq𝔭 : ((q ^ 1 : ℕ) : ℤ) ∉ 𝔭.asIdeal := by
    rw [HeightOneSpectrum.Rat.asIdeal_eq_span_of_mem 𝔭 hℓp.out h𝔭, Ideal.mem_span_singleton,
      pow_one, Int.natCast_dvd_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hℓp.out).1 hcop
  -- `x` descends to `F`: its local degrees above `ℓ` are divisible by `ℓ ^ (e + 1)`
  obtain ⟨γ, hγloc, hγ⟩ := exists_inv_eq_of_smul_inv_eq_zero ℚ L F N x fun u ↦ by
    by_cases hu : u.comap ℚ = v₀
    · rw [hu]
      rcases u with u | u
      · have hu' : u.comap ℚ = 𝔭.toFinitePlace ℚ := Sum.inl_injective (hu.trans hv₀)
        have hinv : ((q ^ 1 : ℕ) : F)⁻¹ ∈ u.val := by
          have h1 := HeightOneSpectrum.inv_algebraMap_mem_valuationSubringAtPrime (K := ℚ) 𝔭
            hq𝔭
          rw [← HeightOneSpectrum.coe_toFinitePlace, ← hu'] at h1
          have h2 : algebraMap ℚ F ((algebraMap ℤ ℚ ((q ^ 1 : ℕ) : ℤ))⁻¹) ∈ u.val := h1
          rwa [map_inv₀, eq_intCast, map_intCast, Int.cast_natCast] at h2
        have hpow := FinitePlace.natCast_card_residueField_pow_localDegree_eq_one (K := ℚ) u
          (IsCyclotomicExtension.zeta_spec (q ^ 1) ℚ F) hinv
        rw [hu', HeightOneSpectrum.Rat.natCard_residueField_toFinitePlace 𝔭 hℓp.out h𝔭] at hpow
        have hcop' : ℓ.Coprime (q ^ 1) := by rw [pow_one]; exact hcop
        have hdvd : ℓ ^ (e + 1) ∣ Place.localDegree ℚ (Sum.inl u : Place F) := by
          rw [← hord' _ (pow_one q) hcop']
          refine orderOf_dvd_of_pow_eq_one (Units.ext ?_)
          rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
          exact hpow
        obtain ⟨c, hc⟩ := (pow_dvd_pow ℓ (Nat.le_succ e)).trans hdvd
        rw [hc, mul_nsmul, htor, smul_zero]
      · exact absurd (hu.trans hv₀) Sum.inr_ne_inl
    · rw [h _ hu, smul_zero]
  -- the reciprocity law for the cyclic `F`
  have hv𝔮 : (Sum.inl (𝔮.toFinitePlace ℚ) : Place ℚ) ≠ v₀ := by
    rw [hv₀]
    intro he
    obtain rfl := HeightOneSpectrum.toFinitePlace_injective ℚ (Sum.inl_injective he)
    exact hq𝔭 (by rw [pow_one]; exact h𝔮)
  rw [← hγ]
  exact Rat.inv_eq_zero_of_isCyclotomicExtension hq2 F 𝔮 h𝔮 _ rfl (.inr Rat.infinitePlace)
    (fun h ↦ by simp [Place.IsFinite] at h) γ ((hγloc _).trans (h _ hv𝔮))
    ((hγloc _).trans (h _ (by rw [hv₀]; exact Sum.inr_ne_inl)))


/-- **Inflation of a cup class**: for `K ⊆ M ⊆ F` with `M / K` normal, the inflation to
`Gal(F/K)` of `a ∪ y`, the image of `y ∈ H²(Gal(M/K), ℤ)` under `ℤ → Mˣ`, `m ↦ aᵐ`, is
`a ∪ inf(y)`: both are `groupCohomology.map` along the restriction `Gal(F/K) → Gal(M/K)` of the
coefficient map `m ↦ aᵐ ∈ Fˣ` (`groupCohomology.map_comp`, `groupCohomology.map_congr`). (NSW
(1.5.3) for the cup product with `H⁰`.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem groupCohomology.galoisUnitsMap_map_intHomOfInvariant (K M F : Type) [Field K] [Field M]
    [Field F] [Algebra K M] [Algebra K F] [Algebra M F] [IsScalarTower K M F] [Normal K M]
    (a : (Rep.ofAlgebraAutOnUnits K M).ρ.invariants)
    (b : (Rep.ofAlgebraAutOnUnits K F).ρ.invariants)
    (hab : (b : Rep.ofAlgebraAutOnUnits K F) = Additive.ofMul (Units.map (algebraMap M F : M →* F)
      (Additive.toMul (a : Rep.ofAlgebraAutOnUnits K M))))
    (y : groupCohomology (Rep.trivial ℤ Gal(M/K) ℤ) 2) :
    (galoisUnitsMap K K M F 2).hom ((groupCohomology.map (MonoidHom.id _)
      (Rep.intHomOfInvariant _ a) 2).hom y) =
      (groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ b) 2).hom
        ((TateCohomology.hTwoZInduced (galoisRestrictHom K K M F)).hom y) := by
  have key : groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2 ≫
      galoisUnitsMap K K M F 2 = TateCohomology.hTwoZInduced (galoisRestrictHom K K M F) ≫
        groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ b) 2 := by
    refine (groupCohomology.map_comp (MonoidHom.id _) (galoisRestrictHom K K M F) _ _ 2).symm.trans
      ((groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl) (LinearMap.ext_ring ?_) 2).trans
        (groupCohomology.map_comp (galoisRestrictHom K K M F) (MonoidHom.id _) _ _ 2))
    -- both coefficient maps send `1 ∈ ℤ` to `a ∈ Fˣ`
    change Additive.ofMul (Units.map (algebraMap M F : M →* F)
      (Additive.toMul ((1 : ℤ) • (a : Rep.ofAlgebraAutOnUnits K M)))) =
        (1 : ℤ) • (b : Rep.ofAlgebraAutOnUnits K F)
    rw [one_smul, one_smul, hab]
  exact congrArg (fun f ↦ f.hom y) key


/-- An automorphism fixing an infinite place `w` sends a root of unity `ζ` to `ζ` or `ζ⁻¹`: it is
`1` or the complex conjugation of `w` (`InfinitePlace.mem_stabilizer_mk_iff`), and `conj z = z⁻¹`
for `|z| = 1`. (Not in NSW; standard.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem NumberField.InfinitePlace.apply_eq_or_eq_inv_of_mem_stabilizer {k F : Type*} [Field k]
    [Field F] [Algebra k F] (w : InfinitePlace F) {σ : Gal(F/k)}
    (hσ : σ ∈ MulAction.stabilizer Gal(F/k) w) {ζ : F} {n : ℕ} (hn : n ≠ 0) (hζ : ζ ^ n = 1) :
    σ ζ = ζ ∨ σ ζ = ζ⁻¹ := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.mem_stabilizer_mk_iff] at hσ
  rcases hσ with rfl | hc
  · exact Or.inl rfl
  · refine Or.inr (w.embedding.injective ?_)
    rw [hc.eq, map_inv₀]
    have h1 : ‖w.embedding ζ‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) hn
    have h2 := Complex.mul_conj (w.embedding ζ)
    rw [Complex.normSq_eq_norm_sq, h1, one_pow, Complex.ofReal_one] at h2
    exact eq_inv_of_mul_eq_one_right h2

namespace IsCyclotomicExtension.Rat

open IsGlobalField

/-- If `σ ζ = ζ ^ m` for the chosen primitive `n`-th root of unity `ζ`, then `σ` corresponds to
`m ∈ (ℤ/n)ˣ`. (Not in NSW; standard.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem coe_galEquivZMod_eq_of_apply_eq_pow {n : ℕ} [NeZero n] (F : Type) [Field F]
    [NumberField F] [IsCyclotomicExtension {n} ℚ F] (σ : Gal(F/ℚ)) (m : ℕ)
    (h : σ (IsCyclotomicExtension.zeta n ℚ F) = IsCyclotomicExtension.zeta n ℚ F ^ m) :
    ((galEquivZMod n F σ : (ZMod n)ˣ) : ZMod n) = m := by
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ F
  have h1 := galEquivZMod_apply_of_pow_eq n F σ hζ.pow_eq_one
  rw [h, (hζ.isOfFinOrder (NeZero.ne _)).pow_inj_mod, ← hζ.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_val, ZMod.cast_id] at h1
  exact h1.symm

/-- The image in `Gal(ℚ(ζ_n)/ℚ)` of the local Galois group at an infinite place consists of
`σ_{±1}`: it fixes the place, so it is `1` or a complex conjugation, which inverts `ζ`
(`InfinitePlace.apply_eq_or_eq_inv_of_mem_stabilizer`). (NSW (7.2.17), VIII §1.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem galEquivZMod_restrictGal_eq_one_or_eq_neg_one {n : ℕ} [NeZero n] (F : Type) [Field F]
    [NumberField F] [IsCyclotomicExtension {n} ℚ F] [IsGalois ℚ F] (v : Place ℚ)
    (hv : ¬ v.IsFinite) (w : Place F) [h : w.LiesOver v] (τ : Gal(w.completion/v.completion)) :
    galEquivZMod n F (Place.restrictGal v w τ) = 1 ∨
      galEquivZMod n F (Place.restrictGal v w τ) = -1 := by
  obtain ⟨rfl⟩ := h
  rcases w with w | w
  · exact (hv rfl).elim
  · have hσ : Place.restrictGal (Place.comap ℚ (Sum.inr w : Place F)) (Sum.inr w)
        (h := Place.liesOver_comap _) τ ∈ MulAction.stabilizer Gal(F/ℚ) w :=
      ((NumberField.InfinitePlace.decompositionGroupMulEquivGal w).symm τ).property
    have hζ := IsCyclotomicExtension.zeta_spec n ℚ F
    rcases InfinitePlace.apply_eq_or_eq_inv_of_mem_stabilizer w hσ (NeZero.ne n)
      hζ.pow_eq_one with h1 | h1
    · refine Or.inl (Units.ext ?_)
      rw [coe_galEquivZMod_eq_of_apply_eq_pow F _ 1 (by rw [h1, pow_one]), Nat.cast_one,
        Units.val_one]
    · refine Or.inr (Units.ext ?_)
      have hinv : (IsCyclotomicExtension.zeta n ℚ F)⁻¹ =
          IsCyclotomicExtension.zeta n ℚ F ^ (n - 1) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← pow_succ', Nat.sub_add_cancel NeZero.one_le, hζ.pow_eq_one]
      rw [coe_galEquivZMod_eq_of_apply_eq_pow F _ (n - 1) (by rw [h1, hinv]),
        Nat.cast_sub NeZero.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub, Units.val_neg,
        Units.val_one]

end IsCyclotomicExtension.Rat


/-- **The real cyclic subfield of `ℚ(ζ_{2^{k+1}})`**: the fixed field `M` of `⟨σ_{-1}⟩ ≤ Gal(F/ℚ)`,
`F = ℚ(ζ_{2^{k+1}})`, is cyclic over `ℚ` (`Gal(M/ℚ) ≅ (ℤ/2^{k+1})ˣ ⧸ ⟨-1⟩`, Mathlib's
`ZMod.isCyclic_units_two_pow_quotient_neg_one`), `[F : M] ∣ 2`, and `σ ∈ Gal(F/ℚ)` restricts to the
identity of `M` iff `σ = σ_{±1}` (Galois correspondence). Packaged as an abstract type. (NSW
(8.1.15) proof: the field `ℚ(ζ_{2^r})⁺` of the blueprint sketch.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem IsCyclotomicExtension.Rat.exists_isCyclic_galoisRestrictHom_eq_one_iff (k : ℕ)
    (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {2 ^ (k + 1)} ℚ F] :
    ∃ (M : Type) (_ : Field M) (_ : Algebra ℚ M) (_ : Algebra M F) (_ : IsScalarTower ℚ M F)
      (_ : FiniteDimensional ℚ M) (_ : IsGalois ℚ M), IsCyclic Gal(M/ℚ) ∧
      Module.finrank M F ∣ 2 ∧ ∀ g : Gal(F/ℚ), groupCohomology.galoisRestrictHom ℚ ℚ M F g = 1 ↔
        (galEquivZMod (2 ^ (k + 1)) F g = 1 ∨ galEquivZMod (2 ^ (k + 1)) F g = -1) := by
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {2 ^ (k + 1)} ℚ F
  -- `f : Gal(F/ℚ) → (ℤ/2^{k+1})ˣ ⧸ ⟨-1⟩`, with cyclic target and kernel `⟨σ_{-1}⟩`
  let f : Gal(F/ℚ) →* (ZMod (2 ^ (k + 1)))ˣ ⧸ Subgroup.zpowers (-1) :=
    (QuotientGroup.mk' (Subgroup.zpowers (-1))).comp
      (galEquivZMod (2 ^ (k + 1)) F).toMonoidHom
  have hfker :
      f.ker = (Subgroup.zpowers (-1)).comap (galEquivZMod (2 ^ (k + 1)) F).toMonoidHom := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  have hker (g : Gal(F/ℚ)) : g ∈ f.ker ↔
      (galEquivZMod (2 ^ (k + 1)) F g = 1 ∨ galEquivZMod (2 ^ (k + 1)) F g = -1) := by
    rw [hfker, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨m, hm⟩
      rcases Int.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl (by rw [← hm, ← two_mul, zpow_mul]; norm_num)
      · exact Or.inr (by rw [← hm, zpow_add_one, zpow_mul]; norm_num)
    · rintro (h | h)
      · exact ⟨0, by rw [zpow_zero, h]⟩
      · exact ⟨1, by rw [zpow_one, h]⟩
  have : IsCyclic (Gal(F/ℚ) ⧸ f.ker) :=
    isCyclic_of_injective (QuotientGroup.kerLift f) (QuotientGroup.kerLift_injective f)
  refine ⟨IntermediateField.fixedField f.ker, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    isCyclic_of_surjective (IsGalois.normalAutEquivQuotient f.ker).toMonoidHom
      (IsGalois.normalAutEquivQuotient f.ker).surjective, ?_, fun g ↦ ?_⟩
  · -- `[F : M] = #⟨σ_{-1}⟩ ∣ 2`
    rw [IntermediateField.finrank_fixedField_eq_card, hfker]
    refine (Subgroup.card_comap_dvd_of_injective _ _
      (galEquivZMod (2 ^ (k + 1)) F).injective).trans ?_
    rw [Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one (by norm_num)
  · -- `g|_M = 1` iff `g` fixes `M` iff `g ∈ ker f`
    have hres : groupCohomology.galoisRestrictHom ℚ ℚ (IntermediateField.fixedField f.ker) F g =
        AlgEquiv.restrictNormalHom (IntermediateField.fixedField f.ker) g := rfl
    rw [hres, ← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker,
      IntermediateField.fixingSubgroup_fixedField, hker]

namespace IsGlobalField.Place

/-- A trivial local symbol at a finite place of `ℚ` means a local norm at any place `u` above it
(`map_restrictGal_localSymbol_eq`, `localSymbol_eq_one_iff_mem_range_norm`). (NSW (7.2.11).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem mem_range_norm_of_map_restrictGal_localSymbol_eq_one {F : Type} [Field F] [NumberField F]
    [IsGalois ℚ F] [IsMulCommutative Gal(F/ℚ)] (v₀ : Place ℚ) (u : FinitePlace F)
    (hu : v₀ = .inl (u.comap ℚ)) (x : ℚˣ)
    (h : Group.Abelianization.map (restrictGal v₀ (over F v₀))
      (localSymbol v₀ (over F v₀) (IdeleGroup.component ℚ v₀ (IdeleGroup.unitEmbedding ℚ x))) =
        1) :
    Units.map (algebraMap ℚ (u.comap ℚ).completion : ℚ →* (u.comap ℚ).completion) x ∈
      (Units.map (Algebra.norm (u.comap ℚ).completion :
        u.completion →* (u.comap ℚ).completion)).range := by
  have hv : v₀ = comap ℚ (Sum.inl u : Place F) := hu
  subst hv
  have h2 := (map_restrictGal_localSymbol_eq x _ (over F _) (Sum.inl u)
    (hw' := liesOver_comap _)).symm.trans h
  have h3 := Group.Abelianization.map_injective_of_injective _
    (restrictGal_injective (h := liesOver_comap _) _ (Sum.inl u)) (h2.trans (map_one _).symm)
  exact (localSymbol_eq_one_iff_mem_range_norm (comap ℚ (Sum.inl u : Place F)) rfl (Sum.inl u)
    (h := liesOver_comap _) _).1 h3

end IsGlobalField.Place

/-- Every rational unit is `±1` times a positive unit. (Not in NSW; standard.) -/
private theorem Rat.units_eq_sign_mul_pos (a₀ : ℚˣ) :
    ∃ ε c : ℚˣ, (ε = 1 ∨ ε = -1) ∧ 0 < (c : ℚ) ∧ a₀ = ε * c := by
  rcases lt_or_gt_of_ne (Units.ne_zero a₀) with h | h
  · exact ⟨-1, -a₀, Or.inr rfl, by rw [Units.val_neg]; linarith, by rw [neg_mul_neg, one_mul]⟩
  · exact ⟨1, a₀, Or.inl rfl, h, (one_mul _).symm⟩

/-- **Character properties of `ψ = χ ∘ res`** (helper for `thm:sum-inv-zero-rat`): `ψ` kills every
`g` whose cyclotomic character is `±1` (`hψ0`), and conversely any `x` killed by `ψ` is `σ_g` for
such a `g` (`hψ1`). Both follow from the naturality of `H¹(-,ℚ/ℤ) ≅ Hom(-,ℚ/ℤ)` along `res`. -/
private theorem inv_eq_zero_aux_psi_props {k : ℕ} (F M : Type)
    [Field F] [NumberField F] [IsCyclotomicExtension {2 ^ (k + 1)} ℚ F] [IsGalois ℚ F]
    [Field M] [NumberField M] [Algebra M F] [IsScalarTower ℚ M F] [IsGalois ℚ M]
    [IsCyclic Gal(M/ℚ)] [IsMulCommutative Gal(F/ℚ)]
    (res : Gal(F/ℚ) →* Gal(M/ℚ)) (χ : groupCohomology (QZMod (G := Gal(M/ℚ))) 1)
    (ψ : groupCohomology (QZMod (G := Gal(F/ℚ))) 1)
    (hψdef : ψ = (hOneQZInduced res).hom χ)
    (hχ : Function.Injective ((hOneQModZIsoHom Gal(M/ℚ)).hom.hom χ))
    (hM : ∀ g : Gal(F/ℚ), res g = 1 ↔
      (IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (k + 1)) F g = 1 ∨
        IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (k + 1)) F g = -1)) :
    (∀ (g : Gal(F/ℚ)), (IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (k + 1)) F g = 1 ∨
          IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (k + 1)) F g = -1) →
        (hOneQModZIsoHom Gal(F/ℚ)).hom.hom ψ (Additive.ofMul (Group.Abelianization.of g)) = 0) ∧
      (∀ (x : Group.Abelianization Gal(F/ℚ)),
          (hOneQModZIsoHom Gal(F/ℚ)).hom.hom ψ (Additive.ofMul x) = 0 →
        ∃ g : Gal(F/ℚ), x = Group.Abelianization.of g ∧
          (IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (k + 1)) F g = 1 ∨
            IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (k + 1)) F g = -1)) := by
  subst hψdef
  have hψ (x : Group.Abelianization Gal(F/ℚ)) :
      (hOneQModZIsoHom Gal(F/ℚ)).hom.hom ((hOneQZInduced res).hom χ) (Additive.ofMul x) =
        (hOneQModZIsoHom Gal(M/ℚ)).hom.hom χ
          (Additive.ofMul (Group.Abelianization.map res x)) :=
    (congrArg (fun f ↦ f.hom χ (Additive.ofMul x)) (hOneQModZIsoHom_naturality res)).symm
  refine ⟨fun g hg => ?_, fun x hx => ?_⟩
  · rw [hψ, Group.Abelianization.map_of, (hM g).2 hg, map_one, ofMul_one, map_zero]
  · obtain ⟨g, rfl⟩ : ∃ g, Group.Abelianization.of g = x := Quotient.exists_rep x
    refine ⟨g, rfl, (hM g).1 ?_⟩
    rw [hψ, Group.Abelianization.map_of] at hx
    have h1 := hχ (hx.trans (map_zero _).symm)
    exact Group.Abelianization.equivOfIsMulCommutative.injective
      ((congrArg Additive.toMul h1).trans (map_one _).symm)

/-- **`ψ(σ_n σ_d⁻¹) = 0`** (helper for `thm:sum-inv-zero-rat`): when `n ≡ ±d mod 2^{k+1}` the
product `σ_n σ_d⁻¹` has cyclotomic character `±1`, so `ψ` kills it (via `hψ0`). -/
private theorem inv_eq_zero_aux_sigma {k : ℕ} (F : Type)
    [Field F] [NumberField F] [IsCyclotomicExtension {2 ^ (k + 1)} ℚ F] [IsGalois ℚ F]
    (ψ : groupCohomology (QZMod (G := Gal(F/ℚ))) 1)
    (hψ0 : ∀ (g : Gal(F/ℚ)), (IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (k + 1)) F g = 1 ∨
        IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (k + 1)) F g = -1) →
        (hOneQModZIsoHom Gal(F/ℚ)).hom.hom ψ (Additive.ofMul (Group.Abelianization.of g)) = 0)
    {n d : ℕ} (hn : n.Coprime 2) (hd : d.Coprime 2)
    (hnd : (2 : ℤ) ^ (k + 1) ∣ (n : ℤ) - d ∨ (2 : ℤ) ^ (k + 1) ∣ (n : ℤ) + d) :
    (hOneQModZIsoHom Gal(F/ℚ)).hom.hom ψ (Additive.ofMul
      (Group.Abelianization.of ((IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (k + 1)) F).symm
        (ZMod.unitOfCoprime n (Nat.Coprime.pow_right (k + 1) hn))) *
      (Group.Abelianization.of ((IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (k + 1)) F).symm
        (ZMod.unitOfCoprime d (Nat.Coprime.pow_right (k + 1) hd))))⁻¹)) = 0 := by
  rw [← map_inv, ← map_mul]
  refine hψ0 _ ?_
  rw [map_mul, map_inv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  rcases hnd with h | h
  · refine Or.inl (mul_inv_eq_one.2 (Units.ext ?_))
    rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
    have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub (d : ℤ) (n : ℤ) (2 ^ (k + 1))).2
      (by exact_mod_cast h)
    exact_mod_cast h1.symm
  · refine Or.inr (mul_inv_eq_iff_eq_mul.2 (Units.ext ?_))
    rw [Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul, ZMod.coe_unitOfCoprime,
      ZMod.coe_unitOfCoprime, eq_neg_iff_add_eq_zero]
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) + d) (2 ^ (k + 1))).2
      (by exact_mod_cast h)
    exact_mod_cast h1

open IsGlobalField in
/-- **The reciprocity law for the real cyclic subfield of `ℚ(ζ_{2^{k+1}})`** (Step 2 for `ℓ = 2`
of the route of gcft-267): for `M ⊆ F = ℚ(ζ_{2^{k+1}})`, `k ≥ 1`, cyclic over `ℚ` with
`Gal(F/M) = ⟨σ_{-1}⟩`, a class `γ ∈ H²(Gal(M/ℚ), Mˣ)` with no invariant at `2` satisfies
`∑_v inv_v(γ) = 0`. `γ = ā ∪ δχ` (periodicity), whose inflation to `F` is `ā ∪ δψ`, `ψ = χ ∘ res`
(`groupCohomology.galoisUnitsMap_map_intHomOfInvariant`), `ker ψ = ⟨σ_{-1}⟩`. The class
`(-1)‾ ∪ δψ` has invariants only at `2` (`ψ` kills the archimedean local Galois groups,
`galEquivZMod_restrictGal_eq_one_or_eq_neg_one`), so `Rat.inv_eq_zero_of_forall_ne_eq_zero`
applies to it: `ψ` kills `(-1, F/ℚ)` and the local symbol `(-1)₂ ≠ 1` of `-1` at `2`. So
`(-1)₂ = σ_{-1}`, and `ψ((a)₂) = inv₂(γ) = 0` forces `±a ∈ N(F₂ˣ)`: for `|a| = 2^j n/d`,
`n ≡ ±d mod 2^{k+1}` (`thm:cyclotomic-norm-group`), whence `ψ((a, F/ℚ)) = ψ(σ_n σ_d⁻¹) = 0`.
(NSW (8.1.15) proof; deviation of gcft-267: no ramified local symbol is evaluated.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.inv_eq_zero_of_galoisRestrictHom_eq_one_iff {k : ℕ} (hk : 1 ≤ k) (F : Type)
    [Field F] [NumberField F] [IsCyclotomicExtension {2 ^ (k + 1)} ℚ F] [IsGalois ℚ F]
    (M : Type) [Field M] [NumberField M] [Algebra M F] [IsScalarTower ℚ M F] [IsGalois ℚ M]
    [IsCyclic Gal(M/ℚ)]
    (hM : ∀ g : Gal(F/ℚ), groupCohomology.galoisRestrictHom ℚ ℚ M F g = 1 ↔
      (IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (k + 1)) F g = 1 ∨
        IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (k + 1)) F g = -1))
    (𝔭 : HeightOneSpectrum ℤ) (h𝔭 : (2 : ℤ) ∈ 𝔭.asIdeal) (v₀ : Place ℚ)
    (hv₀ : v₀ = .inl (𝔭.toFinitePlace ℚ)) (γ : groupCohomology (Rep.ofAlgebraAutOnUnits ℚ M) 2)
    (h₀ : (Place.inv v₀ (Place.over M v₀) ((IdeleGroup.localComponent ℚ M v₀
      (Place.over M v₀)).hom (((groupCohomology.functor ℤ Gal(M/ℚ) 2).map
        (IdeleClassGroup.shortComplex ℚ M).f).hom γ)) : QModZ) = 0) :
    (IdeleGroup.inv ℚ M (((groupCohomology.functor ℤ Gal(M/ℚ) 2).map
      (IdeleClassGroup.shortComplex ℚ M).f).hom γ) : QModZ) = 0 := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have : FiniteDimensional M F := Module.Finite.of_restrictScalars_finite ℚ M F
  have : IsMulCommutative Gal(F/ℚ) := ⟨⟨fun a b ↦
    (IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (k + 1)) F).injective (by
      rw [map_mul, map_mul, mul_comm])⟩⟩
  set res := groupCohomology.galoisRestrictHom ℚ ℚ M F
  set E := QuotientAddGroup.quotientAddEquivOfEq
    (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))
  -- periodicity: `γ = a ∪ δχ`, `χ` faithful, `a ∈ ℚˣ`
  obtain ⟨χ, hχ, hper⟩ := groupCohomology.exists_forall_eq_map_intHomOfInvariant_of_isCyclic
    Gal(M/ℚ)
  obtain ⟨a, rfl⟩ := hper _ γ
  obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
    ((Additive.toMul (a : Rep.ofAlgebraAutOnUnits ℚ M) : Mˣ) : M)).2 fun σ ↦
      congrArg (fun u : Additive Mˣ ↦ ((Additive.toMul u : Mˣ) : M)) (a.property σ)
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hb
    exact (Additive.toMul (a : Rep.ofAlgebraAutOnUnits ℚ M)).ne_zero hb.symm
  set a₀ := Units.mk0 b hb0
  have ha : (a : Rep.ofAlgebraAutOnUnits ℚ M) =
      Additive.ofMul (Units.map (algebraMap ℚ M : ℚ →* M) a₀) :=
    Additive.toMul.injective (Units.ext hb.symm)
  -- the character `ψ = χ ∘ res` of `Gal(F/ℚ)`: `ker ψ = ⟨σ_{-1}⟩`
  set ψ := (hOneQZInduced res).hom χ with hψdef
  obtain ⟨hψ0, hψ1⟩ := inv_eq_zero_aux_psi_props F M res χ ψ hψdef hχ hM
  -- the inflation of `γ` to `F` is `a ∪ δψ`
  let aF : (Rep.ofAlgebraAutOnUnits ℚ F).ρ.invariants :=
    ⟨Additive.ofMul (Units.map (algebraMap ℚ F : ℚ →* F) a₀),
      fun σ ↦ Additive.toMul.injective <| Units.ext <| σ.commutes _⟩
  have hinfl : (groupCohomology.galoisUnitsMap ℚ ℚ M F 2).hom
      ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom
        ((hTwoZIsoHOneQModZ Gal(M/ℚ)).inv.hom χ)) =
      (groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ aF) 2).hom
        ((hTwoZIsoHOneQModZ Gal(F/ℚ)).inv.hom ψ) := by
    rw [groupCohomology.galoisUnitsMap_map_intHomOfInvariant ℚ M F a aF (by
      rw [ha]
      exact congrArg Additive.ofMul (Units.ext (IsScalarTower.algebraMap_apply ℚ M F _)))]
    have hδ : (hTwoZIsoHOneQModZ Gal(M/ℚ)).inv ≫ hTwoZInduced res =
        hOneQZInduced res ≫ (hTwoZIsoHOneQModZ Gal(F/ℚ)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact (hTwoZIsoHOneQModZ_naturality res).symm
    have hδχ : (hTwoZInduced res).hom ((hTwoZIsoHOneQModZ Gal(M/ℚ)).inv.hom χ) =
        (hTwoZIsoHOneQModZ Gal(F/ℚ)).inv.hom ((hOneQZInduced res).hom χ) :=
      congrArg (fun f ↦ f.hom χ) hδ
    rw [hδχ]
  -- the local symbols at `2`, as a homomorphism `ℚˣ → Gal(F/ℚ)ᵃᵇ`
  let s : ℚˣ →* Group.Abelianization Gal(F/ℚ) :=
    (Group.Abelianization.map (Place.restrictGal v₀ (Place.over F v₀))).comp
      ((Place.localSymbol v₀ (Place.over F v₀)).comp
        ((IdeleGroup.component ℚ v₀).comp (IdeleGroup.unitEmbedding ℚ)))
  -- the class `(-1) ∪ δψ` of `F` has invariants only at `2`
  let m1 : (Rep.ofAlgebraAutOnUnits ℚ F).ρ.invariants :=
    ⟨Additive.ofMul (Units.map (algebraMap ℚ F : ℚ →* F) (-1)),
      fun σ ↦ Additive.toMul.injective <| Units.ext <| σ.commutes _⟩
  set δ := (groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ m1) 2).hom
    ((hTwoZIsoHOneQModZ Gal(F/ℚ)).inv.hom ψ)
  set fδ := ((groupCohomology.functor ℤ Gal(F/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ F).f).hom δ
  have hlocδ (v : Place ℚ) : (hOneQModZIsoHom Gal(F/ℚ)).hom.hom ψ (Additive.ofMul
      (Group.Abelianization.map (Place.restrictGal v (Place.over F v))
        (Place.localSymbol v (Place.over F v) (IdeleGroup.component ℚ v
          (IdeleGroup.unitEmbedding ℚ (-1)))))) = E.symm (Place.inv v (Place.over F v)
      ((IdeleGroup.localComponent ℚ F v (Place.over F v)).hom fδ) : QModZ) :=
    char_localSymbol_eq_inv_localComponent_units (-1) m1 rfl ψ v (Place.over F v)
  have hδv (v : Place ℚ) (hv : v ≠ v₀) : (Place.inv v (Place.over F v)
      ((IdeleGroup.localComponent ℚ F v (Place.over F v)).hom fδ) : QModZ) = 0 := by
    have hloc := hlocδ v
    by_cases hvf : v.IsFinite
    · rw [IsCyclotomicExtension.Rat.map_restrictGal_localSymbol_neg_one_eq_one (r := k + 1) F 𝔭
        h𝔭 v hvf (hv₀ ▸ hv), ofMul_one, map_zero] at hloc
      exact (AddEquiv.map_eq_zero_iff _).1 hloc.symm
    · obtain ⟨τ, hτ⟩ : ∃ τ, Group.Abelianization.of τ = Place.localSymbol v (Place.over F v)
          (IdeleGroup.component ℚ v (IdeleGroup.unitEmbedding ℚ (-1))) := Quotient.exists_rep _
      rw [← hτ, Group.Abelianization.map_of, hψ0 _
        (IsCyclotomicExtension.Rat.galEquivZMod_restrictGal_eq_one_or_eq_neg_one F v hvf _ τ)]
        at hloc
      exact (AddEquiv.map_eq_zero_iff _).1 hloc.symm
  have hfin : Module.finrank ℚ F = 2 ^ k := by
    rw [IsCyclotomicExtension.Rat.finrank (2 ^ (k + 1)) F,
      Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  have hδ2 : 2 ^ k • (Place.inv v₀ (Place.over F v₀)
      ((IdeleGroup.localComponent ℚ F v₀ (Place.over F v₀)).hom fδ) : QModZ) = 0 := by
    have h := finrank_nsmul_inv_localComponent ℚ F fδ v₀
    rwa [hfin] at h
  have hδI := Rat.inv_eq_zero_of_forall_ne_eq_zero F 𝔭 h𝔭 v₀ hv₀ δ hδ2 hδv
  have hδ0 : (Place.inv v₀ (Place.over F v₀)
      ((IdeleGroup.localComponent ℚ F v₀ (Place.over F v₀)).hom fδ) : QModZ) = 0 := by
    have h := IdeleGroup.coe_inv_apply ℚ F fδ
    rw [hδI, finsum_eq_single _ v₀ hδv] at h
    exact h.symm
  -- `ψ` kills `(-1)₂` and `(-1, F/ℚ)`, and `(-1)₂ ≠ 1`
  have hs1 : (hOneQModZIsoHom Gal(F/ℚ)).hom.hom ψ (Additive.ofMul (s (-1))) = 0 := by
    have hloc := hlocδ v₀
    rw [hδ0, map_zero] at hloc
    exact hloc
  have hN1 : (hOneQModZIsoHom Gal(F/ℚ)).hom.hom ψ (Additive.ofMul
      (IdeleGroup.normResidueSymbol ℚ F (IdeleGroup.unitEmbedding ℚ (-1)))) = 0 := by
    have hg : (hOneQModZIsoHom Gal(F/ℚ)).hom.hom ψ (Additive.ofMul
        (IdeleGroup.normResidueSymbol ℚ F (IdeleGroup.unitEmbedding ℚ (-1)))) =
        E.symm (IdeleGroup.inv ℚ F (((groupCohomology.functor ℤ Gal(F/ℚ) 2).map
          (IdeleClassGroup.shortComplex ℚ F).f).hom δ) : QModZ) :=
      char_normResidueSymbol_eq_inv_units (-1) m1 rfl ψ
    rw [hδI, map_zero] at hg
    exact hg
  have hs1' : s (-1) ≠ 1 :=
    IsCyclotomicExtension.Rat.map_restrictGal_localSymbol_neg_one_ne_one (r := k + 1) F
      (by calc 2 < 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right two_pos (by omega)) 𝔭 h𝔭 v₀ hv₀
      (Place.over F v₀)
  -- `ψ((a₀)₂) = inv₂(γ) = 0`
  have hsa : (hOneQModZIsoHom Gal(F/ℚ)).hom.hom ψ (Additive.ofMul (s a₀)) = 0 := by
    have hloc : (hOneQModZIsoHom Gal(F/ℚ)).hom.hom ψ (Additive.ofMul (s a₀)) =
        E.symm (Place.inv v₀ (Place.over F v₀) ((IdeleGroup.localComponent ℚ F v₀
          (Place.over F v₀)).hom (((groupCohomology.functor ℤ Gal(F/ℚ) 2).map
            (IdeleClassGroup.shortComplex ℚ F).f).hom
              ((groupCohomology.galoisUnitsMap ℚ ℚ M F 2).hom
                ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom
                  ((hTwoZIsoHOneQModZ Gal(M/ℚ)).inv.hom χ))))) : QModZ) := by
      rw [hinfl]
      exact char_localSymbol_eq_inv_localComponent_units a₀ aF rfl ψ v₀ (Place.over F v₀)
    rw [inv_localComponent_galoisUnitsMap_inf ℚ M F _ v₀, h₀, map_zero] at hloc
    exact hloc
  -- `a₀ = ε c` with `ε = ±1`, `c > 0`
  obtain ⟨ε, c, hε, hcpos, hac⟩ := Rat.units_eq_sign_mul_pos a₀
  have hsε : (hOneQModZIsoHom Gal(F/ℚ)).hom.hom ψ (Additive.ofMul (s ε)) = 0 := by
    rcases hε with rfl | rfl
    · rw [map_one, ofMul_one, map_zero]
    · exact hs1
  have hsc : (hOneQModZIsoHom Gal(F/ℚ)).hom.hom ψ (Additive.ofMul (s c)) = 0 := by
    rw [hac, map_mul, ofMul_mul, map_add, hsε, zero_add] at hsa
    exact hsa
  -- `(-1)₂ = σ_{-1}` and `(c)₂ ∈ {1, σ_{-1}}`: `c` or `-c` is a local norm at `2`
  obtain ⟨g₁, hg₁, hg₁'⟩ := hψ1 _ hs1
  obtain ⟨g₂, hg₂, hg₂'⟩ := hψ1 _ hsc
  have hg₁1 : IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (k + 1)) F g₁ = -1 := by
    refine hg₁'.resolve_left fun h ↦ hs1' ?_
    rw [hg₁, (IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (k + 1)) F).injective
      (h.trans (map_one _).symm), map_one]
  have hc_or : s c = 1 ∨ s (-c) = 1 := by
    rcases hg₂' with h | h
    · left
      rw [hg₂, (IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (k + 1)) F).injective
        (h.trans (map_one _).symm), map_one]
    · right
      have h12 : g₂ = g₁ :=
        (IsCyclotomicExtension.Rat.galEquivZMod (2 ^ (k + 1)) F).injective (h.trans hg₁1.symm)
      rw [neg_eq_neg_one_mul, map_mul, hg₂, h12, ← hg₁, ← map_mul, neg_one_mul, neg_neg,
        map_one]
  -- `c = 2^j n/d` with `n ≡ ±d mod 2^{k+1}`
  obtain ⟨j, n, d, hn, hd, hn0, hd0, hdecomp⟩ := Rat.exists_eq_zpow_mul_div Nat.prime_two c hcpos
  obtain ⟨u, hu⟩ := FinitePlace.exists_comap_eq (L := F) (𝔭.toFinitePlace ℚ)
  have hvu : v₀ = .inl (u.comap ℚ) := by rw [hv₀, hu]
  have hnd : (2 : ℤ) ^ (k + 1) ∣ (n : ℤ) - d ∨ (2 : ℤ) ^ (k + 1) ∣ (n : ℤ) + d := by
    rcases hc_or with h | h
    · left
      have h1 := Place.mem_range_norm_of_map_restrictGal_localSymbol_eq_one v₀ u hvu c h
      rw [hdecomp] at h1
      exact_mod_cast IsCyclotomicExtension.Rat.dvd_sub_of_mem_range_norm (s := k + 1) 𝔭 h𝔭
        (u.comap ℚ) hu u j n d hn hd _ hn0 hd0 h1
    · right
      have h1 := Place.mem_range_norm_of_map_restrictGal_localSymbol_eq_one v₀ u hvu (-c) h
      rw [hdecomp] at h1
      exact_mod_cast IsCyclotomicExtension.Rat.dvd_add_of_neg_mem_range_norm (s := k + 1) 𝔭 h𝔭
        (u.comap ℚ) hu u j n d hn hd _ hn0 hd0 h1
  -- `ψ(σ_n σ_d⁻¹) = 0` (delegated to `inv_eq_zero_aux_sigma`)
  have hσ := inv_eq_zero_aux_sigma F ψ hψ0 hn hd hnd
  -- assemble: `ψ((a₀, F/ℚ)) = ψ((ε, F/ℚ)) + ψ(σ_n σ_d⁻¹) + ψ((c)₂) = 0`
  have hNε : (hOneQModZIsoHom Gal(F/ℚ)).hom.hom ψ (Additive.ofMul
      (IdeleGroup.normResidueSymbol ℚ F (IdeleGroup.unitEmbedding ℚ ε))) = 0 := by
    rcases hε with rfl | rfl
    · rw [map_one, map_one, ofMul_one, map_zero]
    · exact hN1
  have hNc := IsCyclotomicExtension.Rat.normResidueSymbol_zpow_mul_div (r := k + 1) F 𝔭 h𝔭 v₀ hv₀
    j n d hn hd _ hn0 hd0 c hdecomp
  have hg : (hOneQModZIsoHom Gal(F/ℚ)).hom.hom ψ (Additive.ofMul
      (IdeleGroup.normResidueSymbol ℚ F (IdeleGroup.unitEmbedding ℚ a₀))) =
      E.symm (IdeleGroup.inv ℚ F (((groupCohomology.functor ℤ Gal(F/ℚ) 2).map
        (IdeleClassGroup.shortComplex ℚ F).f).hom ((groupCohomology.galoisUnitsMap ℚ ℚ M F 2).hom
          ((groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ a) 2).hom
            ((hTwoZIsoHOneQModZ Gal(M/ℚ)).inv.hom χ)))) : QModZ) := by
    rw [hinfl]
    exact char_normResidueSymbol_eq_inv_units a₀ aF rfl ψ
  rw [inv_galoisUnitsMap_inf ℚ M F, hac, map_mul, map_mul, ofMul_mul, map_add, hNε, zero_add,
    hNc, ofMul_mul, map_add, hσ, zero_add] at hg
  exact (AddEquiv.map_eq_zero_iff _).1 (hg.symm.trans hsc)

namespace IsGlobalField

/-- The local invariants of `H²(G, J_L)` at an infinite place are killed by `2`
(`[L_w : K_v] ≤ 2`). (NSW (7.2.17).) -/
-- blueprint: thm:sum-inv-zero-rat
theorem two_nsmul_inv_localComponent_of_not_isFinite {K L : Type} [Field K] [Field L]
    [Algebra K L] [IsGlobalField K] [FiniteDimensional K L] [IsGalois K L]
    (c : groupCohomology (IdeleGroup.galRep K L) 2) (v : Place K) (hv : ¬ v.IsFinite) :
    2 • (Place.inv v (Place.over L v) ((IdeleGroup.localComponent K L v (Place.over L v)).hom c) :
      QModZ) = 0 := by
  have hw : Place.over L v ∈ infinitePlaces L := by
    have h := (Place.liesOver_over (L := L) v).comap_eq
    rcases hov : Place.over L v with w | w
    · rw [hov] at h
      exact (hv (h ▸ (show (Place.comap K (Sum.inl w : Place L)).isLeft = true from rfl))).elim
    · exact ⟨w, rfl⟩
  have hle := Place.finrank_completion_le_two_of_mem_infinitePlaces v (Place.over L v) hw
  have hpos : 0 < Module.finrank v.completion (Place.over L v).completion := Module.finrank_pos
  have h2 (n : ℕ) (h1 : n ≤ 2) (h0 : 0 < n) : n ∣ 2 := by
    interval_cases n <;> norm_num
  obtain ⟨d, hd⟩ := h2 _ hle hpos
  have key {n : ℕ} (x : cyclicTarget n) (m : ℕ) (hm : m = n * d) : m • (x : QModZ) = 0 := by
    rw [hm, mul_nsmul, ClassFieldTheory.nsmul_eq_zero_of_mem_cyclicTarget x.property, smul_zero]
  exact key _ 2 hd

end IsGlobalField

open IsGlobalField in
/-- **Step 2, `ℓ = 2`, without invariant at `∞`** (route of gcft-267): a `2`-primary class with no
invariant at `2` and at `∞` is split by the real cyclic subfield `M` of `F = ℚ(ζ_{2^{k+1}})`, `k`
large: at a place `u` of `M` over the support, `[F_w : ℚ_p] = [F_w : M_u] [M_u : ℚ_p]` is divisible
by `2 ^ (e + 2)` (`NumberField.pow_dvd_localDegree_of_isPrimitiveRoot`) and `[F_w : M_u] ∣ 2`. So
it descends to `M` (`exists_inv_eq_of_smul_inv_eq_zero`), and
`Rat.inv_eq_zero_of_galoisRestrictHom_eq_one_iff` applies. (NSW (8.1.15) proof.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.inv_eq_zero_of_two_of_inf (N : Type) [Field N] [Algebra ℚ N] [IsGlobalField N]
    [FiniteDimensional ℚ N] [IsGalois ℚ N] {e : ℕ} (𝔭 : HeightOneSpectrum ℤ)
    (h𝔭 : (2 : ℤ) ∈ 𝔭.asIdeal) (v₀ : Place ℚ) (hv₀ : v₀ = .inl (𝔭.toFinitePlace ℚ))
    (α : groupCohomology (Rep.ofAlgebraAutOnUnits ℚ N) 2)
    (htor : ∀ v : Place ℚ, 2 ^ e • (Place.inv v (Place.over N v)
      ((IdeleGroup.localComponent ℚ N v (Place.over N v)).hom
        (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ N).f).hom
          α)) : QModZ) = 0)
    (hv₀0 : (Place.inv v₀ (Place.over N v₀)
      ((IdeleGroup.localComponent ℚ N v₀ (Place.over N v₀)).hom
        (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ N).f).hom
          α)) : QModZ) = 0)
    (hinf : ∀ v : Place ℚ, ¬ v.IsFinite → (Place.inv v (Place.over N v)
      ((IdeleGroup.localComponent ℚ N v (Place.over N v)).hom
        (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ N).f).hom
          α)) : QModZ) = 0) :
    (IdeleGroup.inv ℚ N (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map
      (IdeleClassGroup.shortComplex ℚ N).f).hom α) : QModZ) = 0 := by
  -- a bound `k` for the residue fields at the support of the invariants
  obtain ⟨k, hk, hq⟩ := Rat.exists_card_pow_le {v : Place ℚ | (Place.inv v (Place.over N v)
      ((IdeleGroup.localComponent ℚ N v (Place.over N v)).hom
        (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ N).f).hom
          α)) : QModZ) ≠ 0} ((IdeleGroup.finite_setOf_localComponent_ne_zero
    ℚ N (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ N).f).hom
      α)).subset fun v hv h ↦ hv (by rw [h, map_zero, ZeroMemClass.coe_zero])) 2 (e + 2)
    one_lt_two
  -- `F = ℚ(ζ_{2^{k+1}})`, a compositum `N'` of `N` and `F`, and the real cyclic `M ⊆ F`
  have : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  obtain ⟨F, N', _, _, iF, _, _, _, _, _, _, _, _⟩ :=
    Rat.exists_isCyclotomicExtension_compositum N (2 ^ (k + 1))
  obtain ⟨hcz⟩ : Nonempty (CharZero F) := ⟨charZero_of_injective_algebraMap
    (algebraMap ℚ F).injective⟩
  obtain rfl : iF = @DivisionRing.toRatAlgebra F _ hcz := Subsingleton.elim _ _
  have : FiniteDimensional ℚ F := IsCyclotomicExtension.finiteDimensional {2 ^ (k + 1)} ℚ F
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {2 ^ (k + 1)} ℚ F
  have : NumberField F := NumberField.of_module_finite ℚ F
  obtain ⟨M, _, iM, _, _, _, _, _, hMF, hM⟩ :=
    IsCyclotomicExtension.Rat.exists_isCyclic_galoisRestrictHom_eq_one_iff k F
  obtain ⟨hczM⟩ : Nonempty (CharZero M) := ⟨charZero_of_injective_algebraMap
    (algebraMap ℚ M).injective⟩
  obtain rfl : iM = @DivisionRing.toRatAlgebra M _ hczM := Subsingleton.elim _ _
  have : NumberField M := NumberField.of_module_finite ℚ M
  have : FiniteDimensional M F := Module.Finite.of_restrictScalars_finite ℚ M F
  have : IsGalois M F := IsGalois.tower_top_of_isGalois ℚ M F
  -- `M ⊆ N'`
  let : Algebra M N' := ((algebraMap F N').comp (algebraMap M F)).toAlgebra
  have : IsScalarTower M F N' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower ℚ M N' := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply ℚ F N', IsScalarTower.algebraMap_apply ℚ M F]
    rfl
  have : IsGlobalField N' := IsGlobalField.of_finiteDimensional ℚ N'
  have : FiniteDimensional N N' := Module.Finite.of_restrictScalars_finite ℚ N N'
  have : FiniteDimensional M N' := Module.Finite.of_restrictScalars_finite ℚ M N'
  have : IsGalois M N' := IsGalois.tower_top_of_isGalois ℚ M N'
  -- `α` descends to `M`: its local degrees kill the invariants
  obtain ⟨γ, hγloc, hγ⟩ := exists_inv_eq_of_smul_inv_eq_zero ℚ N M N' α fun u ↦ by
    by_cases h0 : (Place.inv (u.comap ℚ) (Place.over N (u.comap ℚ))
        ((IdeleGroup.localComponent ℚ N (u.comap ℚ) (Place.over N (u.comap ℚ))).hom
          (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ N).f).hom
            α)) : QModZ) = 0
    · rw [h0, smul_zero]
    rcases u with u | u
    · -- a place `w` of `F` over `u`: `2 ^ (e + 2) ∣ [F_w : ℚ_p] = [F_w : M_u] [M_u : ℚ_p]`
      obtain ⟨w, hw⟩ := FinitePlace.exists_comap_eq (K := M) (L := F) u
      have hcm : Place.comap M (Sum.inl w : Place F) = Sum.inl u := by rw [← hw]; rfl
      have h1 := Place.localDegree_mul_localDegree (K := ℚ) (M := M) (L := F) (Sum.inl w : Place F)
      rw [hcm] at h1
      have hwu : Sum.inl (w.comap ℚ) = Place.comap ℚ (Sum.inl u : Place M) := by
        rw [← hcm]
        exact (Place.comap_comap (K := ℚ) (L := M) (Sum.inl w : Place F)).symm
      have hd := NumberField.pow_dvd_localDegree_of_isPrimitiveRoot (K := ℚ) (L := F) (ℓ := 2)
        (k := k) (a := e + 2) (IsCyclotomicExtension.zeta_spec (2 ^ (k + 1)) ℚ F) w
        (by rw [Module.finrank_self]; omega) (hq (w.comap ℚ) (by rw [hwu]; exact h0))
      rw [← h1, mul_comm] at hd
      have hc := (FinitePlace.localDegree_dvd_finrank (K := M) w).trans hMF
      obtain ⟨m, hm⟩ := Nat.Prime.pow_dvd_of_pow_dvd_mul_of_le Nat.prime_two
        (Place.localDegree_pos (K := ℚ) (Sum.inl u : Place M)).ne'
        (Place.localDegree_pos (K := M) (Sum.inl w : Place F)).ne' (Nat.le_of_dvd two_pos hc)
        le_rfl hd
      rw [hm, mul_nsmul, htor, smul_zero]
    · exact (h0 (hinf _ fun h ↦ by simp [Place.IsFinite, Place.comap] at h)).elim
  rw [← hγ]
  exact Rat.inv_eq_zero_of_galoisRestrictHom_eq_one_iff (k := k) (by omega) F M hM 𝔭 h𝔭 v₀ hv₀ γ
    ((hγloc v₀).trans hv₀0)

open IsGlobalField in
/-- **Step 2, `ℓ = 2`** (route of gcft-267, blueprint `thm:sum-inv-zero-rat`): a `2`-primary class
with no invariant at `2` satisfies the reciprocity law. The class `(-1)‾ ∪ δχ` of `ℚ(ζ_3)`
(`Rat.exists_correction_inf`: invariants `1/2` at `∞` and at `3`, none at `2`, sum `0`) removes the
invariant at `∞`, and `Rat.inv_eq_zero_of_two_of_inf` applies to the corrected class. (NSW
(8.1.15) proof.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.inv_eq_zero_of_two (N : Type) [Field N] [Algebra ℚ N] [IsGlobalField N]
    [FiniteDimensional ℚ N] [IsGalois ℚ N] {e : ℕ} (𝔭 : HeightOneSpectrum ℤ)
    (h𝔭 : (2 : ℤ) ∈ 𝔭.asIdeal) (v₀ : Place ℚ) (hv₀ : v₀ = .inl (𝔭.toFinitePlace ℚ))
    (α : groupCohomology (Rep.ofAlgebraAutOnUnits ℚ N) 2)
    (htor : ∀ v : Place ℚ, 2 ^ e • (Place.inv v (Place.over N v)
      ((IdeleGroup.localComponent ℚ N v (Place.over N v)).hom
        (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ N).f).hom
          α)) : QModZ) = 0)
    (hv₀0 : (Place.inv v₀ (Place.over N v₀)
      ((IdeleGroup.localComponent ℚ N v₀ (Place.over N v₀)).hom
        (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ N).f).hom
          α)) : QModZ) = 0) :
    (IdeleGroup.inv ℚ N (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map
      (IdeleClassGroup.shortComplex ℚ N).f).hom α) : QModZ) = 0 := by
  obtain ⟨vinf, hvinf⟩ : ∃ v : Place ℚ, v = .inr Rat.infinitePlace := ⟨_, rfl⟩
  have hvinf' : ¬ vinf.IsFinite := by
    rw [hvinf]
    simp [Place.IsFinite]
  -- the correction `y` at `∞`, of `F = ℚ(ζ_3)`, and a common extension `N'` of `N` and `F`
  obtain ⟨F, N', _, _, _, _, _, _, _, _, _, _, _, y, hyI, hytor, hy2, hyord⟩ :=
    Rat.exists_correction_inf N 𝔭 h𝔭 v₀ hv₀ vinf hvinf'
  have : IsGlobalField N' := IsGlobalField.of_finiteDimensional ℚ N'
  have : FiniteDimensional N N' := Module.Finite.of_restrictScalars_finite ℚ N N'
  have : FiniteDimensional F N' := Module.Finite.of_restrictScalars_finite ℚ F N'
  -- `inv_∞(α) = c inv_∞(y)`
  obtain ⟨c, hc⟩ := ClassFieldTheory.exists_zsmul_eq_of_addOrderOf_eq two_ne_zero hyord
    (two_nsmul_inv_localComponent_of_not_isFinite (L := N) (((groupCohomology.functor ℤ Gal(N/ℚ)
      2).map (IdeleClassGroup.shortComplex ℚ N).f).hom α) vinf hvinf')
  -- `α' = α - c y` in `N'`: no invariant at `2` nor at `∞`, `2`-primary invariants
  have hα (v : Place ℚ) : (Place.inv v (Place.over N' v) ((IdeleGroup.localComponent ℚ N' v
      (Place.over N' v)).hom (((groupCohomology.functor ℤ Gal(N'/ℚ) 2).map
        (IdeleClassGroup.shortComplex ℚ N').f).hom
          ((groupCohomology.galoisUnitsMap ℚ ℚ N N' 2).hom α +
          (-c) • (groupCohomology.galoisUnitsMap ℚ ℚ F N' 2).hom y))) : QModZ) =
      (Place.inv v (Place.over N v) ((IdeleGroup.localComponent ℚ N v (Place.over N v)).hom
        (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ N).f).hom
          α)) : QModZ) + (-c) • (Place.inv v (Place.over F v) ((IdeleGroup.localComponent ℚ F v
            (Place.over F v)).hom (((groupCohomology.functor ℤ Gal(F/ℚ) 2).map
              (IdeleClassGroup.shortComplex ℚ F).f).hom y)) : QModZ) := by
    rw [inv_localComponent_add, inv_localComponent_zsmul, inv_localComponent_galoisUnitsMap_inf,
      inv_localComponent_galoisUnitsMap_inf]
  have hN' := Rat.inv_eq_zero_of_two_of_inf N' (e := e + 1) 𝔭 h𝔭 v₀ hv₀ _
    (fun v ↦ by
      rw [hα, smul_add, smul_comm _ (-c), pow_succ, mul_nsmul, htor, mul_comm, mul_nsmul,
        hytor, smul_zero, smul_zero, smul_zero, add_zero])
    (by rw [hα, hv₀0, hy2, smul_zero, add_zero])
    (fun v hv ↦ by
      obtain rfl : v = vinf := by
        rcases v with v | v
        · exact (hv rfl).elim
        · rw [hvinf, Subsingleton.elim v Rat.infinitePlace]
      rw [hα, neg_zsmul, hc, add_neg_cancel])
  rw [inv_add, inv_zsmul, inv_galoisUnitsMap_inf, inv_galoisUnitsMap_inf, hyI, zsmul_zero,
    add_zero] at hN'
  exact hN'

open IsGlobalField in
/-- **The reciprocity law over `ℚ` for `ℓ`-primary local invariants**: `α = x - c y` (Step 1,
`Rat.exists_correction`, `c` with `inv_ℓ(α) = 0`) satisfies the law by Step 2
(`Rat.inv_eq_zero_of_odd`, `Rat.inv_eq_zero_of_two`), and so does `y`. (NSW (8.1.15) proof.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.inv_eq_zero_of_pow_smul (L : Type) [Field L] [Algebra ℚ L] [IsGlobalField L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] {ℓ k : ℕ} (hℓ : ℓ.Prime) (hk : 0 < k)
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits ℚ L) 2)
    (hx : ∀ v : Place ℚ, ℓ ^ k • (Place.inv v (Place.over L v)
      ((IdeleGroup.localComponent ℚ L v (Place.over L v)).hom
        (((groupCohomology.functor ℤ Gal(L/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ L).f).hom
          x)) : QModZ) = 0) :
    (IdeleGroup.inv ℚ L (((groupCohomology.functor ℤ Gal(L/ℚ) 2).map
      (IdeleClassGroup.shortComplex ℚ L).f).hom x) : QModZ) = 0 := by
  have := Fact.mk hℓ
  obtain ⟨𝔭, h𝔭⟩ := HeightOneSpectrum.Rat.exists_mem_of_prime hℓ
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Place ℚ, v₀ = .inl (𝔭.toFinitePlace ℚ) := ⟨_, rfl⟩
  -- Step 1: the correction class `y`, and a common extension `N` of `L` and its field `F`
  obtain ⟨F, N, _, _, _, _, _, _, _, _, _, _, _, y, e', hyI, hytor, hygen⟩ :=
    Rat.exists_correction L hk 𝔭 h𝔭 v₀ hv₀
  have : IsGlobalField N := IsGlobalField.of_finiteDimensional ℚ N
  have : FiniteDimensional L N := Module.Finite.of_restrictScalars_finite ℚ L N
  have : FiniteDimensional F N := Module.Finite.of_restrictScalars_finite ℚ F N
  obtain ⟨c, hc⟩ := hygen _ (hx v₀)
  -- `α = x - c y` in `N`: no invariant at `ℓ`, `ℓ`-primary invariants
  have hα (v : Place ℚ) : (Place.inv v (Place.over N v) ((IdeleGroup.localComponent ℚ N v
      (Place.over N v)).hom (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map
        (IdeleClassGroup.shortComplex ℚ N).f).hom
          ((groupCohomology.galoisUnitsMap ℚ ℚ L N 2).hom x +
          (-c) • (groupCohomology.galoisUnitsMap ℚ ℚ F N 2).hom y))) : QModZ) =
      (Place.inv v (Place.over L v) ((IdeleGroup.localComponent ℚ L v (Place.over L v)).hom
        (((groupCohomology.functor ℤ Gal(L/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ L).f).hom
          x)) : QModZ) + (-c) • (Place.inv v (Place.over F v) ((IdeleGroup.localComponent ℚ F v
            (Place.over F v)).hom (((groupCohomology.functor ℤ Gal(F/ℚ) 2).map
              (IdeleClassGroup.shortComplex ℚ F).f).hom y)) : QModZ) := by
    rw [inv_localComponent_add, inv_localComponent_zsmul, inv_localComponent_galoisUnitsMap_inf,
      inv_localComponent_galoisUnitsMap_inf]
  have htor (v : Place ℚ) : ℓ ^ (k + e') • (Place.inv v (Place.over N v)
      ((IdeleGroup.localComponent ℚ N v (Place.over N v)).hom
        (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ N).f).hom
          ((groupCohomology.galoisUnitsMap ℚ ℚ L N 2).hom x +
            (-c) • (groupCohomology.galoisUnitsMap ℚ ℚ F N 2).hom y))) : QModZ) = 0 := by
    rw [hα, smul_add, smul_comm _ (-c), pow_add, mul_nsmul, hx, mul_comm, mul_nsmul, hytor,
      smul_zero, smul_zero, smul_zero, add_zero]
  have h0 : (Place.inv v₀ (Place.over N v₀)
      ((IdeleGroup.localComponent ℚ N v₀ (Place.over N v₀)).hom
        (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ N).f).hom
          ((groupCohomology.galoisUnitsMap ℚ ℚ L N 2).hom x +
            (-c) • (groupCohomology.galoisUnitsMap ℚ ℚ F N 2).hom y))) : QModZ) = 0 := by
    rw [hα, neg_zsmul, hc, add_neg_cancel]
  -- Step 2: `α` satisfies the reciprocity law
  have hN : (IdeleGroup.inv ℚ N (((groupCohomology.functor ℤ Gal(N/ℚ) 2).map
      (IdeleClassGroup.shortComplex ℚ N).f).hom ((groupCohomology.galoisUnitsMap ℚ ℚ L N 2).hom x +
        (-c) • (groupCohomology.galoisUnitsMap ℚ ℚ F N 2).hom y)) : QModZ) = 0 := by
    by_cases h2 : ℓ = 2
    · subst h2
      exact Rat.inv_eq_zero_of_two N 𝔭 h𝔭 v₀ hv₀ _ htor h0
    · exact Rat.inv_eq_zero_of_odd N h2 𝔭 h𝔭 v₀ hv₀ _ htor h0
  rw [inv_add, inv_zsmul, inv_galoisUnitsMap_inf, inv_galoisUnitsMap_inf, hyI, zsmul_zero,
    add_zero] at hN
  exact hN

open IsGlobalField in
/-- **The reduction to `ℓ`-primary invariants**: if `m ≠ 0` kills all the local invariants of
`x ∈ H²(Gal(L/ℚ), Lˣ)`, then `∑_v inv_v(x) = 0`, by induction on the factorisation of `m`: the
prime-power case is `Rat.inv_eq_zero_of_pow_smul`, and for coprime `a`, `b` Bézout writes `x` as
the sum of a class with `b`-primary and a class with `a`-primary invariants. (NSW (8.1.15) proof:
"by additivity, `α` of order `ℓ^k`"; here on the local invariants.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.inv_eq_zero_of_nsmul (L : Type) [Field L] [Algebra ℚ L] [IsGlobalField L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] (m : ℕ) :
    m ≠ 0 → ∀ x : groupCohomology (Rep.ofAlgebraAutOnUnits ℚ L) 2,
      (∀ v : Place ℚ, m • (Place.inv v (Place.over L v)
        ((IdeleGroup.localComponent ℚ L v (Place.over L v)).hom
          (((groupCohomology.functor ℤ Gal(L/ℚ) 2).map (IdeleClassGroup.shortComplex ℚ L).f).hom
            x)) : QModZ) = 0) →
      (IdeleGroup.inv ℚ L (((groupCohomology.functor ℤ Gal(L/ℚ) 2).map
        (IdeleClassGroup.shortComplex ℚ L).f).hom x) : QModZ) = 0 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact fun h ↦ (h rfl).elim
  | one =>
    intro _ x hx
    exact (IdeleGroup.coe_inv_apply ℚ L _).trans
      (finsum_eq_zero_of_forall_eq_zero fun v ↦ by simpa using hx v)
  | prime_pow p k hp hk =>
    exact fun _ x hx ↦ Rat.inv_eq_zero_of_pow_smul L hp hk x hx
  | coprime a b ha hb hab iha ihb =>
    intro _ x hx
    -- Bézout: `x = (a u) x + (b w) x`, the two summands having `b`-, resp. `a`-primary invariants
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hab.gcd_eq_one, Nat.cast_one] at h
    have hsplit : (IdeleGroup.inv ℚ L (((groupCohomology.functor ℤ Gal(L/ℚ) 2).map
        (IdeleClassGroup.shortComplex ℚ L).f).hom x) : QModZ) =
        (IdeleGroup.inv ℚ L (((groupCohomology.functor ℤ Gal(L/ℚ) 2).map
          (IdeleClassGroup.shortComplex ℚ L).f).hom (((a : ℤ) * a.gcdA b) • x)) : QModZ) +
        (IdeleGroup.inv ℚ L (((groupCohomology.functor ℤ Gal(L/ℚ) 2).map
          (IdeleClassGroup.shortComplex ℚ L).f).hom (((b : ℤ) * a.gcdB b) • x)) : QModZ) := by
      rw [inv_zsmul, inv_zsmul, ← add_zsmul, ← h, one_zsmul]
    have htor (c d : ℕ) (hcd : c * d = a * b) (n : ℤ) (v : Place ℚ) :
        d • (Place.inv v (Place.over L v) ((IdeleGroup.localComponent ℚ L v
          (Place.over L v)).hom (((groupCohomology.functor ℤ Gal(L/ℚ) 2).map
            (IdeleClassGroup.shortComplex ℚ L).f).hom (((c : ℤ) * n) • x))) : QModZ) = 0 := by
      rw [inv_localComponent_zsmul, ← natCast_zsmul, smul_smul,
        show (d : ℤ) * (c * n) = n * ((c * d : ℕ) : ℤ) by push_cast; ring, hcd, ← smul_smul,
        natCast_zsmul, hx, zsmul_zero]
    rw [hsplit, ihb (by omega) _ (htor a b rfl _), iha (by omega) _ (htor b a (mul_comm _ _) _),
      add_zero]

/-- **The reciprocity law over `ℚ`**: for every finite Galois `L / ℚ`, `∑_v inv_v(x) = 0` for every
`x ∈ H²(Gal(L/ℚ), Lˣ)`. (NSW (8.1.15) proof, after its reduction to `k = ℚ`. Deviation from NSW
(task gcft-267): no ramified local symbol is evaluated. An `ℓ`-primary class is first corrected by
an explicit class `ā ∪ δχ'` of an `ℓ`-power cyclic subfield of `ℚ(ζ_q)`, `q ∣ Φ_{ℓ^K}(ℓ)`, which
is unramified at `ℓ` and whose invariants are all computed by Frobenius (`a = ℓ b ≡ 1 mod q`); the
corrected class has invariant `0` at `ℓ`, is split by `ℚ(ζ_{ℓ^r})` (for `ℓ = 2` by `ℚ(ζ_{2^r})⁺`,
after the quaternion algebra `(-1, -3)` removes the archimedean invariant), and there
`Padic.mem_range_norm_cyclotomic_iff` replaces the ramified symbol.) -/
-- blueprint: thm:sum-inv-zero-rat
theorem Rat.inv_map_units_eq_zero (L : Type) [Field L] [Algebra ℚ L] [IsGlobalField L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] (x : groupCohomology (Rep.ofAlgebraAutOnUnits ℚ L) 2) :
    IsGlobalField.IdeleGroup.inv ℚ L
      (((groupCohomology.functor ℤ Gal(L/ℚ) 2).map
        (IsGlobalField.IdeleClassGroup.shortComplex ℚ L).f).hom x) = 0 :=
  Subtype.ext ((Rat.inv_eq_zero_of_nsmul L _ Module.finrank_pos.ne' x fun v ↦
    IsGlobalField.finrank_nsmul_inv_localComponent ℚ L _ v).trans (ZeroMemClass.coe_zero _).symm)

/-- **Reciprocity for cyclotomic extensions of `ℚ`**: for `n ≥ 1` and `a ∈ ℚˣ`,
`(a, ℚ(ζ_n)/ℚ) = 1`. (NSW (8.1.15) proof, case `k = ℚ`, where it is the input. Here, following task
gcft-267, it is a corollary of `Rat.inv_map_units_eq_zero` through the cup-product formula
`IsGlobalField.IdeleGroup.char_normResidueSymbol_eq_inv_cup`: `χ((a, ℚ(ζ_n)/ℚ)) = inv(ā ∪ δχ) = 0`
for every character `χ`, `ā ∪ δχ` being a global class.)

The characters separate the points of `Gal(L/ℚ)ᵃᵇ` (local-cft's
`TateCohomology.eq_of_hOneQModZIsoHom_apply_eq`), and `χ((a, L/ℚ)) = inv_{L/ℚ}(ā ∪ δχ)` is
`IsGlobalField.char_normResidueSymbol_eq_inv_units`. The argument holds for every finite Galois
`L / ℚ`: the binders `[NeZero n]` and `[IsCyclotomicExtension {n} ℚ L]` carry the node's
cyclotomic setting and are not used by the proof. -/
-- blueprint: thm:reciprocity-cyclotomic-rat
theorem Rat.normResidueSymbol_eq_one_cyclotomic (n : ℕ) [NeZero n] (L : Type) [Field L]
    [Algebra ℚ L] [IsCyclotomicExtension {n} ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (a : ℚˣ) :
    IsGlobalField.IdeleGroup.normResidueSymbol ℚ L (IsGlobalField.IdeleGroup.unitEmbedding ℚ a) =
      1 := by
  have : IsGlobalField L := IsGlobalField.of_finiteDimensional ℚ L
  -- `a`, read in `(Lˣ)^{Gal(L/ℚ)}`
  let b : (Rep.ofAlgebraAutOnUnits ℚ L).ρ.invariants :=
    ⟨Additive.ofMul (Units.map (algebraMap ℚ L : ℚ →* L) a),
      fun σ ↦ Additive.toMul.injective <| Units.ext <| σ.commutes _⟩
  -- the characters of `Gal(L/ℚ)` separate the points of `Gal(L/ℚ)ᵃᵇ`
  refine Additive.ofMul.injective (TateCohomology.eq_of_hOneQModZIsoHom_apply_eq fun χ ↦ ?_)
  -- `χ((a, L/ℚ)) = inv(ā ∪ δχ)`, and `ā ∪ δχ` is the image of a global class
  set δ := (groupCohomology.map (MonoidHom.id _) (Rep.intHomOfInvariant _ b) 2).hom
    ((hTwoZIsoHOneQModZ Gal(L/ℚ)).inv.hom χ)
  have hχ : (hOneQModZIsoHom Gal(L/ℚ)).hom.hom χ (Additive.ofMul
      (IsGlobalField.IdeleGroup.normResidueSymbol ℚ L
        (IsGlobalField.IdeleGroup.unitEmbedding ℚ a))) =
      (QuotientAddGroup.quotientAddEquivOfEq
          (Submodule.span_singleton_toAddSubgroup_eq_zmultiples (1 : ℚ))).symm
        (IsGlobalField.IdeleGroup.inv ℚ L (((groupCohomology.functor ℤ Gal(L/ℚ) 2).map
          (IsGlobalField.IdeleClassGroup.shortComplex ℚ L).f).hom δ) : QModZ) :=
    IsGlobalField.char_normResidueSymbol_eq_inv_units a b rfl χ
  -- the reciprocity law over `ℚ`
  rw [Rat.inv_map_units_eq_zero L δ, ZeroMemClass.coe_zero, map_zero] at hχ
  rw [ofMul_one, map_zero]
  exact hχ

/-- **Norm residue symbols in towers**: for finite Galois extensions `E / F` and `E' / F` of a
nonarchimedean local field with `F ⊆ E ⊆ E'`, the norm residue symbol `(x, E/F)` of `x ∈ Fˣ` is the
image of `(x, E'/F)` under the restriction `Gal(E'/F)ᵃᵇ → Gal(E/F)ᵃᵇ`. (NSW (3.1.8), Remark 5, for
local-cft's class formation: `rec_{G/U}` is `rec_{G/V}` followed by `(G/V)ᵃᵇ → (G/U)ᵃᵇ`. For an
isomorphism `E ≃ E'` over `F` it is the invariance of the symbol under isomorphisms of extensions.)

The characters of `Gal(E/F)` separate the points of `Gal(E/F)ᵃᵇ` (local-cft's
`TateCohomology.eq_of_hOneQModZIsoHom_apply_eq`). On a character `χ` both sides are
`inv_{E/F}(x ∪ δχ)`: by NSW (7.2.12) (`LocalField.char_normResidueMulEquiv_eq_inv_cup`) the left
side is `inv_{E'/F}(x ∪ δ(inf χ))`, where `δ(inf χ) = inf(δχ)` (CFT_clean's
`TateCohomology.hTwoZIsoHOneQModZ_naturality`), `x ∪ inf(δχ) = inf(x ∪ δχ)`
(`groupCohomology.galoisUnitsMap_map_intHomOfInvariant`) and `inv_{E'/F} ∘ inf = inv_{E/F}`
(local-cft's `LocalField.inv_inf`). (A local-cft dependency-change candidate, next to
`LocalField.normResidueMulEquiv_unramified`, recorded in `dashboard/upstream-suggestions.md`;
nothing is filed and nothing is sorried on it.) -/
-- blueprint: thm:local-symbol-cyclotomic
theorem LocalField.map_galoisRestrictHom_normResidueMulEquiv (F E E' : Type) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [Field E']
    [Algebra F E] [Algebra F E'] [Algebra E E'] [IsScalarTower F E E'] [FiniteDimensional F E]
    [IsGalois F E] [FiniteDimensional F E'] [IsGalois F E'] (x : Fˣ) :
    Group.Abelianization.map (groupCohomology.galoisRestrictHom F F E E')
        (LocalField.normResidueMulEquiv F E' (QuotientGroup.mk x)) =
      LocalField.normResidueMulEquiv F E (QuotientGroup.mk x) := by
  -- `x`, read in `(Eˣ)^{Gal(E/F)}` and in `(E'ˣ)^{Gal(E'/F)}`
  let a : (Rep.ofAlgebraAutOnUnits F E).ρ.invariants :=
    ⟨Additive.ofMul (Units.map (algebraMap F E : F →* E) x),
      fun σ ↦ Additive.toMul.injective <| Units.ext <| σ.commutes _⟩
  let b : (Rep.ofAlgebraAutOnUnits F E').ρ.invariants :=
    ⟨Additive.ofMul (Units.map (algebraMap F E' : F →* E') x),
      fun σ ↦ Additive.toMul.injective <| Units.ext <| σ.commutes _⟩
  have hab : (b : Rep.ofAlgebraAutOnUnits F E') = Additive.ofMul (Units.map
      (algebraMap E E' : E →* E') (Additive.toMul (a : Rep.ofAlgebraAutOnUnits F E))) :=
    Additive.toMul.injective (Units.ext (IsScalarTower.algebraMap_apply F E E' _))
  refine Additive.ofMul.injective (TateCohomology.eq_of_hOneQModZIsoHom_apply_eq fun χ ↦ ?_)
  -- `χ`, read on `Gal(E'/F)ᵃᵇ` through the restriction, is its inflation `inf χ`
  have hres := congrArg (fun f ↦ f.hom χ (Additive.ofMul
    (LocalField.normResidueMulEquiv F E' (QuotientGroup.mk x))))
    (hOneQModZIsoHom_naturality (groupCohomology.galoisRestrictHom F F E E'))
  -- `inf(δχ) = δ(inf χ)`
  have hδ : (hTwoZIsoHOneQModZ Gal(E/F)).inv ≫
      hTwoZInduced (groupCohomology.galoisRestrictHom F F E E') =
      hOneQZInduced (groupCohomology.galoisRestrictHom F F E E') ≫
        (hTwoZIsoHOneQModZ Gal(E'/F)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (hTwoZIsoHOneQModZ_naturality _).symm
  have hδχ : (hTwoZInduced (groupCohomology.galoisRestrictHom F F E E')).hom
      ((hTwoZIsoHOneQModZ Gal(E/F)).inv.hom χ) =
      (hTwoZIsoHOneQModZ Gal(E'/F)).inv.hom
        ((hOneQZInduced (groupCohomology.galoisRestrictHom F F E E')).hom χ) :=
    congrArg (fun f ↦ f.hom χ) hδ
  -- NSW (7.2.12) for `E' / F` and `E / F`, inflation of the cup class, `inv ∘ inf = inv`
  refine hres.trans ((LocalField.char_normResidueMulEquiv_eq_inv_cup F E' x b rfl _).trans ?_)
  rw [LocalField.char_normResidueMulEquiv_eq_inv_cup F E x a rfl χ, ← LocalField.inv_inf F E E',
    groupCohomology.galoisUnitsMap_map_intHomOfInvariant F E E' a b hab, hδχ]
  rfl

namespace IsGlobalField.Place

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- **The local symbol at a finite place `w ∣ v`, through local-cft**: read in `Gal(L/K)ᵃᵇ`, the
local symbol `(x, L_w/K_v)` (`Place.localSymbol`) is local-cft's `LocalField.normResidueMulEquiv`
of `L_w / K_v`, for the algebra `K_v → L_w` of `w ∣ v` (`FinitePlace.instAlgebraCompletion`),
followed by the restriction `Gal(L_w/K_v) → Gal(L/K)`. After `v := w|_K` both sides unfold by
`localSymbol_comap` and `localSymbolComap_inl_apply`. (NSW (7.2.11); bookkeeping.)

The statement keeps a variable place `v`, so that a user's `K_v` is not replaced by the
completion at `w|_K`: built in a concrete context (`K = ℚ`, where `Nontrivial ℚ` is
`Rat.nontrivial`), the restriction `w|_K` carries another algebraicity proof than in the generic
unfolding lemmas, and the kernel compares the two inside every instance argument of
`LocalField.normResidueMulEquiv` (seconds per check). Inside the proof the instance arguments are
first replaced by those of the unfolding lemmas. -/
-- blueprint: thm:local-symbol-cyclotomic
theorem map_restrictGal_localSymbol_inl [IsGlobalField K] [FiniteDimensional K L]
    [IsGalois K L] (v : FinitePlace K) (w : FinitePlace L) [w.LiesOver v]
    [Place.LiesOver (Sum.inl w : Place L) (.inl v)] [IsGalois v.completion w.completion]
    (x : (v.completion)ˣ) :
    Group.Abelianization.map (restrictGal (.inl v) (.inl w)) (localSymbol (.inl v) (.inl w) x) =
      Group.Abelianization.map (groupCohomology.galoisRestrictHom K v.completion L w.completion)
        (LocalField.normResidueMulEquiv v.completion w.completion (QuotientGroup.mk x)) := by
  obtain rfl : v = w.comap K := (Subtype.ext ‹w.LiesOver v›.comap_eq).symm
  -- the instance arguments of the unfolding lemmas
  obtain rfl : ‹w.LiesOver (w.comap K)› = FinitePlace.liesOver_comap w := rfl
  obtain rfl : ‹Place.LiesOver (Sum.inl w : Place L) (.inl (w.comap K))› = liesOver_comap _ := rfl
  obtain rfl : ‹IsGalois (w.comap K).completion w.completion› =
    FinitePlace.isGalois_completion K w := rfl
  -- the restriction `Gal(L_w/K_v) → Gal(L/K)` is `τ ↦ τ|_L`
  have hf : restrictGal (.inl (w.comap K)) (.inl w) (h := liesOver_comap _) =
      groupCohomology.galoisRestrictHom K (w.comap K).completion L w.completion :=
    MonoidHom.ext fun _ ↦ rfl
  rw [hf]
  exact congrArg _ ((DFunLike.congr_fun (localSymbol_comap (K := K) (.inl w)) x).trans
    (localSymbolComap_inl_apply K w x))

end IsGlobalField.Place

namespace IsCyclotomicExtension.Rat

open IsGlobalField

variable {ℓ₀ r : ℕ} [hℓ₀ : Fact ℓ₀.Prime] (F : Type) [Field F] [NumberField F]
  [hF : IsCyclotomicExtension {ℓ₀ ^ r} ℚ F] [IsGalois ℚ F]

include hF in
/-- For `F = ℚ(ζ_{ℓ₀^r})` and a positive integer `n` prime to `ℓ₀`, the local symbol of `n` at a
place `w ∣ ℓ₀`, read in `Gal(F/ℚ)`, is `σ_n⁻¹`: the reciprocity law gives `(n, F/ℚ) = 1`
(`Rat.normResidueSymbol_eq_one_cyclotomic`), the local symbols away from `ℓ₀` multiply to `σ_n`
(`normResidueSymbol_natCast`), and the symbol at `ℓ₀` does not depend on the place `w ∣ ℓ₀`
(`map_restrictGal_localSymbol_eq`). (NSW (8.1.15) proof, case `k = ℚ`, read backwards: there the
ramified symbol at `ℓ₀` is the input of the reciprocity law.) -/
-- blueprint: thm:local-symbol-cyclotomic
theorem map_restrictGal_localSymbol_natCast (𝔭₀ : HeightOneSpectrum ℤ)
    (h𝔭₀ : (ℓ₀ : ℤ) ∈ 𝔭₀.asIdeal) (v₀ : Place ℚ) (hv₀ : v₀ = .inl (𝔭₀.toFinitePlace ℚ))
    (w : Place F) [w.LiesOver v₀] (n : ℕ) (hn : n.Coprime ℓ₀) (hn0 : (n : ℚ) ≠ 0) :
    Group.Abelianization.map (Place.restrictGal v₀ w)
        (Place.localSymbol v₀ w (IdeleGroup.component ℚ v₀
          (IdeleGroup.unitEmbedding ℚ (Units.mk0 (n : ℚ) hn0)))) =
      (Group.Abelianization.of ((galEquivZMod (ℓ₀ ^ r) F).symm
        (ZMod.unitOfCoprime n (Nat.Coprime.pow_right r hn))))⁻¹ := by
  have h := normResidueSymbol_natCast (r := r) F 𝔭₀ h𝔭₀ v₀ hv₀ n hn hn0
  rw [Rat.normResidueSymbol_eq_one_cyclotomic (ℓ₀ ^ r) F] at h
  rw [map_restrictGal_localSymbol_eq _ v₀ w (Place.over F v₀)]
  exact eq_inv_of_mul_eq_one_right h.symm

end IsCyclotomicExtension.Rat

open IsGlobalField in
/-- **Ramified cyclotomic local symbols**: let `v` be the finite place of `ℚ` above the prime `p`
and `L = ℚ_p(ζ_{p^r})`. The local norm residue isomorphism of `L / ℚ_p` sends a unit `u ∈ ℤ_pˣ` to
`σ_{u⁻¹}` (`σ_{u⁻¹} ζ = ζ^k` on `μ_{p^r}` for `k u ≡ 1 mod p^r`) and `p` to `1`. (An input of NSW
(8.1.15) for `k = ℚ`, deferred there to a Lubin–Tate computation that local-cft does not contain.
Here, following task gcft-267, it is a corollary of the global law.)

`p = N(1 - ζ)` is a norm (`Padic.mem_range_norm_cyclotomic_iff`). For `r ≥ 1` the integer `k` is
prime to `p` (`σ ζ = ζ ^ k` is a primitive `p^r`-th root of unity) and `k u ∈ 1 + p^rℤ_p` is a
norm, so `(u, L/ℚ_p) = (k, L/ℚ_p)⁻¹`. The global field `F = ℚ(ζ_{p^r})` has a place `w ∣ p` with
`F_w ≅ L` over `ℚ_p` (`IsCyclotomicExtension.completion`); `σ` transported to `F_w` is `τ`,
`τ|_F = σ_k`, and by the reciprocity law for `F / ℚ` the local symbol of `k` at `w`, read in
`Gal(F/ℚ)`, is `σ_k⁻¹` (`IsCyclotomicExtension.Rat.map_restrictGal_localSymbol_natCast`, Frobenius
values at the primes `ℓ ≠ p`, `k > 0` at `∞`). As `Gal(F_w/ℚ_p)` restricts injectively to `F`
(`F` is dense in `F_w`), `(k, F_w/ℚ_p) = τ⁻¹`, and the symbol of `L` is its restriction
(`LocalField.map_galoisRestrictHom_normResidueMulEquiv`): `(k, L/ℚ_p) = σ⁻¹`. Deviation from the
blueprint sketch: `k` itself replaces an integer `a ≡ u mod p^r`. -/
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
        LocalField.normResidueMulEquiv v.completion L (QuotientGroup.mk π) = 1 := by
  refine ⟨fun u hu k hk σ hσ ↦ ?_, fun π hπ ↦ ?_⟩
  swap
  · -- `p = N(1 - ζ)` is a norm
    rw [MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff,
      Padic.mem_range_norm_cyclotomic_iff p r v hv L]
    exact ⟨1, 1, one_mem _, by simp, by simp [hπ]⟩
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- `r = 0`: `L = ℚ_p`, the Galois group is trivial
    have : IsCyclotomicExtension {1} v.completion L := by
      simpa using ‹IsCyclotomicExtension {p ^ 0} v.completion L›
    have hbot := IsCyclotomicExtension.singleton_one v.completion L
    have : Subsingleton Gal(L/v.completion) := ⟨fun σ₁ σ₂ ↦ AlgEquiv.ext fun x ↦ by
      obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 (hbot ▸ Algebra.mem_top : x ∈ (⊥ : Subalgebra _ L))
      rw [AlgEquiv.commutes, AlgEquiv.commutes]⟩
    obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective
      (LocalField.normResidueMulEquiv v.completion L (QuotientGroup.mk u))
    rw [← hτ]
    exact congrArg Group.Abelianization.of (Subsingleton.elim τ σ)
  -- `r ≥ 1`: `k` is prime to `p`, `σ` sending a primitive `p^r`-th root of unity `ζ` to `ζ ^ k`
  have hζ := IsCyclotomicExtension.zeta_spec (p ^ r) v.completion L
  have hkp : k.Coprime (p ^ r) := by
    have h1 := hζ.map_of_injective σ.injective
    rw [hσ _ hζ.pow_eq_one] at h1
    exact (hζ.pow_iff_coprime (pow_pos hp.pos r) k).1 h1
  have hkp' : k.Coprime p := Nat.Coprime.coprime_dvd_right (dvd_pow_self p hr.ne') hkp
  have hk0 : (k : ℚ) ≠ 0 := by
    refine Nat.cast_ne_zero.2 fun h ↦ hp.one_lt.ne' ?_
    rw [h, Nat.coprime_zero_left] at hkp'
    exact hkp'
  -- `v` is the place of `(p) ⊆ ℤ`
  obtain ⟨𝔭, h𝔭v⟩ := HeightOneSpectrum.exists_toFinitePlace_eq (R := ℤ) v (fun r ↦ by simp)
  have h𝔭 : (p : ℤ) ∈ 𝔭.asIdeal := by
    have h1 : 𝔭.valuation ℚ (p : ℚ) < 1 := by
      rw [← h𝔭v, HeightOneSpectrum.coe_toFinitePlace,
        HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at hv
      exact ((Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one).2 hv
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := ℚ)]
    simpa using h1
  -- `k` as a unit of `𝒪_v`
  set k' : (v.completion)ˣ :=
    Units.map (algebraMap ℚ v.completion : ℚ →* v.completion) (Units.mk0 (k : ℚ) hk0)
  have hk'val : (k' : v.completion) = k := by simp [k']
  have hk'unit : k' ∈ v.integers.toSubring.toSubmonoid.units := by
    have hk𝔭 : (k : ℤ) ∉ 𝔭.asIdeal := by
      rw [HeightOneSpectrum.Rat.asIdeal_eq_span_of_mem 𝔭 hp h𝔭, Ideal.mem_span_singleton,
        Int.natCast_dvd_natCast]
      exact fun h ↦ hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hkp'.symm h)
    obtain ⟨-, h2⟩ := HeightOneSpectrum.Rat.mem_toFinitePlace_of_not_mem 𝔭 hk𝔭
    rw [h𝔭v] at h2
    rw [Submonoid.mem_units_iff]
    refine ⟨(FinitePlace.algebraMap_mem_integers_iff v _).2 (by simp), ?_⟩
    rw [← map_inv]
    exact (FinitePlace.algebraMap_mem_integers_iff v _).2 (by simpa using h2)
  -- `k u ∈ 1 + p^r 𝒪_v` is a norm: `(u, L/ℚ_p) = (k, L/ℚ_p)⁻¹`
  have hnorm : k' * u ∈ (Units.map (Algebra.norm v.completion : L →* v.completion)).range :=
    (Padic.mem_range_norm_cyclotomic_iff p r v hv L _).2
      ⟨0, k' * u, Subgroup.mul_mem _ hk'unit hu, by rwa [Units.val_mul, hk'val], by simp⟩
  have hinv : LocalField.normResidueMulEquiv v.completion L (QuotientGroup.mk u) =
      (LocalField.normResidueMulEquiv v.completion L (QuotientGroup.mk k'))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by
      rw [← map_mul, ← QuotientGroup.mk_mul, MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff]
      exact hnorm)
  rw [hinv]
  -- the global cyclotomic field `F = ℚ(ζ_{p^r})` and a place `w ∣ v`
  obtain ⟨F, _, _, _⟩ : ∃ (F : Type) (_ : Field F) (_ : NumberField F),
      IsCyclotomicExtension {p ^ r} ℚ F :=
    ⟨CyclotomicField (p ^ r) ℚ, inferInstance, inferInstance,
      CyclotomicField.isCyclotomicExtension (p ^ r) ℚ⟩
  have : IsGalois ℚ F := IsCyclotomicExtension.isGalois {p ^ r} ℚ F
  have : IsMulCommutative Gal(F/ℚ) := ⟨⟨fun a b ↦
    (IsCyclotomicExtension.Rat.galEquivZMod (p ^ r) F).injective (by
      rw [map_mul, map_mul, mul_comm])⟩⟩
  obtain ⟨w, hw⟩ := FinitePlace.exists_comap_eq (L := F) v
  have : w.LiesOver v := ⟨congrArg Subtype.val hw⟩
  have : Place.LiesOver (Sum.inl w : Place F) (.inl v) := ⟨congrArg Sum.inl hw⟩
  have : IsGalois v.completion w.completion :=
    let := FinitePlace.algebraOfLiesOver v w
    HeightOneSpectrum.adicCompletion.isGalois_of_liesOver ℚ F v.toHeightOneSpectrum
      w.toHeightOneSpectrum
  -- `L ≅ F_w` over `ℚ_p`: both are `ℚ_p(ζ_{p^r})` (`IsCyclotomicExtension.completion`)
  have : IsCyclotomicExtension {p ^ r} v.completion w.completion :=
    IsCyclotomicExtension.completion v w
  let e : L ≃ₐ[v.completion] w.completion :=
    IsCyclotomicExtension.algEquiv {p ^ r} _ L w.completion
  let : Algebra L w.completion := e.toRingHom.toAlgebra
  have : IsScalarTower v.completion L w.completion :=
    .of_algebraMap_eq fun x ↦ (e.commutes x).symm
  -- `σ`, transported to `F_w`: `τ ζ = ζ ^ k` on the `p^r`-th roots of unity of `F_w`
  set τ := AlgEquiv.autCongr e σ with hτdef
  have hτ (ζ : w.completion) (h1 : ζ ^ (p ^ r) = 1) : τ ζ = ζ ^ k := by
    rw [hτdef, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      hσ _ (by rw [← map_pow, h1, map_one]), map_pow, AlgEquiv.apply_symm_apply]
  -- the restriction of `τ` to `L` is `σ`
  have hρ : groupCohomology.galoisRestrictHom v.completion v.completion L w.completion τ = σ := by
    refine AlgEquiv.ext fun y ↦ e.injective ?_
    have h1 := AlgEquiv.restrictNormal_commutes (τ.restrictScalars v.completion) L y
    rw [AlgEquiv.restrictScalars_apply] at h1
    refine h1.trans ?_
    rw [hτdef, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
    exact congrArg (fun z ↦ e (σ z)) (e.symm_apply_apply y)
  -- the restriction of `τ` to `F` is `σ_k`
  set ζF := IsCyclotomicExtension.zeta (p ^ r) ℚ F
  have hζF : IsPrimitiveRoot ζF (p ^ r) := IsCyclotomicExtension.zeta_spec (p ^ r) ℚ F
  have hres : groupCohomology.galoisRestrictHom ℚ v.completion F w.completion τ =
      (IsCyclotomicExtension.Rat.galEquivZMod (p ^ r) F).symm (ZMod.unitOfCoprime k hkp) := by
    rw [MulEquiv.eq_symm_apply]
    refine Units.ext ((IsCyclotomicExtension.Rat.coe_galEquivZMod_eq_of_apply_eq_pow F _ k
      ((algebraMap F w.completion).injective ?_)).trans (ZMod.coe_unitOfCoprime k hkp).symm)
    rw [map_pow]
    refine (AlgEquiv.restrictNormal_commutes (τ.restrictScalars ℚ) F ζF).trans ?_
    exact hτ _ (by rw [← map_pow, hζF.pow_eq_one, map_one])
  -- the restriction to `F` is injective: `F` is dense in `F_w`
  have hinj : Function.Injective
      (groupCohomology.galoisRestrictHom ℚ v.completion F w.completion) := by
    refine (injective_iff_map_eq_one _).2 fun τ' hτ' ↦ AlgEquiv.ext <| congrFun <|
      (HeightOneSpectrum.denseRange_algebraMap F w.toHeightOneSpectrum).equalizer
        (FinitePlace.continuous_algEquiv_completion τ') continuous_id (funext fun x ↦ ?_)
    have h1 := AlgEquiv.restrictNormal_commutes (τ'.restrictScalars ℚ) F x
    have h2 : (τ'.restrictScalars ℚ).restrictNormal F = 1 := hτ'
    rw [h2, AlgEquiv.one_apply, AlgEquiv.restrictScalars_apply] at h1
    exact h1.symm
  -- the global law: the local symbol of `k` at `w`, read in `Gal(F/ℚ)`, is `σ_k⁻¹`
  have hD := IsCyclotomicExtension.Rat.map_restrictGal_localSymbol_natCast (r := r) F 𝔭 h𝔭
    (.inl v) (congrArg Sum.inl h𝔭v.symm) (.inl w) k hkp' hk0
  have hk'eq : IdeleGroup.component ℚ (.inl v)
      (IdeleGroup.unitEmbedding ℚ (Units.mk0 (k : ℚ) hk0)) = k' :=
    IdeleGroup.component_unitEmbedding _ _
  rw [hk'eq, Place.map_restrictGal_localSymbol_inl] at hD
  -- so `(k, F_w/ℚ_p) = τ⁻¹`
  have hglob : LocalField.normResidueMulEquiv v.completion w.completion
      (QuotientGroup.mk k') = (Group.Abelianization.of τ)⁻¹ := by
    refine Group.Abelianization.map_injective_of_injective _ hinj (hD.trans ?_)
    rw [map_inv, Group.Abelianization.map_of, hres]
  -- the symbol of `L` is the restriction of that of `F_w`
  rw [← LocalField.map_galoisRestrictHom_normResidueMulEquiv v.completion L w.completion k',
    hglob, map_inv, Group.Abelianization.map_of, hρ, inv_inv]

/-! ### The reciprocity law for cyclic extensions -/

/-- The **corestriction of the Galois cohomology of units** `Hⁿ(Gal(L/K'), Lˣ) → Hⁿ(Gal(L/K), Lˣ)`
for `K ⊆ K' ⊆ L` with `L / K` finite: CFT_clean's `TateCohomology.cor` for the subgroup
`Gal(L/K') ≤ Gal(L/K)`, the image of the injective `AlgEquiv.restrictScalarsHom` (Mathlib's
`AlgEquiv.restrictScalarsHom_injective`), after relabelling the group along
`Gal(L/K') ≃* Gal(L/K')|_{Gal(L/K)}`; the coefficient map is the identity of `Lˣ`, as
`σ ∈ Gal(L/K')` acts on `Lˣ` as its image in `Gal(L/K)`. The units analogue of
`IsGlobalField.IdeleGroup.cor`, next to local-cft's change-of-layer maps
`groupCohomology.galoisUnitsMap` (a local-cft candidate, `dashboard/upstream-suggestions.md` S81).
(NSW I §5: corestriction; used in the proof of (8.1.15), the reduction to `ℚ`.) -/
-- blueprint: thm:sum-inv-zero-cyclic
def groupCohomology.galoisUnitsCor (K L K' : Type) [Field K] [Field L] [Field K'] [Algebra K L]
    [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L] [FiniteDimensional K L] (n : ℕ) :
    groupCohomology (Rep.ofAlgebraAutOnUnits K' L) n ⟶
      groupCohomology (Rep.ofAlgebraAutOnUnits K L) n :=
  let f : Gal(L/K') →* Gal(L/K) := AlgEquiv.restrictScalarsHom K
  let e : Gal(L/K') ≃* f.range :=
    MonoidHom.ofInjective (f := f) (AlgEquiv.restrictScalarsHom_injective K)
  letI : Fintype (Gal(L/K) ⧸ f.range) := Fintype.ofFinite _
  groupCohomology.map e.symm.toMonoidHom
      (Rep.ofHom
        { toLinearMap := LinearMap.id
          isIntertwining' := fun g ↦ LinearMap.ext fun (x : Additive Lˣ) ↦
            congrArg Additive.ofMul (Units.ext (congrArg (fun σ : Gal(L/K) ↦ σ (x.toMul : L))
              (congrArg Subtype.val (e.apply_symm_apply g)))) }) n ≫
    TateCohomology.cor (Rep.ofAlgebraAutOnUnits K L) f.range n

/-- **The diagonal embedding commutes with corestriction**: for `K ⊆ K' ⊆ L`, the map
`H²(Gal(L/K'), Lˣ) → H²(Gal(L/K'), J_L)` of `Lˣ → J_L` (`IdeleClassGroup.shortComplex`) followed by
the idèlic corestriction `IdeleGroup.cor` is the corestriction of units
`groupCohomology.galoisUnitsCor` followed by the map of `Lˣ → J_L` for `Gal(L/K)`. The relabellings
of the group compose with the coefficient map to `groupCohomology.map`s of the same map
`x ↦ ι_L(x)` (`groupCohomology.map_comp`, `groupCohomology.map_congr`), and corestriction is natural
in the coefficients (CFT_clean's `TateCohomology.cor_naturality`). (NSW I §5: corestriction is
natural in the coefficient module, so it commutes with the maps induced by `Kˣ ⊆ I_K`; used in the
proof of (8.1.15).) -/
-- blueprint: thm:sum-inv-zero-cyclic
theorem IsGlobalField.IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_cor
    (K L K' : Type) [Field K] [Field L] [Field K'] [Algebra K L] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] [FiniteDimensional K L] [IsGlobalField L] :
    (groupCohomology.functor ℤ Gal(L/K') 2).map (IdeleClassGroup.shortComplex K' L).f ≫
        IdeleGroup.cor K L K' =
      groupCohomology.galoisUnitsCor K L K' 2 ≫
        (groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f := by
  -- the subgroup `Gal(L/K') ≤ Gal(L/K)` and the relabelling maps of `J_L` and of `Lˣ`
  let f : Gal(L/K') →* Gal(L/K) := AlgEquiv.restrictScalarsHom K
  let e : Gal(L/K') ≃* f.range :=
    MonoidHom.ofInjective (f := f) (AlgEquiv.restrictScalarsHom_injective K)
  let : Fintype (Gal(L/K) ⧸ f.range) := Fintype.ofFinite _
  let ι : Rep.res e.symm.toMonoidHom (IdeleGroup.galRep K' L) ⟶
      Rep.res f.range.subtype (IdeleGroup.galRep K L) :=
    Rep.ofHom
      { toLinearMap := LinearMap.id
        isIntertwining' := fun g ↦ LinearMap.ext fun (x : Additive (IdeleGroup L)) ↦
          congrArg Additive.ofMul
            ((IdeleGroup.restrictScalars_smul K (e.symm g) x.toMul).symm.trans
              (congrArg (· • x.toMul) (congrArg Subtype.val (e.apply_symm_apply g)))) }
  let ιu : Rep.res e.symm.toMonoidHom (Rep.ofAlgebraAutOnUnits K' L) ⟶
      Rep.res f.range.subtype (Rep.ofAlgebraAutOnUnits K L) :=
    Rep.ofHom
      { toLinearMap := LinearMap.id
        isIntertwining' := fun g ↦ LinearMap.ext fun (x : Additive Lˣ) ↦
          congrArg Additive.ofMul (Units.ext (congrArg (fun σ : Gal(L/K) ↦ σ (x.toMul : L))
            (congrArg Subtype.val (e.apply_symm_apply g)))) }
  -- relabel, then move the coefficient map past the corestriction
  refine (Category.assoc _ (groupCohomology.map e.symm.toMonoidHom ι 2) _).symm.trans ?_
  refine (congrArg (· ≫ TateCohomology.cor (IdeleGroup.galRep K L) f.range 2)
    (((groupCohomology.map_comp _ _ _ _ 2).symm.trans ?_).trans
      (groupCohomology.map_comp e.symm.toMonoidHom (MonoidHom.id f.range) ιu
        ((Rep.resFunctor f.range.subtype).map (IdeleClassGroup.shortComplex K L).f) 2))).trans ?_
  · exact groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl) 2
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (groupCohomology.map e.symm.toMonoidHom ιu 2 ≫ ·)
    (TateCohomology.cor_naturality (IdeleClassGroup.shortComplex K L).f f.range 2).symm).trans ?_
  exact (Category.assoc _ _ _).symm

/-- The diagonal embedding commutes with corestriction, on elements: the elementwise form of
`IsGlobalField.IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_cor`. (NSW I §5; used
in the proof of (8.1.15).) -/
-- blueprint: thm:sum-inv-zero-cyclic
theorem IsGlobalField.IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_cor_apply
    (K L K' : Type) [Field K] [Field L] [Field K'] [Algebra K L] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] [FiniteDimensional K L] [IsGlobalField L]
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K' L) 2) :
    (IdeleGroup.cor K L K').hom
        (((groupCohomology.functor ℤ Gal(L/K') 2).map (IdeleClassGroup.shortComplex K' L).f).hom
          x) =
      ((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom
        ((groupCohomology.galoisUnitsCor K L K' 2).hom x) :=
  congrArg (fun f ↦ f.hom x)
    (IsGlobalField.IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_cor K L K')

/-- **Corestriction preserves the idèlic invariant of a global class**: for `K ⊆ K' ⊆ L` and
`x ∈ H²(Gal(L/K'), Lˣ)`, `inv_{L/K}(cor x) = inv_{L/K'}(x)` in `ℚ/ℤ`: the idèlic identity
`IdeleGroup.inv_cor` after the commutation of the diagonal embedding with corestriction
(`IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_cor_apply`). (NSW (8.1.10); used
in the proof of (8.1.15).) -/
-- blueprint: thm:sum-inv-zero-cyclic
theorem IsGlobalField.inv_galoisUnitsCor (K L K' : Type) [Field K] [Field L] [Field K']
    [Algebra K L] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L] [IsGlobalField K]
    [IsGlobalField K'] [IsGlobalField L] [FiniteDimensional K K'] [FiniteDimensional K L]
    [IsGalois K L] [FiniteDimensional K' L] [IsGalois K' L]
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K' L) 2) :
    (IdeleGroup.inv K L (((groupCohomology.functor ℤ Gal(L/K) 2).map
        (IdeleClassGroup.shortComplex K L).f).hom
          ((groupCohomology.galoisUnitsCor K L K' 2).hom x)) : QModZ) =
      IdeleGroup.inv K' L (((groupCohomology.functor ℤ Gal(L/K') 2).map
        (IdeleClassGroup.shortComplex K' L).f).hom x) := by
  rw [← IsGlobalField.IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_cor_apply]
  exact IdeleGroup.inv_cor K L _

/-- A finite extension `L` of a number field `K` lies in a finite Galois extension `N` of `ℚ`: the
normal closure of `L / ℚ` inside `ℚˢᵉᵖ` (Mathlib's `IntermediateField.normalClosure`), `L`
embedded by `IsSepClosed.lift`. The fields are abstract types, as in
`Rat.exists_isCyclotomicExtension_compositum`. (Not in NSW; bookkeeping for the reduction of
(8.1.15) to `k = ℚ`.) -/
-- blueprint: thm:sum-inv-zero-cyclic
theorem NumberField.exists_isGalois_rat_of_finiteDimensional (K L : Type) [Field K] [Field L]
    [Algebra K L] [NumberField K] [FiniteDimensional K L] :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N) (_ : Algebra K N) (_ : Algebra L N)
      (_ : IsScalarTower K L N), IsGalois ℚ N := by
  have : NumberField L := NumberField.of_module_finite K L
  -- `L` inside `ℚˢᵉᵖ`, and the normal closure `N` of its image
  let : Algebra L (SeparableClosure ℚ) :=
    (IsSepClosed.lift : L →ₐ[ℚ] SeparableClosure ℚ).toAlgebra
  have : IsScalarTower ℚ L (SeparableClosure ℚ) := IsScalarTower.of_algHom _
  let N := IntermediateField.normalClosure ℚ L (SeparableClosure ℚ)
  let : Algebra L N := normalClosure.algebra ℚ L (SeparableClosure ℚ)
  have : NumberField N := NumberField.of_module_finite ℚ N
  let : Algebra K N := ((algebraMap L N).comp (algebraMap K L)).toAlgebra
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance,
    .of_algebraMap_eq fun _ ↦ rfl, inferInstance⟩

/-- **The reciprocity law for number fields**: for a finite Galois extension `L / K` of a number
field, `∑_v inv_v(x) = 0` for every `x ∈ H²(Gal(L/K), Lˣ)`. NSW's reduction to `ℚ`: inflate `x` to a
finite Galois `N / ℚ` containing `L` (`NumberField.exists_isGalois_rat_of_finiteDimensional`;
`inv_{N/K} ∘ inf = inv_{L/K}`, `IsGlobalField.inv_galoisUnitsMap_inf`); then
`inv_{N/K} = inv_{N/ℚ} ∘ cor` (`IsGlobalField.inv_galoisUnitsCor`), and `inv_{N/ℚ}` vanishes on the
global classes by the reciprocity law over `ℚ` (`Rat.inv_map_units_eq_zero`). (NSW (8.1.15) proof,
number fields. The reduction does not use that `L / K` is cyclic, so it is stated for every finite
Galois `L / K`.) -/
-- blueprint: thm:sum-inv-zero-cyclic
theorem NumberField.inv_map_units_eq_zero (K L : Type) [Field K] [Field L] [Algebra K L]
    [NumberField K] [IsGlobalField L] [FiniteDimensional K L] [IsGalois K L]
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    IsGlobalField.IdeleGroup.inv K L
      (((groupCohomology.functor ℤ Gal(L/K) 2).map
        (IsGlobalField.IdeleClassGroup.shortComplex K L).f).hom x) = 0 := by
  obtain ⟨N, _, _, _, _, _, _⟩ := NumberField.exists_isGalois_rat_of_finiteDimensional K L
  have : FiniteDimensional K N := Module.Finite.of_restrictScalars_finite ℚ K N
  have : FiniteDimensional L N := Module.Finite.of_restrictScalars_finite K L N
  have : IsGalois K N := IsGalois.tower_top_of_isGalois ℚ K N
  -- `inv_{L/K}(x) = inv_{N/K}(inf x) = inv_{N/ℚ}(cor (inf x)) = 0`
  refine Subtype.ext ((IsGlobalField.inv_galoisUnitsMap_inf K L N x).symm.trans ?_)
  rw [← IsGlobalField.inv_galoisUnitsCor ℚ N K, Rat.inv_map_units_eq_zero N]
  rfl

/-- **The reciprocity law for a cyclic extension whose norm residue symbol is trivial on `Kˣ`**: if
`L / K` is cyclic and `(a, L/K) = 1` for every `a ∈ Kˣ`, then `∑_v inv_v(x) = 0` for every
`x ∈ H²(G, Lˣ)`. By periodicity `x = ā ∪ δχ` with `a ∈ (Lˣ)^G = Kˣ`
(`groupCohomology.exists_forall_eq_map_intHomOfInvariant_of_isCyclic`, Galois descent
`IsGalois.mem_range_algebraMap_iff_fixed`), and `inv_{L/K}(ā ∪ δχ) = χ((a, L/K)) = 0`
(`IsGlobalField.char_normResidueSymbol_eq_inv_units`, NSW (8.1.11)). (NSW (8.1.15) proof, the
step from the classes `ā ∪ δχ` of a cyclic extension to the local symbols.) -/
-- blueprint: thm:sum-inv-zero-cyclic
theorem IsGlobalField.inv_map_units_eq_zero_of_forall_normResidueSymbol_eq_one (K L : Type)
    [Field K] [Field L] [Algebra K L] [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)]
    (h : ∀ a : Kˣ, IdeleGroup.normResidueSymbol K L (IdeleGroup.unitEmbedding K a) = 1)
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    IdeleGroup.inv K L
      (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom x) =
      0 := by
  -- periodicity: `x = a ∪ δχ` with `a ∈ (Lˣ)^G = Kˣ`
  obtain ⟨χ, -, hper⟩ := groupCohomology.exists_forall_eq_map_intHomOfInvariant_of_isCyclic
    Gal(L/K)
  obtain ⟨a, rfl⟩ := hper _ x
  obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
    ((Additive.toMul (a : Rep.ofAlgebraAutOnUnits K L) : Lˣ) : L)).2 fun σ ↦
      congrArg (fun u : Additive Lˣ ↦ ((Additive.toMul u : Lˣ) : L)) (a.property σ)
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hb
    exact (Additive.toMul (a : Rep.ofAlgebraAutOnUnits K L)).ne_zero hb.symm
  have ha : (a : Rep.ofAlgebraAutOnUnits K L) =
      Additive.ofMul (Units.map (algebraMap K L : K →* L) (Units.mk0 b hb0)) :=
    Additive.toMul.injective (Units.ext hb.symm)
  -- `inv(a ∪ δχ) = χ((a, L/K)) = 0`
  have hg := char_normResidueSymbol_eq_inv_units (Units.mk0 b hb0) a ha χ
  rw [h, ofMul_one, map_zero] at hg
  exact Subtype.ext (((AddEquiv.map_eq_zero_iff _).1 hg.symm).trans (ZeroMemClass.coe_zero _).symm)

open IsGlobalField in
/-- **The reciprocity law for function fields**: for a finite Galois extension `L / K` of a global
field of characteristic `p`, `∑_v inv_v(x) = 0` for every `x ∈ H²(Gal(L/K), Lˣ)`. NSW's proof: the
local components `x_v` vanish outside a finite set `S` of places
(`IdeleGroup.finite_setOf_localComponent_ne_zero`), and for `r = [L : K] ∏_{v ∈ S} deg v` the
constant-field extension `M = K 𝔽_{q^r}` (cyclic, `FunctionField.isCyclic_constantFieldExtension`)
has local degree `r / gcd(r, deg v) = r / deg v` at the places over `v ∈ S`
(`FunctionField.localDegree_constantFieldExtension`), a multiple of `[L : K]`, hence of
`[L_w : K_v]` (`Place.finrank_completion_dvd_finrank`). So the inflation of `x` to the compositum
`N = LM ⊆ Kˢᵉᵖ` is the inflation of a class `y` of `M`
(`IsGlobalField.galoisUnitsMap_mem_range_of_localDegree_dvd`: the Hasse principle for `N / M` and
inflation–restriction), `inv_{L/K}(x) = inv_{M/K}(y)` (`IsGlobalField.inv_galoisUnitsMap_inf`), and
`inv_{M/K}(y) = 0` by `IsGlobalField.inv_map_units_eq_zero_of_forall_normResidueSymbol_eq_one` and
reciprocity for constant-field extensions
(`FunctionField.normResidueSymbol_eq_one_constantFieldExtension`). There are no infinite places
(`NumberField.InfinitePlace.isEmpty_of_charP`). (NSW (8.1.15) proof, function fields: by
(8.1.14)(i) for the constant-field `Ẑ`-extension, `α` comes from a constant-field extension. The
argument does not use that `L / K` is cyclic, so it is stated for every finite Galois `L / K`.) -/
-- blueprint: thm:sum-inv-zero-cyclic
theorem FunctionField.inv_map_units_eq_zero (K L : Type) [Field K] [Field L] [Algebra K L]
    [IsGlobalField K] [IsGlobalField L] (p : ℕ) [Fact p.Prime] [CharP K p] [FiniteDimensional K L]
    [IsGalois K L] (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    IsGlobalField.IdeleGroup.inv K L
      (((groupCohomology.functor ℤ Gal(L/K) 2).map
        (IsGlobalField.IdeleClassGroup.shortComplex K L).f).hom x) = 0 := by
  -- the finite set `S` of places `v` with `x_v ≠ 0`
  obtain ⟨S, hS⟩ : ∃ S : Finset (Place K), ∀ v, v ∈ S ↔
      (IdeleGroup.localComponent K L v (Place.over L v)).hom
        (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom x) ≠
        0 :=
    ⟨_, fun v ↦ (IdeleGroup.finite_setOf_localComponent_ne_zero K L _).mem_toFinset⟩
  -- `r = [L : K] ∏_{v ∈ S} deg v` and `M = K 𝔽_{q^r}`
  let g : Place K → ℕ := Sum.elim (fun v ↦ v.degree) fun _ ↦ 1
  have hg (v : Place K) : 0 < g v := by
    rcases v with v | v
    exacts [FinitePlace.degree_pos K p v, one_pos]
  have hr : 0 < Module.finrank K L * ∏ v ∈ S, g v :=
    Nat.mul_pos Module.finrank_pos (Finset.prod_pos fun v _ ↦ hg v)
  set r := Module.finrank K L * ∏ v ∈ S, g v
  set M := FunctionField.constantFieldExtension K r
  obtain ⟨_, _, _, -⟩ := FunctionField.isCyclic_constantFieldExtension K p r hr
  -- `[L_w : K_v] ∣ [L : K] ∣ r / gcd(r, deg v) = [M_u : K_v]` at the places `u` over `S`
  have hdiv (u : Place M) (hu : u.comap K ∈ S) :
      (Place.over L (u.comap K)).localDegree K ∣ u.localDegree K := by
    rcases u with u | u
    · rw [Place.localDegree_eq_finrank (Place.over L _) (Place.comap K (.inl u : Place M)),
        FunctionField.localDegree_constantFieldExtension K p r hr u]
      refine (Place.finrank_completion_dvd_finrank _ _).trans ?_
      have hdv : (u.comap K).degree ∣ ∏ v ∈ S, g v := Finset.dvd_prod_of_mem g hu
      rw [Nat.gcd_eq_right (hdv.trans (Dvd.intro_left _ rfl)), Nat.mul_div_assoc _ hdv]
      exact Dvd.intro _ rfl
    · exact (NumberField.InfinitePlace.isEmpty_of_charP K p).elim (u.comap (algebraMap K M))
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
  -- the inflation of `x` to `N` is the inflation of a class `y` of `M`
  obtain ⟨y, hy⟩ := galoisUnitsMap_mem_range_of_localDegree_dvd K L M N x fun u hu ↦
    hdiv u ((hS _).2 hu)
  have : IsGlobalField M := IsGlobalField.of_finiteDimensional K M
  have : IsGlobalField N := IsGlobalField.of_finiteDimensional K N
  have : FiniteDimensional L N := FiniteDimensional.right K L N
  have : FiniteDimensional M N := FiniteDimensional.right K M N
  -- `inv_{L/K}(x) = inv_{N/K}(inf x) = inv_{N/K}(inf y) = inv_{M/K}(y) = 0`
  refine Subtype.ext (((inv_galoisUnitsMap_inf K L N x).symm.trans ?_).trans
    (ZeroMemClass.coe_zero _).symm)
  rw [← hy, inv_galoisUnitsMap_inf K M N y,
    inv_map_units_eq_zero_of_forall_normResidueSymbol_eq_one K M
      (FunctionField.normResidueSymbol_eq_one_constantFieldExtension K p r hr) y]
  rfl

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- **The reciprocity law for cyclic extensions** (hard node 6): for `L / K` cyclic,
`H²(G, Lˣ) → H²(G, J_L) → (1/n)ℤ/ℤ` is zero. A case split on the global field `K`. Function fields:
the class comes from a constant-field extension, where `FunctionField.inv_map_units_eq_zero`
evaluates it by `FunctionField.normResidueSymbol_eq_one_constantFieldExtension`; number fields:
inflation and corestriction to `ℚ` as in NSW (`NumberField.inv_map_units_eq_zero`), then
`Rat.inv_map_units_eq_zero` (route of task gcft-267, no ramified local symbol;
`rem:lean-conventions`, F). Neither reduction uses that `L / K` is cyclic. (NSW (8.1.15), second
part.) -/
-- blueprint: thm:sum-inv-zero-cyclic
theorem inv_map_units_eq_zero_of_isCyclic [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]
    (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    IdeleGroup.inv K L
      (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom x) =
      0 := by
  obtain _ | ⟨p, _, _, _⟩ := IsGlobalField.out (K := K)
  · exact NumberField.inv_map_units_eq_zero K L x
  -- `K` has characteristic `p` through `𝔽_p(t) → K`
  have : CharP K p := charP_of_injective_algebraMap' (RatFunc (ZMod p)) p
  exact FunctionField.inv_map_units_eq_zero K L p x

/-- **The reciprocity law**: for every finite Galois `L / K`, `∑_v inv_v(x) = 0` for every global
Brauer class `x ∈ H²(G, Lˣ)`. NSW's reduction to the cyclic case: by (8.1.14)(i)
(`exists_isCyclic_mem_range_inflation`) there are a finite cyclic `M / K`, a finite Galois `N / K`
containing `L` and `M`, and `y ∈ H²(Gal(M/K), Mˣ)` with `inf x = inf y` in `H²(Gal(N/K), Nˣ)`. The
idèlic invariant is compatible with inflation (`inv_galoisUnitsMap_inf`, NSW (8.1.10)), so
`inv_{L/K}(x) = inv_{N/K}(inf x) = inv_{N/K}(inf y) = inv_{M/K}(y)`, which is `0` by the cyclic
case (`inv_map_units_eq_zero_of_isCyclic`). (NSW (8.1.15) proof: "without the assumption of `K|k`
being cyclic".) -/
-- blueprint: thm:sum-inv-zero
theorem inv_map_units_eq_zero [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    [IsGalois K L] (x : groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) :
    IdeleGroup.inv K L
      (((groupCohomology.functor ℤ Gal(L/K) 2).map (IdeleClassGroup.shortComplex K L).f).hom x) =
      0 := by
  -- a cyclic `M / K`, a finite Galois `N ⊇ L, M` and `y` with `inf x = inf y` in `H²(N/K)`
  obtain ⟨M, N, _, _, _, _, _, _, _, _, _, _, _, _, _, y, hy⟩ :=
    exists_isCyclic_mem_range_inflation K L x
  have : IsGlobalField M := of_finiteDimensional K M
  have : IsGlobalField N := of_finiteDimensional K N
  have : FiniteDimensional L N := FiniteDimensional.right K L N
  have : FiniteDimensional M N := FiniteDimensional.right K M N
  -- `inv_{L/K}(x) = inv_{N/K}(inf x) = inv_{N/K}(inf y) = inv_{M/K}(y) = 0`
  rw [← ZeroMemClass.coe_eq_zero, ← inv_galoisUnitsMap_inf K L N x, hy,
    inv_galoisUnitsMap_inf K M N y, inv_map_units_eq_zero_of_isCyclic K M y,
    ZeroMemClass.coe_zero]

end IsGlobalField
