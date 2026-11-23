/-
Copyright (c) 2026 Global Class Field Theory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Global Class Field Theory contributors
-/
module

public import GlobalClassFieldTheory.Foundations.AdeleRing
public import GlobalClassFieldTheory.Galois.DecompositionGroup
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations
public import LocalClassFieldTheory.Foundations.GaloisUnitsMap

import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-!
# The Galois action on adèles, idèles and idèle classes

For a finite extension `L / K` of global fields, `𝔸_K` embeds in `𝔸_L` componentwise, and for
`L / K` Galois the group `Gal(L/K)` acts on `𝔸_L`, `J_L` and `C_L` by permuting the places:
`(σx)_w = σ(x_{σ⁻¹w})`. The idèle group and the idèle class group become representations
`J_L, C_L : Rep ℤ Gal(L/K)`, with `0 → Lˣ → J_L → C_L → 0` short exact, `J_L^G = J_K` and, by
Hilbert 90, `C_L^G = C_K` (NSW VIII §1). The idèlic norm `N_{L/K} : J_L → J_K` is the product of the
local norms; it extends the field norm, `N_{L/K}(x) = ∏_{w ∣ v} N_{L_w/K_v}(x)` in `K_v`, and so
induces `N_{L/K} : C_L → C_K`.

## Main definitions

* `IsGlobalField.AdeleRing.map`, `IsGlobalField.IdeleGroup.map`: `𝔸_K → 𝔸_L`, `J_K → J_L`.
* `IsGlobalField.Place.completionEquivOfSMulEq`: for `σ • v = w`, the continuous extension
  `σ_v : L_v ≃+* L_w` of `σ ∈ Gal(L/K)`; at finite places it is
  `IsDedekindDomain.HeightOneSpectrum.adicCompletion.congr`, the extension of a ring isomorphism
  carrying one adic valuation to another to the adic completions.
* `IsGlobalField.AdeleRing.galAction`: `Gal(L/K)` acting on `𝔸_L`.
* `IsGlobalField.IdeleClassGroup.instMulDistribMulAction`: the induced action on `C_L`.
* `IsGlobalField.IdeleGroup.galRep`, `IsGlobalField.IdeleClassGroup.galRep`: `J_L`, `C_L` as
  `Rep ℤ Gal(L/K)`.
* `IsGlobalField.IdeleClassGroup.shortComplex`: `0 → Lˣ → J_L → C_L → 0`.
* `IsGlobalField.IdeleGroup.galRepInvariantsEquiv`,
  `IsGlobalField.IdeleClassGroup.galRepInvariantsEquiv`: the invariants of `J_L` and `C_L`.
* `IsGlobalField.IdeleClassGroup.map`: the transition map `C_K → C_L`.
* `IsGlobalField.IdeleClassGroup.galoisMap`: its effect on cohomology (inflation, restriction).
* `IsGlobalField.IdeleGroup.norm`, `IsGlobalField.IdeleClassGroup.norm`: idèlic norms.

## Main statements

* `IsGlobalField.AdeleRing.map_injective`, `IsGlobalField.AdeleRing.continuous_map`,
  `IsGlobalField.AdeleRing.map_algebraMap`, `IsGlobalField.IdeleGroup.map_injective`,
  `IsGlobalField.IdeleGroup.continuous_map`, `IsGlobalField.IdeleGroup.map_unitEmbedding`:
  `𝔸_K → 𝔸_L` and `J_K → J_L` are injective, continuous and extend `K → L`; on the way
  `IsGlobalField.Place.algebraMap_mem_integers_of_liesOver` (`K_v → L_w` maps `𝒪_v` into `𝒪_w`)
  and `IsGlobalField.Place.tendsto_comap_cofinite` (`w ↦ w|_K` has finite fibres).
* `IsGlobalField.AdeleRing.galAction_apply`, `IsGlobalField.AdeleRing.smul_apply`: the Galois
  action componentwise.
* `IsGlobalField.AdeleRing.continuous_galAction`, `IsGlobalField.IdeleGroup.continuous_galAction`
  (and the instances `IsGlobalField.AdeleRing.instContinuousConstSMul`,
  `IsGlobalField.IdeleGroup.instContinuousConstSMul`): `Gal(L/K)` acts on `𝔸_L` and `J_L` by
  homeomorphisms; `IsGlobalField.IdeleGroup.galAction_principalSubgroup`: it preserves `Lˣ`.
* `IsGlobalField.AdeleRing.smul_algebraMap`, `IsGlobalField.IdeleGroup.smul_unitEmbedding`: it
  extends the action on `L` (on `Lˣ`); `IsGlobalField.IdeleClassGroup.smul_mk`: the action on
  `C_L` on representatives.
* `IsGlobalField.Place.continuous_completionEquivOfSMulEq`,
  `IsGlobalField.Place.completionEquivOfSMulEq_algebraMap`,
  `IsGlobalField.Place.completionEquivOfSMulEq_mem_integers`,
  `IsGlobalField.Place.completionEquivOfSMulEq_one`,
  `IsGlobalField.Place.completionEquivOfSMulEq_trans`: `σ_v` is continuous, extends `σ`, maps
  `𝒪_v` into `𝒪_w` and is functorial in `σ`;
  `WithVal.uniformContinuous_congr`: a ring isomorphism carrying one valuation to another is
  uniformly continuous.
* `IsGlobalField.AdeleRing.smul_map`, `IsGlobalField.IdeleGroup.smul_map`,
  `IsGlobalField.AdeleRing.exists_map_eq_of_forall_smul_eq`,
  `IsGlobalField.IdeleGroup.exists_map_eq_of_forall_smul_eq`: for `L / K` finite Galois, the
  `Gal(L/K)`-invariant adèles and idèles of `L` are those of `K`, whence the isomorphism
  `IsGlobalField.IdeleGroup.galRepInvariantsEquiv` (pinned by
  `IsGlobalField.IdeleGroup.galRepInvariantsEquiv_symm_apply`); on the way
  `IsGlobalField.Place.mem_range_algebraMap_of_forall_completionEquivOfSMulEq` (`L_w^{G_w} = K_v`),
  `IsGlobalField.Place.exists_completionEquivOfSMulEq_eq` (every `τ ∈ Gal(L_w/K_v)` is some `σ_w`),
  `IsGlobalField.Place.completionEquivOfSMulEq_algebraMap_of_liesOver` (`σ_w` is the identity on
  `K_v`), `IsGlobalField.Place.algebraMap_mem_integers_iff_of_liesOver` (`𝒪_w ∩ K_v = 𝒪_v`) and
  `IsGlobalField.AdeleRing.exists_algebraMap_eq_of_forall_smul_eq` (the components of an invariant
  adèle at the places over `v` are one element of `K_v`).
* `IsGlobalField.IdeleClassGroup.shortComplex_shortExact`: `0 → Lˣ → J_L → C_L → 0` is exact; on
  the way `IsGlobalField.Place.instNonempty` (a global field has a place),
  `IsGlobalField.AdeleRing.instNontrivial` and `IsGlobalField.IdeleGroup.unitEmbedding_injective`
  (`Kˣ → J_K` is injective).
* `IsGlobalField.IdeleClassGroup.map_injective`, `IsGlobalField.IdeleClassGroup.map_comp`,
  `IsGlobalField.IdeleClassGroup.map_smul`: the transition maps `C_K → C_L` are injective (for
  every finite extension `L / K`), functorial in towers and Galois-equivariant; on the way
  `IsGlobalField.AdeleRing.map_map`, `IsGlobalField.IdeleGroup.map_map` (functoriality on adèles
  and idèles), `IsGlobalField.Place.comap_smul_eq_smul_comap` (`(σ w)|_F = τ (w|_F)` for
  `σ ∘ ι = ι ∘ τ`), `IsGlobalField.Place.completionEquivOfSMulEq_algebraMap_comap`,
  `IsGlobalField.AdeleRing.smul_map_eq_map_smul`, `IsGlobalField.IdeleGroup.smul_map_eq_map_smul`,
  `IsGlobalField.IdeleClassGroup.smul_map_eq_map_smul` (equivariance for compatible automorphisms,
  which also makes the change-of-layer map `IsGlobalField.IdeleClassGroup.galoisMap` well defined),
  `Algebra.mem_range_algebraMap_of_span_eq_top` and
  `IsGlobalField.Place.mem_range_algebraMap_of_forall_algebraMap_eq` (`K_v` and `L` are linearly
  disjoint over `K`).
* `IsGlobalField.IdeleClassGroup.smul_map`,
  `IsGlobalField.IdeleGroup.map_mem_principalSubgroup_iff`,
  `IsGlobalField.IdeleClassGroup.map_injective_of_isGalois`,
  `IsGlobalField.IdeleClassGroup.exists_map_eq_of_forall_smul_eq`: for `L / K` finite Galois, the
  image of `C_K` in `C_L` is invariant, `J_K ∩ Lˣ = Kˣ` (so `C_K → C_L` is injective) and every
  invariant idèle class comes from `C_K` (Hilbert 90), whence the isomorphism
  `IsGlobalField.IdeleClassGroup.galRepInvariantsEquiv` (`C_L^G = C_K`, pinned by
  `IsGlobalField.IdeleClassGroup.galRepInvariantsEquiv_symm_apply`).
* `IsGlobalField.IdeleGroup.norm_apply`: `(Nα)_v = ∏_{w ∣ v} N_{L_w/K_v}(α_w)`;
  `IsGlobalField.Place.norm_mem_integers` (`N_{L_w/K_v}(𝒪_w) ⊆ 𝒪_v`, from
  `IsDedekindDomain.HeightOneSpectrum.adicCompletion.norm_mem_adicCompletionIntegers`) and
  `IsGlobalField.Place.eventually_forall_comap_eq` on the way.
* `IsGlobalField.Place.algebraMap_norm_eq_finprod`: `N_{L/K}(x) = ∏_{w ∣ v} N_{L_w/K_v}(x)` in
  `K_v`, whence `IsGlobalField.IdeleGroup.norm_unitEmbedding`: the idèlic norm extends the field
  norm. On the way `Algebra.norm_algebraMap_eq_of_span_eq_top` (norms along a base change
  `F ⊗_K L ≅ E`), `Algebra.norm_pi`, `LinearMap.det_piMap`, `Matrix.det_blockDiagonal'` (norms
  and determinants on finite products), `IsGlobalField.Place.isClosed_of_finiteDimensional`,
  `IsGlobalField.Place.denseRange_algebraMap_pi_comap_eq` and
  `IsGlobalField.Place.finsum_finrank_completion_eq`.
* `IsGlobalField.IdeleGroup.norm_norm`, `IsGlobalField.IdeleClassGroup.norm_norm`: the norm is
  transitive in towers, `N_{K'/K} ∘ N_{L/K'} = N_{L/K}`.

## Implementation notes

This file formalises the first part of blueprint chapter `chap:idele-cohomology` (nodes
`def:adele-map`, `def:idele-galois-action`, `thm:idele-galois-action-continuous`,
`thm:idele-invariants`, `def:idele-class-ses`, `thm:idele-class-invariants`,
`def:idele-norm-map`) and the node `def:idele-class-transition` of chapter `chap:formation-module`
(placed here because chapters 2–5 already use the map `C_K → C_L`). All maps are explicit. The
embedding `𝔸_K → 𝔸_L` is written out componentwise, so that `AdeleRing.map_apply` holds by `rfl`;
as a function it is Mathlib's `RestrictedProduct.mapAlong` along `w ↦ w|_K`, whence its continuity.

The Galois action on `𝔸_L` is constructed explicitly, for any field extension `L / K` (no
finiteness or global-field hypothesis is needed): `σ` acts by Mathlib's
`RestrictedProduct.mapAlongRingHom` along the bijection `w ↦ σ⁻¹ w` of the places, with factor
maps `σ_{σ⁻¹ w} = Place.completionEquivOfSMulEq σ _ : L_{σ⁻¹ w} → L_w`, so that its pin
`IsGlobalField.AdeleRing.galAction_apply` holds by construction (`AdeleRing.smul_apply` is `rfl`).
At an infinite place `σ_v` is `AbsoluteValue.Completion.congr` (`σ` is an isometry for `w ∘ σ = v`);
at a finite place it is the completion of `σ : L → L` for the two adic valuations, which `σ`
identifies (`FinitePlace.valuation_apply_of_comap_eq`: the pullback of the `w`-adic valuation is
surjective onto `ℤᵐ⁰` with valuation ring `v`, so it is the `v`-adic valuation), hence uniformly
continuous (`WithVal.uniformContinuous_congr`). The action axioms reduce to
`completionEquivOfSMulEq_one` and `completionEquivOfSMulEq_trans`, which hold because the maps are
continuous, agree on the dense subfield `L` (`Place.denseRange_algebraMap`) and the completions are
Hausdorff (`Place.instT2SpaceCompletion`, in `GlobalClassFieldTheory.Foundations.AdeleRing`);
dependent-type transport between `L_{(στ)⁻¹ w}` and `L_{τ⁻¹ σ⁻¹ w}` is handled by stating the
composition rules for a family `x : ∀ v, L_v` and an equation of places
(`completionEquivOfSMulEq_one_apply`, `completionEquivOfSMulEq_mul_apply`).
On `J_L = 𝔸_Lˣ` the action is Mathlib's `Units.mulDistribMulActionRight`; it maps the principal
idèle of `x ∈ Lˣ` to that of `σ x` (`IdeleGroup.smul_unitEmbedding`, because each `σ_v` extends
`σ`), so each `σ` descends to `C_L = J_L / Lˣ` by `QuotientGroup.map`, and the action axioms on
`C_L` are those on `J_L`, checked on representatives (`IdeleClassGroup.smul_mk` is `rfl`).
Each `σ` acts continuously on `𝔸_L`, as a restricted-product map of continuous maps
(`RestrictedProduct.mapAlong_continuous`, as for `AdeleRing.continuous_map`), hence on `J_L`
(`Units.continuous_iff`); these are the `ContinuousConstSMul` instances, so that Mathlib's
`Homeomorph.smul σ` is the homeomorphism of `σ`.
The invariants `J_L^G = J_K` (`thm:idele-invariants`) need neither a global field nor anything
beyond a finite Galois extension `L / K`. An invariant adèle `a` has `a_{σw} = σ_w(a_w)`, so its
component at a place `w` over `v` is fixed by the extensions `σ_w` of the elements of the
decomposition group `G_w`; every element of `Gal(L_w/K_v)` is such a `σ_w` (by restriction to `L`
and density at finite places, `FinitePlace.restrictDecompositionGroup`; by construction at
infinite places, `NumberField.InfinitePlace.decompositionGroupMulEquivGal`), and `L_w / K_v` is
Galois (`Place.isGalois_completion`, `thm:decomposition-equiv-local-galois`), so `a_w ∈ K_v`.
The components at the places over one `v` agree, as `σ_w` is the identity on `K_v` and `Gal(L/K)`
is transitive on them, and the resulting family is integral at almost all `v` because
`𝒪_w ∩ K_v = 𝒪_v`. Idèles follow from adèles (`y` and `y⁻¹` are invariant together), by
injectivity of `𝔸_K → 𝔸_L`. The dependent-type transports along equations of places are the two
`rfl` lemmas `Place.completionEquivOfSMulEq_apply_congr` and
`Place.algebraMap_completion_apply_congr`.
The idèle class sequence `0 → Lˣ → J_L → C_L → 0` is exact at `J_L` and on the right by the
definition of `C_L` as a quotient; on the left it needs `𝔸_L ≠ 0`, i.e. a place of `L`
(`Place.instNonempty`: an infinite place of a number field, and for a function field a place over
a finite place of `𝔽_p(t)`).
The invariants `C_L^G = C_K` (`thm:idele-class-invariants`) are the two ends of the long exact
cohomology sequence `0 → Kˣ → J_K → C_L^G → H¹(G, Lˣ) = 0` of the idèle class sequence, checked on
representatives with the connecting map made explicit. If an idèle of `K` becomes the principal
idèle of `a ∈ Lˣ` in `J_L`, then `a` is invariant (the diagonal embedding `Lˣ → J_L` is injective
and equivariant), so `a ∈ Kˣ` and the idèle is principal (`J_K → J_L` is injective). For a
representative `y` of an invariant class, `σ ↦ σ y / y` is a 1-cocycle with values in `Lˣ`, hence a
coboundary `σ ↦ σ β / β` by Hilbert's Satz 90 (Mathlib's
`groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`), and `y / β` is an invariant
idèle in the class of `y`, which comes from `J_K` (`J_L^G = J_K`).
The generic ingredients (`WithVal.uniformContinuous_congr`,
`IsDedekindDomain.HeightOneSpectrum.adicCompletion.congr`,
`AbsoluteValue.Completion.congr_algebraMap`, `ValuationSubring.comap_eq_of_smul_eq`,
`NumberField.InfinitePlace.apply_eq_of_smul_eq`) are stated in the namespaces Mathlib would use,
directly above their users (`dashboard/upstream-suggestions.md`, S12).

The idèlic norm (`def:idele-norm-map`) is defined for any finite extension `L / K` of fields: the
local norm of an integer is an integer because `𝒪_w` is finite over `𝒪_v` and `𝒪_v` is
integrally closed, so no global-field hypothesis is needed. That it extends the field norm is the
decomposition `K_v ⊗_K L ≅ ∏_{w ∣ v} L_w` (NSW VIII §1), proved without forming the tensor
product: the image of `L` spans `∏_{w ∣ v} L_w` over `K_v` (its span is finite-dimensional, hence
closed, and contains the image of `L`, dense by weak approximation for `L`), and
`∑_{w ∣ v} [L_w : K_v] = [L : K]` (`thm:local-degree`), so the images of a `K`-basis of `L` form a
`K_v`-basis of `∏_{w ∣ v} L_w`; the norm on a finite product of algebras is the product of the norms
(a dependent block diagonal determinant). The generic algebra (`Matrix.det_blockDiagonal'`,
`LinearMap.det_piMap`, `Algebra.norm_pi`, `Module.Basis.algebraMap_eq_sum_smul`,
`Algebra.finiteDimensional_span_range_algebraMap`, `Algebra.norm_algebraMap_eq_of_span_eq_top`) and
the Dedekind-level `HeightOneSpectrum.adicCompletion.norm_mem_adicCompletionIntegers` are stated in
the namespaces Mathlib would use, directly above their users (`dashboard/upstream-suggestions.md`,
S53). Transitivity in a tower `K ⊆ K' ⊆ L` is checked componentwise, grouping the places `w ∣ v`
by `w|_{K'}` (Mathlib's `Equiv.sigmaSubtypeFiberEquivSubtype`), from Mathlib's `Algebra.norm_norm`
for the completions `K_v ⊆ K'_u ⊆ L_w`; it is stated here, with the norm, rather than above its
first user `IsGlobalField.IdeleClassGroup.ContainsNormSubgroup.of_comap_norm`, because the towers
of chapter `chap:second-inequality` need it too.

The transition maps `C_K → C_L` (`def:idele-class-transition`) are functorial componentwise, by the
scalar towers of completions `K_v ⊆ L_w ⊆ M_u` (`Place.isScalarTower_completion`). They are
equivariant for any compatible pair `σ ∈ Gal(L/K)`, `τ ∈ Gal(F/E)` (`σ ∘ ι = ι ∘ τ` on `F`, for
arbitrary bases `K`, `E`): restriction of places is then equivariant, and
`σ_w ∘ (F_{w|_F} → L_w) = (F_{(σ w)|_F} → L_{σ w}) ∘ τ_{w|_F}` because both sides are continuous and
agree on the dense subfield `F`. This one statement gives `IdeleClassGroup.map_smul` (`τ = σ|_F`)
and the compatibility behind the change-of-layer map `IdeleClassGroup.galoisMap` (`σ ∈ Gal(N/L)`,
`τ = σ|_M ∈ Gal(M/K)`), so no comparison of the actions of `Gal(N/L)` and `Gal(N/K)` is needed.
(These five lemmas were first proved in `GlobalClassFieldTheory.Cohomology.H1Trivial`, for
`thm:idele-class-quotient-invariants`, and live here next to the transition map.)
Injectivity is proved at one place `v`, by the linear disjointness of `K_v` and `L` over `K`
(`K_v ⊗_K L ≅ ∏_{w ∣ v} L_w`, from the same span and dimension count as the norm formula
`Place.algebraMap_norm_eq_finprod`), for every finite extension, separable or not; it closes the
file because it uses the density and dimension lemmas of the norm section.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII §1

## Tags

adèle, idèle, idèle class group, Galois action, invariants, norm
-/

@[expose] public noncomputable section

open CategoryTheory ClassFieldTheory

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

variable {K L} in
/-- For finite places `w ∣ v`, the embedding `K_v → L_w` maps `𝒪_v` into `𝒪_w`: the valuation of
`L_w` restricts to the `e(w|v)`-th power of that of `K_v`
(`HeightOneSpectrum.adicCompletion.valued_liesOver` for the discrete valuation rings `A = v`,
`B = w`), so `|x|_v ≤ 1` implies `|x|_w ≤ 1`. (NSW VIII §1, implicit: `𝒪_𝔭 ⊆ 𝒪_𝔓`.) -/
-- blueprint: def:adele-map
theorem FinitePlace.algebraMap_mem_integers_of_liesOver {v : FinitePlace K} {w : FinitePlace L}
    [w.LiesOver v] {x : v.completion} (hx : x ∈ v.integers) :
    algebraMap v.completion w.completion x ∈ w.integers := by
  let := FinitePlace.algebraOfLiesOver v w
  rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] at hx ⊢
  rw [← IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_liesOver K L
    v.toHeightOneSpectrum w.toHeightOneSpectrum x]
  exact pow_le_one₀ zero_le hx

variable {K L} in
/-- For places `w ∣ v`, the embedding `K_v → L_w` maps `𝒪_v` into `𝒪_w`:
`FinitePlace.algebraMap_mem_integers_of_liesOver` at finite places, while `𝒪_w = L_w` at infinite
places. (NSW VIII §1, implicit.) -/
-- blueprint: def:adele-map
theorem Place.algebraMap_mem_integers_of_liesOver [Algebra.IsAlgebraic K L] {v : Place K}
    {w : Place L} [w.LiesOver v] {x : v.completion} (hx : x ∈ v.integers) :
    algebraMap v.completion w.completion x ∈ w.integers := by
  obtain ⟨rfl⟩ := ‹w.LiesOver v›
  rcases w with w | w
  · exact FinitePlace.algebraMap_mem_integers_of_liesOver (v := w.comap K) (w := w) hx
  · trivial

variable {K L} in
/-- For `L / K` finite, the restriction of places `w ↦ w|_K` has finite fibres
(`Place.finite_comap_eq`), so it tends to the cofinite filter along the cofinite filter: what holds
at almost all places of `K` holds at the places of `L` over them, which are almost all places of
`L`. (NSW VIII §1, implicit.) -/
-- blueprint: def:adele-map
theorem Place.tendsto_comap_cofinite [FiniteDimensional K L] :
    Filter.Tendsto (Place.comap K : Place L → Place K) Filter.cofinite Filter.cofinite :=
  .cofinite_of_finite_preimage_singleton fun v => (Place.finite_comap_eq v).to_subtype

/-- The embedding `𝔸_K → 𝔸_L`, `(x_v)_v ↦ (x_{w|_K})_w`, componentwise the embeddings
`K_v → L_w`: an injective continuous ring homomorphism extending `K → L`
(`AdeleRing.map_injective`, `AdeleRing.continuous_map`, `AdeleRing.map_algebraMap`). An adèle of
`K` is integral at almost all places `v`; its image is integral at the places of `L` over them
(`Place.algebraMap_mem_integers_of_liesOver`), which are almost all places of `L`
(`Place.tendsto_comap_cofinite`). (NSW VIII §1: "`I_k` naturally injects into `I_K`".) -/
-- blueprint: def:adele-map
def AdeleRing.map [FiniteDimensional K L] : AdeleRing K →+* AdeleRing L where
  toFun x := ⟨fun w => algebraMap (w.comap K).completion w.completion (x (w.comap K)),
    (Place.tendsto_comap_cofinite.eventually x.property).mono fun _ hx =>
      Place.algebraMap_mem_integers_of_liesOver hx⟩
  map_one' := Subtype.ext <| funext fun w => map_one (algebraMap (w.comap K).completion _)
  map_mul' x y := Subtype.ext <| funext fun w =>
    map_mul (algebraMap (w.comap K).completion w.completion) (x (w.comap K)) (y (w.comap K))
  map_zero' := Subtype.ext <| funext fun w => map_zero (algebraMap (w.comap K).completion _)
  map_add' x y := Subtype.ext <| funext fun w =>
    map_add (algebraMap (w.comap K).completion w.completion) (x (w.comap K)) (y (w.comap K))

/-- `AdeleRing.map` componentwise: the `w`-component of the image of `x` is `x_{w|_K} ∈ K_{w|_K}`
embedded in `L_w`. -/
-- blueprint: def:adele-map
@[simp]
theorem AdeleRing.map_apply [FiniteDimensional K L] (x : AdeleRing K) (w : Place L) :
    AdeleRing.map K L x w = algebraMap (w.comap K).completion w.completion (x (w.comap K)) :=
  rfl

/-- `𝔸_K → 𝔸_L` extends `K → L`: it sends the principal adèle of `x ∈ K` to the principal adèle of
`x ∈ L`, componentwise because `K_v → L_w` extends `K → L`
(`Place.algebraMap_completion_algebraMap`). (NSW VIII §1.) -/
-- blueprint: def:adele-map
theorem AdeleRing.map_algebraMap [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    (x : K) :
    AdeleRing.map K L (algebraMap K (AdeleRing K) x) =
      algebraMap L (AdeleRing L) (algebraMap K L x) :=
  Subtype.ext <| funext fun w => Place.algebraMap_completion_algebraMap (w.comap K) w x

/-- `𝔸_K → 𝔸_L` is continuous: it is Mathlib's `RestrictedProduct.mapAlong` along `w ↦ w|_K`
(`Place.tendsto_comap_cofinite`) of the continuous embeddings `K_v → L_w`
(`Place.continuousSMul_completion`), which map `𝒪_v` into `𝒪_w`, and such a map is continuous
(`RestrictedProduct.mapAlong_continuous`). (NSW VIII §1, implicit.) -/
-- blueprint: def:adele-map
theorem AdeleRing.continuous_map [FiniteDimensional K L] : Continuous (AdeleRing.map K L) :=
  RestrictedProduct.mapAlong_continuous (fun v : Place K => v.completion)
    (fun w : Place L => w.completion) (Place.comap K) Place.tendsto_comap_cofinite
    (fun w => algebraMap (w.comap K).completion w.completion)
    (.of_forall fun _ _ hx => Place.algebraMap_mem_integers_of_liesOver hx)
    fun w => continuous_algebraMap (w.comap K).completion w.completion

/-- `𝔸_K → 𝔸_L` is injective: every place `v` of `K` has a place `w ∣ v` of `L`
(`Place.exists_comap_eq`), and the field homomorphism `K_v → L_w` is injective. (NSW VIII §1:
"`I_k` naturally injects into `I_K`".) -/
-- blueprint: def:adele-map
theorem AdeleRing.map_injective [FiniteDimensional K L] :
    Function.Injective (AdeleRing.map K L) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext <| funext fun v => ?_
  obtain ⟨w, rfl⟩ := Place.exists_comap_eq (L := L) v
  exact (map_eq_zero_iff _ (algebraMap (w.comap K).completion w.completion).injective).1
    (congrArg (fun y : AdeleRing L => y w) hx)

/-- The embedding `J_K → J_L` of idèle groups. -/
-- blueprint: def:adele-map
def IdeleGroup.map [FiniteDimensional K L] : IdeleGroup K →* IdeleGroup L :=
  Units.map (AdeleRing.map K L).toMonoidHom

/-- `J_K → J_L` is injective, as `𝔸_K → 𝔸_L` is (`AdeleRing.map_injective`). (NSW VIII §1:
"`I_k` naturally injects into `I_K`".) -/
-- blueprint: def:adele-map
theorem IdeleGroup.map_injective [FiniteDimensional K L] :
    Function.Injective (IdeleGroup.map K L) :=
  Units.map_injective (AdeleRing.map_injective K L)

/-- `J_K → J_L` is continuous for the unit-group topologies, as `𝔸_K → 𝔸_L` is
(`AdeleRing.continuous_map`). -/
-- blueprint: def:adele-map
theorem IdeleGroup.continuous_map [FiniteDimensional K L] : Continuous (IdeleGroup.map K L) :=
  Units.continuous_map (AdeleRing.continuous_map K L)

end IsGlobalField

/-! ### The continuous extension `σ_w : L_w → L_{σ w}` of a Galois automorphism

The Galois action on `𝔸_L` is built from the continuous extensions of `σ ∈ Gal(L/K)` to the
completions. At an infinite place this is `AbsoluteValue.Completion.congr`; at a finite place it is
the completion of `σ : L → L`, which carries the adic valuation of `σ w` to that of `w` and is
therefore uniformly continuous (`WithVal.uniformContinuous_congr`,
`IsDedekindDomain.HeightOneSpectrum.adicCompletion.congr`). -/

namespace WithVal

variable {R S Γ₀ : Type*} [Ring R] [Ring S] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation R Γ₀} {w : Valuation S Γ₀}

/-- A ring isomorphism `f : R ≃+* S` carrying the valuation `w` to `v` (`w (f x) = v x`) is
uniformly continuous `WithVal v → WithVal w`: a unit `γ = w(r) / w(s)` of the value group of `w`
pulls back to `v(f⁻¹ r) / v(f⁻¹ s)`, and `f` maps the `v`-ball of that radius into the `w`-ball of
radius `γ`. (Not in NSW; the valuation analogue of `WithAbs.isometry_congr`.) -/
-- blueprint: def:idele-galois-action
theorem uniformContinuous_congr (f : R ≃+* S) (hf : ∀ x, w (f x) = v x) :
    UniformContinuous (WithVal.congr v w f) := by
  refine uniformContinuous_of_continuousAt_zero (WithVal.congr v w f) ?_
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
    (Valued.hasBasis_nhds_zero _ _)]
  intro γ _
  obtain ⟨r, s, hr, hs, hrs⟩ := Valuation.exists_div_eq_of_unit Valued.v γ
  have hv (x : WithVal v) : Valued.v (WithVal.congr v w f x) = Valued.v x := hf x.ofVal
  set r' := (WithVal.congr v w f).symm r
  set s' := (WithVal.congr v w f).symm s
  have hr' : Valued.v r' = Valued.v r := by rw [← hv, RingEquiv.apply_symm_apply]
  have hs' : Valued.v s' = Valued.v s := by rw [← hv, RingEquiv.apply_symm_apply]
  refine ⟨Units.mk0 (Valued.v.restrict r' / Valued.v.restrict s') ?_, trivial, fun x hx => ?_⟩
  · simp [hr', hs', hr.ne', hs.ne']
  · have hs'0 : 0 < Valued.v.restrict s' := by simp [hs', hs]
    have hs0 : 0 < Valued.v.restrict s := by simp [hs]
    rw [Set.mem_ofPred_eq, Units.val_mk0, lt_div_iff₀ hs'0, ← map_mul,
      Valuation.restrict_lt_iff] at hx
    rw [Set.mem_ofPred_eq, ← hrs, lt_div_iff₀ hs0, ← map_mul, Valuation.restrict_lt_iff]
    have := hv (x * s')
    rw [map_mul, RingEquiv.apply_symm_apply] at this
    rwa [this, ← hr']

end WithVal

namespace IsDedekindDomain.HeightOneSpectrum.adicCompletion

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  {K L : Type*} [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra S L]
  [IsFractionRing S L] {v : HeightOneSpectrum R} {w : HeightOneSpectrum S}

/-- A ring isomorphism `f : K ≃+* L` carrying the `w`-adic valuation to the `v`-adic one
(`w (f x) = v x`) extends to a ring isomorphism `K_v ≃+* L_w` of the adic completions: the
completion of the uniform isomorphism `WithVal.congr _ _ f` (`WithVal.uniformContinuous_congr`),
transported along `adicCompletion.equiv`. (Not in NSW; the adic analogue of
`AbsoluteValue.Completion.congr`.) -/
-- blueprint: def:idele-galois-action
def congr (f : K ≃+* L) (hf : ∀ x, w.valuation L (f x) = v.valuation K x) :
    v.adicCompletion K ≃+* w.adicCompletion L :=
  ((equiv K v).trans (UniformSpace.Completion.mapRingEquiv (WithVal.congr _ _ f)
    (WithVal.uniformContinuous_congr f hf).continuous
    (WithVal.uniformContinuous_congr f.symm fun x ↦ by
      rw [← hf, RingEquiv.apply_symm_apply]).continuous)).trans (equiv L w).symm

/-- `congr f hf` is the completion `UniformSpace.Completion.map` of `WithVal.congr _ _ f`. -/
-- blueprint: def:idele-galois-action
theorem toCompletion_congr (f : K ≃+* L) (hf : ∀ x, w.valuation L (f x) = v.valuation K x)
    (x : v.adicCompletion K) :
    (congr f hf x).toCompletion =
      UniformSpace.Completion.map (WithVal.congr _ _ f) x.toCompletion :=
  rfl

/-- `congr f hf` is continuous. -/
-- blueprint: def:idele-galois-action
theorem continuous_congr (f : K ≃+* L) (hf : ∀ x, w.valuation L (f x) = v.valuation K x) :
    Continuous (congr f hf) :=
  (continuous_ofCompletion L w).comp
    (UniformSpace.Completion.continuous_map.comp (continuous_toCompletion K v))

/-- `congr f hf` extends `f`: `K → K_v → L_w` is `K → L → L_w`. -/
-- blueprint: def:idele-galois-action
theorem congr_algebraMap (f : K ≃+* L) (hf : ∀ x, w.valuation L (f x) = v.valuation K x)
    (k : K) :
    congr f hf (algebraMap K (v.adicCompletion K) k) = algebraMap L (w.adicCompletion L) (f k) := by
  refine adicCompletion.ext L w ?_
  rw [toCompletion_congr]
  simp only [algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self,
    RingHom.id_apply]
  exact UniformSpace.Completion.map_coe (WithVal.uniformContinuous_congr f hf) _

/-- `congr f hf` preserves the valuations: they agree on the dense subfield `K` (where this is
`hf`) and are locally constant away from `0`. -/
-- blueprint: def:idele-galois-action
theorem valued_congr (f : K ≃+* L) (hf : ∀ x, w.valuation L (f x) = v.valuation K x)
    (x : v.adicCompletion K) : Valued.v (congr f hf x) = Valued.v x := by
  have hcl : IsClosed {x | Valued.v (congr f hf x) = Valued.v x} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    filter_upwards [Valued.locally_const (x := x) (by simpa using hx0),
      (continuous_congr f hf).continuousAt.preimage_mem_nhds
        (Valued.locally_const (x := congr f hf x) (by simpa using hx0))]
      with y hy1 hy2
    simp_all
  refine (denseRange_algebraMap K v).induction_on x hcl fun k ↦ ?_
  rw [congr_algebraMap, algebraMap_adicCompletion, algebraMap_adicCompletion,
    Function.comp_apply, Function.comp_apply, valued_coe, valued_coe]
  simpa using hf k

end IsDedekindDomain.HeightOneSpectrum.adicCompletion

/-- `AbsoluteValue.Completion.congr f hf` extends `f`: `K → K_v → L_w` is `K → L → L_w`. -/
-- blueprint: def:idele-galois-action
theorem AbsoluteValue.Completion.congr_algebraMap {K L : Type*} [Field K] [Field L]
    {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ} (f : K ≃+* L) (hf : ∀ x, w (f x) = v x)
    (a : K) : congr f hf (algebraMap K v.Completion a) = algebraMap L w.Completion (f a) := by
  rw [show algebraMap K v.Completion a = (WithAbs.toAbs v a : v.Completion) from
      algebraMap_ofAbs v _, congr_coe, WithAbs.congr_apply]
  exact (algebraMap_ofAbs w _).symm

open scoped Pointwise in
/-- If `g • A = B` for valuation subrings of `L`, then `A` is the pullback of `B` along `g`. -/
-- blueprint: def:idele-galois-action
theorem ValuationSubring.comap_eq_of_smul_eq {L G : Type*} [Field L] [Group G]
    [MulSemiringAction G L] {g : G} {A B : ValuationSubring L} (h : g • A = B) :
    B.comap (MulSemiringAction.toRingHom G L g) = A := by
  ext x
  rw [← h, ValuationSubring.mem_comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  simp

/-- If `σ • v = w` for infinite places, then `w ∘ σ = v`. -/
-- blueprint: def:idele-galois-action
theorem NumberField.InfinitePlace.apply_eq_of_smul_eq {K L : Type*} [Field K] [Field L]
    [Algebra K L] {σ : Gal(L/K)} {v w : InfinitePlace L} (h : σ • v = w) (x : L) :
    w (σ x) = v x := by
  rw [← h, smul_apply, AlgEquiv.symm_apply_apply]

namespace IsGlobalField

/-- A ring isomorphism `f : K ≃+* L` carrying a finite place `v` of `K` to a finite place `w` of
`L` (`f⁻¹(w) = v`) carries the adic valuation of `w` to that of `v`: the pullback along `f` of the
`w`-adic valuation is surjective onto `ℤᵐ⁰` and has valuation ring `f⁻¹(w) = v`, so it is the
`v`-adic valuation (`Valuation.IsEquiv.eq_of_surjective`). (Not in NSW; standard.) -/
-- blueprint: def:idele-galois-action
theorem FinitePlace.valuation_apply_of_comap_eq {K L : Type*} [Field K] [Field L] (f : K ≃+* L)
    {v : FinitePlace K} {w : FinitePlace L} (h : w.val.comap (f : K →+* L) = v.val) (x : K) :
    w.toHeightOneSpectrum.valuation L (f x) = v.toHeightOneSpectrum.valuation K x := by
  have hw := IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv w.val
  have hv := IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv v.val
  suffices (w.toHeightOneSpectrum.valuation L).comap (f : K →+* L) =
      v.toHeightOneSpectrum.valuation K from congrArg (· x) this
  refine Valuation.IsEquiv.eq_of_surjective ?_
    ((IsDedekindDomain.HeightOneSpectrum.valuation_surjective L _).comp f.surjective)
    (IsDedekindDomain.HeightOneSpectrum.valuation_surjective K _)
  refine ((hw.comap (f : K →+* L)).trans ?_).trans hv.symm
  rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation, ← h]
  ext y
  simp [Valuation.mem_valuationSubring_iff, ValuationSubring.valuation_le_one_iff]

open scoped Pointwise in
/-- If `σ ∈ Gal(L/K)` carries the finite place `v` to `w` (`σ • v = w` as valuation subrings),
then `σ` carries the adic valuation of `w` to that of `v`. -/
-- blueprint: def:idele-galois-action
theorem FinitePlace.valuation_apply_of_smul_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    {σ : Gal(L/K)} {v w : FinitePlace L} (h : σ • v.val = w.val) (x : L) :
    w.toHeightOneSpectrum.valuation L (σ x) = v.toHeightOneSpectrum.valuation L x :=
  valuation_apply_of_comap_eq σ.toRingEquiv (ValuationSubring.comap_eq_of_smul_eq h) x

namespace Place

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- For `σ ∈ Gal(L/K)` and places `v`, `w` of `L` with `σ • v = w`, the continuous extension
`σ_v : L_v ≃+* L_w` of `σ : L → L` (NSW VIII §1, implicit in "`I_K` is a `G`-module"):
`HeightOneSpectrum.adicCompletion.congr` at finite places (`σ` carries the adic valuation of `w` to
that of `v`, `FinitePlace.valuation_apply_of_smul_eq`) and `AbsoluteValue.Completion.congr` at
infinite places (`w ∘ σ = v`, `InfinitePlace.apply_eq_of_smul_eq`). It is continuous
(`continuous_completionEquivOfSMulEq`), extends `σ` (`completionEquivOfSMulEq_algebraMap`) and maps
`𝒪_v` into `𝒪_w` (`completionEquivOfSMulEq_mem_integers`); `σ_v` is therefore the unique
continuous extension of `σ` (`L` is dense in `L_v`), which gives the composition rules
`completionEquivOfSMulEq_one` and `completionEquivOfSMulEq_trans`. -/
-- blueprint: def:idele-galois-action
def completionEquivOfSMulEq (σ : Gal(L/K)) :
    ∀ {v w : Place L}, σ • v = w → v.completion ≃+* w.completion
  | .inl _, .inl _, h => IsDedekindDomain.HeightOneSpectrum.adicCompletion.congr σ.toRingEquiv
      (FinitePlace.valuation_apply_of_smul_eq (congrArg Subtype.val (Sum.inl.inj h)))
  | .inr _, .inr _, h => AbsoluteValue.Completion.congr σ.toRingEquiv
      (NumberField.InfinitePlace.apply_eq_of_smul_eq (Sum.inr.inj h))
  | .inl _, .inr _, h => (Sum.inl_ne_inr h).elim
  | .inr _, .inl _, h => (Sum.inr_ne_inl h).elim

/-- `σ_v : L_v ≃+* L_w` is continuous. -/
-- blueprint: def:idele-galois-action
theorem continuous_completionEquivOfSMulEq (σ : Gal(L/K)) :
    ∀ {v w : Place L} (h : σ • v = w), Continuous (completionEquivOfSMulEq σ h)
  | .inl _, .inl _, h => IsDedekindDomain.HeightOneSpectrum.adicCompletion.continuous_congr
      σ.toRingEquiv (FinitePlace.valuation_apply_of_smul_eq (congrArg Subtype.val (Sum.inl.inj h)))
  | .inr _, .inr _, h => AbsoluteValue.Completion.continuous_congr σ.toRingEquiv
      (NumberField.InfinitePlace.apply_eq_of_smul_eq (Sum.inr.inj h))
  | .inl _, .inr _, h => (Sum.inl_ne_inr h).elim
  | .inr _, .inl _, h => (Sum.inr_ne_inl h).elim

/-- `σ_v : L_v ≃+* L_w` extends `σ : L → L`. -/
-- blueprint: def:idele-galois-action
theorem completionEquivOfSMulEq_algebraMap (σ : Gal(L/K)) :
    ∀ {v w : Place L} (h : σ • v = w) (a : L),
      completionEquivOfSMulEq σ h (algebraMap L v.completion a) = algebraMap L w.completion (σ a)
  | .inl _, .inl _, h, a => IsDedekindDomain.HeightOneSpectrum.adicCompletion.congr_algebraMap
      σ.toRingEquiv
      (FinitePlace.valuation_apply_of_smul_eq (congrArg Subtype.val (Sum.inl.inj h))) a
  | .inr _, .inr _, h, a => AbsoluteValue.Completion.congr_algebraMap σ.toRingEquiv
      (NumberField.InfinitePlace.apply_eq_of_smul_eq (Sum.inr.inj h)) a
  | .inl _, .inr _, h, _ => (Sum.inl_ne_inr h).elim
  | .inr _, .inl _, h, _ => (Sum.inr_ne_inl h).elim

/-- `σ_v : L_v ≃+* L_w` maps `𝒪_v` into `𝒪_w`: at a finite place it preserves the valuations
(`HeightOneSpectrum.adicCompletion.valued_congr`); at an infinite place `𝒪_w = L_w`. -/
-- blueprint: def:idele-galois-action
theorem completionEquivOfSMulEq_mem_integers (σ : Gal(L/K)) :
    ∀ {v w : Place L} (h : σ • v = w) {x : v.completion}, x ∈ v.integers →
      completionEquivOfSMulEq σ h x ∈ w.integers
  | .inl _, .inl _, h, x, hx =>
      (IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_congr σ.toRingEquiv
        (FinitePlace.valuation_apply_of_smul_eq (congrArg Subtype.val (Sum.inl.inj h))) x).trans_le
        hx
  | .inr _, .inr _, _, _, _ => trivial
  | .inl _, .inr _, h, _, _ => (Sum.inl_ne_inr h).elim
  | .inr _, .inl _, h, _, _ => (Sum.inr_ne_inl h).elim

/-- The extension of the identity is the identity: both are continuous and the identity on the
dense subfield `L` (`denseRange_algebraMap`). -/
-- blueprint: def:idele-galois-action
theorem completionEquivOfSMulEq_one {v : Place L} (h : (1 : Gal(L/K)) • v = v) :
    completionEquivOfSMulEq 1 h = RingEquiv.refl v.completion :=
  RingEquiv.ext <| congrFun <| (denseRange_algebraMap v).equalizer
    (continuous_completionEquivOfSMulEq 1 h) continuous_id <| funext fun a => by
      simp [completionEquivOfSMulEq_algebraMap]

/-- The extension of a composite is the composite of the extensions: both are continuous and agree
on the dense subfield `L` (`denseRange_algebraMap`). -/
-- blueprint: def:idele-galois-action
theorem completionEquivOfSMulEq_trans {σ τ : Gal(L/K)} {u v w : Place L} (h₁ : τ • u = v)
    (h₂ : σ • v = w) :
    (completionEquivOfSMulEq τ h₁).trans (completionEquivOfSMulEq σ h₂) =
      completionEquivOfSMulEq (σ * τ) (by rw [mul_smul, h₁, h₂]) :=
  RingEquiv.ext <| congrFun <| (denseRange_algebraMap u).equalizer
    ((continuous_completionEquivOfSMulEq σ h₂).comp (continuous_completionEquivOfSMulEq τ h₁))
    (continuous_completionEquivOfSMulEq _ _) <| funext fun a => by
      simp [completionEquivOfSMulEq_algebraMap, AlgEquiv.mul_apply]

/-- `completionEquivOfSMulEq_one` for the components of a family `x = (x_v)_v`. -/
-- blueprint: def:idele-galois-action
theorem completionEquivOfSMulEq_one_apply (x : ∀ v : Place L, v.completion) {v w : Place L}
    (h : (1 : Gal(L/K)) • v = w) : completionEquivOfSMulEq 1 h (x v) = x w := by
  obtain rfl : v = w := (one_smul _ v).symm.trans h
  rw [completionEquivOfSMulEq_one]
  rfl

/-- `completionEquivOfSMulEq_trans` for the components of a family `x = (x_v)_v`. -/
-- blueprint: def:idele-galois-action
theorem completionEquivOfSMulEq_mul_apply (x : ∀ v : Place L, v.completion) {σ τ : Gal(L/K)}
    {u u' v w : Place L} (hu : u = u') (h₁ : τ • u = v) (h₂ : σ • v = w)
    (h₃ : (σ * τ) • u' = w) :
    completionEquivOfSMulEq σ h₂ (completionEquivOfSMulEq τ h₁ (x u)) =
      completionEquivOfSMulEq (σ * τ) h₃ (x u') := by
  subst hu
  rw [← RingEquiv.trans_apply, completionEquivOfSMulEq_trans]

end Place

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The action of `Gal(L/K)` on `𝔸_L` by ring automorphisms, `(σx)_{σw} = σ_w(x_w)` with
`σ_w : L_w → L_{σw}` the continuous extension of `σ` (`Place.completionEquivOfSMulEq`). Pinned by
`AdeleRing.galAction_apply`. (NSW VIII §1: "the idèle group `I_K` is then a `G`-module".)

Construction: `σ` acts by Mathlib's `RestrictedProduct.mapAlongRingHom` along the bijection
`w ↦ σ⁻¹ w` of the places, with the factor maps `σ_{σ⁻¹ w} : L_{σ⁻¹ w} → L_w`, which map
`𝒪_{σ⁻¹ w}` into `𝒪_w` (`Place.completionEquivOfSMulEq_mem_integers`). The action axioms are the
composition rules `Place.completionEquivOfSMulEq_one_apply` and
`Place.completionEquivOfSMulEq_mul_apply`, componentwise. -/
-- blueprint: def:idele-galois-action
instance AdeleRing.galAction : MulSemiringAction Gal(L/K) (AdeleRing L) where
  smul σ := RestrictedProduct.mapAlongRingHom (fun v : Place L => v.completion)
    (fun v : Place L => v.completion) (fun w => σ⁻¹ • w) (MulAction.injective σ⁻¹).tendsto_cofinite
    (fun w => (Place.completionEquivOfSMulEq σ (smul_inv_smul σ w)).toRingHom)
    (Filter.Eventually.of_forall fun _ _ hx => Place.completionEquivOfSMulEq_mem_integers σ _ hx)
  one_smul x := Subtype.ext <| funext fun w =>
    Place.completionEquivOfSMulEq_one_apply (⇑x) (smul_inv_smul 1 w)
  mul_smul σ τ x := Subtype.ext <| funext fun w =>
    (Place.completionEquivOfSMulEq_mul_apply (⇑x) (by rw [mul_inv_rev, mul_smul])
      (smul_inv_smul τ (σ⁻¹ • w)) (smul_inv_smul σ w) (smul_inv_smul (σ * τ) w)).symm
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

variable {K L} in
/-- The Galois action on `𝔸_L` componentwise: `(σx)_w = σ_{σ⁻¹ w}(x_{σ⁻¹ w})`. -/
-- blueprint: def:idele-galois-action
theorem AdeleRing.smul_apply (σ : Gal(L/K)) (x : AdeleRing L) (w : Place L) :
    (σ • x) w = Place.completionEquivOfSMulEq σ (smul_inv_smul σ w) (x (σ⁻¹ • w)) :=
  rfl

/-- The componentwise description of the Galois action on `𝔸_L`: `(σx)_w = f(x_{σ⁻¹w})` for the
unique continuous ring homomorphism `f : L_{σ⁻¹w} → L_w` extending `σ : L → L`, namely
`f = Place.completionEquivOfSMulEq σ _`. -/
-- blueprint: def:idele-galois-action
theorem AdeleRing.galAction_apply (σ : Gal(L/K)) (w : Place L) :
    ∃ f : (σ⁻¹ • w).completion →+* w.completion, Continuous f ∧
      (∀ a : L, f (algebraMap L (σ⁻¹ • w).completion a) = algebraMap L w.completion (σ a)) ∧
      ∀ x : AdeleRing L, (σ • x) w = f (x (σ⁻¹ • w)) :=
  ⟨Place.completionEquivOfSMulEq σ (smul_inv_smul σ w),
    Place.continuous_completionEquivOfSMulEq σ _,
    Place.completionEquivOfSMulEq_algebraMap σ _, fun _ => rfl⟩

/-- `Gal(L/K)` acts on `J_L = 𝔸_Lˣ` through its action on `𝔸_L` by ring automorphisms
(Mathlib's `Units.mulDistribMulActionRight`). (NSW VIII §1.) -/
-- blueprint: def:idele-galois-action
instance IdeleGroup.instMulDistribMulAction : MulDistribMulAction Gal(L/K) (IdeleGroup L) :=
  Units.mulDistribMulActionRight

/-- The idèle group `J_L` as a `Gal(L/K)`-representation. -/
-- blueprint: def:idele-galois-action
abbrev IdeleGroup.galRep : Rep ℤ Gal(L/K) :=
  Rep.ofMulDistribMulAction Gal(L/K) (IdeleGroup L)

variable {K L} in
/-- The Galois action on `𝔸_L` extends the action on `L`: `σ` maps the principal adèle of `a ∈ L`
to the principal adèle of `σ a`, componentwise because each `σ_v : L_v → L_{σ v}` extends `σ`
(`Place.completionEquivOfSMulEq_algebraMap`). (NSW VIII §1, implicit: `L` is a `G`-submodule of
`𝔸_L`.) -/
-- blueprint: def:idele-galois-action
@[simp]
theorem AdeleRing.smul_algebraMap [IsGlobalField L] (σ : Gal(L/K)) (a : L) :
    σ • algebraMap L (AdeleRing L) a = algebraMap L (AdeleRing L) (σ a) :=
  Subtype.ext <| funext fun _ => Place.completionEquivOfSMulEq_algebraMap σ _ a

variable {K L} in
/-- The Galois action on `J_L` extends the action on `Lˣ`: `σ` maps the principal idèle of
`x ∈ Lˣ` to the principal idèle of `σ x` (`AdeleRing.smul_algebraMap`). -/
-- blueprint: def:idele-galois-action
@[simp]
theorem IdeleGroup.smul_unitEmbedding [IsGlobalField L] (σ : Gal(L/K)) (x : Lˣ) :
    σ • IdeleGroup.unitEmbedding L x = IdeleGroup.unitEmbedding L (σ • x) :=
  Units.ext <| AdeleRing.smul_algebraMap σ x

/-- `Gal(L/K)` acts on `C_L = J_L / Lˣ`: each `σ` acts on `J_L` by a group automorphism mapping
the principal idèle of `x ∈ Lˣ` to that of `σ x` (`IdeleGroup.smul_unitEmbedding`), so it
preserves `Lˣ` and descends to the quotient (`QuotientGroup.map`); the action axioms hold on
representatives. Pinned by `IdeleClassGroup.smul_mk` (`rfl`). (NSW VIII §1: the idèle class group
of a Galois extension is a `G`-module.) -/
-- blueprint: def:idele-galois-action
instance IdeleClassGroup.instMulDistribMulAction [IsGlobalField L] :
    MulDistribMulAction Gal(L/K) (IdeleClassGroup L) where
  smul σ := QuotientGroup.map _ _ (MulDistribMulAction.toMonoidHom (IdeleGroup L) σ) <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨σ • x, (IdeleGroup.smul_unitEmbedding σ x).symm⟩
  one_smul x := QuotientGroup.induction_on x fun y => congrArg QuotientGroup.mk (one_smul _ y)
  mul_smul σ τ x := QuotientGroup.induction_on x fun y =>
    congrArg QuotientGroup.mk (mul_smul σ τ y)
  smul_mul _ := map_mul _
  smul_one _ := map_one _

variable {K L} in
/-- The Galois action on `C_L` on representatives: `σ [x] = [σ x]` for `x ∈ J_L`. -/
-- blueprint: def:idele-galois-action
@[simp]
theorem IdeleClassGroup.smul_mk [IsGlobalField L] (σ : Gal(L/K)) (x : IdeleGroup L) :
    σ • (x : IdeleClassGroup L) = ((σ • x : IdeleGroup L) : IdeleClassGroup L) :=
  rfl

/-- The idèle class group `C_L` as a `Gal(L/K)`-representation. -/
-- blueprint: def:idele-galois-action
abbrev IdeleClassGroup.galRep [IsGlobalField L] : Rep ℤ Gal(L/K) :=
  Rep.ofMulDistribMulAction Gal(L/K) (IdeleClassGroup L)

variable {K L}

/-- Each `σ ∈ Gal(L/K)` acts continuously on `𝔸_L`, hence by a homeomorphism with inverse the
action of `σ⁻¹` (`AdeleRing.instContinuousConstSMul`, Mathlib's `Homeomorph.smul`): `σ` permutes
the places, and `σ_w : L_w → L_{σw}` is continuous and maps `𝒪_w` into `𝒪_{σw}`. By construction
`x ↦ σ • x` is Mathlib's `RestrictedProduct.mapAlong` along the bijection `w ↦ σ⁻¹ w` of the
places (injective, so it tends to the cofinite filter along the cofinite filter) of the continuous
maps `σ_{σ⁻¹ w} : L_{σ⁻¹ w} → L_w` (`Place.continuous_completionEquivOfSMulEq`), which map
`𝒪_{σ⁻¹ w}` into `𝒪_w` (`Place.completionEquivOfSMulEq_mem_integers`), and such a map is
continuous (`RestrictedProduct.mapAlong_continuous`). (NSW VIII §1, implicit in "the idèle group
`I_K` is then a `G`-module".) -/
-- blueprint: thm:idele-galois-action-continuous
theorem AdeleRing.continuous_galAction (σ : Gal(L/K)) :
    Continuous (fun x : AdeleRing L => σ • x) :=
  RestrictedProduct.mapAlong_continuous (fun v : Place L => v.completion)
    (fun v : Place L => v.completion) (fun w => σ⁻¹ • w) (MulAction.injective σ⁻¹).tendsto_cofinite
    (fun w => Place.completionEquivOfSMulEq σ (smul_inv_smul σ w))
    (Filter.Eventually.of_forall fun _ _ hx => Place.completionEquivOfSMulEq_mem_integers σ _ hx)
    fun _ => Place.continuous_completionEquivOfSMulEq σ _

/-- `Gal(L/K)` acts on `𝔸_L` by homeomorphisms (`AdeleRing.continuous_galAction`): the
homeomorphism of `σ` is Mathlib's `Homeomorph.smul σ : 𝔸_L ≃ₜ 𝔸_L`. -/
-- blueprint: thm:idele-galois-action-continuous
instance AdeleRing.instContinuousConstSMul : ContinuousConstSMul Gal(L/K) (AdeleRing L) :=
  ⟨AdeleRing.continuous_galAction⟩

/-- Each `σ ∈ Gal(L/K)` acts continuously on `J_L`, hence by a homeomorphism: Mathlib's topology
on `J_L = 𝔸_Lˣ` is induced by `x ↦ (x, x⁻¹)` (`Units.continuous_iff`), and the unit `σ • x` has
underlying adèle `σ • ↑x` and inverse `σ • ↑x⁻¹` (`Units.mulDistribMulActionRight`), both
continuous in `x` by `AdeleRing.continuous_galAction`. (NSW VIII §1, implicit.) -/
-- blueprint: thm:idele-galois-action-continuous
theorem IdeleGroup.continuous_galAction (σ : Gal(L/K)) :
    Continuous (fun x : IdeleGroup L => σ • x) :=
  Units.continuous_iff.2 ⟨(AdeleRing.continuous_galAction σ).comp Units.continuous_val,
    (AdeleRing.continuous_galAction σ).comp Units.continuous_coe_inv⟩

/-- `Gal(L/K)` acts on `J_L` by homeomorphisms (`IdeleGroup.continuous_galAction`): the
homeomorphism of `σ` is Mathlib's `Homeomorph.smul σ : J_L ≃ₜ J_L`. -/
-- blueprint: thm:idele-galois-action-continuous
instance IdeleGroup.instContinuousConstSMul : ContinuousConstSMul Gal(L/K) (IdeleGroup L) :=
  ⟨IdeleGroup.continuous_galAction⟩

/-- The Galois action preserves the principal idèles: `σ(Lˣ) = Lˣ`. It maps the principal idèle of
`x ∈ Lˣ` to that of `σ x` (`IdeleGroup.smul_unitEmbedding`), so `σ(Lˣ) ⊆ Lˣ`; and the principal
idèle of `x` is the image of that of `σ⁻¹ x`, so `Lˣ ⊆ σ(Lˣ)`. (NSW VIII §1, implicit: `Lˣ` is a
`G`-submodule of `J_L`, so that `C_L = J_L / Lˣ` is a `G`-module.) -/
-- blueprint: thm:idele-galois-action-continuous
theorem IdeleGroup.galAction_principalSubgroup [IsGlobalField L] (σ : Gal(L/K)) :
    (IdeleGroup.principalSubgroup L).map (MulDistribMulAction.toMonoidHom (IdeleGroup L) σ) =
      IdeleGroup.principalSubgroup L := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨σ • x, (IdeleGroup.smul_unitEmbedding σ x).symm⟩
  · obtain ⟨x, rfl⟩ := hy
    exact ⟨_, ⟨σ⁻¹ • x, rfl⟩, by
      rw [MulDistribMulAction.toMonoidHom_apply, IdeleGroup.smul_unitEmbedding, smul_inv_smul]⟩

/-- Transport of `σ_u : L_u → L_w` along an equation of places `u = u'`, for the components of a
family `x = (x_v)_v`: `σ_u(x_u) = σ_{u'}(x_{u'})`. (Not in NSW; dependent-type bookkeeping.) -/
-- blueprint: thm:idele-invariants
theorem Place.completionEquivOfSMulEq_apply_congr (x : ∀ v : Place L, v.completion)
    (σ : Gal(L/K)) {u u' w : Place L} (hu : u = u') (h : σ • u = w) (h' : σ • u' = w) :
    Place.completionEquivOfSMulEq σ h (x u) = Place.completionEquivOfSMulEq σ h' (x u') := by
  subst hu
  rfl

/-- Transport of `K_v → L_w` along an equation `v = v'` of places of `K` below `w`, for the
components of a family `x = (x_v)_v`. (Not in NSW; dependent-type bookkeeping.) -/
-- blueprint: thm:idele-invariants
theorem Place.algebraMap_completion_apply_congr [Algebra.IsAlgebraic K L]
    (x : ∀ v : Place K, v.completion) {v v' : Place K} (hv : v = v') (w : Place L)
    [w.LiesOver v] [w.LiesOver v'] :
    algebraMap v.completion w.completion (x v) = algebraMap v'.completion w.completion (x v') := by
  subst hv
  rfl

/-- For places `u` and `w = σ u` of `L` over a place `v` of `K`, the extension
`σ_u : L_u → L_w` of `σ ∈ Gal(L/K)` is `K_v`-linear: it is the identity on `K_v`. Both sides are
continuous in `x ∈ K_v` (`Place.continuous_completionEquivOfSMulEq`,
`Place.continuousSMul_completion`) and agree on the dense subfield `K` of `K_v`
(`Place.denseRange_algebraMap`), where `σ` is the identity
(`Place.algebraMap_completion_algebraMap`, `Place.completionEquivOfSMulEq_algebraMap`). (NSW
VIII §1, implicit: `σ : K_𝔓 → K_{σ𝔓}` is an isomorphism over `k_𝔭`.) -/
-- blueprint: thm:idele-invariants
theorem Place.completionEquivOfSMulEq_algebraMap_of_liesOver [Algebra.IsAlgebraic K L]
    (σ : Gal(L/K)) {u w : Place L} (h : σ • u = w) (v : Place K) [u.LiesOver v] [w.LiesOver v]
    (x : v.completion) :
    Place.completionEquivOfSMulEq σ h (algebraMap v.completion u.completion x) =
      algebraMap v.completion w.completion x := by
  refine congrFun ((Place.denseRange_algebraMap v).equalizer
    ((Place.continuous_completionEquivOfSMulEq σ h).comp
      (continuous_algebraMap v.completion u.completion))
    (continuous_algebraMap v.completion w.completion) (funext fun k => ?_)) x
  simp only [Function.comp_apply, Place.algebraMap_completion_algebraMap,
    Place.completionEquivOfSMulEq_algebraMap, AlgEquiv.commutes]

/-- For `L / K` finite Galois and a place `w` of `L` over `v = w|_K`, every `K_v`-automorphism `τ`
of `L_w` is the extension `σ_w` of an element `σ` of the decomposition group `G_w`. At a finite
place, `σ = τ|_L` (`FinitePlace.restrictDecompositionGroup`), and the continuous maps `τ`
(`FinitePlace.continuous_algEquiv_completion`) and `σ_w` agree on the dense subfield `L`
(`FinitePlace.restrictDecompositionGroup_commutes`, `Place.completionEquivOfSMulEq_algebraMap`);
at an infinite place, `τ` is the continuous extension of
`σ = (NumberField.InfinitePlace.decompositionGroupMulEquivGal w).symm τ`, which is `σ_w` by
construction. (NSW VIII §1: `G(K_𝔓|k_𝔭) = G_𝔓(K|k)`.) -/
-- blueprint: thm:idele-invariants
theorem Place.exists_completionEquivOfSMulEq_eq [FiniteDimensional K L] [IsGalois K L] :
    ∀ (w : Place L) (τ : Gal(w.completion/(w.comap K).completion)),
      ∃ (σ : Gal(L/K)) (h : σ • w = w), ∀ y, τ y = Place.completionEquivOfSMulEq σ h y
  | .inl w, τ => by
    let σ := FinitePlace.restrictDecompositionGroup K w τ
    refine ⟨σ, σ.property, congrFun (?_ : (τ : w.completion → w.completion) =
      Place.completionEquivOfSMulEq (σ : Gal(L/K)) σ.property)⟩
    refine (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap L
      w.toHeightOneSpectrum).equalizer (β := w.completion) (γ := w.completion)
      (FinitePlace.continuous_algEquiv_completion τ)
      (Place.continuous_completionEquivOfSMulEq _ σ.property) (funext fun x => ?_)
    exact (FinitePlace.restrictDecompositionGroup_commutes K w τ x).symm.trans
      (Place.completionEquivOfSMulEq_algebraMap (σ : Gal(L/K)) σ.property x).symm
  | .inr w, τ => by
    let σ := (NumberField.InfinitePlace.decompositionGroupMulEquivGal w).symm τ
    refine ⟨σ, congrArg Sum.inr (MulAction.mem_stabilizer_iff.1 σ.property), fun y => ?_⟩
    rw [← MulEquiv.apply_symm_apply (NumberField.InfinitePlace.decompositionGroupMulEquivGal w) τ]
    rfl

/-- For `L / K` finite Galois and a place `w` of `L` over `v = w|_K`, an element of `L_w` fixed by
the extensions `σ_w` of the elements `σ` of the decomposition group `G_w` lies in `K_v`: `L_w / K_v`
is Galois (`Place.isGalois_completion`), and every element of `Gal(L_w / K_v)` is some `σ_w`
(`Place.exists_completionEquivOfSMulEq_eq`). (NSW VIII §1, implicit: `K_𝔓^{G_𝔓} = k_𝔭`.) -/
-- blueprint: thm:idele-invariants
theorem Place.mem_range_algebraMap_of_forall_completionEquivOfSMulEq [FiniteDimensional K L]
    [IsGalois K L] (w : Place L) {y : w.completion}
    (hy : ∀ (σ : Gal(L/K)) (h : σ • w = w), Place.completionEquivOfSMulEq σ h y = y) :
    y ∈ Set.range (algebraMap (w.comap K).completion w.completion) := by
  refine (IsGalois.mem_range_algebraMap_iff_fixed y).2 fun τ => ?_
  obtain ⟨σ, h, hτ⟩ := Place.exists_completionEquivOfSMulEq_eq w τ
  rw [hτ, hy]

/-- For finite places `w ∣ v`, an element `x ∈ K_v` is integral iff its image in `L_w` is: the
valuation of `L_w` restricts to the `e(w|v)`-th power of that of `K_v`
(`IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_liesOver`), with `e(w|v) > 0`, so
`|x|_v ≤ 1` iff `|x|_w ≤ 1`. (NSW VIII §1, implicit: `𝒪_𝔓 ∩ k_𝔭 = 𝒪_𝔭`.) -/
-- blueprint: thm:idele-invariants
theorem FinitePlace.algebraMap_mem_integers_iff_of_liesOver {v : FinitePlace K}
    {w : FinitePlace L} [w.LiesOver v] {x : v.completion} :
    algebraMap v.completion w.completion x ∈ w.integers ↔ x ∈ v.integers := by
  let := FinitePlace.algebraOfLiesOver v w
  rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
    IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
    ← IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_liesOver K L v.toHeightOneSpectrum
      w.toHeightOneSpectrum x]
  exact pow_le_one_iff (Ideal.ramificationIdx_pos_of_isDedekindDomain'
    w.toHeightOneSpectrum.asIdeal v.toHeightOneSpectrum.ne_bot).ne'

/-- For places `w ∣ v`, an element `x ∈ K_v` is integral iff its image in `L_w` is:
`FinitePlace.algebraMap_mem_integers_iff_of_liesOver` at finite places, while `𝒪_v = K_v` and
`𝒪_w = L_w` at infinite places. (NSW VIII §1, implicit.) -/
-- blueprint: thm:idele-invariants
theorem Place.algebraMap_mem_integers_iff_of_liesOver [Algebra.IsAlgebraic K L] {v : Place K}
    {w : Place L} [w.LiesOver v] {x : v.completion} :
    algebraMap v.completion w.completion x ∈ w.integers ↔ x ∈ v.integers := by
  obtain ⟨rfl⟩ := ‹w.LiesOver v›
  rcases w with w | w
  · exact FinitePlace.algebraMap_mem_integers_iff_of_liesOver (v := w.comap K) (w := w)
  · exact ⟨fun _ => trivial, fun _ => trivial⟩

/-- The image of `𝔸_K → 𝔸_L` is `Gal(L/K)`-invariant: for `y = (x_{w|_K})_w`,
`(σ • y)_w = σ_{σ⁻¹ w}(y_{σ⁻¹ w})` (`AdeleRing.smul_apply`), `(σ⁻¹ w)|_K = w|_K`
(`Place.comap_smul`), and `σ_{σ⁻¹ w}` is the identity on `K_{w|_K}`
(`Place.completionEquivOfSMulEq_algebraMap_of_liesOver`). (NSW VIII §1, implicit in
"`I_K = I^{G_K}`".) -/
-- blueprint: thm:idele-invariants
theorem AdeleRing.smul_map [FiniteDimensional K L] (σ : Gal(L/K)) (x : AdeleRing K) :
    σ • AdeleRing.map K L x = AdeleRing.map K L x := by
  refine DFunLike.ext _ _ fun w => ?_
  have : (σ⁻¹ • w).LiesOver (w.comap K) := ⟨Place.comap_smul σ⁻¹ w⟩
  rw [AdeleRing.smul_apply, AdeleRing.map_apply, AdeleRing.map_apply,
    Place.algebraMap_completion_apply_congr (⇑x) (Place.comap_smul σ⁻¹ w) (σ⁻¹ • w),
    Place.completionEquivOfSMulEq_algebraMap_of_liesOver]

/-- The image of `J_K → J_L` is `Gal(L/K)`-invariant (`AdeleRing.smul_map`). (NSW VIII §1,
implicit in "`I_K = I^{G_K}`".) -/
-- blueprint: thm:idele-invariants
theorem IdeleGroup.smul_map [FiniteDimensional K L] (σ : Gal(L/K)) (x : IdeleGroup K) :
    σ • IdeleGroup.map K L x = IdeleGroup.map K L x :=
  Units.ext (AdeleRing.smul_map σ x.val)

/-- For `L / K` finite Galois and a `Gal(L/K)`-invariant adèle `a` of `L`, at every place `v` of
`K` some `x ∈ K_v` is the component `a_w` at every place `w ∣ v`. For one `w₀ ∣ v`, `a_{w₀}` is
fixed by the decomposition group (`a = σ • a` and `(σ • a)_{w₀} = σ_{w₀}(a_{w₀})` if `σ w₀ = w₀`,
`AdeleRing.smul_apply`), so it lies in `K_v`
(`Place.mem_range_algebraMap_of_forall_completionEquivOfSMulEq`); every `w ∣ v` is some `σ w₀`
(`Place.exists_smul_eq_of_comap_eq`), and `a_w = σ_{w₀}(a_{w₀}) = a_{w₀}` because `σ_{w₀}` is the
identity on `K_v` (`Place.completionEquivOfSMulEq_algebraMap_of_liesOver`). (NSW VIII §1: an
invariant idèle is determined by its components at one `𝔓 ∣ 𝔭` for each `𝔭`.) -/
-- blueprint: thm:idele-invariants
theorem AdeleRing.exists_algebraMap_eq_of_forall_smul_eq [FiniteDimensional K L] [IsGalois K L]
    {a : AdeleRing L} (ha : ∀ σ : Gal(L/K), σ • a = a) (v : Place K) :
    ∃ x : v.completion, ∀ (w : Place L) [w.LiesOver v],
      algebraMap v.completion w.completion x = a w := by
  obtain ⟨w₀, rfl⟩ := Place.exists_comap_eq (L := L) v
  obtain ⟨x, hx⟩ := Place.mem_range_algebraMap_of_forall_completionEquivOfSMulEq w₀
    (y := a w₀) fun σ h => by
      conv_rhs => rw [← ha σ]
      rw [AdeleRing.smul_apply]
      exact Place.completionEquivOfSMulEq_apply_congr (⇑a) σ (eq_inv_smul_iff.2 h) h _
  refine ⟨x, fun w _ => ?_⟩
  obtain ⟨σ, rfl⟩ := Place.exists_smul_eq_of_comap_eq (K := K) w₀ w
    ‹w.LiesOver (Place.comap K w₀)›.comap_eq.symm
  rw [← ha σ, AdeleRing.smul_apply,
    Place.completionEquivOfSMulEq_apply_congr (⇑a) σ (inv_smul_smul σ w₀) _ rfl, ← hx,
    Place.completionEquivOfSMulEq_algebraMap_of_liesOver]

/-- **Invariant adèles.** For `L / K` finite Galois, every `Gal(L/K)`-invariant adèle of `L` comes
from `𝔸_K`. Its components lie in the `K_v`
(`AdeleRing.exists_algebraMap_eq_of_forall_smul_eq`), and the resulting family `(x_v)_v` is
integral at almost all `v`: `x_v` is integral iff its image in `L_w` is
(`Place.algebraMap_mem_integers_iff_of_liesOver`), so every `v` where `x_v` is not integral is the
restriction of a place `w ∣ v` (`Place.over`) where the given adèle is not integral. (NSW VIII §1,
implicit in "`I_K = I^{G_K}`".) -/
-- blueprint: thm:idele-invariants
theorem AdeleRing.exists_map_eq_of_forall_smul_eq [FiniteDimensional K L] [IsGalois K L]
    {a : AdeleRing L} (ha : ∀ σ : Gal(L/K), σ • a = a) :
    ∃ b : AdeleRing K, AdeleRing.map K L b = a := by
  have hex := AdeleRing.exists_algebraMap_eq_of_forall_smul_eq ha
  let b : ∀ v : Place K, v.completion := fun v => (hex v).choose
  have hb (v : Place K) (w : Place L) [w.LiesOver v] :
      algebraMap v.completion w.completion (b v) = a w :=
    (hex v).choose_spec w
  refine ⟨⟨b, ?_⟩, Subtype.ext <| funext fun w => hb (w.comap K) w⟩
  refine Filter.eventually_cofinite.2 (((Filter.eventually_cofinite.1 a.property).image
    (Place.comap K)).subset fun v hv => ⟨Place.over L v, fun h => hv ?_,
      (Place.liesOver_over v).comap_eq⟩)
  refine (Place.algebraMap_mem_integers_iff_of_liesOver (w := Place.over L v)).1 ?_
  rw [hb v (Place.over L v)]
  exact h

/-- **Invariant idèles.** For `L / K` finite Galois, every `Gal(L/K)`-invariant idèle `y` of `L`
comes from `J_K`: `y` and `y⁻¹` are invariant adèles, hence come from adèles `a`, `b` of `K`
(`AdeleRing.exists_map_eq_of_forall_smul_eq`), and `a b = b a = 1` because `𝔸_K → 𝔸_L` is an
injective ring homomorphism (`AdeleRing.map_injective`). (NSW VIII §1: "`I_K = I^{G_K}`".) -/
-- blueprint: thm:idele-invariants
theorem IdeleGroup.exists_map_eq_of_forall_smul_eq [FiniteDimensional K L] [IsGalois K L]
    {y : IdeleGroup L} (hy : ∀ σ : Gal(L/K), σ • y = y) :
    ∃ x : IdeleGroup K, IdeleGroup.map K L x = y := by
  obtain ⟨a, ha⟩ := AdeleRing.exists_map_eq_of_forall_smul_eq (K := K) (a := (y : AdeleRing L))
    fun σ => congrArg Units.val (hy σ)
  obtain ⟨b, hb⟩ := AdeleRing.exists_map_eq_of_forall_smul_eq (K := K)
    (a := ((y⁻¹ : IdeleGroup L) : AdeleRing L))
    fun σ => congrArg Units.val ((smul_inv' σ y).trans (congrArg (·⁻¹) (hy σ)))
  have hab : a * b = 1 := AdeleRing.map_injective K L (by
    rw [map_mul, ha, hb, Units.mul_inv, map_one])
  have hba : b * a = 1 := AdeleRing.map_injective K L (by
    rw [map_mul, ha, hb, Units.inv_mul, map_one])
  exact ⟨⟨a, b, hab, hba⟩, Units.ext ha⟩

variable (K L)

/-- **Invariant idèles**: `J_L^{Gal(L/K)} = J_K`, the map `J_K → J_L` being an isomorphism onto the
invariants (`IdeleGroup.galRepInvariantsEquiv_symm_apply`): the image of `J_K` is invariant
(`IdeleGroup.smul_map`), `J_K → J_L` is injective (`IdeleGroup.map_injective`), and every
invariant idèle comes from `J_K` (`IdeleGroup.exists_map_eq_of_forall_smul_eq`). (NSW VIII §1:
"`I_K = I^{G_K}`". Deviation: stated for every finite Galois extension of fields `L / K`, with the
places of `rem:lean-conventions`; no global-field hypothesis is needed.) -/
-- blueprint: thm:idele-invariants
def IdeleGroup.galRepInvariantsEquiv [FiniteDimensional K L] [IsGalois K L] :
    classInv (IdeleGroup.galRep K L) ≃+ Additive (IdeleGroup K) :=
  (AddEquiv.ofBijective
    ({ toFun := fun x => ⟨Additive.ofMul (IdeleGroup.map K L x.toMul),
        (Representation.mem_invariants _ _).2 fun σ =>
          congrArg Additive.ofMul (IdeleGroup.smul_map σ x.toMul)⟩
       map_zero' := Subtype.ext (congrArg Additive.ofMul (map_one (IdeleGroup.map K L)))
       map_add' x y := Subtype.ext
        (congrArg Additive.ofMul (map_mul (IdeleGroup.map K L) x.toMul y.toMul)) } :
      Additive (IdeleGroup K) →+ classInv (IdeleGroup.galRep K L))
    ⟨fun x y h => Additive.toMul.injective <| IdeleGroup.map_injective K L
      (congrArg (fun z : classInv (IdeleGroup.galRep K L) => Additive.toMul z.val) h),
      fun y => by
        obtain ⟨x, hx⟩ := IdeleGroup.exists_map_eq_of_forall_smul_eq (y := Additive.toMul y.val)
          fun σ => congrArg Additive.toMul ((Representation.mem_invariants _ _).1 y.property σ)
        exact ⟨Additive.ofMul x, Subtype.ext (congrArg Additive.ofMul hx)⟩⟩).symm

/-- The inverse of `IdeleGroup.galRepInvariantsEquiv` is the embedding `J_K → J_L`
(`IdeleGroup.map`), onto the invariants. -/
-- blueprint: thm:idele-invariants
@[simp]
theorem IdeleGroup.galRepInvariantsEquiv_symm_apply [FiniteDimensional K L] [IsGalois K L]
    (x : Additive (IdeleGroup K)) :
    ((IdeleGroup.galRepInvariantsEquiv K L).symm x).val =
      Additive.ofMul (IdeleGroup.map K L x.toMul) :=
  rfl

open Polynomial in
/-- A global field has a place: an infinite place if it is a number field (Mathlib's
`NumberField.InfinitePlace K` is nonempty), and otherwise a finite place over the finite place of
`𝔽_p(t)` at a maximal ideal of `𝔽_p[t]` (`HeightOneSpectrum.toFinitePlace`), places extending
along the finite extension `K / 𝔽_p(t)` (`FinitePlace.exists_comap_eq`). (Not in NSW; standard.) -/
-- blueprint: def:idele-class-ses
instance Place.instNonempty [IsGlobalField K] : Nonempty (Place K) := by
  obtain _ | ⟨p, _, _, _⟩ := IsGlobalField.out (K := K)
  · exact ⟨.inr (Classical.arbitrary _)⟩
  · -- the place of `𝔽_p(t)` at a maximal ideal of `𝔽_p[t]`, which is not a field
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (ZMod p)[X]
    let 𝔭 : IsDedekindDomain.HeightOneSpectrum (ZMod p)[X] :=
      ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (Polynomial.not_isField _)⟩
    obtain ⟨w, -⟩ := FinitePlace.exists_comap_eq (L := K) (𝔭.toFinitePlace (RatFunc (ZMod p)))
    exact ⟨.inl w⟩

/-- The adèle ring of a field with a place is nontrivial: `0 ≠ 1` at that place. In particular the
adèle ring of a global field is nontrivial (`Place.instNonempty`). (Not in NSW; standard.) -/
-- blueprint: def:idele-class-ses
instance AdeleRing.instNontrivial [Nonempty (Place K)] : Nontrivial (AdeleRing K) := by
  obtain ⟨v⟩ := ‹Nonempty (Place K)›
  exact ⟨0, 1, fun h ↦ zero_ne_one (congrArg (fun a : AdeleRing K ↦ a v) h)⟩

/-- The diagonal embedding `Kˣ → J_K` is injective: `K → 𝔸_K` is a ring homomorphism from a field
to a nontrivial ring (`AdeleRing.instNontrivial`). (NSW VIII §1, implicit: `Kˣ ⊆ J_K`.) -/
-- blueprint: def:idele-class-ses
theorem IdeleGroup.unitEmbedding_injective [IsGlobalField K] :
    Function.Injective (IdeleGroup.unitEmbedding K) :=
  Units.map_injective (algebraMap K (AdeleRing K)).injective

/-- The idèle class sequence `0 → Lˣ → J_L → C_L → 0` in `Rep ℤ Gal(L/K)`. (NSW VIII §1.)

The first map is the diagonal embedding `Lˣ → J_L` onto the principal idèles, equivariant because
the Galois action on `J_L` extends that on `Lˣ` (`IdeleGroup.smul_unitEmbedding`); the second is
the quotient map `J_L → C_L = J_L / Lˣ`, equivariant by construction of the action on `C_L`
(`IdeleClassGroup.smul_mk` is `rfl`); their composite is trivial because a principal idèle has
trivial class. -/
-- blueprint: def:idele-class-ses
def IdeleClassGroup.shortComplex [IsGlobalField L] : ShortComplex (Rep ℤ Gal(L/K)) where
  X₁ := Rep.ofAlgebraAutOnUnits K L
  X₂ := IdeleGroup.galRep K L
  X₃ := IdeleClassGroup.galRep K L
  f := Rep.ofHom
    { toLinearMap := (IdeleGroup.unitEmbedding L).toAdditive.toIntLinearMap
      isIntertwining' := fun σ ↦ LinearMap.ext fun x ↦
        congrArg Additive.ofMul (IdeleGroup.smul_unitEmbedding σ x.toMul).symm }
  g := Rep.ofHom
    { toLinearMap := (QuotientGroup.mk' (IdeleGroup.principalSubgroup L)).toAdditive.toIntLinearMap
      isIntertwining' := fun _ ↦ rfl }
  zero := by
    ext x
    exact (QuotientGroup.eq_one_iff _).2 ⟨x.toMul, rfl⟩

/-- The idèle class sequence is short exact: `C_L` is by definition the quotient of `J_L` by the
principal idèles, the image of `Lˣ`, so the sequence is exact at `J_L` and `J_L → C_L` is onto; and
`Lˣ → J_L` is injective (`IdeleGroup.unitEmbedding_injective`). (NSW VIII §1.) -/
-- blueprint: def:idele-class-ses
theorem IdeleClassGroup.shortComplex_shortExact [IsGlobalField L] :
    (IdeleClassGroup.shortComplex K L).ShortExact where
  exact := by
    apply (forget₂ (Rep ℤ Gal(L/K)) (ModuleCat ℤ)).reflects_exact_of_faithful
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx' : (Additive.toMul x : IdeleGroup L) ∈
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup L)).ker := hx
    rw [QuotientGroup.ker_mk'] at hx'
    obtain ⟨u, hu⟩ := hx'
    exact ⟨Additive.ofMul u, hu⟩
  mono_f := (Rep.mono_iff_injective _).2 fun _ _ h ↦
    Additive.toMul.injective (IdeleGroup.unitEmbedding_injective L (congrArg Additive.toMul h))
  epi_g := (Rep.epi_iff_surjective _).2
    (QuotientGroup.mk_surjective (s := IdeleGroup.principalSubgroup L))

/-- `J_K → J_L` maps principal idèles to principal idèles: the principal idèle of `x ∈ Kˣ` goes to
that of `x ∈ Lˣ` (`AdeleRing.map_algebraMap`). (NSW VIII §1.) -/
-- blueprint: def:adele-map
theorem IdeleGroup.map_unitEmbedding [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    (x : Kˣ) :
    IdeleGroup.map K L (IdeleGroup.unitEmbedding K x) =
      IdeleGroup.unitEmbedding L (Units.map (algebraMap K L : K →* L) x) :=
  Units.ext (AdeleRing.map_algebraMap K L x)

/-- The transition map `C_K → C_L` induced by `J_K → J_L`, which maps `Kˣ` into `Lˣ`
(`IdeleGroup.map_unitEmbedding`). (NSW VIII §1: `C = lim C_K`.) -/
-- blueprint: def:adele-map
def IdeleClassGroup.map [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] :
    IdeleClassGroup K →* IdeleClassGroup L :=
  QuotientGroup.map _ _ (IdeleGroup.map K L) <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨Units.map (algebraMap K L : K →* L) x, (IdeleGroup.map_unitEmbedding K L x).symm⟩

/-- **Functoriality of `𝔸_K → 𝔸_L`** in towers `K ⊆ L ⊆ M`: `𝔸_K → 𝔸_L → 𝔸_M` is `𝔸_K → 𝔸_M`.
At a place `u` of `M` the two `u`-components are the images of `x_{(u|_L)|_K} = x_{u|_K}`
(`Place.comap_comap`, `Place.algebraMap_completion_apply_congr`) under
`K_{u|_K} → L_{u|_L} → M_u` and under `K_{u|_K} → M_u`, which agree
(`Place.isScalarTower_completion`). (NSW VIII §1, implicit in `C = lim C_K`.) -/
-- blueprint: def:idele-class-transition
theorem AdeleRing.map_map {M : Type} [Field M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [FiniteDimensional K L] [FiniteDimensional L M]
    [FiniteDimensional K M] (x : AdeleRing K) :
    AdeleRing.map L M (AdeleRing.map K L x) = AdeleRing.map K M x := by
  refine DFunLike.ext _ _ fun u => ?_
  rw [AdeleRing.map_apply, AdeleRing.map_apply, AdeleRing.map_apply,
    Place.algebraMap_completion_apply_congr (⇑x) (Place.comap_comap u) (u.comap L),
    ← IsScalarTower.algebraMap_apply]

/-- Functoriality of `J_K → J_L` in towers `K ⊆ L ⊆ M` (`AdeleRing.map_map`). (NSW VIII §1,
implicit in `C = lim C_K`.) -/
-- blueprint: def:idele-class-transition
theorem IdeleGroup.map_map {M : Type} [Field M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [FiniteDimensional K L] [FiniteDimensional L M]
    [FiniteDimensional K M] (x : IdeleGroup K) :
    IdeleGroup.map L M (IdeleGroup.map K L x) = IdeleGroup.map K M x :=
  Units.ext (AdeleRing.map_map K L x.val)

/-- The transition maps are functorial in towers `K ⊆ L ⊆ M`: `C_K → C_L → C_M` is `C_K → C_M`, on
representatives `IdeleGroup.map_map`. (NSW VIII §1: the `C_K` form the direct system of
`C = lim C_K`.) -/
-- blueprint: def:idele-class-transition
theorem IdeleClassGroup.map_comp {M : Type} [Field M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [IsGlobalField K] [IsGlobalField L] [IsGlobalField M]
    [FiniteDimensional K L] [FiniteDimensional L M] [FiniteDimensional K M] :
    (IdeleClassGroup.map L M).comp (IdeleClassGroup.map K L) = IdeleClassGroup.map K M :=
  QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun y =>
    congrArg QuotientGroup.mk (IdeleGroup.map_map K L y))

section Equivariance

/-! ### Equivariance of the transition maps along compatible automorphisms

For `F → L` and automorphisms `σ ∈ Gal(L/K)`, `τ ∈ Gal(F/E)` with `σ ∘ (F → L) = (F → L) ∘ τ`, the
transition maps `𝔸_F → 𝔸_L`, `J_F → J_L`, `C_F → C_L` intertwine `τ` and `σ`, over arbitrary bases
`K`, `E`. The equivariance `IdeleClassGroup.map_smul` (`τ = σ|_F`) and the compatibility behind the
change-of-layer map `IdeleClassGroup.galoisMap` (`σ ∈ Gal(N/L)`, `τ = σ|_M ∈ Gal(M/K)`) are its
cases. -/

variable {K L} {F E : Type} [Field F] [Field E] [Algebra F L] [Algebra E F]

open scoped Pointwise in
/-- Restriction of places commutes with compatible automorphisms: if `σ ∈ Gal(L/K)` and
`τ ∈ Gal(F/E)` satisfy `σ ∘ (F → L) = (F → L) ∘ τ`, then `(σ w)|_F = τ (w|_F)` for every place `w`
of `L`. At a finite place both sides are the valuation subring `{x ∈ F : σ⁻¹ x ∈ w}` of `F`
(`σ⁻¹` and `τ⁻¹` are compatible too); at an infinite place both are
`w ∘ σ⁻¹ ∘ (F → L) = w ∘ (F → L) ∘ τ⁻¹`.
(NSW VIII §1, implicit: `σ𝔓 ∩ k = σ(𝔓 ∩ k)`.) -/
-- blueprint: def:idele-class-transition
theorem Place.comap_smul_eq_smul_comap [Algebra.IsAlgebraic F L] {σ : Gal(L/K)} {τ : Gal(F/E)}
    (h : ∀ x : F, σ (algebraMap F L x) = algebraMap F L (τ x)) (w : Place L) :
    (σ • w).comap F = τ • w.comap F := by
  have h' (x : F) : σ.symm (algebraMap F L x) = algebraMap F L (τ.symm x) := by
    conv_lhs => rw [← AlgEquiv.apply_symm_apply τ x, ← h, AlgEquiv.symm_apply_apply]
  rcases w with w | w
  · refine congrArg Sum.inl (Subtype.ext ?_)
    ext x
    simp only [FinitePlace.comap, ValuationSubring.mem_comap,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.coe_inv, h']
  · refine congrArg Sum.inr ?_
    rw [NumberField.InfinitePlace.comap_smul, NumberField.InfinitePlace.smul_eq_comap,
      ← NumberField.InfinitePlace.comap_comp]
    exact congrArg w.comap (RingHom.ext h')

/-- The continuous extensions of compatible automorphisms commute with the embeddings of
completions: if `σ ∈ Gal(L/K)` and `τ ∈ Gal(F/E)` satisfy `σ ∘ (F → L) = (F → L) ∘ τ`, `σ w = w'`
and `τ (w|_F) = w'|_F`, then `σ_w ∘ (F_{w|_F} → L_w) = (F_{w'|_F} → L_{w'}) ∘ τ_{w|_F}`. Both sides
are continuous (`Place.continuous_completionEquivOfSMulEq`, `Place.continuousSMul_completion`) and
agree on the dense subfield `F` (`Place.denseRange_algebraMap`), where both are `x ↦ σ x = τ x`
(`Place.completionEquivOfSMulEq_algebraMap`, `Place.algebraMap_completion_algebraMap`).
(NSW VIII §1, implicit.) -/
-- blueprint: def:idele-class-transition
theorem Place.completionEquivOfSMulEq_algebraMap_comap [Algebra.IsAlgebraic F L] {σ : Gal(L/K)}
    {τ : Gal(F/E)} (h : ∀ x : F, σ (algebraMap F L x) = algebraMap F L (τ x)) {w w' : Place L}
    (hw : σ • w = w') (hu : τ • w.comap F = w'.comap F) (z : (w.comap F).completion) :
    completionEquivOfSMulEq σ hw (algebraMap (w.comap F).completion w.completion z) =
      algebraMap (w'.comap F).completion w'.completion (completionEquivOfSMulEq τ hu z) := by
  refine congrFun ((Place.denseRange_algebraMap (w.comap F)).equalizer
    ((Place.continuous_completionEquivOfSMulEq σ hw).comp (continuous_algebraMap _ _))
    ((continuous_algebraMap _ _).comp (Place.continuous_completionEquivOfSMulEq τ hu))
    (funext fun x => ?_)) z
  simp only [Function.comp_apply, Place.algebraMap_completion_algebraMap,
    Place.completionEquivOfSMulEq_algebraMap, h]

/-- **Equivariance of `𝔸_F → 𝔸_L`**: if `σ ∈ Gal(L/K)` and `τ ∈ Gal(F/E)` satisfy
`σ ∘ (F → L) = (F → L) ∘ τ`, then `σ (map a) = map (τ a)` for every adèle `a` of `F`. At a place `w`
of `L` the two components are `σ_{σ⁻¹ w}` and `τ_{(σ⁻¹ w)|_F}` applied to the component of `a` at
`(σ⁻¹ w)|_F = τ⁻¹ (w|_F)` (`Place.comap_smul_eq_smul_comap`), embedded in `L_w`, and these agree
(`Place.completionEquivOfSMulEq_algebraMap_comap`). (NSW VIII §1, implicit: the transition maps of
`C = lim C_K` are compatible with the Galois action.) -/
-- blueprint: def:idele-class-transition
theorem AdeleRing.smul_map_eq_map_smul [FiniteDimensional F L] {σ : Gal(L/K)} {τ : Gal(F/E)}
    (h : ∀ x : F, σ (algebraMap F L x) = algebraMap F L (τ x)) (a : AdeleRing F) :
    σ • AdeleRing.map F L a = AdeleRing.map F L (τ • a) := by
  have h' (x : F) : σ⁻¹ (algebraMap F L x) = algebraMap F L (τ⁻¹ x) := by
    rw [AlgEquiv.aut_inv, AlgEquiv.aut_inv]
    conv_lhs => rw [← AlgEquiv.apply_symm_apply τ x, ← h, AlgEquiv.symm_apply_apply]
  refine DFunLike.ext _ _ fun w => ?_
  have hu : (σ⁻¹ • w).comap F = τ⁻¹ • w.comap F := Place.comap_smul_eq_smul_comap h' w
  have hτ : τ • (σ⁻¹ • w).comap F = w.comap F := by rw [hu, smul_inv_smul]
  rw [AdeleRing.smul_apply, AdeleRing.map_apply, AdeleRing.map_apply, AdeleRing.smul_apply,
    Place.completionEquivOfSMulEq_algebraMap_comap h (smul_inv_smul σ w) hτ,
    Place.completionEquivOfSMulEq_apply_congr (⇑a) τ hu hτ (smul_inv_smul τ _)]

/-- **Equivariance of `J_F → J_L`** along compatible automorphisms
(`AdeleRing.smul_map_eq_map_smul`). (NSW VIII §1, implicit.) -/
-- blueprint: def:idele-class-transition
theorem IdeleGroup.smul_map_eq_map_smul [FiniteDimensional F L] {σ : Gal(L/K)} {τ : Gal(F/E)}
    (h : ∀ x : F, σ (algebraMap F L x) = algebraMap F L (τ x)) (α : IdeleGroup F) :
    σ • IdeleGroup.map F L α = IdeleGroup.map F L (τ • α) :=
  Units.ext (AdeleRing.smul_map_eq_map_smul h α.val)

/-- **Equivariance of the transition map `C_F → C_L`** along compatible automorphisms: if
`σ ∈ Gal(L/K)` and `τ ∈ Gal(F/E)` satisfy `σ ∘ (F → L) = (F → L) ∘ τ`, then
`σ (map x) = map (τ x)`; on representatives this is `IdeleGroup.smul_map_eq_map_smul`. (NSW VIII §1,
implicit: the transition maps of `C = lim C_K` are compatible with the Galois action.) -/
-- blueprint: def:idele-class-transition
theorem IdeleClassGroup.smul_map_eq_map_smul [IsGlobalField F] [IsGlobalField L]
    [FiniteDimensional F L] {σ : Gal(L/K)} {τ : Gal(F/E)}
    (h : ∀ x : F, σ (algebraMap F L x) = algebraMap F L (τ x)) (x : IdeleClassGroup F) :
    σ • IdeleClassGroup.map F L x = IdeleClassGroup.map F L (τ • x) := by
  induction x using QuotientGroup.induction_on with
  | H α => exact congrArg QuotientGroup.mk (IdeleGroup.smul_map_eq_map_smul h α)

end Equivariance

/-- The transition maps are equivariant: for `K ⊆ L ⊆ M` with `L / K` normal and `σ ∈ Gal(M/K)`,
`σ (map x) = map (σ|_L x)`, because `σ ∘ ι = ι ∘ σ|_L` on `L` (Mathlib's
`AlgEquiv.restrictNormal_commutes`; `IdeleClassGroup.smul_map_eq_map_smul`). (NSW VIII §1,
implicit in "`C = lim C_K` is a `G_k`-module".) -/
-- blueprint: def:idele-class-transition
theorem IdeleClassGroup.map_smul {M : Type} [Field M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [IsGlobalField L] [IsGlobalField M] [FiniteDimensional L M]
    [Normal K L] (σ : Gal(M/K)) (x : IdeleClassGroup L) :
    σ • IdeleClassGroup.map L M x = IdeleClassGroup.map L M (AlgEquiv.restrictNormal σ L • x) :=
  IdeleClassGroup.smul_map_eq_map_smul (fun a => (AlgEquiv.restrictNormal_commutes σ L a).symm) x

/-- The change-of-layer map `Hⁿ(Gal(M/K), C_M) → Hⁿ(Gal(N/L), C_N)` for compatible towers, induced
by the transition map `C_M → C_N` (the analogue of local-cft's `groupCohomology.galoisUnitsMap`):
inflation for `K = L`, restriction for `M = N`. The pair (restriction `Gal(N/L) → Gal(M/K)`,
`C_M → C_N`) is compatible because `σ ∘ ι = ι ∘ σ|_M` on `M` (Mathlib's
`AlgEquiv.restrictNormal_commutes`; `IdeleClassGroup.smul_map_eq_map_smul`). (NSW VIII §1: the
inflation and restriction maps of the class formation `C`.) -/
-- blueprint: def:idele-class-transition
def IdeleClassGroup.galoisMap (K L M N : Type) [Field K] [Field L] [Field M] [Field N]
    [Algebra K L] [Algebra K M] [Algebra K N] [Algebra L N] [Algebra M N] [IsScalarTower K L N]
    [IsScalarTower K M N] [Normal K M] [IsGlobalField M] [IsGlobalField N] [FiniteDimensional M N]
    (n : ℕ) :
    groupCohomology (IdeleClassGroup.galRep K M) n ⟶
      groupCohomology (IdeleClassGroup.galRep L N) n :=
  groupCohomology.map (groupCohomology.galoisRestrictHom K L M N)
    (Rep.ofHom
      { toLinearMap := (IdeleClassGroup.map M N).toAdditive.toIntLinearMap
        isIntertwining' := fun σ => LinearMap.ext fun (x : Additive (IdeleClassGroup M)) =>
          congrArg Additive.ofMul (IdeleClassGroup.smul_map_eq_map_smul (σ := σ)
            (τ := groupCohomology.galoisRestrictHom K L M N σ)
            (fun a => (AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars K σ) M a).symm)
            x.toMul).symm }) n

variable {K L} in
/-- The image of `C_K → C_L` is `Gal(L/K)`-invariant: on representatives this is the invariance of
the image of `J_K → J_L` (`IdeleGroup.smul_map`), the action on `C_L` being induced by that on
`J_L` (`IdeleClassGroup.smul_mk`). (NSW VIII §1, implicit in "`C_K = C^{G_K}`".) -/
-- blueprint: thm:idele-class-invariants
theorem IdeleClassGroup.smul_map [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    (σ : Gal(L/K)) (x : IdeleClassGroup K) :
    σ • IdeleClassGroup.map K L x = IdeleClassGroup.map K L x := by
  induction x using QuotientGroup.induction_on with
  | H y => exact congrArg QuotientGroup.mk (IdeleGroup.smul_map σ y)

variable {K L} in
/-- `J_K ∩ Lˣ = Kˣ` inside `J_L` for `L / K` finite Galois: an idèle of `K` whose image in `J_L` is
the principal idèle of some `a ∈ Lˣ` is a principal idèle of `K`. The principal idèle of `a` is
invariant (`IdeleGroup.smul_map`), hence so is `a` (`IdeleGroup.smul_unitEmbedding`,
`IdeleGroup.unitEmbedding_injective`), so `a ∈ K` (Galois theory, Mathlib's
`IsGalois.mem_range_algebraMap_iff_fixed`); conclude by injectivity of `J_K → J_L`
(`IdeleGroup.map_injective`, `IdeleGroup.map_unitEmbedding`). (NSW VIII §1, implicit: the left end
`0 → Kˣ → J_K → C_L^G` of the long exact cohomology sequence of `0 → Lˣ → J_L → C_L → 0`, with
`(Lˣ)^G = Kˣ` and `J_L^G = J_K`.) -/
-- blueprint: thm:idele-class-invariants
theorem IdeleGroup.map_mem_principalSubgroup_iff [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] {x : IdeleGroup K} :
    IdeleGroup.map K L x ∈ IdeleGroup.principalSubgroup L ↔
      x ∈ IdeleGroup.principalSubgroup K := by
  refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨b, hb⟩ => ⟨_, hb ▸ (IdeleGroup.map_unitEmbedding K L b).symm⟩⟩
  -- the element `a ∈ Lˣ` is `Gal(L/K)`-invariant, hence lies in `K`
  obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (a : L)).2 fun σ =>
    congrArg Units.val (IdeleGroup.unitEmbedding_injective L (by
      rw [← IdeleGroup.smul_unitEmbedding, ha, IdeleGroup.smul_map]) : σ • a = a)
  refine ⟨Units.mk0 b fun h => a.ne_zero (by rw [← hb, h, map_zero]),
    IdeleGroup.map_injective K L ?_⟩
  rw [IdeleGroup.map_unitEmbedding, ← ha]
  exact congrArg _ (Units.ext hb)

/-- For `L / K` finite Galois, the transition map `C_K → C_L` is injective: an idèle of `K` whose
image in `J_L` is principal is principal (`IdeleGroup.map_mem_principalSubgroup_iff`). (NSW VIII §1,
implicit in "`C_K = C^{G_K}`".) -/
-- blueprint: thm:idele-class-invariants
theorem IdeleClassGroup.map_injective_of_isGalois [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] : Function.Injective (IdeleClassGroup.map K L) := by
  refine (injective_iff_map_eq_one _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  rw [QuotientGroup.eq_one_iff]
  exact IdeleGroup.map_mem_principalSubgroup_iff.1 ((QuotientGroup.eq_one_iff _).1 hx)

variable {K L} in
/-- **Hilbert 90 for idèle classes.** For `L / K` finite Galois, every `Gal(L/K)`-invariant idèle
class of `L` comes from `C_K`. For a representative `y ∈ J_L` of an invariant class, `σ y / y` is
the principal idèle of some `f(σ) ∈ Lˣ`; `f` is a 1-cocycle (`IdeleGroup.unitEmbedding_injective`),
hence `f(σ) = σ β / β` for some `β ∈ Lˣ` (Hilbert's Satz 90, Mathlib's
`groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`); then `y / β` is an invariant
idèle in the class of `y`, and it comes from `J_K` (`IdeleGroup.exists_map_eq_of_forall_smul_eq`).
(NSW VIII §1, implicit: the connecting map `C_L^G → H¹(G, Lˣ) = 0` of the long exact cohomology
sequence of `0 → Lˣ → J_L → C_L → 0`.) -/
-- blueprint: thm:idele-class-invariants
theorem IdeleClassGroup.exists_map_eq_of_forall_smul_eq [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] {c : IdeleClassGroup L}
    (hc : ∀ σ : Gal(L/K), σ • c = c) :
    ∃ x : IdeleClassGroup K, IdeleClassGroup.map K L x = c := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective c
  -- the 1-cocycle `σ ↦ σ y / y` with values in the principal idèles
  have h (σ : Gal(L/K)) : ∃ a : Lˣ, IdeleGroup.unitEmbedding L a = σ • y / y :=
    QuotientGroup.eq_iff_div_mem.1 (hc σ)
  choose f hf using h
  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f
    fun σ τ => IdeleGroup.unitEmbedding_injective L <| by
      rw [map_mul, ← IdeleGroup.smul_unitEmbedding, hf, hf, hf, smul_div', mul_smul]
      exact (div_mul_div_cancel _ _ _).symm
  -- `y / β` is an invariant idèle
  obtain ⟨x, hx⟩ := IdeleGroup.exists_map_eq_of_forall_smul_eq (K := K)
    (y := y / IdeleGroup.unitEmbedding L β) fun σ => by
      have := hf σ
      rw [← hβ σ, map_div, ← IdeleGroup.smul_unitEmbedding] at this
      rw [smul_div', div_eq_div_iff_div_eq_div, ← this]
  refine ⟨x, ?_⟩
  rw [IdeleClassGroup.map, QuotientGroup.map_mk, hx]
  exact QuotientGroup.eq_iff_div_mem.2 ⟨β⁻¹, by rw [map_inv, div_div_cancel_left]⟩

/-- **Invariant idèle classes**: `C_L^{Gal(L/K)} = C_K`, the transition map `C_K → C_L` being an
isomorphism onto the invariants (`IdeleClassGroup.galRepInvariantsEquiv_symm_apply`): the image of
`C_K` is invariant (`IdeleClassGroup.smul_map`), `C_K → C_L` is injective
(`IdeleClassGroup.map_injective_of_isGalois`, from `J_K ∩ Lˣ = Kˣ`), and every invariant class comes
from `C_K` (`IdeleClassGroup.exists_map_eq_of_forall_smul_eq`, Hilbert 90 for `Lˣ` with
`J_L^G = J_K`). (NSW VIII §1: "a straightforward application of Hilbert's Satz 90 implies
`C_K = C^{G_K}`".) -/
-- blueprint: thm:idele-class-invariants
def IdeleClassGroup.galRepInvariantsEquiv [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] :
    classInv (IdeleClassGroup.galRep K L) ≃+ Additive (IdeleClassGroup K) :=
  (AddEquiv.ofBijective
    ({ toFun := fun x => ⟨Additive.ofMul (IdeleClassGroup.map K L x.toMul),
        (Representation.mem_invariants _ _).2 fun σ =>
          congrArg Additive.ofMul (IdeleClassGroup.smul_map σ x.toMul)⟩
       map_zero' := Subtype.ext (congrArg Additive.ofMul (map_one (IdeleClassGroup.map K L)))
       map_add' x y := Subtype.ext
        (congrArg Additive.ofMul (map_mul (IdeleClassGroup.map K L) x.toMul y.toMul)) } :
      Additive (IdeleClassGroup K) →+ classInv (IdeleClassGroup.galRep K L))
    ⟨fun x y h => Additive.toMul.injective <| IdeleClassGroup.map_injective_of_isGalois K L
      (congrArg (fun z : classInv (IdeleClassGroup.galRep K L) => Additive.toMul z.val) h),
      fun y => by
        obtain ⟨x, hx⟩ := IdeleClassGroup.exists_map_eq_of_forall_smul_eq (K := K)
          (c := Additive.toMul y.val)
          fun σ => congrArg Additive.toMul ((Representation.mem_invariants _ _).1 y.property σ)
        exact ⟨Additive.ofMul x, Subtype.ext (congrArg Additive.ofMul hx)⟩⟩).symm

/-- The inverse of `IdeleClassGroup.galRepInvariantsEquiv` is the transition map `C_K → C_L`
(`IdeleClassGroup.map`), onto the invariants. -/
-- blueprint: thm:idele-class-invariants
@[simp]
theorem IdeleClassGroup.galRepInvariantsEquiv_symm_apply [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] [IsGalois K L] (x : Additive (IdeleClassGroup K)) :
    ((IdeleClassGroup.galRepInvariantsEquiv K L).symm x).val =
      Additive.ofMul (IdeleClassGroup.map K L x.toMul) :=
  rfl

end IsGlobalField

/-! ### The idèlic norm

For `L / K` finite, the idèlic norm `N_{L/K} : J_L → J_K` is
`(Nα)_v = ∏_{w ∣ v} N_{L_w/K_v}(α_w)`, a finite product (`IsGlobalField.Place.finite_comap_eq`). It
lands in `J_K` because the local norm of an integer is an integer
(`IsGlobalField.Place.norm_mem_integers`) and almost all components of an idèle are units
(`IsGlobalField.Place.eventually_forall_comap_eq`). -/

namespace IsDedekindDomain.HeightOneSpectrum

variable {A : Type*} (K L : Type*) {B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Field K] [Field L] [Algebra K L]
  [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L] [Algebra B L]
  [IsFractionRing B L] [IsScalarTower A B L] (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
  [w.asIdeal.LiesOver v.asIdeal]

/-- For height-one primes `w ∣ v` of Dedekind domains with `L / K` finite, the local norm
`N_{L_w/K_v}` maps `𝒪_w` into `𝒪_v`: an element of `𝒪_w` is integral over `𝒪_v`, `𝒪_w` being
a finite `𝒪_v`-module (`adicCompletionIntegers.moduleFinite_of_liesOver`), so its norm is integral
over `𝒪_v` (Mathlib's `Algebra.isIntegral_norm`, which needs no separability), and the valuation
ring `𝒪_v` is integrally closed in `K_v` (`ValuationSubring.mem_of_isIntegral`). (NSW VIII §1,
implicit in the definition of the norm of idèles: `N_{K_𝔓|k_𝔭} U_𝔓 ⊆ U_𝔭`.) -/
-- blueprint: def:idele-norm-map
theorem adicCompletion.norm_mem_adicCompletionIntegers [FiniteDimensional K L]
    {x : w.adicCompletion L} (hx : x ∈ w.adicCompletionIntegers L) :
    letI := adicCompletion.algebraOfLiesOver K L v w
    Algebra.norm (v.adicCompletion K) x ∈ v.adicCompletionIntegers K := by
  let := adicCompletion.algebraOfLiesOver K L v w
  let := adicCompletionIntegers.algebraOfLiesOver K L v w
  have := adicCompletionIntegers.moduleFinite_of_liesOver K L v w
  have : IsScalarTower (v.adicCompletionIntegers K) (v.adicCompletion K) (w.adicCompletion L) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (v.adicCompletionIntegers K) (w.adicCompletionIntegers L)
      (w.adicCompletion L) := .of_algebraMap_eq fun _ ↦ rfl
  have hint : IsIntegral (v.adicCompletionIntegers K) x :=
    (Algebra.IsIntegral.isIntegral (R := v.adicCompletionIntegers K)
      (⟨x, hx⟩ : w.adicCompletionIntegers L)).map
      (IsScalarTower.toAlgHom (v.adicCompletionIntegers K) (w.adicCompletionIntegers L)
        (w.adicCompletion L))
  exact ValuationSubring.mem_of_isIntegral _ (fun s ↦ s.property)
    (Algebra.isIntegral_norm (v.adicCompletion K) hint)

end IsDedekindDomain.HeightOneSpectrum

namespace IsGlobalField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- For places `w ∣ v`, the local norm `N_{L_w/K_v}` maps `𝒪_w` into `𝒪_v`:
`HeightOneSpectrum.adicCompletion.norm_mem_adicCompletionIntegers` for the discrete valuation rings
`v`, `w` at finite places, while `𝒪_v = K_v` at infinite places. (NSW VIII §1, implicit.) -/
-- blueprint: def:idele-norm-map
theorem Place.norm_mem_integers [FiniteDimensional K L] {v : Place K} {w : Place L}
    [w.LiesOver v] {x : w.completion} (hx : x ∈ w.integers) :
    Algebra.norm v.completion x ∈ v.integers := by
  obtain ⟨rfl⟩ := ‹w.LiesOver v›
  rcases w with w | w
  · let := FinitePlace.algebraOfLiesOver (w.comap K) w
    exact IsDedekindDomain.HeightOneSpectrum.adicCompletion.norm_mem_adicCompletionIntegers K L
      (w.comap K).toHeightOneSpectrum w.toHeightOneSpectrum hx
  · trivial

/-- What holds at almost all places of `L` holds, at almost all places `v` of `K`, at every place
`w ∣ v`: the places `v` with a bad `w ∣ v` are among the restrictions of the finitely many bad
places of `L`. (Not in NSW; bookkeeping.) -/
-- blueprint: def:idele-norm-map
theorem Place.eventually_forall_comap_eq [Algebra.IsAlgebraic K L] {p : Place L → Prop}
    (h : ∀ᶠ w in Filter.cofinite, p w) :
    ∀ᶠ v in Filter.cofinite, ∀ w : Place L, w.comap K = v → p w := by
  refine Filter.eventually_cofinite.2
    (((Filter.eventually_cofinite.1 h).image (comap K)).subset fun v hv ↦ ?_)
  simp only [Set.mem_ofPred_eq, not_forall] at hv
  obtain ⟨w, hw, hpw⟩ := hv
  exact ⟨w, hpw, hw⟩

variable (K L)

/-- The **idèlic norm** `N_{L/K} : J_L → J_K`, `(Nα)_v = ∏_{w ∣ v} N_{L_w/K_v}(α_w)` (a finite
product, `Place.finite_comap_eq`), pinned by `IdeleGroup.norm_apply`. (NSW VIII §1: the norm map
`N_{K|k} : I_K → I_k`.)

Almost all components of `α` and of `α⁻¹` are integral (`Place.eventually_forall_comap_eq`), and the
local norms preserve the integers (`Place.norm_mem_integers`), so the families `(Nα)_v` and
`(Nα)_v⁻¹` are adèles; multiplicativity is that of the local norms (`finprod_mul_distrib` over the
finite sets of places `w ∣ v`). -/
-- blueprint: def:idele-norm-map
def IdeleGroup.norm [FiniteDimensional K L] : IdeleGroup L →* IdeleGroup K where
  toFun α :=
    let n : (v : Place K) → (v.completion)ˣ := fun v =>
      ∏ᶠ w : {w : Place L // w.comap K = v},
        haveI : w.val.LiesOver v := ⟨w.property⟩
        Units.map (Algebra.norm v.completion : w.val.completion →* v.completion)
          (IdeleGroup.component L w.val α)
    ⟨⟨fun v => (n v : v.completion), by
      refine (Place.eventually_forall_comap_eq (K := K) (α : AdeleRing L).property).mono
        fun v hv => ?_
      refine finprod_induction (fun u : (v.completion)ˣ => (u : v.completion) ∈ v.integers)
        (by simp) (fun x y hx hy => by simp only [Units.val_mul]; exact mul_mem hx hy)
        fun w => ?_
      have : w.val.LiesOver v := ⟨w.property⟩
      exact Place.norm_mem_integers (hv w.val w.property)⟩,
      ⟨fun v => ((n v)⁻¹ : (v.completion)ˣ), by
      refine (Place.eventually_forall_comap_eq (K := K) (↑α⁻¹ : AdeleRing L).property).mono
        fun v hv => ?_
      refine finprod_induction (fun u : (v.completion)ˣ => (↑u⁻¹ : v.completion) ∈ v.integers)
        (by simp) (fun x y hx hy => by simp only [mul_inv_rev, Units.val_mul]; exact mul_mem hy hx)
        fun w => ?_
      have : w.val.LiesOver v := ⟨w.property⟩
      rw [← map_inv, ← map_inv]
      exact Place.norm_mem_integers (hv w.val w.property)⟩,
      Subtype.ext <| funext fun v => Units.mul_inv (n v),
      Subtype.ext <| funext fun v => Units.inv_mul (n v)⟩
  map_one' := by
    refine Units.ext (Subtype.ext (funext fun v => ?_))
    simp only [map_one, finprod_one]
    rfl
  map_mul' α β := by
    refine Units.ext (Subtype.ext (funext fun v => ?_))
    have : Finite {w : Place L // w.comap K = v} := (Place.finite_comap_eq (L := L) v).to_subtype
    simp only [map_mul]
    rw [finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
    rfl

/-- The idèlic norm componentwise: `(Nα)_v = ∏_{w ∣ v} N_{L_w/K_v}(α_w)`. (NSW VIII §1.) -/
-- blueprint: def:idele-norm-map
theorem IdeleGroup.norm_apply [FiniteDimensional K L] (α : IdeleGroup L) (v : Place K) :
    (IdeleGroup.norm K L α : AdeleRing K) v =
      ∏ᶠ w : {w : Place L // w.comap K = v},
        haveI : w.val.LiesOver v := ⟨w.property⟩
        Algebra.norm v.completion ((α : AdeleRing L) w.val) := by
  have : Finite {w : Place L // w.comap K = v} := (Place.finite_comap_eq (L := L) v).to_subtype
  exact (Units.coeHom v.completion).map_finprod (Set.toFinite _)

end IsGlobalField

/-! ### The idèlic norm extends the field norm

For a place `v` of `K`, `K_v ⊗_K L ≅ ∏_{w ∣ v} L_w`, whence
`N_{L/K}(x) = ∏_{w ∣ v} N_{L_w/K_v}(x)` in `K_v` (`IsGlobalField.Place.algebraMap_norm_eq_finprod`).
The proof does not form the tensor product. The images in `∏_{w ∣ v} L_w` of a `K`-basis of `L` span
it over `K_v`: their span is finite-dimensional, hence closed
(`IsGlobalField.Place.isClosed_of_finiteDimensional`: `K_v` is a complete nontrivially normed
field), and contains the image of `L`, which is dense by weak approximation
(`IsGlobalField.Place.denseRange_algebraMap_pi_comap_eq`). They are
`[L : K] = ∑_{w ∣ v} [L_w : K_v]` many (`IsGlobalField.Place.finsum_finrank_completion_eq`,
`thm:local-degree`), so they form a `K_v`-basis, in which multiplication by `x ∈ L` has the matrix
of multiplication by `x` on `L` (`Algebra.norm_algebraMap_eq_of_span_eq_top`); and the norm on a
finite product of algebras is the product of the norms (`Algebra.norm_pi`, from the dependent block
diagonal determinant `LinearMap.det_piMap`, `Matrix.det_blockDiagonal'`). -/

/-- The determinant of a block diagonal matrix whose blocks have varying sizes is the product of the
determinants of the blocks: the dependent version of Mathlib's `Matrix.det_blockDiagonal`, from
`Matrix.BlockTriangular.det_fintype` for any linear order on the set of blocks. (Not in NSW;
standard.) -/
-- blueprint: def:idele-norm-map
theorem Matrix.det_blockDiagonal' {R o : Type*} [CommRing R] [Fintype o] [DecidableEq o]
    {m' : o → Type*} [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)]
    (M : ∀ i, Matrix (m' i) (m' i) R) :
    (blockDiagonal' M).det = ∏ k, (M k).det := by
  let : LinearOrder o := LinearOrder.lift' (Fintype.equivFin o) (Fintype.equivFin o).injective
  rw [(blockTriangular_blockDiagonal' M).det_fintype]
  refine Fintype.prod_congr _ _ fun k => ?_
  rw [← Matrix.det_reindex_self (Equiv.sigmaSubtype k)]
  congr 1
  ext i j
  simp only [toSquareBlock_def, reindex_apply, submatrix_apply]
  exact blockDiagonal'_apply_eq M k i j

/-- The determinant of a "block diagonal" endomorphism `LinearMap.piMap f` of a finite product of
finite free modules is the product of the determinants of the blocks: the dependent version of
Mathlib's `LinearMap.det_pi`. In the product basis `Pi.basis` its matrix is the block diagonal
matrix of the matrices of the `f i` (`Matrix.det_blockDiagonal'`). (Not in NSW; standard.) -/
-- blueprint: def:idele-norm-map
theorem LinearMap.det_piMap {R ι : Type*} [CommRing R] [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)]
    [∀ i, Module.Finite R (M i)] (f : ∀ i, M i →ₗ[R] M i) :
    (LinearMap.piMap f).det = ∏ i, (f i).det := by
  classical
  let b i := Module.Free.chooseBasis R (M i)
  have : LinearMap.toMatrix (Pi.basis b) (Pi.basis b) (LinearMap.piMap f) =
      Matrix.blockDiagonal' fun i => LinearMap.toMatrix (b i) (b i) (f i) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [LinearMap.toMatrix_apply, Pi.basis_apply, Pi.basis_repr, LinearMap.coe_piMap,
      Matrix.blockDiagonal'_apply]
    by_cases h : i₁ = j₁
    · subst h
      simp
    · simp [h]
  rw [← LinearMap.det_toMatrix (Pi.basis b), this, Matrix.det_blockDiagonal']
  simp only [LinearMap.det_toMatrix]

/-- The norm of a finite product of finite free algebras is the product of the norms:
`N_{∏ S_i/R}((x_i)_i) = ∏_i N_{S_i/R}(x_i)` (`LinearMap.det_piMap`). (Not in NSW; standard.) -/
-- blueprint: def:idele-norm-map
theorem Algebra.norm_pi {R ι : Type*} [CommRing R] [Fintype ι] {S : ι → Type*}
    [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] [∀ i, Module.Free R (S i)]
    [∀ i, Module.Finite R (S i)] (x : ∀ i, S i) :
    Algebra.norm R x = ∏ i, Algebra.norm R (x i) := by
  have : Algebra.lmul R (∀ i, S i) x = LinearMap.piMap fun i => Algebra.lmul R (S i) (x i) := by
    ext y i
    simp
  simp only [Algebra.norm_apply, this, LinearMap.det_piMap]

/-- For field extensions `L / K`, `F / K` and an algebra `E` over `F` and over `L` on which the two
maps from `K` agree, the image in `E` of `l ∈ L` is the `F`-combination of the images of a `K`-basis
`b` of `L`, with coefficients the coordinates of `l` mapped to `F`. (Not in NSW; standard.) -/
-- blueprint: def:idele-norm-map
theorem Module.Basis.algebraMap_eq_sum_smul {K L F E : Type*} [Field K] [Field L] [Field F]
    [Algebra K L] [Algebra K F] [CommRing E] [Algebra F E] [Algebra L E]
    (hcomp : ∀ k : K, algebraMap F E (algebraMap K F k) = algebraMap L E (algebraMap K L k))
    {ι : Type*} [Fintype ι] (b : Module.Basis ι K L) (l : L) :
    algebraMap L E l = ∑ j, algebraMap K F (b.repr l j) • algebraMap L E (b j) := by
  conv_lhs => rw [← b.sum_repr l]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, map_mul, ← hcomp, ← Algebra.smul_def]

/-- In the setting of `Module.Basis.algebraMap_eq_sum_smul` with `L / K` finite, the `F`-span of
the image of `L` in `E` is finite-dimensional: it is spanned by the images of a `K`-basis of `L`.
(Not in NSW; standard.) -/
-- blueprint: def:idele-norm-map
theorem Algebra.finiteDimensional_span_range_algebraMap {K L F E : Type*} [Field K] [Field L]
    [Field F] [Algebra K L] [Algebra K F] [FiniteDimensional K L] [CommRing E] [Algebra F E]
    [Algebra L E]
    (hcomp : ∀ k : K, algebraMap F E (algebraMap K F k) = algebraMap L E (algebraMap K L k)) :
    FiniteDimensional F (Submodule.span F (Set.range (algebraMap L E))) := by
  let b := Module.finBasis K L
  have : Submodule.span F (Set.range (algebraMap L E)) =
      Submodule.span F (Set.range fun j => algebraMap L E (b j)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨l, rfl⟩
      rw [SetLike.mem_coe, b.algebraMap_eq_sum_smul hcomp l]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      exact ⟨b j, rfl⟩
  rw [this]
  exact FiniteDimensional.span_of_finite F (Set.finite_range _)

/-- **Norms along a base change.** Let `L / K` be finite, `F / K` a field extension and `E` an
algebra over `F` and over `L` on which the two maps from `K` agree. If the image of `L` spans `E`
over `F` and `[E : F] = [L : K]` (i.e. `F ⊗_K L → E` is an isomorphism), then
`N_{E/F}(x) = N_{L/K}(x)` for `x ∈ L`: the images of a `K`-basis of `L` are a spanning family of
`[E : F]` vectors, hence an `F`-basis of `E`, in which multiplication by `x` has the matrix of
multiplication by `x` on `L`. (Not in NSW; standard.) -/
-- blueprint: def:idele-norm-map
theorem Algebra.norm_algebraMap_eq_of_span_eq_top {K L F E : Type*} [Field K] [Field L]
    [Field F] [Algebra K L] [Algebra K F] [FiniteDimensional K L] [CommRing E] [Algebra F E]
    [Algebra L E]
    (hcomp : ∀ k : K, algebraMap F E (algebraMap K F k) = algebraMap L E (algebraMap K L k))
    (hspan : Submodule.span F (Set.range (algebraMap L E)) = ⊤)
    (hdim : Module.finrank F E = Module.finrank K L) (x : L) :
    Algebra.norm F (algebraMap L E x) = algebraMap K F (Algebra.norm K x) := by
  classical
  let b := Module.finBasis K L
  have hsum := b.algebraMap_eq_sum_smul hcomp
  have hle : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L E (b j)) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    rw [SetLike.mem_coe, hsum l]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let B := basisOfTopLeSpanOfCardEqFinrank (fun j => algebraMap L E (b j)) hle
    (by rw [Fintype.card_fin, hdim])
  have hB (l : L) (j) : B.repr (algebraMap L E l) j = algebraMap K F (b.repr l j) := by
    have : algebraMap L E l = ∑ j, algebraMap K F (b.repr l j) • B j := by
      rw [hsum l]
      simp [B]
    rw [this, B.repr_sum_self]
  have hmat : Algebra.leftMulMatrix B (algebraMap L E x) =
      (algebraMap K F).mapMatrix (Algebra.leftMulMatrix b x) := by
    ext k j
    rw [Algebra.leftMulMatrix_eq_repr_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul]
    simp only [B, coe_basisOfTopLeSpanOfCardEqFinrank, ← map_mul, hB]
  rw [Algebra.norm_eq_matrix_det b, RingHom.map_det, ← hmat, ← Algebra.norm_eq_matrix_det B]

namespace IsGlobalField.Place

open scoped WithZero in
/-- A finite-dimensional subspace of a Hausdorff topological vector space over a completion `K_v` is
closed: `K_v` is a complete nontrivially normed field inducing its topology (a rank-one
normalisation `‖x‖ = 2 ^ (-v(x))` of its discrete valuation at a finite place, inside the proof
only; the absolute value of the infinite place, for which `‖2‖ = 2`), so Mathlib's
`Submodule.isClosed_of_finiteDimensional` applies. (Not in NSW; standard.) -/
-- blueprint: def:idele-norm-map
theorem isClosed_of_finiteDimensional {K : Type*} [Field K] (v : Place K) {E : Type*}
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
    [hE : Module v.completion E] [hcont : ContinuousSMul v.completion E]
    (W : Submodule v.completion E) [hW : FiniteDimensional v.completion W] :
    IsClosed (W : Set E) := by
  rcases v with v | v
  · let : (Valued.v : Valuation v.completion ℤᵐ⁰).RankOne :=
      Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two
    let : NontriviallyNormedField v.completion :=
      Valued.toNontriviallyNormedField v.completion ℤᵐ⁰
    let : Module v.completion E := hE
    have : ContinuousSMul v.completion E := hcont
    let W' : Submodule v.completion E := W
    have : FiniteDimensional v.completion W' := hW
    exact Submodule.isClosed_of_finiteDimensional (𝕜 := v.completion) W'
  · have hiso := NumberField.InfinitePlace.Completion.isometry_extensionEmbedding v
    have h2 : ‖(2 : v.Completion)‖ = 2 := by
      rw [← hiso.norm_map_of_map_zero (map_zero _), map_ofNat, Complex.norm_ofNat]
    let : NontriviallyNormedField v.Completion :=
      .ofNormNeOne ⟨2, fun h => by simp [h] at h2, by rw [h2]; norm_num⟩
    let : Module v.Completion E := hE
    have : ContinuousSMul v.Completion E := hcont
    let W' : Submodule v.Completion E := W
    have : FiniteDimensional v.Completion W' := hW
    exact Submodule.isClosed_of_finiteDimensional (𝕜 := v.Completion) W'

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- `L` is dense in `∏_{w ∣ v} L_w` for a place `v` of `K` and `L / K` finite: weak approximation
for `L` at the finitely many places over `v` (`denseRange_algebraMap_pi_completion`,
`Place.finite_comap_eq`). (Not in NSW; standard.) -/
-- blueprint: def:idele-norm-map
theorem denseRange_algebraMap_pi_comap_eq [IsGlobalField L] [FiniteDimensional K L]
    (v : Place K) :
    DenseRange fun (x : L) (w : {w : Place L // w.comap K = v}) =>
      algebraMap L w.val.completion x := by
  let S := (finite_comap_eq (L := L) v).toFinset
  let g : (∀ w : S, (w : Place L).completion) →
      ∀ w : {w : Place L // w.comap K = v}, w.val.completion :=
    fun y w => y ⟨w.val, (Set.Finite.mem_toFinset _).2 w.property⟩
  have hg : Continuous g := continuous_pi fun w => continuous_apply _
  have hgs : Function.Surjective g := fun z =>
    ⟨fun w => z ⟨w.val, (Set.Finite.mem_toFinset _).1 w.property⟩, rfl⟩
  exact hgs.denseRange.comp (denseRange_algebraMap_pi_completion L S) hg

/-- `∑_{w ∣ v} [L_w : K_v] = [L : K]`, as a sum over the subtype of the places over `v`
(`Place.sum_localDegree_eq`). (NSW VIII §1, used in the proof of (8.1.10).) -/
-- blueprint: def:idele-norm-map
theorem finsum_finrank_completion_eq [IsGlobalField K] [FiniteDimensional K L] (v : Place K) :
    ∑ᶠ w : {w : Place L // w.comap K = v},
      (haveI : w.val.LiesOver v := ⟨w.property⟩
      Module.finrank v.completion w.val.completion) = Module.finrank K L := by
  rw [← sum_localDegree_eq v, ← finsum_subtype_eq_finsum_cond]
  refine finsum_congr fun w => ?_
  have : w.val.LiesOver v := ⟨w.property⟩
  exact (localDegree_eq_finrank w.val v).symm

/-- **The norm is the product of the local norms**: for `L / K` finite, `x ∈ L` and a place `v`
of `K`, `N_{L/K}(x) = ∏_{w ∣ v} N_{L_w/K_v}(x)` in `K_v`. (NSW VIII §1, where
`L ⊗_K K_v = ∏_{w ∣ v} L_w`. Deviation: `L / K` need not be separable, and the tensor product is not
formed.)

`Algebra.norm_algebraMap_eq_of_span_eq_top` for `E = ∏_{w ∣ v} L_w`: the image of `L` spans `E`
over `K_v`, its span being finite-dimensional (`Algebra.finiteDimensional_span_range_algebraMap`),
hence closed (`isClosed_of_finiteDimensional`), and dense (`denseRange_algebraMap_pi_comap_eq`), and
`[E : K_v] = ∑_{w ∣ v} [L_w : K_v] = [L : K]` (`finsum_finrank_completion_eq`); then
`Algebra.norm_pi`. -/
-- blueprint: def:idele-norm-map
theorem algebraMap_norm_eq_finprod [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L]
    (v : Place K) (x : L) :
    algebraMap K v.completion (Algebra.norm K x) =
      ∏ᶠ w : {w : Place L // w.comap K = v},
        haveI : w.val.LiesOver v := ⟨w.property⟩
        Algebra.norm v.completion (algebraMap L w.val.completion x) := by
  have : Finite {w : Place L // w.comap K = v} := (finite_comap_eq (L := L) v).to_subtype
  let : Fintype {w : Place L // w.comap K = v} := Fintype.ofFinite _
  have (w : {w : Place L // w.comap K = v}) : w.val.LiesOver v := ⟨w.property⟩
  have hcomp (k : K) :
      algebraMap v.completion (∀ w : {w : Place L // w.comap K = v}, w.val.completion)
        (algebraMap K v.completion k) =
      algebraMap L (∀ w : {w : Place L // w.comap K = v}, w.val.completion) (algebraMap K L k) :=
    funext fun w => algebraMap_completion_algebraMap v w.val k
  have hspan : Submodule.span v.completion (Set.range (algebraMap L
      (∀ w : {w : Place L // w.comap K = v}, w.val.completion))) = ⊤ := by
    have := Algebra.finiteDimensional_span_range_algebraMap hcomp
    refine eq_top_iff.2 fun y _ => ?_
    exact (isClosed_of_finiteDimensional v _).closure_subset_iff.2 Submodule.subset_span
      (denseRange_algebraMap_pi_comap_eq v y)
  have hdim : Module.finrank v.completion
      (∀ w : {w : Place L // w.comap K = v}, w.val.completion) = Module.finrank K L := by
    rw [Module.finrank_pi_fintype, ← finsum_eq_sum_of_fintype]
    exact finsum_finrank_completion_eq v
  rw [finprod_eq_prod_of_fintype, ← Algebra.norm_algebraMap_eq_of_span_eq_top hcomp hspan hdim,
    Algebra.norm_pi]
  rfl

end IsGlobalField.Place

namespace IsGlobalField

variable (K L : Type) [Field K] [Field L] [Algebra K L]

/-- The idèlic norm extends the field norm: `N_{L/K}` maps the principal idèle of `x ∈ Lˣ` to the
principal idèle of `N_{L/K}(x) ∈ Kˣ`, componentwise `Place.algebraMap_norm_eq_finprod`.
(NSW VIII §1.) -/
-- blueprint: def:idele-norm-map
theorem IdeleGroup.norm_unitEmbedding [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] (x : Lˣ) :
    IdeleGroup.norm K L (IdeleGroup.unitEmbedding L x) =
      IdeleGroup.unitEmbedding K (Units.map (Algebra.norm K : L →* K) x) :=
  Units.ext <| Subtype.ext <| funext fun v =>
    (IdeleGroup.norm_apply K L _ v).trans (Place.algebraMap_norm_eq_finprod v (x : L)).symm

/-- The norm `N_{L/K} : C_L → C_K` induced by the idèlic norm, which maps `Lˣ` into `Kˣ`
(`IdeleGroup.norm_unitEmbedding`). (NSW VIII §1.) -/
-- blueprint: def:idele-norm-map
def IdeleClassGroup.norm [IsGlobalField K] [IsGlobalField L] [FiniteDimensional K L] :
    IdeleClassGroup L →* IdeleClassGroup K :=
  QuotientGroup.map _ _ (IdeleGroup.norm K L) <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨Units.map (Algebra.norm K : L →* K) x, (IdeleGroup.norm_unitEmbedding K L x).symm⟩

/-- **Transitivity of the idèlic norm** in a tower `K ⊆ K' ⊆ L` of finite extensions:
`N_{K'/K} ∘ N_{L/K'} = N_{L/K}` on `J_L`. (Not stated separately in NSW; standard.)

At a place `v` of `K`, grouping the places `w ∣ v` of `L` by their restrictions `u = w|_{K'}`
(`Place.comap_comap`, Mathlib's `Equiv.sigmaSubtypeFiberEquivSubtype`) turns
`∏_{u ∣ v} N_{K'_u/K_v}(∏_{w ∣ u} N_{L_w/K'_u}(α_w))` into `∏_{w ∣ v} N_{L_w/K_v}(α_w)`, by
Mathlib's `Algebra.norm_norm` for the scalar tower `K_v ⊆ K'_u ⊆ L_w`
(`Place.isScalarTower_completion`). -/
-- blueprint: def:idele-norm-map
theorem IdeleGroup.norm_norm (K' : Type) [Field K'] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] [FiniteDimensional K K'] [FiniteDimensional K' L]
    [FiniteDimensional K L] (α : IdeleGroup L) :
    IdeleGroup.norm K K' (IdeleGroup.norm K' L α) = IdeleGroup.norm K L α := by
  refine Units.ext (DFunLike.ext _ _ fun v => ?_)
  have : Finite {u : Place K' // u.comap K = v} := (Place.finite_comap_eq (L := K') v).to_subtype
  have : Finite {w : Place L // w.comap K = v} := (Place.finite_comap_eq (L := L) v).to_subtype
  have (u : Place K') : Finite {w : Place L // w.comap K' = u} :=
    (Place.finite_comap_eq (L := L) u).to_subtype
  let : Fintype {u : Place K' // u.comap K = v} := Fintype.ofFinite _
  let : Fintype {w : Place L // w.comap K = v} := Fintype.ofFinite _
  let (u : Place K') : Fintype {w : Place L // w.comap K' = u} := Fintype.ofFinite _
  -- the places `w ∣ v` of `L`, grouped by `u = w|_{K'}`
  let e := Equiv.sigmaSubtypeFiberEquivSubtype (Place.comap K' : Place L → Place K')
    (p := fun w => w.comap K = v) (q := fun u => u.comap K = v)
    (fun w => by rw [Place.comap_comap])
  rw [IdeleGroup.norm_apply, IdeleGroup.norm_apply, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype, ← Fintype.prod_equiv e (fun p =>
      haveI : p.2.val.LiesOver v := ⟨(e p).property⟩
      Algebra.norm v.completion ((α : AdeleRing L) p.2.val)) _ (fun _ => rfl), Fintype.prod_sigma]
  refine Fintype.prod_congr _ _ fun u => ?_
  have : u.val.LiesOver v := ⟨u.property⟩
  rw [IdeleGroup.norm_apply, MonoidHom.map_finprod _ (Set.toFinite _),
    finprod_eq_prod_of_fintype]
  refine Fintype.prod_congr _ _ fun w => ?_
  have : w.val.LiesOver u.val := ⟨w.property⟩
  have : w.val.LiesOver v := ⟨(e ⟨u, w⟩).property⟩
  exact Algebra.norm_norm

/-- **Transitivity of the norm on idèle classes** in a tower `K ⊆ K' ⊆ L` of finite extensions:
`N_{K'/K} ∘ N_{L/K'} = N_{L/K}` on `C_L`, from `IdeleGroup.norm_norm` on representatives. (Not
stated separately in NSW; standard.) -/
-- blueprint: def:idele-norm-map
theorem IdeleClassGroup.norm_norm (K' : Type) [Field K'] [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] [IsGlobalField K] [IsGlobalField K'] [IsGlobalField L]
    [FiniteDimensional K K'] [FiniteDimensional K' L] [FiniteDimensional K L]
    (x : IdeleClassGroup L) :
    IdeleClassGroup.norm K K' (IdeleClassGroup.norm K' L x) = IdeleClassGroup.norm K L x := by
  induction x using QuotientGroup.induction_on with
  | H α => exact congrArg QuotientGroup.mk (IdeleGroup.norm_norm K L K' α)

end IsGlobalField

/-! ### Injectivity of the transition maps

For `L / K` finite, `C_K → C_L` is injective (`IsGlobalField.IdeleClassGroup.map_injective`). If an
idèle `y` of `K` becomes the principal idèle of `a ∈ Lˣ` in `J_L`, then at any place `v` of `K` the
image of `a` in `∏_{w ∣ v} L_w` is that of `y_v ∈ K_v`. As `K_v ⊗_K L ≅ ∏_{w ∣ v} L_w` (the images
of a `K`-basis of `L` form a `K_v`-basis of `∏_{w ∣ v} L_w`, exactly as for
`IsGlobalField.Place.algebraMap_norm_eq_finprod`), this forces `a ∈ K`
(`IsGlobalField.Place.mem_range_algebraMap_of_forall_algebraMap_eq`), and `y` is principal. The
argument needs neither a Galois closure nor separability. -/

/-- **Linear disjointness along a base change.** In the setting of
`Algebra.norm_algebraMap_eq_of_span_eq_top` (`F ⊗_K L ≅ E`: the image of `L` spans `E` over `F` and
`[E : F] = [L : K]`), an element `l ∈ L` whose image in `E` comes from `c ∈ F` lies in `K`. The
images of a `K`-basis `b` of `L` form an `F`-basis of `E`, in which the coordinates of the image of
`l` are the images in `F` of the coordinates of `l`; they are `c` times those of `1`, so `c ∈ K`
(some coordinate of `1 ≠ 0` is nonzero) and `l = c`. (Not in NSW; standard.) -/
-- blueprint: def:idele-class-transition
theorem Algebra.mem_range_algebraMap_of_span_eq_top {K L F E : Type*} [Field K] [Field L]
    [Field F] [Algebra K L] [Algebra K F] [FiniteDimensional K L] [CommRing E] [Algebra F E]
    [Algebra L E]
    (hcomp : ∀ k : K, algebraMap F E (algebraMap K F k) = algebraMap L E (algebraMap K L k))
    (hspan : Submodule.span F (Set.range (algebraMap L E)) = ⊤)
    (hdim : Module.finrank F E = Module.finrank K L) {l : L} {c : F}
    (h : algebraMap L E l = algebraMap F E c) : l ∈ Set.range (algebraMap K L) := by
  classical
  let b := Module.finBasis K L
  have hsum := b.algebraMap_eq_sum_smul hcomp
  have hle : ⊤ ≤ Submodule.span F (Set.range fun j => algebraMap L E (b j)) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    rw [SetLike.mem_coe, hsum l]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let B := basisOfTopLeSpanOfCardEqFinrank (fun j => algebraMap L E (b j)) hle
    (by rw [Fintype.card_fin, hdim])
  have hB (l : L) (j) : B.repr (algebraMap L E l) j = algebraMap K F (b.repr l j) := by
    have : algebraMap L E l = ∑ j, algebraMap K F (b.repr l j) • B j := by
      rw [hsum l]
      simp [B]
    rw [this, B.repr_sum_self]
  -- the coordinates of `l` are `c` times those of `1`
  have hcoord (j) : algebraMap K F (b.repr l j) = c * algebraMap K F (b.repr 1 j) := by
    rw [← hB, h, Algebra.algebraMap_eq_smul_one c, ← map_one (algebraMap L E), map_smul,
      Finsupp.smul_apply, smul_eq_mul, hB]
  obtain ⟨j₀, hj₀⟩ : ∃ j, b.repr 1 j ≠ 0 := by
    by_contra! H
    exact one_ne_zero (b.repr.injective (Finsupp.ext fun j => by simp [H]) : (1 : L) = 0)
  have hk : algebraMap K F (b.repr l j₀ / b.repr 1 j₀) = c := by
    rw [map_div₀, hcoord, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hj₀)]
  refine ⟨b.repr l j₀ / b.repr 1 j₀, b.repr.injective (Finsupp.ext fun j => ?_)⟩
  refine (algebraMap K F).injective ?_
  rw [Algebra.algebraMap_eq_smul_one (A := L), map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
    hk, hcoord]

namespace IsGlobalField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- **`K_v` and `L` are linearly disjoint over `K`**: for `L / K` finite and a place `v` of `K`, an
element `a ∈ L` whose images in the completions `L_w`, `w ∣ v`, are the images of one `x ∈ K_v`
lies in `K`. This is `Algebra.mem_range_algebraMap_of_span_eq_top` for `E = ∏_{w ∣ v} L_w`: as in
`Place.algebraMap_norm_eq_finprod`, the image of `L` spans `E` over `K_v` (its span is
finite-dimensional, `Algebra.finiteDimensional_span_range_algebraMap`, hence closed,
`Place.isClosed_of_finiteDimensional`, and dense, `Place.denseRange_algebraMap_pi_comap_eq`), and
`[E : K_v] = ∑_{w ∣ v} [L_w : K_v] = [L : K]` (`Place.finsum_finrank_completion_eq`). (NSW VIII §1:
`L ⊗_K K_v = ∏_{w ∣ v} L_w`. Deviation: `L / K` need not be separable, and the tensor product is
not formed.) -/
-- blueprint: def:idele-class-transition
theorem Place.mem_range_algebraMap_of_forall_algebraMap_eq [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] (v : Place K) {a : L} {x : v.completion}
    (h : ∀ (w : Place L) [w.LiesOver v],
      algebraMap L w.completion a = algebraMap v.completion w.completion x) :
    a ∈ Set.range (algebraMap K L) := by
  have : Finite {w : Place L // w.comap K = v} := (Place.finite_comap_eq (L := L) v).to_subtype
  let : Fintype {w : Place L // w.comap K = v} := Fintype.ofFinite _
  have (w : {w : Place L // w.comap K = v}) : w.val.LiesOver v := ⟨w.property⟩
  have hcomp (k : K) :
      algebraMap v.completion (∀ w : {w : Place L // w.comap K = v}, w.val.completion)
        (algebraMap K v.completion k) =
      algebraMap L (∀ w : {w : Place L // w.comap K = v}, w.val.completion) (algebraMap K L k) :=
    funext fun w => Place.algebraMap_completion_algebraMap v w.val k
  have hspan : Submodule.span v.completion (Set.range (algebraMap L
      (∀ w : {w : Place L // w.comap K = v}, w.val.completion))) = ⊤ := by
    have := Algebra.finiteDimensional_span_range_algebraMap hcomp
    refine eq_top_iff.2 fun y _ => ?_
    exact (Place.isClosed_of_finiteDimensional v _).closure_subset_iff.2 Submodule.subset_span
      (Place.denseRange_algebraMap_pi_comap_eq v y)
  have hdim : Module.finrank v.completion
      (∀ w : {w : Place L // w.comap K = v}, w.val.completion) = Module.finrank K L := by
    rw [Module.finrank_pi_fintype, ← finsum_eq_sum_of_fintype]
    exact Place.finsum_finrank_completion_eq v
  exact Algebra.mem_range_algebraMap_of_span_eq_top hcomp hspan hdim (funext fun w => h w.val)

variable (K L)

/-- **The transition map `C_K → C_L` is injective**, for every finite extension `L / K` of global
fields. If an idèle `y` of `K` becomes the principal idèle of `a ∈ Lˣ` in `J_L`, then at a place `v`
of `K` (`Place.instNonempty`) the images of `a` in the `L_w`, `w ∣ v`, are those of `y_v ∈ K_v`, so
`a ∈ K` (`Place.mem_range_algebraMap_of_forall_algebraMap_eq`), and `y` is the principal idèle of
`a` (`IdeleGroup.map_injective`, `IdeleGroup.map_unitEmbedding`). (NSW VIII §1, implicit in
`C = lim C_K` with `C_K = C^{G_K}` for finite separable `K | k`. Deviation: `L / K` need not be
separable; instead of passing to a Galois closure `N` and using `C_K = C_N^{Gal(N/K)}`
(`IdeleClassGroup.map_injective_of_isGalois`), the proof works at one place, so it also covers
inseparable extensions, which have no Galois closure.) -/
-- blueprint: def:idele-class-transition
theorem IdeleClassGroup.map_injective [IsGlobalField K] [IsGlobalField L]
    [FiniteDimensional K L] : Function.Injective (IdeleClassGroup.map K L) := by
  refine (injective_iff_map_eq_one _).2 fun c hc => ?_
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff _).1 hc
  -- `a ∈ K`, by linear disjointness at one place `v`
  obtain ⟨v⟩ := Place.instNonempty K
  obtain ⟨b, hb⟩ := Place.mem_range_algebraMap_of_forall_algebraMap_eq v (a := (a : L))
    (x := (y : AdeleRing K) v) fun w _ =>
      (congrArg (fun z : IdeleGroup L => (z : AdeleRing L) w) ha).trans
        (Place.algebraMap_completion_apply_congr (⇑(y : AdeleRing K)) ‹w.LiesOver v›.comap_eq w)
  rw [QuotientGroup.eq_one_iff]
  refine ⟨Units.mk0 b fun h => a.ne_zero (by rw [← hb, h, map_zero]),
    IdeleGroup.map_injective K L ?_⟩
  rw [IdeleGroup.map_unitEmbedding, ← ha]
  exact congrArg _ (Units.ext hb)

end IsGlobalField
