# The spine brief — global class field theory by the NSW cohomological route

*Operator design input for the swarm (2026-11-21). This document is the mathematical specification
the blueprint task `gcft-00-blueprint` realises as `blueprint/src/content.tex`; the scaffold task
`gcft-01-scaffold` turns the blueprint into sorried Lean; `gcft-02-nodetasks` turns the DAG into proof
tasks. It is a DESIGN, not a theorem list to be trusted blindly: every reused name below must be
`#check`ed against the pinned build, every statement must be checked against NSW before it is anchored,
and every ambiguity in §6 must be resolved by the blueprint author and recorded in
`rem:lean-conventions`.*

**Reference.** J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.
(https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.pdf) — Chapter VIII (cohomology of global
fields: idèle class group, first/second inequality, reciprocity, norm theorem, existence theorem,
Brauer group) and Chapter VII (zeta functions, L-series, density). NSW is the ONLY reference; cite its
theorem numbers in node docstrings. No other Lean project is a reference.

**Operator decisions encoded here (do not relitigate):** global fields = number fields (NF) AND global
function fields (FF); deliverables (a)–(e) all in scope; the second inequality is ALGEBRAIC
(Chevalley/Kummer); the first inequality via Herbrand quotients; archimedean local class field theory
is built in this repo, Mathlib-style; missing Mathlib infrastructure is built in this repo under the
Mathlib namespace it would occupy; Mathlib naming only — NO declaration lives in a `GlobalClassFieldTheory`
namespace (the lint forbids it); `K : Type` (universe 0, forced by CFT_clean's `Reciprocity.lean` and
local-cft); Chapter 11 (analytic / Chebotarev) is sequenced LAST and no deliverable (a)–(d) may depend on it.

**The two dependencies and what they give.** `cft` (CFT_clean `main@e73f1a875`): the abstract class
formation `ClassFieldTheory.FormationModule`, the profinite layer stack (`layerCohH2/H1`, `layerInf/Res/Cor`,
`cyclicTarget/Incl/Mul`, `layerIndex`), `rec`/`recMul`/`rec_denseRange`/`rec_ker`/`finiteRec*`/
`nakayamaTateProfinite`, Herbrand quotients (`groupCohomology.herbrandG`, `herbrandG_mul`,
`herbrandG_eq_one_of_finite`), cyclic periodicity, Shapiro/induced machinery (`TateCohomology.IsInduced`,
`tateSh`). `localClassFieldTheory` (local-cft `main@3a963635f`): for `K : Type` with
`[Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]` — `LocalField.formationModule`,
`LocalField.inv`, `invUnramified`, `layerInv` (+`_inf/_res`), `localReciprocityMap`, `normResidueMulEquiv`
(+`_unramified`: Frobenius^addVal), `brauerAddEquiv : Br K ≃ ℚ/ℤ`, `herbrandG_units = [L:K]`,
`herbrandG_integerUnits = 1`, `IsUnramified.tateTrivial_integerUnits`, `IsUnramified.norm_units_surjective`,
`frobenius`, `galMaximalUnramifiedEquivZHat`, the local existence theorem, and the field-generic
`SeparableClosure.*` layer bridge (`fixedFieldAlgebra`, `layerMulEquiv`, `layerIndex_eq_finrank`,
`layerCohH2UnitsIso`, …) that is reused VERBATIM for the global module. Mathlib (`6c9a0a07`) gives adeles/
idèles (`NumberField.AdeleRing/IdeleGroup/IdeleClassGroup` — a bare quotient, no Galois action, no topology
lemmas), completions and places, Hilbert decomposition theory, `arithFrobAt`, Dirichlet's unit theorem,
finiteness of the class group, cyclic Kummer theory, cyclotomic Galois groups, Hilbert 90, `dedekindZeta` +
the class number formula, `HeckeCharacter`/`LFunction` as definitions only.

---

## 0. Standing shapes (used by every node)

| Symbol | Lean | Notes |
|---|---|---|
| `K` | `(K : Type) [Field K] [IsGlobalField K]` | NEW Prop class `IsGlobalField K` with two instances: from `[NumberField K]`, and from `[Fintype Fq] [Field Fq] [Algebra Fq K] [Algebra (RatFunc Fq) K] [FunctionField Fq K]`. Namespace `IsGlobalField` (Mathlib-style, like `IsNonarchimedeanLocalField`). Nodes whose proofs differ are stated per case (`NumberField.*`, `FunctionField.*`) and glued at the `IsGlobalField` level where the statement is uniform; headline deliverables are stated at the `IsGlobalField` level. |
| `Σ_K` (all places) | `IsGlobalField.Place K` | NEW: `HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K` for NF; for FF `HeightOneSpectrum (ringOfIntegers Fq K) ⊕ HeightOneSpectrum (ringOfIntegersAtInfinity Fq K)` (§5). |
| `K_v` | `IsGlobalField.Place.completion v : Type` | NF finite: `v.adicCompletion K`; NF infinite: `v.Completion` (`NumberField.InfinitePlace.Completion`); FF: `adicCompletion` for both parts. |
| `G_K` | `Gal(SeparableClosure K/K)` (local notation) | as local-cft. |
| `L/K` finite | `(L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]` (+ `[IsGalois K L]`) | the global-field structure of `L` is DERIVED (`NumberField L` is in Mathlib; `FunctionField Fq L` is NEW `FunctionField.of_finiteDimensional`). |
| `C_L` | `NumberField.IdeleClassGroup (𝓞 L) L` (reused) / `FunctionField.IdeleClassGroup Fq L` (new) | made a `Rep ℤ Gal(L/K)` via NEW `IdeleClassGroup.galRep K L`. |
| `C` (profinite module) | `SeparableClosure.ideleClassRep K : Rep ℤ G_K` | NEW; carrier `colim_U C_{F_U}` (§5 item 7). |

---

## 1. The DAG

Row format: `label | kind | statement | Lean name(s) | reuse | \uses | hardness | NF/FF/both`.
`[ok]` = `\leanok` node (exists upstream, reused — never redefined). Node counts: Ch0 30 · Ch1 12 · Ch2 16 ·
Ch3 6 · Ch4 11 · Ch5 11 · Ch6 5 · Ch7 11 · Ch8 14 · Ch9 17 · Ch10 17 · Ch11 13 ≈ 163, plus the
`rem:lean-conventions` remark and chapter labels.

### Chapter 0 — Foundations: global fields, places, completions, local fields at places

| label | kind | statement | Lean | reuse | uses | hard | scope |
|---|---|---|---|---|---|---|---|
| def:number-field | def | `NumberField K`, `𝓞 K`, Dedekind, `Ring.HasFiniteQuotients (𝓞 K)` | `NumberField`, `NumberField.RingOfIntegers`, `NumberField.instHasFiniteQuotients…` | [ok] Mathlib | — | — | NF |
| def:function-field | def | `FunctionField Fq K` with `[Fintype Fq]`; `FunctionField.ringOfIntegers Fq K` Dedekind | `FunctionField`, `FunctionField.ringOfIntegers`, `FunctionField.ringOfIntegers.instIsDedekindDomain` | [ok] Mathlib | — | — | FF |
| thm:function-field-finite-quotients | thm | `Ring.HasFiniteQuotients (ringOfIntegers Fq K)` (finite `Fq`, finite rank over `Fq[X]`) | `FunctionField.ringOfIntegers.instHasFiniteQuotients` | NEW | def:function-field | easy | FF |
| def:global-field | def | class `IsGlobalField K`; instances from NF and FF | `IsGlobalField`, `IsGlobalField.ofNumberField`, `IsGlobalField.ofFunctionField` | NEW | def:number-field, def:function-field | easy | both |
| thm:finite-ext-global | thm | `L/K` finite ⇒ `NumberField L` (Mathlib) / `FunctionField Fq L` (new) | `NumberField.of_module_finite` (verify exact Mathlib name), `FunctionField.of_finiteDimensional` | partial | def:global-field | easy | both |
| def:finite-place | def | `HeightOneSpectrum (𝓞 K)`, `v.adicCompletion K`, `v.adicCompletionIntegers K`, `v.valuation K` | `IsDedekindDomain.HeightOneSpectrum`, `….adicCompletion`, `….adicCompletionIntegers`, `NumberField.FinitePlace.equivHeightOneSpectrum` | [ok] | — | — | both |
| def:infinite-place | def | `InfinitePlace K`, `v.Completion`, `mult`, `IsReal/IsComplex`, `ringEquivRealOfIsReal`, `ringEquivComplexOfIsComplex` | `NumberField.InfinitePlace`, `NumberField.InfinitePlace.Completion`, `….Completion.ringEquivRealOfIsReal`, `….ringEquivComplexOfIsComplex`, `NumberField.InfinitePlace.mult` | [ok] | — | — | NF |
| def:ff-infinite-places | def | For `FunctionField Fq K` fix the transcendental `t`; places of `K` over `∞` of `Fq(t)` are `HeightOneSpectrum (ringOfIntegersAtInfinity Fq K)`, `ringOfIntegersAtInfinity` = integral closure of `Fq[t⁻¹]` in `K` | `FunctionField.ringOfIntegersAtInfinity`, `FunctionField.InfinitePlace` (abbrev for that height-one spectrum) | NEW | def:function-field | medium | FF |
| thm:ff-ostrowski | thm | every nontrivial valuation of `Fq(t)` is equivalent to a `p`-adic one or `inftyValuation` | `RatFunc.valuation_isEquiv_infty_or_adic`, `RatFunc.inftyValuation` | [ok] | — | — | FF |
| thm:ff-places-partition | thm | the places of `K` (valuation classes trivial on `Fq`) are exactly `HeightOneSpectrum (ringOfIntegers Fq K) ⊕ FunctionField.InfinitePlace Fq K`, disjointly | `FunctionField.place_equiv_sum` | NEW | def:ff-infinite-places, thm:ff-ostrowski | hard | FF |
| def:place | def | `IsGlobalField.Place K := finite ⊕ infinite`; `Place.completion v : Type`; `Place.IsFinite` | `IsGlobalField.Place`, `IsGlobalField.Place.completion`, `IsGlobalField.Place.IsFinite` | NEW | def:finite-place, def:infinite-place, def:ff-infinite-places | easy | both |
| thm:local-field-of-compactSpace | thm | `Valued.integer` bridge: `CompactSpace 𝒪 ↔ CompleteSpace 𝒪 ∧ IsDiscreteValuationRing 𝒪 ∧ Finite 𝓀` | `Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField` | [ok] | — | — | both |
| thm:adic-residue-finite | thm | `Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K))` under `Ring.HasFiniteQuotients R` (residue field ≅ `R ⧸ v.asIdeal`) | `IsDedekindDomain.HeightOneSpectrum.residueFieldEquivAdicCompletion`, `….finite_residueField_adicCompletionIntegers` | NEW | def:finite-place | medium | both |
| thm:adic-locally-compact | thm | `LocallyCompactSpace (v.adicCompletion K)` | `IsDedekindDomain.HeightOneSpectrum.instLocallyCompactSpaceAdicCompletion` | NEW | thm:adic-residue-finite, thm:local-field-of-compactSpace | medium | both |
| thm:adic-is-local-field | thm | `IsNonarchimedeanLocalField (v.adicCompletion K)` for `v : HeightOneSpectrum R`, `[Ring.HasFiniteQuotients R]` — THE GATEWAY NODE: nothing of local-cft applies at a place before it | `IsDedekindDomain.HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion` | NEW (upstream suggestion; dependency-PR candidate for local-cft) | thm:adic-locally-compact | easy | both |
| thm:finite-adele-locally-compact | thm | `LocallyCompactSpace (FiniteAdeleRing R K)` | `IsDedekindDomain.FiniteAdeleRing.instLocallyCompactSpace` | NEW; Mathlib `RestrictedProduct` instance | thm:adic-locally-compact | easy | both |
| def:adele-ring | def | `𝔸[K] := NumberField.AdeleRing (𝓞 K) K`, `IdeleGroup`, `IdeleClassGroup` (NF) | `NumberField.AdeleRing`, `NumberField.IdeleGroup`, `NumberField.IdeleClassGroup`, `NumberField.IdeleGroup.principalSubgroup`, `NumberField.IdeleClassGroup.ofAdicCompletion`, `….ofCompletion` | [ok] | def:place | — | NF |
| def:ff-adele-ring | def | `FunctionField.AdeleRing Fq K` as the restricted product over ALL places (`Place K`); `IdeleGroup`, `IdeleClassGroup`. Do NOT use `NumberField.IdeleClassGroup (ringOfIntegers Fq K) K` — it omits the places at ∞ | `FunctionField.AdeleRing`, `FunctionField.IdeleGroup`, `FunctionField.IdeleClassGroup` | NEW | def:place, def:ff-infinite-places | medium | FF |
| def:idele-class-group | def | uniform `IsGlobalField.IdeleClassGroup K` (abbrev by cases) with topological-group structure; `C_K` notation | `IsGlobalField.IdeleClassGroup`, `IsGlobalField.IdeleClassGroup.ofCompletion (v : Place K)` | NEW (thin wrapper) | def:adele-ring, def:ff-adele-ring | easy | both |
| thm:idele-topology | thm | `IdeleGroup` carries the restricted-product topology; `IsTopologicalGroup` for `IdeleGroup` and `IdeleClassGroup`; `principalSubgroup` discrete and closed | `NumberField.IdeleGroup.instIsTopologicalGroup`, `NumberField.IdeleGroup.discreteTopology_principalSubgroup`, `NumberField.IdeleGroup.isClosed_principalSubgroup` | NEW | def:idele-class-group | hard | both |
| thm:adele-discrete-cocompact | thm | `K ⊂ 𝔸_K` discrete with compact quotient | `NumberField.AdeleRing.discreteTopology_principalSubgroup`, `NumberField.AdeleRing.compactSpace_quotient` | NEW | def:adele-ring, thm:finite-adele-locally-compact | hard | both |
| def:idele-norm | def | `‖·‖ : IdeleGroup →* ℝ>0`, `C_K^1 := ker`; FF: `deg : IdeleGroup →* ℤ` | `NumberField.IdeleGroup.norm` (reuse `AdeleRing.norm_def`), `NumberField.IdeleClassGroup.normOne`, `FunctionField.IdeleGroup.degree` | partial [ok] | def:idele-class-group | easy | both |
| thm:product-formula | thm | `‖x‖ = 1` for `x ∈ Kˣ` | `NumberField.AdeleRing.norm_algebraMap_eq_one_of_ne_zero` [ok]; FF: `FunctionField.degree_algebraMap_eq_zero` NEW | partial | def:idele-norm | medium (FF) | both |
| thm:idele-class-one-compact | thm | `C_K^1 = (IdeleGroup^1)/Kˣ` is compact (NSW VIII §1 / Fujisaki) | `NumberField.IdeleClassGroup.compactSpace_normOne`, `FunctionField.IdeleClassGroup.compactSpace_degreeZero` | NEW | thm:adele-discrete-cocompact, thm:product-formula | hard | both |
| thm:idele-class-one-split | thm | `C_K ≅ C_K^1 × ℝ>0` (NF); FF: `C_K/C_K^1 ≅ ℤ` | `NumberField.IdeleClassGroup.normOneProdEquiv`, `FunctionField.IdeleClassGroup.degree_surjective` | NEW | def:idele-norm | medium | both |
| def:s-ideles | def | for finite `S ⊆ Place K` containing ∞: `J_S := ∏_{v∈S} K_vˣ × ∏_{v∉S} 𝒪_vˣ ≤ IdeleGroup`, open | `NumberField.IdeleGroup.sIdeles (S : Finset (Place K))`, `….isOpen_sIdeles` | NEW | def:idele-class-group | easy | both |
| thm:ideles-union-s-ideles | thm | `⨆_S J_S = ⊤` (directed union) | `NumberField.IdeleGroup.iSup_sIdeles_eq_top` | NEW | def:s-ideles | easy | both |
| def:s-units | def | `K_Sˣ := Kˣ ∩ J_S = S.unit K` | `Set.unit`, `Set.unitEquivUnitsInteger` [ok]; `NumberField.IdeleGroup.unitEmbedding_mem_sIdeles_iff` NEW | partial | def:s-ideles | easy | both |
| thm:s-unit-theorem | thm | `S.unit K` is f.g. of rank `|S| − 1` (torsion = roots of unity) | `IsDedekindDomain.Set.unit.rank_eq`, `IsDedekindDomain.Set.unit.moduleFinite` (a stated Mathlib TODO) | NEW (upstream suggestion) | def:s-units, def:dirichlet-unit | hard | both |
| def:dirichlet-unit | def | Dirichlet: `(𝓞 K)ˣ` f.g., rank `r₁+r₂−1`, `basisModTorsion`, `fundSystem` | `NumberField.Units.rank`, `NumberField.Units.basisModTorsion`, `NumberField.Units.fundSystem`, `NumberField.Units.instMonoidFG`, `NumberField.Units.logEmbedding`, `NumberField.Units.unitLattice` | [ok] | — | — | NF |
| thm:ff-units | thm | FF analogue: `(ringOfIntegers)ˣ`/S-units f.g. of rank `|S|−1` | `FunctionField.Set.unit.rank_eq` | NEW | thm:ff-places-partition | hard | FF |
| thm:idele-class-finite-index-S | thm | `J = Kˣ J_S` for `S ⊇ S_∞` large (class group finite) ⇒ `C_K = J_S / K_Sˣ` for such `S` | `NumberField.IdeleGroup.exists_finset_mul_sIdeles_eq_top`, `NumberField.IdeleClassGroup.sIdelesQuotEquiv` | NEW | def:s-ideles, thm:class-group-finite | medium | both |
| thm:class-group-finite | thm | `Fintype (ClassGroup (𝓞 K))` | `NumberField.RingOfIntegers.instFintypeClassGroup`, `FunctionField.instFintypeClassGroupRingOfIntegers` | [ok] | — | — | both |

### Chapter 1 — Galois structure: places in extensions, decomposition groups, local–global comparison

| label | kind | statement | Lean | reuse | uses | hard | scope |
|---|---|---|---|---|---|---|---|
| def:places-over | def | for `L/K` finite, `w ∣ v`: `Ideal.primesOver`, `LiesOver`; `InfinitePlace.comap`; `MulAction Gal(L/K) (Place L)` | `Ideal.primesOver`, `Ideal.LiesOver`, `NumberField.InfinitePlace.comap`, `NumberField.InfinitePlace.instMulActionGal` | [ok] | — | — | NF |
| def:place-action | def | `MulAction Gal(L/K) (Place L)` on the sum type, transitive on fibres | `IsGlobalField.Place.instMulAction`, `IsGlobalField.Place.isPretransitive_over` | NEW | def:places-over, `Ideal.isPretransitive_of_isGaloisGroup` [ok], `NumberField.InfinitePlace.exists_smul_eq_of_comap_eq` [ok] | easy | both |
| def:decomposition-group | def | `G_w := MulAction.stabilizer Gal(L/K) w` | `MulAction.stabilizer` [ok]; `IsGlobalField.Place.decompositionGroup` abbrev | partial | def:place-action | easy | both |
| def:local-extension | def | for `w ∣ v` finite: the algebra `K_v → L_w`, `FiniteDimensional K_v L_w`, `ValuativeExtension K_v L_w`, `IsNonarchimedeanLocalField L_w` | `IsDedekindDomain.HeightOneSpectrum.adicCompletion.algebraOfLiesOver`, `….finiteDimensional_adicCompletion`, `….valuativeExtension_adicCompletion` | NEW (Mathlib has `Completion/LiesOverInstances.lean` for infinite places only) | def:places-over, thm:adic-is-local-field | medium | both |
| thm:local-degree | thm | `[L_w : K_v] = e(w/v) f(w/v)`; `Σ_{w∣v} [L_w:K_v] = [L:K]` | `IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion_eq_ramificationIdx_mul_inertiaDeg`, `….sum_finrank_adicCompletion_eq` | NEW; uses `Ideal.sum_ramification_inertia` [ok] | def:local-extension | medium | both |
| thm:decomposition-equiv-local-galois | thm | `L/K` Galois ⇒ `L_w/K_v` Galois and `G_w ≃* Gal(L_w/K_v)` (restriction), compatible with the action on `L ⊂ L_w` | `IsDedekindDomain.HeightOneSpectrum.decompositionGroupMulEquivGal`, `NumberField.InfinitePlace.decompositionGroupMulEquivGal` | NEW | def:decomposition-group, def:local-extension, `Ideal.IsDecompositionField` [ok] | hard | both |
| thm:isUnramified-compare | thm | `Algebra.IsUnramifiedAt (𝓞 K) w` ⇔ `LocalField.IsUnramified K_v L_w` ⇔ `e(w/v)=1`; Mathlib `Ideal.ramificationIdx` = local-cft `LocalField.ramificationIdx K_v L_w` | `IsDedekindDomain.HeightOneSpectrum.ramificationIdx_adicCompletion_eq`, `….inertiaDeg_adicCompletion_eq`, `….isUnramified_adicCompletion_iff` | NEW | def:local-extension, `LocalField.ramificationIdx` [ok], `Ideal.ramificationIdx` [ok] | medium | both |
| thm:frobenius-compare | thm | for `w ∣ v` unramified, `decompositionGroupMulEquivGal` sends `arithFrobAt (𝓞 K) Gal(L/K) w` to `LocalField.frobenius K_v L_w` | `IsDedekindDomain.HeightOneSpectrum.decompositionGroupMulEquivGal_arithFrobAt` | NEW | thm:decomposition-equiv-local-galois, `AlgHom.IsArithFrobAt`, `arithFrobAt`, `LocalField.frobenius`, `LocalField.isArithFrobAt_frobenius` [ok] | medium | both |
| thm:almost-all-unramified | thm | all but finitely many `v` are unramified in `L` | `NumberField.finite_setOf_isRamified`, `FunctionField.finite_setOf_isRamified` | NEW | def:places-over | medium | both |
| def:arch-local-field | def | completions at infinite places as `ℝ`/`ℂ`; `Gal(ℂ/ℝ) ≅ ZMod 2`, `[L_w:K_v] = mult w / mult v` | `NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal` [ok], `NumberField.InfinitePlace.IsRamified.finrank_eq_two` [ok], `NumberField.InfinitePlace.IsUnramified.finrank_eq_one` [ok] | [ok] | — | — | NF |
| thm:arch-galois | thm | `L/K` Galois, `w ∣ v` infinite: `G_w ≃* Gal(L_w/K_v)` (order 1 or 2) | `NumberField.InfinitePlace.decompositionGroupMulEquivGal` | NEW | def:arch-local-field | medium | NF |

### Chapter 2 — Cohomology of the idèle group: `H^q(G, J_L) = ⊕_v H^q(G_w, L_wˣ)`

| label | kind | statement | Lean | reuse | uses | hard | scope |
|---|---|---|---|---|---|---|---|
| def:idele-galois-action | def | `Gal(L/K)` acts on `𝔸_L`, `J_L`, permuting factors along `def:place-action`; `J_L`, `C_L` as `Rep ℤ Gal(L/K)` | `NumberField.AdeleRing.galAction`, `NumberField.IdeleGroup.galRep K L : Rep ℤ Gal(L/K)`, `NumberField.IdeleClassGroup.galRep K L` | NEW | def:place-action, def:idele-class-group | hard | both |
| thm:idele-galois-action-continuous | thm | the action is by homeomorphisms; `principalSubgroup` is stable | `NumberField.IdeleGroup.continuous_galAction`, `NumberField.IdeleGroup.galAction_principalSubgroup` | NEW | def:idele-galois-action | medium | both |
| thm:idele-invariants | thm | `J_L^{Gal(L/K)} = J_K` | `NumberField.IdeleGroup.galRepInvariantsEquiv` | NEW | def:idele-galois-action | medium | both |
| thm:idele-class-invariants | thm | `C_L^{Gal(L/K)} = C_K` (Hilbert 90 for `Lˣ` on `1 → Lˣ → J_L → C_L → 1`) | `NumberField.IdeleClassGroup.galRepInvariantsEquiv` | NEW | thm:idele-invariants, def:idele-class-ses, `groupCohomology.H1ofAutOnUnitsUnique` [ok] | medium | both |
| def:idele-class-ses | def | short exact `0 → Rep.ofAlgebraAutOnUnits K L → IdeleGroup.galRep → IdeleClassGroup.galRep → 0` | `NumberField.IdeleClassGroup.shortComplex`, `….shortComplex_shortExact` | NEW | def:idele-galois-action | easy | both |
| def:local-factor-rep | def | for `v : Place K`: `J_{L,v} := ∏_{w∣v} L_wˣ` as `Rep ℤ Gal(L/K)`; `U_{L,v} := ∏_{w∣v} 𝒪_wˣ` | `NumberField.IdeleGroup.localFactorRep K L v`, `NumberField.IdeleGroup.localUnitsRep K L v` | NEW | def:idele-galois-action | easy | both |
| thm:local-factor-induced | thm | `J_{L,v} ≅ Rep.coind G_w.subtype (Rep.ofAlgebraAutOnUnits K_v L_w)` (choose `w ∣ v`; transitivity) | `NumberField.IdeleGroup.localFactorRepIsoCoind`, `NumberField.IdeleGroup.localUnitsRepIsoCoind` | NEW | def:local-factor-rep, thm:decomposition-equiv-local-galois, `Rep.coind` [ok] | hard | both |
| thm:local-factor-shapiro | thm | `H^q(Gal(L/K), J_{L,v}) ≅ H^q(Gal(L_w/K_v), L_wˣ)` and the `Ĥ^q` version | `NumberField.IdeleGroup.groupCohomologyLocalFactorIso`, `NumberField.IdeleGroup.tateCohomologyLocalFactorIso` | NEW via `groupCohomology.coindIso` [ok] and CFT_clean `TateCohomology.tateSh` | thm:local-factor-induced | medium | both |
| thm:local-units-unramified-trivial | thm | `v` unramified in `L` ⇒ `Ĥ^q(G, U_{L,v}) = 0` ∀q | `NumberField.IdeleGroup.tateTrivial_localUnitsRep_of_isUnramified` | NEW; from `LocalField.IsUnramified.tateTrivial_integerUnits` [ok] + Shapiro + thm:isUnramified-compare | thm:local-factor-shapiro, thm:isUnramified-compare | medium | both |
| def:s-idele-rep | def | `J_{L,S} := ∏_{v∈S} J_{L,v} × ∏_{v∉S} U_{L,v}` as `Rep ℤ Gal(L/K)` | `NumberField.IdeleGroup.sIdelesRep K L S` | NEW | def:local-factor-rep, def:s-ideles | easy | both |
| thm:s-idele-cohomology | thm | `S ⊇ S_∞ ∪ Ram(L/K)` ⇒ `Ĥ^q(G, J_{L,S}) ≅ ⊕_{v∈S} Ĥ^q(G_w, L_wˣ)` | `NumberField.IdeleGroup.tateCohomologySIdelesIso` | NEW | thm:local-factor-shapiro, thm:local-units-unramified-trivial, thm:almost-all-unramified | hard | both |
| thm:idele-cohomology | thm | `Ĥ^q(G, J_L) ≅ ⊕_{v} Ĥ^q(G_w, L_wˣ)` (directed colimit over `S`; Tate cohomology of a finite group commutes with filtered colimits) | `NumberField.IdeleGroup.tateCohomologyIso`, `NumberField.IdeleGroup.tateCohomology_eq_directSum` | NEW | thm:s-idele-cohomology, thm:ideles-union-s-ideles | hard | both |
| thm:idele-h1 | thm | `H¹(G, J_L) = 0` | `NumberField.IdeleGroup.isZero_groupCohomology_one` | NEW | thm:idele-cohomology, `groupCohomology.H1ofAutOnUnitsUnique` [ok] | easy | both |
| thm:idele-h2-local-brauer | thm | `H²(G, J_L) ≅ ⊕_v H²(G_w, L_wˣ) ≅ ⊕_v (1/n_v)ℤ/ℤ` | `NumberField.IdeleGroup.groupCohomologyTwoIso`, `NumberField.IdeleGroup.groupCohomologyTwoAddEquivDirectSum` | NEW; uses `LocalField.inv` [ok], def:arch-inv | thm:idele-cohomology, thm:arch-brauer | medium | both |
| thm:idele-norm-image | thm | `J_K / N_{L/K} J_L ≅ ⊕_v K_vˣ/N L_wˣ`; `x ∈ J_K` is a norm iff each component is a local norm | `NumberField.IdeleGroup.mem_range_norm_iff_forall` | NEW | thm:idele-cohomology | medium | both |

### Chapter 3 — Archimedean local theory (ℝ, ℂ)

| label | kind | statement | Lean | reuse | uses | hard | scope |
|---|---|---|---|---|---|---|---|
| def:arch-units-rep | def | `Rep.ofAlgebraAutOnUnits ℝ ℂ : Rep ℤ Gal(ℂ/ℝ)`; `Gal(ℂ/ℝ) ≅ ZMod 2`, generator = conj | `Rep.ofAlgebraAutOnUnits` [ok]; `Complex.galEquivZMod2`, `Complex.conjAe_generator` NEW | partial | — | easy | NF |
| thm:arch-tate-cohomology | thm | `Ĥ⁰(Gal(ℂ/ℝ), ℂˣ) ≅ ZMod 2`, `Ĥ¹ = 0`, `Ĥ² ≅ ZMod 2`, `Ĥ^{odd}=0`; for `ℂ/ℂ` everything 0 | `Complex.tateCohomology_units_even_equiv`, `Complex.isZero_tateCohomology_units_odd`, `Complex.natCard_H2_units` | NEW; `cyclic_periodicity` (CFT_clean) + `Complex.norm` surjective onto `ℝ>0` | def:arch-units-rep | medium | NF |
| def:arch-inv | def | `inv_∞ : H²(Gal(L_w/K_v), L_wˣ) ≃+ cyclicTarget [L_w:K_v]` for infinite `w ∣ v`; normalised `inv(fundamental class of ℂ/ℝ) = 1/2` | `NumberField.InfinitePlace.inv`, `Real.brauerInv` | NEW | thm:arch-tate-cohomology, thm:arch-galois | easy | NF |
| thm:arch-brauer | thm | `Br ℝ ≅ (1/2)ℤ/ℤ`, `Br ℂ = 0`; `inv_∞` compatible with inflation (trivial) and restriction `res_{ℂ/ℝ} = ·2` | `Real.brauerAddEquiv`, `NumberField.InfinitePlace.inv_res` | NEW | def:arch-inv | easy | NF |
| thm:arch-herbrand | thm | `h(Gal(ℂ/ℝ), ℂˣ) = 2`; `h(Gal(ℂ/ℂ), ℂˣ) = 1`; uniform `herbrandG (units K_v L_w) = [L_w:K_v]` for all places | `NumberField.InfinitePlace.herbrandG_units`, `IsGlobalField.Place.herbrandG_units` | NEW | thm:arch-tate-cohomology, `LocalField.herbrandG_units` [ok] | easy | NF |
| thm:arch-norm-index | thm | `[ℝˣ : N ℂˣ] = 2`; local norm residue symbol at ∞ | `Real.index_range_norm_complex` | NEW | thm:arch-tate-cohomology | easy | NF |

### Chapter 4 — The first inequality (cyclic `L/K`): `h(C_L) = [L:K]`

| label | kind | statement | Lean | reuse | uses | hard | scope |
|---|---|---|---|---|---|---|---|
| def:herbrand | def | `herbrandG`, `HerbrandGDefined`, `herbrandG_mul`, `herbrandG_eq_one_of_finite`, `chi0`, `span_chi0` | `groupCohomology.herbrandG`, `groupCohomology.HerbrandGDefined`, `groupCohomology.herbrandG_mul`, `groupCohomology.herbrandG_eq_one_of_finite`, `groupCohomology.chi0`, `groupCohomology.span_chi0` | [ok] CFT_clean | — | — | both |
| thm:herbrand-s-ideles | thm | `L/K` cyclic, `S ⊇ S_∞ ∪ Ram`: `h(J_{L,S}) = ∏_{v∈S} n_v` | `NumberField.IdeleGroup.herbrandG_sIdelesRep` | NEW | thm:s-idele-cohomology, `LocalField.herbrandG_units` [ok], thm:arch-herbrand, `LocalField.herbrandG_integerUnits` [ok] | medium | both |
| def:s-units-rep | def | `L_Sˣ := S_L.unit L` as `Rep ℤ Gal(L/K)` | `NumberField.Units.sUnitsRep K L S` | NEW | def:s-units, def:idele-galois-action | easy | both |
| thm:idele-class-S-ses | thm | for `S` large: `0 → L_Sˣ → J_{L,S} → C_L → 0` short exact in `Rep ℤ Gal(L/K)` | `NumberField.IdeleClassGroup.sUnitsShortComplex`, `….sUnitsShortComplex_shortExact` | NEW | def:s-units-rep, def:s-idele-rep, thm:idele-class-finite-index-S | medium | both |
| def:lattice-herbrand | def | abstract: `G` finite cyclic, `V` a f.d. `ℝ[G]`-module with two `G`-stable full lattices `M₁, M₂ ⊂ V` ⇒ `h(M₁) = h(M₂)` (both defined) | `groupCohomology.herbrandG_eq_of_isZLattice` | NEW (pure algebra; CFT_clean candidate) | def:herbrand | hard | both |
| thm:s-units-log-lattice | thm | the `S`-unit log-embedding `L_Sˣ/μ → ℝ^{S_L}` has image a full lattice in the trace-zero hyperplane; the `G`-action on `ℝ^{S_L}` is the permutation action; `V ⊕ ℝ ≅ ℝ^{S_L} = ⊕_{v∈S} Ind_{G_w}^G ℝ` | `NumberField.Units.sUnitsLogEmbedding`, `NumberField.Units.isZLattice_sUnitsLogLattice`, `NumberField.Units.sUnitsLogLattice_add_eq` | NEW | thm:s-unit-theorem, `NumberField.Units.logEmbedding` [ok], `NumberField.Units.unitLattice` [ok] | hard | both |
| thm:herbrand-s-units | thm | `L/K` cyclic: `h(L_Sˣ) = (∏_{v∈S} n_v) / [L:K]` | `NumberField.Units.herbrandG_sUnitsRep` | NEW | def:lattice-herbrand, thm:s-units-log-lattice, `herbrandGDefined_trivial_int_and_herbrandG_eq_card` [ok] (local-cft; migrate) | hard | both |
| thm:herbrand-idele-class | thm | `L/K` cyclic: `h(Gal(L/K), C_L) = [L:K]` | `NumberField.IdeleClassGroup.herbrandG_eq_finrank` | NEW | thm:herbrand-s-ideles, thm:herbrand-s-units, thm:idele-class-S-ses, def:herbrand | medium | both |
| thm:first-inequality | thm | `L/K` cyclic: `[L:K] ∣ #Ĥ⁰(G, C_L)`; `[C_K : N_{L/K} C_L] ≥ [L:K]` | `NumberField.IdeleClassGroup.finrank_dvd_natCard_tateCohomology_zero`, `NumberField.IdeleClassGroup.finrank_le_index_norm` | NEW | thm:herbrand-idele-class | easy | both |
| thm:first-inequality-corollaries | thm | `N_{L/K} C_L ≠ C_K` for `L ≠ K` cyclic | `NumberField.IdeleClassGroup.range_norm_ne_top_of_isCyclic` | NEW | thm:first-inequality | easy | both |

### Chapter 5 — Kummer theory and the algebraic second inequality (Chevalley)

| label | kind | statement | Lean | reuse | uses | hard | scope |
|---|---|---|---|---|---|---|---|
| def:kummer-cyclic | def | cyclic Kummer theory (Mathlib) | `isCyclic_tfae`, `autEquivRootsOfUnity`, `autEquivZmod`, `exists_root_adjoin_eq_top_of_isCyclic` | [ok] | — | — | both |
| def:kummer-pairing | def | `K ∋ μ_n`, `Δ ≤ Kˣ/Kˣⁿ` finite: `L = K(Δ^{1/n})`, pairing `Gal(L/K) × Δ → μ_n` | `Field.kummerExtension (Δ : Subgroup Kˣ) (n)`, `Field.kummerPairing` | NEW | def:kummer-cyclic | medium | both |
| thm:kummer-correspondence | thm | `Δ ↦ K(Δ^{1/n})` bijection {finite `Δ` with `Kˣⁿ ≤ Δ ≤ Kˣ`} ↔ {finite abelian `L/K` of exponent ∣ `n`}, `Gal(L/K) ≅ Hom(Δ/Kˣⁿ, μ_n)`, `[L:K] = [Δ : Kˣⁿ]` | `Field.kummerPairing_nondegenerate`, `Field.finrank_kummerExtension`, `Field.kummerGalEquiv` | NEW (non-cyclic) | def:kummer-pairing | hard | both |
| thm:kummer-unramified-criterion | thm | `v ∤ n`: `K_v(a^{1/n})/K_v` unramified iff `a ∈ 𝒪_vˣ Kᵥˣⁿ`; `a` a local `n`-th power iff `v` splits completely in `K(a^{1/n})` | `Field.isUnramified_kummer_iff`, `Field.splitsCompletely_kummer_iff` | NEW | def:kummer-pairing, thm:isUnramified-compare, `LocalField.exists_forall_exists_pow_eq` [ok] | medium | both |
| def:second-inequality-setup | def | NSW VIII.3: `p` prime, `μ_p ⊂ K`, `S ⊇ S_∞ ∪ S_p` finite with `J = Kˣ J_S`, `|S| = s`; `T := K(K_Sˣ^{1/p})` (exponent `p`, `[T:K] = p^s`); choose `S'` of `s` places splitting completely in `T` (the Chevalley trick) | `NumberField.chevalleyField K S p`, `NumberField.exists_chevalley_places` | NEW | thm:kummer-correspondence, thm:s-unit-theorem | hard | both |
| thm:kummer-norm-group | thm | for `L = K(Δ^{1/p})`, `Δ ≤ K_Sˣ`: `N_{L/K} C_L ⊇` image of `D := ∏_{v∈S} K_vˣ^p ∏_{v∈S'} K_vˣ ∏_{v∉S∪S'} 𝒪_vˣ`; `[C_K : Kˣ D]` computed via `[K_vˣ : K_vˣ^p] = p² / |p|_v` and `[K_Sˣ : K_Sˣ^p] = p^s` | `NumberField.IdeleClassGroup.index_le_of_kummer` | NEW | def:second-inequality-setup, thm:local-pow-index, thm:idele-norm-image, thm:kummer-unramified-criterion | hard | both |
| thm:local-pow-index | thm | `[K_vˣ : K_vˣⁿ] = n² / |n|_v` (finite `v`); `= n/|n|_v · |μ_n(K_v)|` general | `LocalField.index_range_powMonoidHom` (local-cft `finiteIndex_range_powMonoidHom` [ok] gives finiteness; equality NEW) | partial (dependency-PR candidate for local-cft) | — | medium | both |
| thm:second-inequality-kummer | thm | `L/K` cyclic of prime degree `p`, `μ_p ⊂ K`, `p ≠ char K`: `[C_K : N C_L] ≤ p` | `NumberField.IdeleClassGroup.index_norm_le_of_isCyclic_prime_of_hasEnoughRootsOfUnity` | NEW | thm:kummer-norm-group, thm:first-inequality | hard | both |
| thm:second-inequality-artin-schreier | thm | `p = char K` (FF), `L/K` cyclic of degree `p`: `[C_K : N C_L] ≤ p` via Artin–Schreier | `FunctionField.IdeleClassGroup.index_norm_le_of_isCyclic_charP` | NEW; local-cft `artinSchreierSymbol`, `containsNormSubgroup_of_index_eq_charP` [ok] patterns | thm:first-inequality, `LocalField.artinSchreierRange` [ok] | hard | FF |
| thm:second-inequality-reduction | thm | reduce general cyclic prime degree to `μ_p ⊂ K` (adjoin `ζ_p`, `cor ∘ res = [K':K]` on `Ĥ⁰(C)`); reduce arbitrary cyclic to prime degree by towers | `NumberField.IdeleClassGroup.index_norm_le_of_isCyclic_prime`, `NumberField.IdeleClassGroup.index_norm_le_of_isCyclic` | NEW | thm:second-inequality-kummer, thm:second-inequality-artin-schreier, thm:idele-class-base-change | hard | both |
| thm:idele-class-base-change | thm | compatibility of `C` with restriction/corestriction: `Rep.res` of `C_L` along `Gal(L/K') ≤ Gal(L/K)` is `C_L` as `Gal(L/K')`-module; `N_{K'/K} : C_{K'} → C_K` is CFT_clean `layerCor` in degree 0 | `NumberField.IdeleClassGroup.galRep_res`, `NumberField.IdeleClassGroup.norm_eq_cor` | NEW | def:idele-galois-action | medium | both |
| thm:second-inequality | thm | `L/K` cyclic: `[C_K : N C_L] ≤ [L:K]`; with ch.4: `#Ĥ⁰(G,C_L) = [L:K]`, `Ĥ^{-1}(G,C_L) = 0`, hence `H¹(G,C_L)=0` and `#H²(G,C_L) = [L:K]` | `NumberField.IdeleClassGroup.index_norm_eq_finrank_of_isCyclic`, `….isZero_groupCohomology_one_of_isCyclic`, `….natCard_groupCohomology_two_of_isCyclic` | NEW | thm:second-inequality-reduction, thm:herbrand-idele-class, `groupCohomology.cyclic_periodicity` [ok] | medium | both |

### Chapter 6 — `H¹(G, C_L) = 0` and `#H²(G, C_L) ∣ [L:K]` for all finite Galois `L/K`

| label | kind | statement | Lean | reuse | uses | hard | scope |
|---|---|---|---|---|---|---|---|
| thm:h1-idele-class-trivial | thm | `H¹(Gal(L/K), C_L) = 0` for every finite Galois `L/K` (Sylow + cyclic layers via inflation–restriction) | `NumberField.IdeleClassGroup.isZero_groupCohomology_one` | NEW | thm:second-inequality, thm:idele-class-invariants, Mathlib `groupCohomology` inflation–restriction | medium | both |
| thm:card-h2-dvd-abstract | thm | abstract: `H¹(N,A)=0 ∀N` and `#H²(H/N, A^N) ∣ [H:N]` on cyclic layers ⇒ `#H²(G,A) ∣ #G` | `groupCohomology.natCard_H2_dvd_of_cyclic_layers` | [ok] local-cft (migrate to CFT_clean) | — | — | both |
| thm:h2-idele-class-dvd | thm | `#H²(Gal(L/K), C_L) ∣ [L:K]` (includes the bridge `A^N ↔ C_{L^N}`, cf. §6 ambiguity 3) | `NumberField.IdeleClassGroup.natCard_groupCohomology_two_dvd` | NEW | thm:card-h2-dvd-abstract, thm:second-inequality, thm:h1-idele-class-trivial | medium | both |
| def:brauer-ses | def | `0 → H²(G,Lˣ) → H²(G,J_L) → H²(G,C_L)` (left exact from `H¹(G,C_L)=0`) | `NumberField.IdeleClassGroup.groupCohomologyTwo_exact` | NEW | def:idele-class-ses, thm:h1-idele-class-trivial | easy | both |
| thm:global-brauer-injects-local | thm | `H²(Gal(L/K), Lˣ) → ⊕_v H²(G_w, L_wˣ)` injective (Hasse principle for `Br`) | `NumberField.groupCohomologyTwo_units_injective_localization` | NEW | def:brauer-ses, thm:idele-h2-local-brauer | easy | both |

### Chapter 7 — The global invariant map and the Brauer group (Albert–Brauer–Hasse–Noether)

| label | kind | statement | Lean | reuse | uses | hard | scope |
|---|---|---|---|---|---|---|---|
| def:sum-local-inv | def | `inv_{L/K} := Σ_v inv_v : H²(G, J_L) → (1/n)ℤ/ℤ` via `cyclicIncl` | `NumberField.IdeleGroup.inv K L : groupCohomology (IdeleGroup.galRep K L) 2 →+ cyclicTarget (finrank K L)` | NEW | thm:idele-h2-local-brauer, `LocalField.inv` [ok], def:arch-inv, `ClassFieldTheory.cyclicIncl` [ok] | medium | both |
| thm:sum-local-inv-surjective | thm | `inv_{L/K}` on `H²(G,J_L)` surjects onto `(1/n)ℤ/ℤ` (via the cyclotomic lemma, which supplies a place of local degree divisible by any prescribed `m`) | `NumberField.IdeleGroup.inv_surjective` | NEW | def:sum-local-inv, thm:cyclotomic-local-degrees | medium | both |
| thm:sum-local-inv-inf-res | thm | `inv` compatible with inflation (`cyclicIncl`) and restriction (`cyclicMul`) along `K ⊆ K' ⊆ L`, from `LocalField.inv_inf`, `LocalField.inv_res`, the archimedean versions, and the decomposition of `res` on Shapiro factors | `NumberField.IdeleGroup.inv_inf`, `NumberField.IdeleGroup.inv_res` | NEW | def:sum-local-inv, `LocalField.inv_inf` [ok], `LocalField.inv_res` [ok], thm:arch-brauer, thm:local-degree | hard | both |
| thm:cyclotomic-local-degrees | thm | NSW VIII.1: for finite `S ⊆ Place K` and `m ≥ 1` there is a cyclic (cyclotomic for NF; constant-field for FF) extension `M/K` with `m ∣ [M_v:K_v]` for all `v ∈ S` | `NumberField.exists_isCyclic_forall_dvd_finrank_completion`, `FunctionField.exists_constantFieldExtension_forall_dvd_finrank_completion` | NEW | `IsCyclotomicExtension.autEquivPow` [ok], `IsCyclotomicExtension.Rat.inertiaDeg_eq` [ok], `….ramificationIdxIn_eq` [ok] | hard (NF) / medium (FF) | both |
| thm:brauer-split-cyclic | thm | every class in `H²(Gal(L/K),Lˣ)` is split by a cyclic `M/K` (take `M` from the cyclotomic lemma for `S = {v : inv_v x ≠ 0}`, `m = n`) | `NumberField.exists_isCyclic_mem_range_inflation` | NEW | thm:cyclotomic-local-degrees, thm:global-brauer-injects-local, thm:sum-local-inv-inf-res | hard | both |
| thm:sum-inv-zero-cyclic | thm | `L/K` cyclic: `H²(G,Lˣ) → H²(G,J_L) → (1/n)ℤ/ℤ` is zero. **RESEARCH-LEVEL — see hard node 6.** Route: formalise NSW VIII.1's `Σ_v inv_v(a, L/K) = 0` for `a ∈ Kˣ`, first for cyclotomic (NF) / constant-field (FF) `L`, where the local symbols are explicit (`inv_v(a ∪ δχ) = χ_v(rec_v a)`, `rec_v a = Frob_v^{v(a)}` at unramified `v` by `LocalField.normResidueMulEquiv_unramified`), then transported to general cyclic `L` via thm:brauer-split-cyclic | `NumberField.sum_inv_units_eq_zero_of_isCyclic`, `NumberField.sum_inv_cup_eq_zero_cyclotomic` | NEW | thm:second-inequality, thm:h2-idele-class-dvd, thm:cyclotomic-local-degrees, `LocalField.normResidueMulEquiv_unramified` [ok], `LocalField.brauer_split_unramified` [ok] | research | both |
| thm:sum-inv-zero | thm | all finite Galois `L/K`: the composite `H²(G,Lˣ) → H²(G,J_L) → (1/n)ℤ/ℤ` is zero | `NumberField.sum_inv_units_eq_zero` | NEW | thm:sum-inv-zero-cyclic, thm:brauer-split-cyclic, thm:sum-local-inv-inf-res | medium | both |
| def:global-inv | def | `inv_{L/K} : H²(Gal(L/K), C_L) ≃+ (1/n)ℤ/ℤ` induced on the cokernel | `NumberField.IdeleClassGroup.inv K L` | NEW | thm:sum-inv-zero, thm:h2-idele-class-dvd, thm:sum-local-inv-surjective | hard | both |
| thm:global-inv-iso | thm | `inv_{L/K}` bijective; `#H²(G,C_L) = [L:K]` | `NumberField.IdeleClassGroup.inv_bijective`, `NumberField.IdeleClassGroup.natCard_groupCohomology_two` | NEW | def:global-inv | medium | both |
| thm:abhn | thm | **Albert–Brauer–Hasse–Noether**: `0 → H²(Gal(L/K),Lˣ) → ⊕_v H²(G_w,L_wˣ) → (1/n)ℤ/ℤ → 0` exact; in the limit `0 → Br K → ⊕_v Br K_v → ℚ/ℤ → 0` | `NumberField.brauerShortComplex`, `NumberField.brauerShortComplex_exact`, `NumberField.brauerGroupExact` (over `tateProfinite (unitsRep K) 2`) | NEW | thm:global-brauer-injects-local, thm:sum-inv-zero, thm:global-inv-iso, `LocalField.brauerAddEquiv` [ok] | medium | both |
| thm:hasse-norm | thm | **Hasse norm theorem**: `L/K` cyclic, `a ∈ Kˣ` a local norm everywhere ⇒ a global norm | `NumberField.exists_norm_eq_of_forall_isLocalNorm` | NEW | thm:second-inequality (`Ĥ^{-1}(C_L) = 0`), thm:idele-norm-image, def:idele-class-ses | easy | both |

### Chapter 8 — The global class formation (`FormationModule` instance)

| label | kind | statement | Lean | reuse | uses | hard | scope |
|---|---|---|---|---|---|---|---|
| def:formation-module | def | CFT_clean `FormationModule`, `layerCohH2/H1`, `layerInf/Res/Cor`, `cyclicTarget`, `layerIndex` | `ClassFieldTheory.FormationModule`, `ClassFieldTheory.layerCohH2`, `ClassFieldTheory.layerCohH1`, `ClassFieldTheory.layerInf`, `ClassFieldTheory.layerRes`, `ClassFieldTheory.layerIndex`, `ClassFieldTheory.cyclicTarget`, `ClassFieldTheory.cyclicIncl`, `ClassFieldTheory.cyclicMul`, `ClassFieldTheory.QModZ` | [ok] | — | — | both |
| def:absolute-galois | def | `G_K`, open subgroups ↔ finite extensions, `fixedFieldAlgebra`, `layerMulEquiv`, `layerIndex_eq_finrank` | `SeparableClosure.fixedFieldAlgebra`, `SeparableClosure.layerMulEquiv`, `SeparableClosure.layerIndex_eq_finrank`, `SeparableClosure.finiteDimensional_fixedField`, `SeparableClosure.isGalois_fixedField_of_normal`, `SeparableClosure.layerIndex_ne_zero` | [ok] local-cft (any `[Field K]`) | — | — | both |
| thm:fixed-field-global | thm | for `U ≤ G_K` open, `F_U` is a global field of the same type | `SeparableClosure.numberField_fixedField`, `SeparableClosure.functionField_fixedField` | NEW | thm:finite-ext-global, def:absolute-galois | easy | both |
| def:idele-class-transition | def | for `F ⊆ F'` inside `Kˢᵉᵖ`: `C_F → C_{F'}` induced by `𝔸_F → 𝔸_{F'}`; injective; functorial | `NumberField.IdeleClassGroup.map (F F')`, `….map_injective`, `….map_comp` | NEW | def:idele-galois-action, thm:idele-class-invariants | medium | both |
| def:idele-class-rep | def | the discrete `G_K`-module `C := colim_U C_{F_U}` over open normal `U ⊴ G_K`, `G_K` acting through `G_K/U ≃ Gal(F_U/K)`; as `Rep ℤ G_K` | `SeparableClosure.ideleClassRep K` | NEW | def:idele-class-transition, def:absolute-galois | hard | both |
| thm:idele-class-rep-discrete | thm | `ContinuousCohomology.IsDiscrete (ideleClassRep K)` | `SeparableClosure.isDiscrete_ideleClassRep` | NEW | def:idele-class-rep | easy | both |
| thm:idele-class-rep-invariants | thm | `C^U ≅ C_{F_U}` for every open `U`; `classInv (ideleClassRep K) ≃+ Additive C_K` | `SeparableClosure.ideleClassRepInvariantsEquiv`, `SeparableClosure.ideleClassRepInvariantsEquivFixedField` | NEW | def:idele-class-rep, thm:idele-class-invariants | medium | both |
| thm:layer-coeff-iso | thm | layer bridge: `layerCohH2 (ideleClassRep K) U V ≅ H²(Gal(F_V/F_U), C_{F_V})`, `layerCohH1 … ≅ H¹(…)`; colimit-system version | `SeparableClosure.layerCohH2IdeleClassIso`, `SeparableClosure.layerCohH1IdeleClassIso`, `SeparableClosure.quotientCohH2IdeleClassIso` | NEW (mirror `SeparableClosure.layerCohH2UnitsIso`) | thm:idele-class-rep-invariants, `groupCohomology.isIso_map_of_mulEquiv` [ok] | medium | both |
| thm:layer-coeff-iso-inf-res | thm | the bridge intertwines `layerInf`/`layerRes` with Galois-cohomology inflation/restriction | `SeparableClosure.layerCohH2IdeleClassIso_inf`, `SeparableClosure.layerCohH2IdeleClassIso_res`, `NumberField.IdeleClassGroup.galoisMap` | NEW | thm:layer-coeff-iso | medium | both |
| thm:h1-layer-trivial | thm | axiom (I): `IsZero (layerCohH1 (ideleClassRep K) U V hVU)` | `SeparableClosure.isZero_layerCohH1_ideleClassRep` | NEW | thm:h1-idele-class-trivial, thm:layer-coeff-iso, thm:fixed-field-global | easy | both |
| def:layer-inv | def | `layerInv U V : layerCohH2 (ideleClassRep K) U V hVU ≃+ cyclicTarget (layerIndex U V)` = transport of `IdeleClassGroup.inv F_U F_V` | `IsGlobalField.layerInv` | NEW (mirror `LocalField.layerInv`) | def:global-inv, thm:layer-coeff-iso, thm:fixed-field-global | easy | both |
| thm:layer-inv-inf-res | thm | axiom (II): `layerInv_inf`, `layerInv_res` | `IsGlobalField.layerInv_inf`, `IsGlobalField.layerInv_res` | NEW | def:layer-inv, thm:global-inv-inf-res, thm:layer-coeff-iso-inf-res | medium | both |
| thm:global-inv-inf-res | thm | `IdeleClassGroup.inv` satisfies the inf/res squares for `K ⊆ K' ⊆ L` | `NumberField.IdeleClassGroup.inv_inf`, `NumberField.IdeleClassGroup.inv_res` | NEW | def:global-inv, thm:sum-local-inv-inf-res | medium | both |
| def:global-formation-module | def | `IsGlobalField.formationModule K : FormationModule (SeparableClosure.ideleClassRep K)` | `IsGlobalField.formationModule` | NEW | def:layer-inv, thm:h1-layer-trivial, thm:layer-inv-inf-res, `SeparableClosure.layerIndex_ne_zero` [ok] | easy | both |
| thm:is-class-formation | thm | `IsClassFormation (ideleClassRep K)` | `IsGlobalField.isClassFormation` | NEW | def:global-formation-module | easy | both |

### Chapter 9 — Deliverables I: Artin reciprocity, norm groups, the existence theorem

| label | kind | statement | Lean | reuse | uses | hard | scope |
|---|---|---|---|---|---|---|---|
| def:abstract-rec | def | CFT_clean `rec`, `recMul`, `rec_denseRange`, `rec_ker`, `universalNorms`, `finiteRec*`, `normResidueSymbol_eq_zero_iff`, `nakayamaTateProfinite` | `ClassFieldTheory.rec`, `ClassFieldTheory.recMul`, `ClassFieldTheory.rec_denseRange`, `ClassFieldTheory.rec_ker`, `ClassFieldTheory.universalNorms`, `ClassFieldTheory.finiteRec`, `ClassFieldTheory.finiteRec_surjective`, `ClassFieldTheory.finiteRec_ker`, `ClassFieldTheory.normResidueSymbol_eq_zero_iff`, `ClassFieldTheory.nakayamaTateProfinite` | [ok] | — | — | both |
| def:artin-map | def | `artinMap K : C_K →* profiniteAbelianization G_K := recMul (formationModule K) ∘ (ideleClassRepInvariantsEquiv).symm` | `IsGlobalField.artinMap`, `IsGlobalField.artinMap_apply` | NEW | thm:is-class-formation, thm:idele-class-rep-invariants, `ContinuousCohomology.profiniteAbelianization` [ok] | easy | both |
| thm:artin-map-dense | thm | `DenseRange (artinMap K)` | `IsGlobalField.denseRange_artinMap` | NEW | def:artin-map, `ClassFieldTheory.rec_denseRange` [ok] | easy | both |
| thm:artin-map-ker | thm | `ker (artinMap K) = universalNormSubgroup K := ⋂_L N_{L/K} C_L` | `IsGlobalField.universalNormSubgroup`, `IsGlobalField.artinMap_eq_one_iff` | NEW | def:artin-map, `ClassFieldTheory.rec_ker` [ok] | easy | both |
| thm:artin-map-local | thm | **local–global compatibility**: `artinMap K ∘ ofCompletion v = (G_{K_v} → G_K)^{ab} ∘ localReciprocityMap K_v` (finite `v`; sign map at real `v`) | `IsGlobalField.artinMap_ofCompletion`, `IsGlobalField.artinMap_ofCompletion_infinite` | NEW | def:artin-map, `LocalField.localReciprocityMap` [ok], def:decomposition-embedding, def:sum-local-inv | hard | both |
| def:decomposition-embedding | def | `G_{K_v} →ₜ* G_K` (choose `Kˢᵉᵖ → K_vˢᵉᵖ` over `K → K_v`), well defined up to conjugacy, image = decomposition group | `IsGlobalField.Place.absoluteGaloisEmbedding` | NEW | def:absolute-galois, def:local-extension | hard | both |
| thm:finite-artin | thm | `L/K` finite Galois: `C_K / N_{L/K} C_L ≃* Gal(L/K)ᵃᵇ` | `NumberField.IdeleClassGroup.normResidueMulEquiv K L` | NEW | thm:is-class-formation, `ClassFieldTheory.finiteRec_surjective` [ok], `ClassFieldTheory.finiteRec_ker` [ok] | medium | both |
| thm:finite-artin-frobenius | thm | `L/K` abelian, `v` finite unramified, `π_v` uniformiser: `normResidueMulEquiv (ι_v π_v) = Frob_v` | `NumberField.IdeleClassGroup.normResidueMulEquiv_uniformizer_eq_arithFrobAt` | NEW | thm:finite-artin, thm:artin-map-local, thm:frobenius-compare, `LocalField.normResidueMulEquiv_unramified` [ok] | medium | both |
| thm:norm-group-open | thm | `N_{L/K} C_L` open of finite index in `C_K` | `NumberField.IdeleClassGroup.isOpen_range_norm`, `NumberField.IdeleClassGroup.finiteIndex_range_norm` | NEW | thm:finite-artin, thm:local-units-unramified-trivial (`LocalField.IsUnramified.norm_units_surjective` [ok]) | medium | both |
| thm:norm-group-connected-component | thm | `universalNormSubgroup K = D_K` (connected component of `1` in `C_K`): `D_K ⊆ ⋂ N C_L` and `⋂ N C_L ⊆ D_K` via the existence theorem | `NumberField.IdeleClassGroup.universalNormSubgroup_eq_connectedComponent` | NEW | thm:artin-map-ker, thm:existence | medium | both |
| def:contains-norm-subgroup | def | `ContainsNormSubgroup (H : Subgroup C_K)`; `mono`, `top`, base-change lemma | `NumberField.IdeleClassGroup.ContainsNormSubgroup`, `….ContainsNormSubgroup.mono`, `….of_comap_norm` | NEW (mirror local-cft `ContainsNormSubgroup`) | def:idele-class-group | easy | both |
| thm:existence-reduction-prime | thm | reduce to `H` of prime index `p` with `μ_p ⊂ K` | `NumberField.IdeleClassGroup.containsNormSubgroup_of_forall_index_prime` | NEW | def:contains-norm-subgroup, thm:idele-class-base-change | medium | both |
| thm:existence-kummer | thm | `μ_p ⊂ K`, `H ≤ C_K` open of index `p` (`p ≠ char`): `H ⊇ N C_L` for `L = K(Δ^{1/p})`, `Δ` dual to `H` | `NumberField.IdeleClassGroup.containsNormSubgroup_of_index_prime_of_hasEnoughRootsOfUnity` | NEW | thm:kummer-norm-group, thm:kummer-correspondence, thm:norm-group-open | hard | both |
| thm:existence-artin-schreier | thm | `p = char K` (FF): Artin–Schreier version | `FunctionField.IdeleClassGroup.containsNormSubgroup_of_index_eq_charP` | NEW | thm:second-inequality-artin-schreier | hard | FF |
| thm:existence | thm | **Existence theorem**: `H ≤ C_K` open of finite index ⇒ `∃ L/K` finite abelian with `N_{L/K} C_L = H`; inclusion-reversing bijection {finite abelian `L/K`} ↔ {open finite-index `H ≤ C_K`} | `NumberField.IdeleClassGroup.exists_range_norm_eq`, `NumberField.IdeleClassGroup.normGroupOrderIso` | NEW | thm:existence-reduction-prime, thm:existence-kummer, thm:existence-artin-schreier, thm:finite-artin, thm:norm-group-open | medium | both |
| thm:existence-compact | thm | open subgroups of `C_K^1` have finite index (compactness) | `NumberField.IdeleClassGroup.finiteIndex_of_isOpen_normOne` | NEW | thm:idele-class-one-compact | easy | both |
| thm:artin-map-injective-mod-D | thm | `C_K/D_K ↪ G_K^{ab}` with dense image; FF: `C_K → G_K^{ab}` injective | `IsGlobalField.artinMap_injective_quotient`, `FunctionField.artinMap_injective` | NEW | thm:norm-group-connected-component | easy | both |
| def:tate-nakayama-global | def | global Tate–Nakayama duality for `C` | `IsGlobalField.tateNakayamaDuality` | NEW (one-liner) | thm:is-class-formation, `ClassFieldTheory.nakayamaTateProfinite` [ok] | easy | both |

### Chapter 10 — Deliverables II: ideal-theoretic forms

| label | kind | statement | Lean | reuse | uses | hard | scope |
|---|---|---|---|---|---|---|---|
| def:modulus | def | modulus `𝔪 = (𝔪_f, 𝔪_∞)` | `NumberField.Modulus` | NEW | def:place | easy | NF (FF: `𝔪_∞ = ∅`) |
| def:ray-class-group | def | `Cl_𝔪 := I^𝔪 / P_𝔪` | `NumberField.RayClassGroup 𝔪` | NEW | def:modulus, `FractionalIdeal`, `ClassGroup` [ok] | medium | both |
| thm:ray-class-group-finite | thm | `Finite (RayClassGroup 𝔪)`; exact `0 → (𝓞_K)ˣ → (𝓞/𝔪)ˣ×{±1}^{𝔪_∞} → Cl_𝔪 → Cl_K → 0` | `NumberField.RayClassGroup.finite`, `NumberField.RayClassGroup.exact_…` | NEW | def:ray-class-group, thm:class-group-finite | medium | both |
| def:congruence-subgroup | def | `C_K^𝔪` := image of `∏_{v∣𝔪_f} U_v^{(n_v)} × ∏_{v∈𝔪_∞} ℝ>0 × ∏_{v∤𝔪} 𝒪_vˣ (resp. ℂˣ)`; open | `NumberField.IdeleClassGroup.congruenceSubgroup 𝔪`, `….isOpen_congruenceSubgroup` | NEW | def:modulus, def:s-ideles | easy | both |
| thm:congruence-subgroups-basis | thm | every open finite-index `H ≤ C_K` contains some `C_K^𝔪` | `NumberField.IdeleClassGroup.exists_congruenceSubgroup_le` | NEW | def:congruence-subgroup, thm:existence-compact | medium | both |
| thm:idele-class-ray-class | thm | `C_K / C_K^𝔪 ≃* Cl_𝔪` | `NumberField.IdeleClassGroup.quotientCongruenceSubgroupEquivRayClassGroup 𝔪` | NEW | def:congruence-subgroup, def:ray-class-group, thm:weak-approximation | hard | both |
| thm:weak-approximation | thm | `K` dense in `∏_{v∈S} K_v` for finite `S` | `IsGlobalField.denseRange_algebraMap_pi_completion` | NEW | def:place | medium | both |
| def:conductor | def | `𝔣(L/K)` = minimal `𝔪` with `C_K^𝔪 ≤ N C_L` | `NumberField.conductor K L`, `NumberField.congruenceSubgroup_conductor_le_norm` | NEW | thm:congruence-subgroups-basis, thm:norm-group-open | medium | both |
| thm:conductor-ramified | thm | `v ∤ 𝔣(L/K)` ⇔ `v` unramified in `L` | `NumberField.dvd_conductor_iff_isRamified` | NEW | def:conductor, thm:artin-map-local, `LocalField.IsUnramified.norm_units_surjective` [ok] | hard | both |
| def:artin-map-ideals | def | `L/K` abelian with `𝔣 ∣ 𝔪`: `Cl_𝔪 →* Gal(L/K)`, `𝔭 ↦ Frob_𝔭` | `NumberField.artinMapIdeal 𝔪 K L`, `NumberField.artinMapIdeal_prime_eq_arithFrobAt` | NEW | thm:idele-class-ray-class, thm:finite-artin-frobenius, def:conductor | medium | both |
| thm:artin-reciprocity-ideals | thm | `artinMapIdeal` surjective with kernel `P_𝔪 · N_{L/K}(I_L^𝔪)` | `NumberField.artinMapIdeal_surjective`, `NumberField.ker_artinMapIdeal` | NEW | def:artin-map-ideals, thm:finite-artin | medium | both |
| thm:kronecker-weber | thm | **Kronecker–Weber**: every finite abelian `L/ℚ` lies in some `ℚ(ζ_m)` | `Rat.exists_isCyclotomicExtension_of_isAbelianGalois`, `Rat.rayClassGroupEquivZModUnits` | NEW | thm:existence, thm:congruence-subgroups-basis, `IsCyclotomicExtension.autEquivPow` [ok], `IsAbelianGalois` [ok] | medium | NF |
| def:hilbert-class-field | def | `H_K` := the abelian extension with norm group `C_K^{(1)}` | `NumberField.hilbertClassField K : IntermediateField K (SeparableClosure K)` | NEW | thm:existence, thm:conductor-ramified | easy | NF |
| thm:hilbert-class-field | thm | `Gal(H_K/K) ≃* ClassGroup (𝓞 K)`, `[H_K:K] = classNumber K`, `𝔭` splits completely iff principal | `NumberField.galHilbertClassFieldEquivClassGroup`, `NumberField.finrank_hilbertClassField`, `NumberField.splitsCompletely_hilbertClassField_iff_isPrincipal` | NEW | def:hilbert-class-field, thm:idele-class-ray-class, def:artin-map-ideals | medium | NF |
| thm:ff-hilbert-class-field | thm | FF: the unramified-abelian / constant-field structure; `artinMap` sends degree-1 idèles to Frobenius | `FunctionField.galConstantFieldExtensionEquivZHat`, `FunctionField.artinMap_degree` | NEW | def:ff-constant-extension, thm:artin-map-local | medium | FF |
| def:ff-constant-extension | def | constant field extensions `K 𝔽_{q^r}/K`: cyclic of degree `r`, unramified everywhere, local degree `r / gcd(r, deg v)`; `Gal(K𝔽̄_q/K) ≅ Ẑ` | `FunctionField.constantFieldExtension K r`, `FunctionField.isCyclic_constantFieldExtension`, `FunctionField.isUnramified_constantFieldExtension`, `FunctionField.finrank_completion_constantFieldExtension` | NEW | def:function-field, def:ff-infinite-places, `LocalField.galMaximalUnramifiedEquivZHat` [ok] pattern | medium | FF |

### Chapter 11 — Analytic: L-functions and Chebotarev (SEQUENCED LAST; research-level nodes marked)

| label | kind | statement | Lean | reuse | uses | hard | scope |
|---|---|---|---|---|---|---|---|
| def:dedekind-zeta | def | `ζ_K`, residue at 1 (class number formula) | `NumberField.dedekindZeta`, `NumberField.dedekindZeta_residue`, `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT` | [ok] | — | — | NF |
| def:dirichlet-density | def | `HasDirichletDensity`, `dirichletDensity` | `NumberField.Set.HasDirichletDensity`, `NumberField.Set.dirichletDensity` | [ok] (shell) | — | — | NF |
| def:hecke-character | def | `HeckeCharacter R K`, `restrict`, `IsUnramifiedAt`, `LFunction` (formal Euler product) | `NumberField.HeckeCharacter`, `….restrict`, `….IsUnramifiedAt`, `….LFunction`, `….localEulerFactor` | [ok] definitions only | — | — | NF |
| def:ray-class-character | def | finite-order Hecke characters = characters of `Cl_𝔪`; `L(s,χ)` as a Dirichlet series over ideals coprime to `𝔪` | `NumberField.RayClassGroup.heckeCharacter`, `NumberField.RayClassCharacter.LSeries` | NEW | thm:idele-class-ray-class, def:hecke-character | medium | NF |
| thm:hecke-l-convergence | thm | `L(s,χ)` converges absolutely for `Re s > 1`, Euler product | `NumberField.RayClassCharacter.LSeries_hasSum_of_one_lt_re`, `….eulerProduct` | NEW | def:ray-class-character | medium | NF |
| thm:hecke-l-continuation | thm | **research**: `χ ≠ 1` finite order ⇒ `L(s,χ)` extends holomorphically to a neighbourhood of `Re s ≥ 1` (partial zeta functions of ray classes, NSW VII) | `NumberField.RayClassCharacter.LSeries_differentiableAt_of_ne_one`, `NumberField.partialZeta_residue` | NEW | thm:hecke-l-convergence, `NumberField.dedekindZeta_residue` [ok] pattern | research | NF |
| thm:hecke-l-nonvanishing | thm | **research**: `L(1,χ) ≠ 0` for `χ ≠ 1` finite order | `NumberField.RayClassCharacter.LSeries_one_ne_zero` | NEW | thm:hecke-l-continuation, thm:zeta-factorisation | research | NF |
| thm:zeta-factorisation | thm | `L/K` abelian with norm group `H ⊇ C_K^𝔪`: `ζ_L(s) = ∏_{χ} L(s,χ)` up to finitely many Euler factors (uses thm:artin-reciprocity-ideals) | `NumberField.dedekindZeta_eq_prod_LSeries` | NEW | thm:artin-reciprocity-ideals, thm:hecke-l-convergence, def:dedekind-zeta | hard | NF |
| thm:density-ray-classes | thm | primes in a ray class have Dirichlet density `1/#Cl_𝔪` | `NumberField.hasDirichletDensity_rayClass` | NEW | thm:hecke-l-nonvanishing, def:dirichlet-density | hard | NF |
| thm:density-split-primes | thm | `L/K` finite Galois: primes splitting completely have density `1/[L:K]` | `NumberField.hasDirichletDensity_splitsCompletely` | NEW | thm:density-ray-classes, thm:artin-reciprocity-ideals | hard | NF |
| thm:chebotarev | thm | **Chebotarev**: conjugacy class `C ⊆ Gal(L/K)`: `{𝔭 unramified : Frob_𝔭 ∈ C}` has Dirichlet density `#C / [L:K]` (Deuring reduction) | `NumberField.hasDirichletDensity_arithFrobAt_mem_conjClass`, `NumberField.chebotarev` | NEW | thm:density-split-primes, thm:density-ray-classes, `arithFrobAt` [ok], `isConj_arithFrobAt` [ok] | research | NF |
| thm:bauer | thm | Bauer: `L/K` Galois is determined by `Spl(L/K)` up to density zero | `NumberField.eq_of_splitsCompletely_eq` | NEW | thm:density-split-primes | easy | NF |
| thm:ff-chebotarev | thm | FF Chebotarev — **optional** (not in NSW VII in this form) | `FunctionField.chebotarev` | NEW | — | research | FF |

---

## 2. Module layout (root module `GlobalClassFieldTheory`; declarations NEVER in that namespace)

```
GlobalClassFieldTheory.lean                      -- root: public imports of the CFT aggregator, LocalClassFieldTheory, and every module below
GlobalClassFieldTheory/
  Foundations/
    GlobalField.lean           -- Ch0: IsGlobalField, finite-ext-global, function-field-finite-quotients      [IsGlobalField, FunctionField]
    Place.lean                 -- Ch0: Place, completion, FF places at ∞, ff-places-partition                  [IsGlobalField.Place, FunctionField]
    LocalFieldAtPlace.lean     -- Ch0: adic-residue-finite / locally-compact / is-local-field; FiniteAdeleRing locally compact  [IsDedekindDomain.HeightOneSpectrum, IsDedekindDomain.FiniteAdeleRing]
    AdeleRing.lean             -- Ch0: FF adele ring, IsGlobalField.IdeleClassGroup, idele topology, discrete/cocompact   [FunctionField, NumberField.AdeleRing, NumberField.IdeleGroup, IsGlobalField]
    IdeleNorm.lean             -- Ch0: idele norm / degree, product formula (FF), C_K^1 compact, split         [NumberField.IdeleGroup, NumberField.IdeleClassGroup, FunctionField]
    SIdeles.lean               -- Ch0: J_S, union, S-units, J = Kˣ J_S                                          [NumberField.IdeleGroup, Set, NumberField.IdeleClassGroup]
    SUnits.lean                -- Ch0: S-unit theorem (NF, FF)                                                  [IsDedekindDomain.Set.unit, NumberField.Units, FunctionField]
  Galois/
    PlacesOver.lean            -- Ch1: place action, decomposition group, K_v → L_w, local degree              [IsGlobalField.Place, IsDedekindDomain.HeightOneSpectrum]
    DecompositionGroup.lean    -- Ch1: G_w ≃ Gal(L_w/K_v) (finite & infinite), IsUnramified bridge, Frobenius compare, almost-all-unramified
    AbsoluteGalois.lean        -- Ch8/9: fixed-field-global, decomposition-embedding                           [SeparableClosure, IsGlobalField.Place]
  Archimedean/
    Basic.lean                 -- Ch3: Gal(ℂ/ℝ), Tate cohomology of ℂˣ                                          [Complex, Real]
    InvariantMap.lean          -- Ch3: arch-inv, arch-brauer, arch-herbrand, arch-norm-index, uniform Place.inv [NumberField.InfinitePlace, Real, IsGlobalField.Place]
  IdeleCohomology/
    GaloisAction.lean          -- Ch2: Galois action on 𝔸_L/J_L/C_L, continuity, invariants, SES, transition maps
    LocalFactors.lean          -- Ch2: local factor reps, coinduction iso, Shapiro, unramified units trivial
    SIdelesCohomology.lean     -- Ch2: s-idele-cohomology, idele-cohomology, H¹=0, H² = ⊕ local Brauer, norm image
  FirstInequality/
    HerbrandLattice.lean       -- Ch4: lattice-herbrand (abstract)                                              [groupCohomology]
    SUnitsHerbrand.lean        -- Ch4: s-units-log-lattice, herbrand-s-units                                    [NumberField.Units]
    Basic.lean                 -- Ch4: herbrand-s-ideles, herbrand-idele-class, first-inequality
  SecondInequality/
    KummerTheory.lean          -- Ch5: non-cyclic Kummer pairing / correspondence, unramified criterion         [Field]
    LocalIndices.lean          -- Ch5: local-pow-index                                                          [LocalField]
    Chevalley.lean             -- Ch5: setup, kummer-norm-group, second-inequality-kummer
    ArtinSchreier.lean         -- Ch5: second-inequality-artin-schreier (FF)                                    [FunctionField.IdeleClassGroup]
    Basic.lean                 -- Ch5: base change, reduction, second-inequality
  Cohomology/
    H1Trivial.lean             -- Ch6: h1-idele-class-trivial
    H2Order.lean               -- Ch6: h2-idele-class-dvd, brauer-ses, global-brauer-injects-local
  InvariantMap/
    SumLocal.lean              -- Ch7: sum-local-inv, surjectivity, inf/res
    CyclotomicSplitting.lean   -- Ch7: cyclotomic-local-degrees (NF & FF), brauer-split-cyclic                  [NumberField, FunctionField, IsCyclotomicExtension]
    Reciprocity.lean           -- Ch7: sum-inv-zero-cyclic (RESEARCH), sum-inv-zero
    Basic.lean                 -- Ch7: global-inv, global-inv-iso, inf/res for C
    BrauerHasseNoether.lean    -- Ch7: abhn, hasse-norm
  FormationModule/
    IdeleClassRep.lean         -- Ch8: idele-class-rep, discrete, invariants                                    [SeparableClosure]
    Layers.lean                -- Ch8: layer bridge + inf/res compat                                            [SeparableClosure, NumberField.IdeleClassGroup]
    Basic.lean                 -- Ch8: layerInv, layerInv_inf/res, formationModule, isClassFormation           [IsGlobalField]
  Reciprocity/
    ArtinMap.lean              -- Ch9: artinMap, dense, kernel, finite Artin, Frobenius, local–global compat, Tate–Nakayama
    NormGroups.lean            -- Ch9: open / finite index, connected component
    Existence.lean             -- Ch9: ContainsNormSubgroup, reductions, Kummer/AS steps, existence theorem
  IdealTheoretic/
    Modulus.lean               -- Ch10: Modulus, RayClassGroup, finiteness                                      [NumberField]
    CongruenceSubgroup.lean    -- Ch10: congruence subgroups, basis, weak approximation, C_K/C_K^𝔪 ≅ Cl_𝔪
    Conductor.lean             -- Ch10: conductor, conductor–ramification
    ArtinMapIdeals.lean        -- Ch10: artinMapIdeal, classical reciprocity
    KroneckerWeber.lean        -- Ch10                                                                          [Rat]
    HilbertClassField.lean     -- Ch10                                                                          [NumberField]
  FunctionField/
    ConstantFieldExtension.lean -- Ch10: constant-field extensions, Ẑ, degree compatibility                    [FunctionField]
  Analytic/
    RayClassCharacter.lean     -- Ch11: finite-order Hecke chars, L-series, convergence, Euler product
    Continuation.lean          -- Ch11: partial zeta, continuation (research)
    Nonvanishing.lean          -- Ch11: zeta factorisation, L(1,χ) ≠ 0 (research)
    Density.lean               -- Ch11: density of ray classes / split primes
    Chebotarev.lean            -- Ch11: chebotarev, bauer
```

`Archimedean/*` depends only on Mathlib + CFT_clean; `IdeleCohomology/LocalFactors` imports `LocalClassFieldTheory`
(for `LocalField.*`); `Foundations/LocalFieldAtPlace` is the gateway to applying local-cft at all and is scheduled
first. `Analytic/` imports only Ch10 + Mathlib's `LSeries`/`DedekindZeta`.

---

## 3. Critical path and hard nodes

**Critical path** (longest serial chain of to-prove nodes, ~35):
`adic-residue-finite → adic-is-local-field → local-extension → decomposition-equiv-local-galois → local-factor-induced →
local-factor-shapiro → s-idele-cohomology → idele-cohomology → herbrand-s-ideles ⊕ (s-unit-theorem → s-units-log-lattice →
herbrand-s-units) → herbrand-idele-class → first-inequality → second-inequality-kummer (⊕ kummer-correspondence,
kummer-norm-group) → second-inequality-reduction → second-inequality → h1-idele-class-trivial → h2-idele-class-dvd →
sum-inv-zero-cyclic (⊕ cyclotomic-local-degrees) → sum-inv-zero → global-inv → global-inv-iso → global-inv-inf-res →
layer-inv → layer-inv-inf-res → global-formation-module → artin-map → finite-artin → norm-group-open → existence-kummer →
existence → idele-class-ray-class → artin-reciprocity-ideals → zeta-factorisation → hecke-l-nonvanishing →
density-ray-classes → chebotarev`.

**Day-one parallel fronts (off the critical path):** all of Ch3; `def:lattice-herbrand`; `thm:kummer-correspondence`;
`thm:s-unit-theorem`; `thm:adele-discrete-cocompact` / `thm:idele-class-one-compact`; `def:ray-class-group` /
`thm:ray-class-group-finite`; `thm:cyclotomic-local-degrees`; `thm:weak-approximation`; `def:idele-class-rep`.

**Hard nodes and how to split them (gcft-02 pre-splits these):**
1. **thm:decomposition-equiv-local-galois** — (a) `def:local-extension` algebra + `ValuativeExtension` (density of `L` in
   `L_w`); (b) `Gal(L_w/K_v) → G_w` by restriction, injective by density; (c) `[L_w:K_v] = ef = #G_w` gives bijectivity.
   Infinite case separately (`thm:arch-galois`).
2. **thm:local-factor-induced / thm:idele-cohomology** — (a) `∏_{w∣v} L_wˣ ≅ coind_{G_w}^G L_wˣ` (orbit–stabiliser
   `G/G_w ≃ {w ∣ v}`); (b) finite products commute with `groupCohomology`; (c) Tate cohomology of a finite group commutes
   with filtered colimits (CFT_clean candidate). Fallback if (c) is hard: do Ch4–7 on `J_{L,S}` as NSW does; only
   ABHN needs the full sum, where the colimit is taken at the level of `⊕_{v∈S}`.
3. **thm:herbrand-s-units** — the pure-algebra `def:lattice-herbrand` (common finite-index sublattice;
   `herbrandG_eq_one_of_finite` + `herbrandG_mul`) and the arithmetic `thm:s-units-log-lattice`; then
   `h(ℝ^{S_L}) = ∏ n_v` as a permutation module minus `h(ℤ) = n`.
4. **thm:kummer-correspondence** — (a) `K(Δ^{1/n})` Galois abelian of exponent `n`; (b) pairing well defined and
   left-nondegenerate; (c) right-nondegeneracy via the cyclic case; (d) `[L:K] = [Δ:Kˣⁿ]` by counting `Hom(Δ/Kˣⁿ, μ_n)`.
5. **thm:kummer-norm-group / thm:second-inequality-kummer** — (a) `thm:local-pow-index`; (b) `[J_S : D] = ∏ [K_vˣ : K_vˣ^p]`;
   (c) `Kˣ ∩ D` via Kummer theory; (d) assemble.
6. **thm:sum-inv-zero-cyclic — RESEARCH-LEVEL.** NSW VIII.1 proves `Σ_v inv_v(a, L/K) = 0` by reducing to `K = ℚ`,
   `L ⊆ ℚ(ζ_m)` via the cyclotomic lemma, where the local symbols are explicit (`rec_p(a)|_{ℚ(ζ_m)} = σ_{a_p}`). The
   unramified local symbols are given by `LocalField.normResidueMulEquiv_unramified`; the RAMIFIED cyclotomic symbol
   (`ℚ_p(ζ_{p^r})/ℚ_p`) is NOT in local-cft. The first worker on `InvariantMap/Reciprocity.lean` must assess whether the
   sum-zero statement can be derived from `#H²(G,C_L) ∣ n` + surjectivity + a single nonvanishing computation, or whether a
   ramified local computation is needed (then a local-cft dependency change is the honest route). Record the finding in
   `notes:` and the ledger before attempting proofs.
7. **thm:artin-map-local** — needs `def:decomposition-embedding` and a CFT_clean lemma "functoriality of `rec` along a
   morphism of class formations" (does not exist; dependency change). Once `inv_{L/K}` is *defined* as the sum of local
   invariants, the compatibility is formal.
8. **Chapter 11** — research; isolated; never blocks (a)–(d).

---

## 4. Dependency-repo change candidates (flow through the `upstream/` protocol — see `prompts/worker.md`)

| where | what | why upstream is the honest route |
|---|---|---|
| local-cft | `IsDedekindDomain.HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion` (thm:adic-is-local-field) | the single thing between local-cft and every completion of a global field; belongs next to `isNonarchimedeanLocalField_of_finite`. Build in-repo first, PR after. |
| local-cft | comparison lemmas `LocalField.ramificationIdx = Ideal.ramificationIdx …`, `LocalField.IsUnramified ↔ Algebra.IsUnramifiedAt` | local-cft's `rem:lean-conventions` says these are definitional wrappers over Mathlib's notions, so the lemmas are one-liners there. |
| local-cft | exact `[K_vˣ : K_vˣⁿ] = n²/|n|_v` (finiteness exists: `finiteIndex_range_powMonoidHom`) | same toolkit as `ArtinSchreierCounting`. |
| local-cft | ramified cyclotomic reciprocity symbol, if hard node 6 needs it | purely local computation. |
| local-cft → CFT_clean | migrate the field-free lemmas `groupCohomology.natCard_H2_dvd_of_cyclic_layers`, `H2TrivialIntAddEquiv`, `herbrandGDefined_of_finite`, `herbrandGDefined_and_herbrandG_eq_one_of_tateTrivial`, `herbrandGDefined_trivial_int_and_herbrandG_eq_card`, `tateTrivial_of_isComplete_filtration`, `TateTrivial.of_iso_res`, `groupCohomology.isIso_map_of_mulEquiv`, `ModuleCat.hom_apply_eq_of_inv_comp_eq` | all depend on CFT_clean only (local-cft's UPSTREAM.md lists them so); the global repo needs every one. |
| CFT_clean | `herbrandG_eq_of_isZLattice` (def:lattice-herbrand); `herbrandG` of `Rep.coind`/induced `ℤ` (= `[G:H]`); `herbrandG` commutes with finite products | pure Herbrand-quotient algebra, belongs in `FiniteCyclic/HerbrandG.lean`. |
| CFT_clean | Tate cohomology (finite `G`) commutes with filtered colimits and finite products; `TateCohomology.IsInduced` closed under finite products | needed by thm:idele-cohomology. |
| CFT_clean | `FormationModule` morphisms + `rec` functoriality (`rec' = φ^{ab} ∘ rec`) | needed by thm:artin-map-local. |
| CFT_clean | a generic layer-bridge transport `FormationModule.ofLayerIsos` building `inv` on all layers from a field-indexed system of isos | would remove ~400 duplicated lines between local-cft's `Compatibility.lean` and `FormationModule/Layers.lean` here. |
| Mathlib (record in `dashboard/upstream-suggestions.md`) | `IsNonarchimedeanLocalField (v.adicCompletion K)`; finite residue fields of `adicCompletionIntegers`; `LocallyCompactSpace (FiniteAdeleRing R K)`; `K ⊂ 𝔸_K` discrete/cocompact; the S-unit theorem (declared TODO in `SInteger.lean`); non-cyclic Kummer theory; Galois action on `IdeleClassGroup`; ray class groups; FF places at infinity / adele ring; decomposition group ≃ local Galois group | each built in-repo under the namespace it would occupy in Mathlib. |

Archimedean local CFT is in-repo (operator decision), but local-cft's API shape forces: `def:arch-inv` must produce
`≃+ cyclicTarget (finrank K_v L_w)` exactly like `LocalField.inv`, and `inv_inf`/`inv_res` statements must match
`LocalField.inv_inf`/`inv_res`, so that `def:sum-local-inv` is written uniformly over `v : Place K` via a uniform
`IsGlobalField.Place.inv` that is `LocalField.inv` at finite `v` and `NumberField.InfinitePlace.inv` at infinite `v`.

---

## 5. `rem:lean-conventions` — decisions to fix up front (gcft-00 writes these into the blueprint)

1. **Universe.** `K : Type`; all fields `: Type`. Field-agnostic helper lemmas may be universe-polymorphic.
2. **Global fields.** Prop class `IsGlobalField K` with instances from `[NumberField K]` and from
   `[Fintype Fq] [Field Fq] [Algebra Fq K] [Algebra (RatFunc Fq) K] [FunctionField Fq K]`; nodes whose proofs differ are
   stated per case and glued by a case split at the `IsGlobalField` level; headline deliverables at `IsGlobalField` level.
3. **Galois group.** `G_K := Gal(SeparableClosure K/K)` with the Krull topology (FF are imperfect). Reuse local-cft's
   `SeparableClosure.*` layer API verbatim (stated for any `[Field K]`).
4. **Finite extensions.** `(L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]` with the global-field structure of
   `L` derived; towers via `IsScalarTower`; inside `Kˢᵉᵖ`, extensions are `IntermediateField K (SeparableClosure K)` with
   `SeparableClosure.fixedFieldAlgebra`.
5. **Places.** `IsGlobalField.Place K := Sum finite infinite`; NF finite = `HeightOneSpectrum (𝓞 K)` (never
   `NumberField.FinitePlace`, used only via `FinitePlace.equivHeightOneSpectrum` to reach Mathlib's product formula), NF
   infinite = `InfinitePlace K`; FF: finite = `HeightOneSpectrum (ringOfIntegers Fq K)`, infinite =
   `HeightOneSpectrum (ringOfIntegersAtInfinity Fq K)`; both FF parts are nonarchimedean and get the `adicCompletion`
   local-field instance. `Place.completion v : Type`. `S_∞ := range Sum.inr`.
6. **Idèle class group.** Reuse `NumberField.IdeleClassGroup (𝓞 K) K` for NF. FF: new `FunctionField.IdeleClassGroup Fq K`
   as `(restricted product over ALL places)ˣ ⧸ Kˣ`; never `NumberField.IdeleClassGroup (ringOfIntegers Fq K) K`.
   Uniform `IsGlobalField.IdeleClassGroup K` is an `abbrev` by cases. `C_K` multiplicative; `Additive` only inside `Rep`.
7. **`C_L` as a representation and the profinite module.** `NumberField.IdeleClassGroup.galRep K L : Rep ℤ Gal(L/K) :=
   Rep.ofMulDistribMulAction Gal(L/K) (IdeleClassGroup …)` after providing `MulDistribMulAction Gal(L/K) (IdeleClassGroup …)`
   from the action on `𝔸_L`. The profinite module `SeparableClosure.ideleClassRep K : Rep ℤ G_K` is the directed colimit
   `colim_{U ⊴ G_K open} Additive (IdeleClassGroup 𝓞F_U F_U)` along the injective transition maps (Mathlib's
   `Module.DirectLimit` over `(OpenNormalSubgroup G_K)ᵒᵈ`), `G_K` acting on the `U`-layer through
   `InfiniteGalois.normalAutEquivQuotient : G_K/U ≃* Gal(F_U/K)`. Discreteness and `C^U = C_{F_U}` are theorems. The layer
   bridge mirrors `SeparableClosure.layerCohH2UnitsIso` line by line.
8. **Local fields at places.** `IsNonarchimedeanLocalField (v.adicCompletion K)` is an in-repo instance; `L_w/K_v` carries
   `[Algebra K_v L_w] [ValuativeExtension K_v L_w] [FiniteDimensional K_v L_w]` so every `LocalField.*` statement applies
   unchanged. Archimedean completions via `NumberField.InfinitePlace.*` wrappers with the same statement shapes.
9. **Two `IsUnramified` vocabularies.** Global statements use Mathlib's ideal-theoretic `Algebra.IsUnramifiedAt (𝓞 K) w` /
   `Ideal.ramificationIdx`; local statements use local-cft's `LocalField.IsUnramified K_v L_w`; the bridge is
   `thm:isUnramified-compare` (one lemma). Infinite places: `NumberField.InfinitePlace.IsUnramified k w`.
10. **Normalisation of `inv`.** Serre/NSW: `inv_v = LocalField.inv` at finite places; at real places
    `inv_∞(fundamental class of ℂ/ℝ) = 1/2`; `inv_{L/K} := Σ_v inv_v`. Sign check: `artinMap(ι_v π_v) = Frob_v` at unramified
    `v` (thm:finite-artin-frobenius) against `LocalField.normResidueMulEquiv_unramified`.
11. **`FormationModule` layers.** Indexed by `OpenSubgroup G_K` pairs `V ≤ U` with `[((V:Subgroup G_K).subgroupOf U).Normal]`
    exactly as CFT_clean; `IsGlobalField.layerInv U V hVU` transports `IdeleClassGroup.inv (fixedField U) (fixedField V)`
    along the bridge and `SeparableClosure.layerIndex_eq_finrank`, with `thm:fixed-field-global` supplying the global-field
    instance (the analogue of local-cft's `isNonarchimedeanLocalField_of_finite` `haveI`s in `LocalField.layerInv`).
12. **Cohomology.** Finite-layer cohomology is `groupCohomology (IdeleClassGroup.galRep K L) n`; Tate groups are Mathlib's
    `tateCohomology`; Herbrand quotient and periodicity via CFT_clean with `[IsCyclic Gal(L/K)]`, `letI := IsCyclic.commGroup`,
    `chi0 σ hσ`/`span_chi0` (local-cft convention 7, verbatim). Shapiro via `groupCohomology.coindIso` / CFT_clean
    `TateCohomology.tateSh`. Profinite Tate groups are `ContinuousCohomology.tateProfinite`;
    `Br K := tateProfinite (SeparableClosure.unitsRep K) 2` (local-cft's definition applied to the global field).
13. **Reuse, never redefine.** Every Mathlib/CFT_clean/local-cft notion gets a `\leanok` node; wrappers
    (`IsGlobalField.IdeleClassGroup`, `Place.completion`, `Place.inv`) are thin `abbrev`s unfolding by `rfl`.
14. **Analytic chapter** isolated under `Analytic/`; no headline deliverable (a)–(d) depends on it.
15. **NSW citations.** Every node's blueprint statement and Lean docstring cite the NSW theorem/proposition number
    (Ch. VII–VIII) it formalises; deviations from NSW's formulation are stated explicitly in the node.
16. **Verification duty of gcft-00.** Every `\lean{}` name marked `\leanok` is `#check`ed against the pinned build
    (`lake env lean` scratch); names that do not resolve are corrected or re-classified NEW before the task completes.

---

## 6. Ambiguities handed to the blueprint author (resolve, record in `rem:lean-conventions`)

1. **FF adele ring with ∞.** Mathlib's `FiniteAdeleRing R K` is over `HeightOneSpectrum R` for one Dedekind `R`; the FF
   adele ring needs two rings or a single restricted product over all places. Recommendation: ONE `RestrictedProduct` over
   `Place K`, and prove `NumberField.AdeleRing (𝓞 K) K ≃ RestrictedProduct over Place K` for NF so both cases share lemmas.
2. **Cyclotomic API shape.** `IsCyclotomicExtension.Rat.*`/`autEquivPow` are stated for abstract `L`; `cyclotomicCharacter`
   needs an algebraically closed target — avoid it; prove `thm:cyclotomic-local-degrees` from `autEquivPow` +
   `inertiaDeg_eq`.
3. **`natCard_H2_dvd_of_cyclic_layers` for `C_L`.** Its cyclic-layer hypothesis needs `A^N` identified with `C_{L^N}`
   (thm:idele-class-invariants for the subextension) — a bridge lemma analogous to local-cft's
   `natCard_H2_quotientToInvariants_units_of_isCyclic`; fold into `thm:h2-idele-class-dvd` or make it a node.
4. **Full `J_L` vs `J_{L,S}`.** CFT_clean's `IsInduced` covers `J_{L,S}` factors, not the restricted product. The DAG
   routes through `S` deliberately; if the colimit-commutation lemma is hard, keep Ch4–7 on `J_{L,S}` (NSW does) and pass
   to `C_L` via `thm:idele-class-S-ses`.
5. **Hard node 6's ramified cyclotomic symbol** — see §3 item 6.
6. **`HasFiniteQuotients (FunctionField.ringOfIntegers Fq K)`** — check against Mathlib's available
   `IsNoetherian F[X] (ringOfIntegers)` (under separability) before relying on it.
7. **FF Chebotarev** — optional research node; not in NSW Ch. VII in this form.
