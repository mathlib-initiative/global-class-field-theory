# Upstream suggestions — Mathlib changes this repository wants

A running list of the changes to Mathlib that this repository wants: a missing lemma, a too-weak
statement, a defeq seam that a proper Mathlib API would close. One `### S<n> — <title>` entry per
suggestion, each with **Target** (Mathlib file / namespace), **Statement** (the precise Lean statement
wanted), **Not already in Mathlib** (what was searched, and why the closest existing result does not
do), **Retires here** (the debt sites, sorries or workarounds in this repository it would retire) and
**Status** (`proposed` → `drafted` → `PR #n` → `merged` / `rejected`). Curated by the swarm's reviewer;
a suggestion never becomes a Mathlib PR without the operator's go. (Changes wanted in `cft` or
`localClassFieldTheory` are dependency-change proposals and live under `upstream/<pkg>/` instead.)

Seeded 2026-11-21 at the review of `gcft-00-blueprint` from the blueprint's Mathlib-shaped NEW nodes. Every
entry below was probed by the reviewer with `#synth`/`#check` against the pinned Mathlib `6c9a0a07` (+ local-cft
`3a963635f`) in a `lake env lean` scratch; "Retires here" names the blueprint node / Lean name the scaffold
(gcft-01) will lay down, since no Lean exists yet.

## Index

| id | title | target | retires here | status |
|---|---|---|---|---|
| S1 | `Ring.HasFiniteQuotients 𝔽_q[X]` and for function-field rings of integers | `RingTheory/Ideal/Quotient/HasFiniteQuotients`, `NumberTheory/FunctionField` | `thm:polynomial-finite-quotients`, `thm:function-field-finite-quotients` | proposed (both halves proved: polynomial at gcft-101, ring of integers at gcft-102 → `TechDebt.md` M2; PR-ready as one PR, no new import) |
| S2 | Finite residue field of `v.adicCompletionIntegers K` under `HasFiniteQuotients R` | `RingTheory/DedekindDomain/AdicValuation/Completion` | `thm:adic-residue-finite` | drafted (in-repo, gcft-111) |
| S3 | `CompactSpace (v.adicCompletionIntegers K)`, `LocallyCompactSpace (v.adicCompletion K)` | same | `thm:adic-locally-compact` | drafted (in-repo, gcft-112) |
| S4 | `IsNonarchimedeanLocalField (v.adicCompletion K)` (the gateway instance) | same (or `Topology/Algebra/Valued/LocalField`) | `thm:adic-is-local-field` | proposed (proved axiom-clean in the local-cft dependency change `upstream/local-cft/0001-adic-completion-local-field`, gcft-113, which carries S2 + S3 along; the in-repo declaration stays sorried until the pin bump) |
| S5 | `LocallyCompactSpace (FiniteAdeleRing R K)` / `(NumberField.AdeleRing (𝓞 K) K)` | `RingTheory/DedekindDomain/FiniteAdeleRing`, `NumberTheory/NumberField/AdeleRing` | `thm:finite-adele-locally-compact` (sorry-free since gcft-118, in its all-places form) | proposed (the all-places form `IsGlobalField.AdeleRing.instLocallyCompactSpace` proved axiom-clean at gcft-118; both Mathlib forms proof-ready on top of S3 — worker probe, see the S5 section; ships with or after S3); graduated to `TechDebt.md` Part IV **M31** at the gcft-118 review, the worker's probe re-run there (numbered M28 at that review; M30 since the gcft-118 worker's merge with `main` @ `908975e`, 2026-11-22, where gcft-224 and gcft-282 had meanwhile taken M28 and M29; **M31** since the second review's merge with `main` @ `52d07e1`, where gcft-123 had taken M30)) |
| S6 | `K` discrete and `𝔸_K / K` compact; strong approximation `𝔸_K^f = K + ∏_v 𝒪_v` for the finite adèles of a Dedekind domain (with `R` dense in `𝒪_v`, a common denominator, and the compactness of `∏_v 𝒪_v`); `𝓞 K` cocompact in `K_∞`; `‖x‖ = v x` in `v.Completion`; and the idèle corollaries: `Kˣ` discrete and closed in `J_K`, `C_K` Hausdorff, with `T2Space` for the (finite, infinite) adèles (proofs ready) | `NumberTheory/NumberField/AdeleRing`, `RingTheory/DedekindDomain/FiniteAdeleRing`, `NumberTheory/NumberField/InfiniteAdeleRing`, `Analysis/Normed/Field/WithAbs` | `thm:adele-discrete-cocompact` (sorry-free since gcft-120); `thm:idele-topology` (sorry-free since gcft-121) | proposed (proved axiom-clean at gcft-120, the idèle corollaries at gcft-121; the Dedekind and number-field inputs Mathlib-shaped in `Foundations/StrongApproximation.lean`, see the S6 section); graduated to `TechDebt.md` Part IV **M36** at the gcft-120 review (2026-11-22), the worker's not-in-Mathlib probes re-run there |
| S7 | `IsEmpty (NumberField.InfinitePlace K)` in positive characteristic | `NumberTheory/NumberField/InfinitePlace/Basic` | `thm:infinite-place-global` | proposed (proved at gcft-107 → `TechDebt.md` M3, PR-ready with no new import) |
| S8 | The `S`-unit theorem (`Set.unit K` f.g. of rank `#S − 1`), declared TODO in Mathlib's `SInteger.lean`; the Dedekind lemma "a height-one prime is the radical of a principal ideal when the class group is finite"; the log-lattice form (the `S`-unit analogue of `NumberField.Units.unitLattice`) | `NumberTheory/NumberField/Units/…` / `RingTheory/DedekindDomain/SInteger` | `thm:s-unit-theorem` (sorry-free since gcft-131); `thm:s-units-log-lattice` (the log-lattice form, sorry-free since gcft-207) | proposed (the log-lattice form `IsGlobalField.isZLattice_sUnitsLogLattice` proved at gcft-207, axiom-clean, see the S8 section; both halves proved: function fields at gcft-130, ingredients S39; number fields, the Dedekind lemma `HeightOneSpectrum.exists_ne_zero_forall_mem_iff_eq` and the `IsGlobalField` assembly at gcft-131, 2026-11-22; proofs ready, axiom-clean; → `TechDebt.md` M32 (M31 on the branch; renumbered at the reviewer's second merge with `main` @ `d9cae2e`, where gcft-118 had taken M31)) |
| S9 | Non-cyclic Kummer theory (`K(Δ^{1/n})`, the Kummer pairing, `[L:K] = [Δ:Kˣⁿ]`) | `FieldTheory/KummerExtension` | `def:kummer-pairing`, `thm:kummer-galois-abelian`, `thm:kummer-correspondence` | proposed (all three nodes proved here, gcft-221–225: hard node 4 closed; one PR together with local-cft's M10, see **Coordinate with**) |
| S10 | Extensions of adic completions `K_v → L_w` (`Algebra`, `FiniteDimensional`, `ValuativeExtension`, `[L_w:K_v] = e f`, `∑_{w∣v} [L_w:K_v] = [L:K]`) | `RingTheory/DedekindDomain/AdicValuation/Ramification` | `def:local-extension` (sorry-free since gcft-144), `thm:local-degree` (sorry-free since gcft-145) | proposed (Dedekind-form `FiniteDimensional`/`ValuativeExtension` drafted sorry-free, gcft-143; specialisation to places of fields sorry-free, gcft-144; `[L_w:K_v] = e f` in the Dedekind form and the sum formula sorry-free, gcft-145) |
| S11 | Decomposition group `≃*` local Galois group `Gal(L_w/K_v)`; the base change of a finite Galois extension is Galois (`IsGalois.of_adjoin_range_eq_top`; proof ready) | `NumberTheory/RamificationInertia/HilbertTheory` (+ completions); infinite places: `NumberTheory/NumberField/Completion/Ramification`, `Analysis/Normed/Field/WithAbs`; base change: `FieldTheory/Galois/Basic` (next to `IsGalois.sup_right`) | `thm:decomposition-equiv-local-galois` (sorry-free since gcft-148), `thm:arch-galois` (sorry-free since gcft-152), `thm:decomposition-card` (sorry-free since gcft-147), `thm:frobenius-compare` (sorry-free since gcft-150) | proposed (infinite-place half proved at gcft-152, with the generic `AbsoluteValue.Completion.congr` → `TechDebt.md` M15, PR-ready — both import-minimal probes re-run by the reviewer, 2026-11-22; finite-place count `#G_w = [L_w : K_v]` proved at gcft-147; finite isomorphism proved at gcft-148, axiom-clean, its Galois step Mathlib-shaped: the generic `IsGalois.of_adjoin_range_eq_top` (compiles over `Mathlib.FieldTheory.Galois.Basic` alone, `exact?` under `import Mathlib` finds nothing — worker probes, both re-run by the reviewer 2026-11-23 → `TechDebt.md` **M46**, PR-ready) and its Dedekind form `HeightOneSpectrum.adicCompletion.isGalois_of_liesOver` (ships with S10); Frobenius comparison proved at gcft-150, axiom-clean, on the intrinsic places (rides with S14; PR drops the unused `_h` of `isArithFrobAt_frobenius`)) |
| S12 | Galois action on adèles, idèles and idèle classes; its generic ingredients: a ring isomorphism carrying one valuation to another is uniformly continuous for them (`WithVal.uniformContinuous_congr`) and extends to the adic completions (`HeightOneSpectrum.adicCompletion.congr`, valuation-preserving), Galois translates of valuation subrings / infinite places (proofs ready) | `NumberTheory/NumberField/AdeleRing`; `Topology/Algebra/Valued/WithVal`, `RingTheory/DedekindDomain/AdicValuation/Completion`, `RingTheory/Valuation/ValuationSubring`, `NumberTheory/NumberField/InfinitePlace/Ramification`, `Analysis/Normed/Field/WithAbs` (with S11) | `def:idele-galois-action` (sorry-free and `\leanok` since gcft-163: the adèle half `AdeleRing.galAction` + pin at gcft-162, the `C_L` half `IdeleClassGroup.instMulDistribMulAction` at gcft-163), `thm:idele-galois-action-continuous` (sorry-free and `\leanok` since gcft-164); `thm:idele-invariants` (`J_L^G = J_K`, sorry-free and `\leanok` since gcft-165); `def:adele-map` (functoriality in the field, sorry-free since gcft-161); `def:idele-class-ses` (the idèle class sequence, sorry-free since gcft-166); `def:local-factor-rep` (the local factors `J_L(v)`, `U_L(v)`, sorry-free and `\leanok` since gcft-168); `def:s-idele-rep` (the `S`-idèles `J_{L,S}` of an extension, sorry-free and `\leanok` since gcft-172); the equivariance half of `thm:s-units-log-lattice` (`|σ x|_{σ v} = |x|_v`, `sUnitsLogEmbedding_smul`, sorry-free since gcft-206); `thm:local-factor-induced` (the coinduction isomorphisms `localFactorRepIsoCoind`, `localUnitsRepIsoCoind`, sorry-free and `\leanok` since gcft-169); `thm:idele-class-S-ses` (the `S`-unit sequence `0 → L_Sˣ → J_{L,S} → C_L → 0`, sorry-free and `\leanok` since gcft-204); `thm:idele-class-invariants` (`C_L^G = C_K`, sorry-free and `\leanok` since gcft-167); `thm:idele-class-base-change` (base change and the corestriction in degree `0`, sorry-free and `\leanok` since gcft-240); `thm:idele-class-quotient-invariants` (the bridge `C_L^N = C_{L^N}` and the equivariance of the transition maps along compatible automorphisms, sorry-free and `\leanok` since gcft-251); `def:idele-class-transition` (the transition maps `C_K → C_L`: injective for every finite `L / K`, functorial, equivariant, and the change-of-layer map `galoisMap`; sorry-free and `\leanok` since gcft-291); `def:idele-class-rep` (the idèle class module `C = lim→ C_{F_U}` of `Kˢᵉᵖ` as `Rep ℤ G_K`; sorry-free and `\leanok` since gcft-292); `thm:idele-class-rep-discrete` (`C` is a discrete `G_K`-module; sorry-free and `\leanok` since gcft-293); `thm:idele-class-rep-invariants` (`C^{G_K} = C_K`, `C^U = C_{F_U}`; sorry-free and `\leanok` since gcft-294) | proposed (functoriality half proved at gcft-161; adèle half of the action proved at gcft-162, axiom-clean; the generic ingredients PR-ready → `TechDebt.md` M40 (M38 at the gcft-162 review; M39 at the gcft-162 worker's merge with `main` @ `01db45a`, where gcft-149 had taken M38; renumbered M40 at the second gcft-162 review's merge with `main` @ `e5f6962`, where gcft-124 had taken M39), import-minimal probes by the gcft-162 worker, re-run by the reviewer 2026-11-23, see the S12 section; the `C_L` half proved at gcft-163, axiom-clean; continuity and stability of `Lˣ` proved at gcft-164, axiom-clean; equivariance of the normalised absolute values proved at gcft-206, axiom-clean, with the Mathlib-shaped `NumberField.InfinitePlace.mult_smul` and `nnNorm_algebraMap_completion_of_smul_eq` → `TechDebt.md` M45, probe re-run by the reviewer 2026-11-23; the idèle class sequence proved at gcft-166, axiom-clean; the invariants `J_L^G = J_K` proved at gcft-165, axiom-clean; the local factors coinduced at gcft-169, axiom-clean, with the Mathlib-shaped `HeightOneSpectrum.mem_integer_adicCompletion_iff` (Mathlib-only proof compiled by the worker over `AdicValuation/Completion` + `Valued/ValuativeRel`, re-run by the reviewer 2026-11-23 → `TechDebt.md` **M47**), see the S12 section; the `S`-unit sequence proved at gcft-204, axiom-clean; the invariants `C_L^G = C_K` proved at gcft-167, axiom-clean, in-repo vocabulary only; base change and the corestriction in degree `0` proved at gcft-240, axiom-clean, with the two Mathlib-shaped lemmas filed as S58; the invariants under a normal subgroup and the equivariance of the transition maps along compatible automorphisms proved at gcft-251, axiom-clean, in-repo vocabulary only; the transition maps proved at gcft-291, axiom-clean, with the Mathlib-shaped `Algebra.mem_range_algebraMap_of_span_eq_top` filed as S59; the idèle class module of `Kˢᵉᵖ` proved at gcft-292, axiom-clean, in-repo vocabulary only; its discreteness proved at gcft-293, axiom-clean, in-repo vocabulary only; its invariants proved at gcft-294, axiom-clean, with the Mathlib-shaped `Module.DirectLimit.of_injective` filed as S63; the norm of the `Gal(L/K)`-module `C_L` as `N_{L/K}` followed by `C_K → C_L` and `#Ĥ⁰(G, C_L) = [C_K : N_{L/K} C_L]` proved at gcft-210, axiom-clean, in-repo vocabulary only (the base-change node moved, verbatim, to `IdeleCohomology/BaseChange.lean`)) |
| S13 | Moduli and ray class groups | new `NumberTheory/NumberField/RayClassGroup` | `def:modulus`, `def:ray-class-group` (sorry-free since gcft-331), `thm:ray-class-group-finite` (sorry-free since gcft-332) | proposed (whole file proved here → `TechDebt.md` M11; PR = move, after M10) |
| S14 | Function-field places at infinity | `NumberTheory/FunctionField` | `def:ff-infinite-places`, `thm:ff-places-partition` | proposed (definition half proved at gcft-108 → `TechDebt.md` M4, PR-ready; partition half proved at gcft-109 → `TechDebt.md` M16 (M14 at the gcft-109 review; renumbered at the gcft-109 worker's merge with `main` @ `fad94cd`, where M14/M15 are gcft-221's/gcft-152's), PR form restated there on `{A : ValuationSubring K // IsDiscreteValuationRing A}`; order M8 (c) → M4 → M16) |
| S15 | `K⟮α⟯ = ⊥ ↔ a ∈ Kˣⁿ` for `αⁿ = a` (triviality half of the Kummer criterion; proved in `upstream/local-cft/0002`) | `FieldTheory/KummerExtension` (+ `RingTheory/Valuation/ValuationSubring` glue) | `thm:kummer-unramified-criterion` (`LocalField.finrank_kummer_eq_one_iff` at the pin bump) → `TechDebt.md` M5 | proposed |
| S16 | `Gal(ℂ/ℝ) = ⟨conj⟩` has order 2 (`Complex.mem_zpowers_conjAe`, `Complex.natCard_algEquivReal`, `Complex.algEquivReal_eq_one_or_conjAe`, `Complex.conjAe_ne_one`, `IsCyclic` instance; proofs ready) | `LinearAlgebra/Complex/Module` | `def:arch-units-rep` (proved here; PR = move) | proposed |
| S17 | `FractionalIdeal.count` of a principal fractional ideal `spanSingleton (algebraMap x)` | `RingTheory/DedekindDomain/Factorization` (next to `count_coeIdeal`) | the inline `key` of `Modulus.map_raySubgroup_le_idealsCoprime` (retired at gcft-332); gcft-332's kernel computation | proposed (drafted sorry-free at gcft-332, with two companion Dedekind lemmas → `TechDebt.md` M10; PR-ready) |
| S18 | Units of a restricted product: `RestrictedProduct.unitsEquiv` is a homeomorphism (`continuous_unitsEquiv`, `continuous_unitsEquiv_symm`; proofs ready) | `Topology/Algebra/RestrictedProduct/TopologicalSpace` (+ `RestrictedProduct/Units`) | `thm:idele-topology` half (a), `IdeleGroup.homeomorphRestrictedProduct` (proved here, gcft-119; PR = move) | proposed (proved at gcft-119 → `TechDebt.md` M7; PR = verbatim move + the bundled `≃ₜ*`) |
| S19 | Equivalent surjective `ℤᵐ⁰`-valued valuations are equal; `adicCompletion` at `v` ≃ at the localisation `R_v`; conversely a valuation subring `A ≠ K` containing `R` is `R_v` (gcft-109) | `RingTheory/Valuation/Discrete/Basic`, `RingTheory/DedekindDomain/AdicValuation/Completion`, `…/AdicValuation/Valuation`, `RingTheory/Valuation/LocalSubring` | `thm:height-one-to-finite-place` (proved here) | proposed (proved at gcft-106 → `TechDebt.md` M8; the valuation lemma PR-ready, the comparison to be restated in Mathlib vocabulary; S15 on the gcft-106 branch, S16 at its second review, S19 since the gcft-106 worker's second merge with `main`, which had meanwhile taken S15–S18 for gcft-226, gcft-191, gcft-331 and gcft-119) |
| S20 | Restriction and Galois translates of discrete valuation subrings are discrete valuation rings | `RingTheory/Valuation/Discrete/IsDiscreteValuationRing`, `RingTheory/Valuation/ValuationSubring` | `def:place-action` (sorry-free, gcft-141) | proposed (→ `TechDebt.md` M9; S15 on the gcft-141 branch, S16 at its first merge with `main`, S20 since its second, `main` having meanwhile taken S16–S19 for gcft-191, gcft-331, gcft-119 and gcft-106) |
| S21 | A separating transcendental in transcendence degree one over a perfect field (`trdeg k K = 1`, `k` perfect, `K/k` f.g. ⇒ `∃ x`, `K/k⟮x⟯` finite separable) | `FieldTheory/SeparablyGenerated` | nothing sorried; shortens `IsGlobalField.exists_isSeparable_functionField` (`thm:ff-separating-transcendental`, proved at gcft-104) | proposed (low priority; S17 at the gcft-104 review, S18 at its reviewer merge with `main` @ `e1955d5`, S20 since the gcft-104 worker's merge with `main` @ `7e450d0`, which had meanwhile taken S18 and S19 for gcft-119 and gcft-106; **S21** since the gcft-104 second review's merge with `main` @ `1affa23`, where gcft-141 had taken S20) |
| S22 | `IsGalois ℝ ℂ` as an instance; `(Lˣ)^H = (L^H)ˣ` for `H ≤ Gal(L/K)` (local-cft's `IsGalois.mem_unitsInvariants_iff`, already in its `UPSTREAM.md`) | `RingTheory/Complex` (+ `FieldTheory/Galois/Basic`), `RepresentationTheory/Homological/GroupCohomology/Hilbert90` | nothing sorried; shrinks `Complex.mem_invariants_ofAlgebraAutOnUnits_iff` and `Complex.coe_toMul_norm_ofAlgebraAutOnUnits` (`thm:arch-tate-cohomology`, proved at gcft-192) to one-liners and pre-pays `thm:arch-herbrand` / `thm:arch-norm-index` → `TechDebt.md` M12 | proposed |
| S23 | A valuation subring `A ≠ K` containing a Dedekind domain `R` is a localisation `R_v`; every valuation subring of `K` contains `𝓞 K` | `RingTheory/DedekindDomain/AdicValuation/Valuation` (next to `valuationSubringAtPrime_eq_valuationSubring`), `NumberTheory/NumberField/Basic` | `thm:nf-places` (proved here, gcft-110) | proposed (→ `TechDebt.md` M13; proved at gcft-110; PR = verbatim move, the Dedekind lemma with no new import — both import-minimal probes and the `exact?` gap re-run by the reviewer, 2026-11-22) |
| S24 | Integral representations conjugate over `ℝ` are isogenous over `ℤ` (an integral intertwiner of nonzero determinant) | `RepresentationTheory/Intertwining` or `LinearAlgebra/Matrix/…` | the matrix half of `def:lattice-herbrand` (CFT_clean proposal `upstream/cft/0004-herbrand-lattice`, private helper `exists_int_intertwiner`) | proposed |
| S25 | Homology preserves exact limits (dual of `HomologyFunctorAccessible`) + closure of `preservesLimitsOfShape K` under limits | `Algebra/Homology/…`, `Abelian/GrothendieckCategory/HomologyFunctorAccessible`, `ObjectProperty/FunctorCategory/PreservesLimits` | the staged file `CFT/Algebra/Homology/HomologyFunctorLimits.lean` of `upstream/cft/0001-tate-cohomology-pi` (input of `thm:tate-cohomology-pi`) | proposed (staged in the CFT_clean proposal; PR to be opened from CFT_clean) |
| S26 | Automorphism groups and Galois cohomology of units transported along compatible ring isomorphisms (`AlgEquiv.autCongrOfRingEquiv`, `groupCohomology.galoisUnitsIso`; proofs ready) | `Algebra/Algebra/Equiv` (next to `AlgEquiv.autCongr`), `RepresentationTheory/Homological/GroupCohomology/Functoriality` (next to `groupCohomology.mapIso`) | nothing sorried; the transport step of `NumberField.InfinitePlace.inv` (`def:arch-inv`, proved at gcft-193; PR = move) | proposed (→ `TechDebt.md` M17; both import-minimal probes and the not-in-Mathlib greps re-run by the reviewer, 2026-11-22) |
| S27 | The automorphism `t ↦ t⁻¹` of `F(t)` (`RatFunc.invert`); the residue field of `R_v` is `R ⧸ v`; `x ∈ R_v` for almost all `v` | `FieldTheory/RatFunc/AsPolynomial`, `RingTheory/DedekindDomain/FiniteAdeleRing` (or `…/AdicValuation/Valuation`) | `thm:global-valuation-subring-dvr` (sorry-free since gcft-114) | proposed (→ `TechDebt.md` M18; proved at gcft-114; both import-minimal probes and the not-in-Mathlib greps re-run by the reviewer, 2026-11-22 — no new import for the `RatFunc` part and the support lemma) |
| S28 | Tate cohomology of a finite group preserves filtered colimits | `RepresentationTheory/Homological/TateCohomology` | `thm:tate-cohomology-colimit` (via CFT_clean proposal `upstream/cft/0002`) | proposed |
| S29 | Places over a place: valuation subrings over `A` are localisations of the integral closure of `A`; restriction is injective in purely inseparable extensions (Frobenius); finitely many infinite places over a place | `RingTheory/DedekindDomain/AdicValuation/Valuation`, `RingTheory/Valuation/ValuationSubring`, `FieldTheory/PurelyInseparable/Exponent`, `NumberTheory/NumberField/InfinitePlace/Ramification` | `thm:place-action-transitive` (`Place.exists_smul_eq_of_comap_eq`, `Place.finite_comap_eq`, proved at gcft-142; `Place.exists_comap_eq`, proved at its revision; `\leanok`) | proposed (→ `TechDebt.md` M19, numbered M15 at the gcft-142 review and M17 at the gcft-142 worker's merge with `main` @ `bbbf90d`; S25 until the worker's merge with `main` @ `e95bb0f`, where gcft-173, gcft-193 and gcft-114 had meanwhile taken S25–S27 (gcft-193 and gcft-114 also M17 and M18); S28 until the reviewer's merge with `main` @ `a8005ae` at the gcft-142 approval review, where gcft-175 had meanwhile taken S28 — the gcft-142 ledger entries, task notes and the module docstring of `Galois/PlacesOver.lean`, kept verbatim, still say S28 and mean this row; proved here, gcft-142; name grep and `exact?` probes re-run by the reviewer 2026-11-22 — genuine gaps; the Dedekind half ships after S23 / M13, the Frobenius and infinite-place halves are independent) |
| S30 | Reindexing a restricted product: `RestrictedProduct.congr` along `ι ≃ ι'` with compatible factor isomorphisms (as `≃ₜ+*`), and the splitting `Πʳ (i : ι ⊕ κ) ≃ₜ+* Πʳ ι × Πʳ κ` (`∏ κ` for `κ` finite) | `Topology/Algebra/RestrictedProduct/Basic` (+ `TopologicalSpace`) | the by-hand reindexing `NumberField.AdeleRing.toIsGlobalFieldAdeleRing` + `continuous_toIsGlobalFieldAdeleRing` (~60 lines of `thm:nf-adele-ring-equiv`, proved at gcft-116) and the same construction gcft-117 (`def:ff-adele-ring`) is about to repeat | proposed (filed by the reviewer at the gcft-116 review, 2026-11-22) |
| S31 | The trivial open normal subgroup of a discrete group (`Bot`/`OrderBot (OpenNormalSubgroup G)` under `[DiscreteTopology G]`, `@[to_additive]`); `IsAlgClosure ℝ ℂ`; `FiniteDimensional ℝ (SeparableClosure ℝ)` (proofs ready) | `Topology/Algebra/OpenSubgroup` (next to the `OpenNormalSubgroup` lattice), `Analysis/Complex/Polynomial/Basic` (next to `Complex.isAlgClosed`) | nothing sorried; the terminal layer of `Real.brauerAddEquiv`, `Complex.isZero_tateProfinite_unitsRep_two` (`thm:arch-brauer`, proved at gcft-194; PR = move) | proposed (→ `TechDebt.md` M20; numbered S30 on the branch and S31 at the reviewer's merge with `main` @ `5557f05`, where gcft-116 had taken S30; proved at gcft-194; both import-minimal probes, the not-in-Mathlib greps and `#synth IsAlgClosure ℝ ℂ` under `import Mathlib` re-run by the reviewer, 2026-11-22 — genuine gaps) |
| S32 | Membership in the unit group of a valuation subring: `x ∈ A.unitGroup ↔ ↑x ∈ A ∧ ↑x⁻¹ ∈ A` (`ValuationSubring.mem_unitGroup_iff_mem_and_inv_mem`; proof ready) | `RingTheory/Valuation/ValuationSubring` (next to `mem_unitGroup_iff`) | nothing sorried; the one Mathlib-shaped step of `IsGlobalField.mem_sUnits`, hence of `IsGlobalField.IdeleGroup.unitEmbedding_mem_sIdeles_iff` (`def:s-units`, proved at gcft-129; PR = move) | proposed (→ `TechDebt.md` M21; S28 on the branch, S31 at the worker's merge with `main` @ `5557f05`, **S32** since the reviewer's merge with `main` @ `d21ac13` at the gcft-129 approval review, where gcft-194 had meanwhile taken S31 — the gcft-129 task notes and the two `S31` tokens in the docstrings of `Foundations/SIdeles.lean`, kept verbatim, mean this row; the two docstring tokens were updated to S32 by gcft-132) |
| S33 | Higher unit groups `U^{(γ)} = {u ∈ Kˣ : v(u) = 1, v(u − 1) ≤ γ}` of a valued field as a `Subgroup Kˣ` (generalising `ValuationSubring.principalUnitGroup`), filtered in `γ`, open when `[Valued K Γ₀]` | `RingTheory/Valuation/ValuationSubring` (algebra), `Topology/Algebra/Valued/ValuationTopology` (openness) | nothing sorried; the three subgroup obligations of `NumberField.Modulus.congruenceSubgroup` (`def:congruence-subgroup`, proved at gcft-333 by hand) and `U_v^{(n)}` by name for `thm:idele-class-ray-class`, `def:conductor`, `thm:conductor-ramified` | proposed (filed by the reviewer at the gcft-333 review; local-cft's `LocalField.higherUnitGroup` is the local-field `ℕ`-indexed specialisation, listed in its `UPSTREAM.md`) |
| S34 | Weak approximation for finite and infinite places: the `v`-adic absolute value `HeightOneSpectrum.adicAbv` is nontrivial, is `≤ 1` exactly on the `v`-integers and makes `K → K_v` continuous; `K` is dense in `AbsoluteValue.Completion`; an archimedean place is inequivalent to a nonarchimedean absolute value | `RingTheory/DedekindDomain/AdicValuation/Valuation` (+ `…/Completion` with `Analysis/Normed/Field/WithAbs` for the continuity lemma), `Analysis/Normed/Field/WithAbs`, `NumberTheory/NumberField/InfinitePlace/Basic` | `thm:weak-approximation` (sorry-free since gcft-126) | proposed (→ `TechDebt.md` M22, numbered at the gcft-126 review on the merged tree; S28 on the branch, S31 and S32 at the worker's merges with `main` @ `5557f05` and @ `d21ac13`, S33 at the reviewer's first merge with `main` @ `b04818c` at the gcft-126 approval review, where gcft-129 had meanwhile taken S32, **S34** since the reviewer's second merge there, with `main` @ `9e1c1d8`, where gcft-333 had meanwhile taken S33 — the gcft-126 task notes, kept verbatim, say S32 and mean this row; proved at gcft-126; the four import-minimal probes and the not-in-Mathlib greps re-run by the reviewer, 2026-11-22 — genuine gaps) |
| S35 | A discrete valuation ring with finite residue field has finite quotients (`Ring.HasFiniteQuotients.of_isDiscreteValuationRing`; proof ready) | `RingTheory/Ideal/Quotient/HasFiniteQuotients/Basic` (or a new `…/HasFiniteQuotients/DiscreteValuationRing`) | `thm:finite-place-local-field` (`IsGlobalField.FinitePlace.instHasFiniteQuotients`, proved at gcft-115; PR = move) | proposed (filed by the gcft-115 worker, 2026-11-22; S32 on the branch, S34 at the worker's merge with `main` @ `9e1c1d8`, where gcft-129 and gcft-333 had taken S32 and S33, **S35** since the reviewer's merge with `main` @ `b5cda3d` at the gcft-115 approval review, where gcft-126 had meanwhile taken S34 — the gcft-115 task notes and the one `S34` token in the module docstring of `Foundations/LocalFieldAtPlace.lean`, kept verbatim, mean this row; import-minimal probe and the not-in-Mathlib greps / `exact?` under `import Mathlib` run by the worker) |
| S36 | Maps into a restricted product through a principal factor (`RestrictedProduct.continuous_rng_of_le_principal`); a function field has finitely many places over `∞` | `Topology/Algebra/RestrictedProduct/TopologicalSpace`; `NumberTheory/FunctionField` (with S14) | `def:ff-adele-ring` (sorry-free since gcft-117) | proposed (→ `TechDebt.md` M24 (M20 at the gcft-117 review, M22 after the gcft-117 worker's merge with `main` @ `9e1c1d8`, where gcft-194 and gcft-129 had meanwhile taken M20 and M21, M23 after the reviewer's merge with `main` @ `b5cda3d`, where gcft-126 had taken M22, M24 since the reviewer's second merge with `main` @ `4c9ca72`, where gcft-115 had taken M23); proved at gcft-117; S29 on the branch, S30 from the worker's merge with `main` @ `a8f934f`, S34 from its merge with `main` @ `9e1c1d8`, where gcft-116, gcft-194, gcft-129 and gcft-333 had meanwhile taken S30–S33, S35 from the reviewer's merge with `main` @ `b5cda3d` at the gcft-117 second review (2026-11-22), where gcft-126 had meanwhile taken S34 and M22, and **S36** since the reviewer's second merge at that review, with `main` @ `4c9ca72`, where gcft-115 had meanwhile taken S35 and M23 — the gcft-117 task notes and `TechDebt.md` entries, kept verbatim, say S30 / M20, S34 / M22 or S35 / M23 and mean this row and M24; both import-minimal probes and the `exact?` gap run by the worker and re-run by the reviewer, 2026-11-22 — (a) a genuine gap, (b) needs M4's Dedekind instance of the integral closure in the scratch and ships with S14; nearest Mathlib facts for (b): `HeightOneSpectrum.equivPrimesOver` + `IsDedekindDomain.primesOver_finite`, fibre over one prime only; S30 is the Mathlib-level generalisation of the construction this row serves) |
| S37 | Groups of order at most two (two non-identity elements coincide, commutative, subgroups `⊥`/`⊤`); `H ≃* Hᵃᵇ` for an `IsMulCommutative` group; `N_{ℂ/ℝ}(ℂˣ) = ℝ_{>0}` (index `2`); `L_w / K_v` finite Galois at every infinite place `w ∣ v` of any `L / K` (proofs ready) | `GroupTheory/SpecificGroups/Cyclic/Subgroup` (next to `Subgroup.eq_bot_or_eq_top_of_prime_card`), `GroupTheory/Abelianization/Defs` (next to `equivOfComm`), `Analysis/Complex/…` (needs `Real.sqrt`), `NumberTheory/NumberField/Completion/Ramification` | nothing sorried; helpers of `NumberField.InfinitePlace.normResidueMulEquiv` and `Real.index_range_norm_complex` (`thm:arch-norm-index`, proved at gcft-196; PR = move) | proposed (→ `TechDebt.md` M25 — M21 at the gcft-196 review, M23 at the worker's merge with `main` @ `b5cda3d` (gcft-129 and gcft-126 had taken M21 and M22), M25 since its merge with `main` @ `c08e4ff`, where gcft-115 and gcft-117 had taken M23 and M24; S29 on the branch, S30 at the worker's merge with `main` @ `a8f934f`, S31 at the reviewer's merge with `main` @ `5557f05` where gcft-116 had taken S30, S32 at the gcft-196 review's verdict (`main` @ `d21ac13`, where gcft-194 took S31), S35 at the worker's merge with `main` @ `b5cda3d`, where gcft-129, gcft-333 and gcft-126 had taken S32–S34, **S37** since its merge with `main` @ `c08e4ff`, where gcft-115 and gcft-117 had taken S35 and S36 — the gcft-196 task notes and the entries written before say S30/S31/S32/S35 and mean this row; all nine statements proved at gcft-196; the three import-minimal probes and the not-in-Mathlib greps re-run by the reviewer, 2026-11-22) |
| S38 | The order of a principal fractional ideal is the `v`-adic order of its generator (`FractionalIdeal.count_spanSingleton_eq_neg_log_valuation`); a finite class group dies away from finitely many primes: every divisor is principal outside a finite set of primes (`ClassGroup.exists_finite_forall_exists_valuation_eq`; proofs ready) | `RingTheory/DedekindDomain/Factorization` (next to `count_coeIdeal` and `ClassGroup.exists_mk0_eq_and_isCoprime`; needs the new import `RingTheory/DedekindDomain/AdicValuation/Valuation`) | nothing sorried; the Dedekind-domain half of `IsGlobalField.IdeleGroup.exists_finset_mul_sIdeles_eq_top` (`thm:idele-class-finite-index-S`, proved at gcft-132; PR = move) | proposed (→ `TechDebt.md` M26, numbered at the gcft-132 review; filed by the gcft-132 worker, 2026-11-22; numbered S33 on the branch, S37 at the worker's merge with `main` @ `061bbb7`, where gcft-333, gcft-126, gcft-115 and gcft-117 had meanwhile taken S33–S36, **S38** since the reviewer's merge with `main` @ `5a5fbf8` at the gcft-132 approval review, where gcft-196 had meanwhile taken S37 and M25 — the gcft-132 task notes and the three `S37` tokens in the docstrings of `Foundations/SIdeles.lean` (module docstring, `count_spanSingleton_eq_neg_log_valuation`, `exists_finite_forall_exists_valuation_eq`), kept verbatim, mean this row; the import-minimal probe and the not-in-Mathlib greps re-run by the reviewer, 2026-11-22 — genuine gaps) |
| S39 | Separating transcendentals and the finiteness inputs of the function-field `S`-unit theorem: a finite `K / F` with `K = F(Kᵖ)` is separable; `K = Kᵖ(t) ⇒ K = Kᵖ(g)` for `g ∉ Kᵖ`; the expansion of `f ∈ F(t)` at `∞`; the constants and `K / (R + R_∞)` (the genus) of a function field are finite; a function with a single pole | `FieldTheory/PurelyInseparable/PerfectClosure`, `FieldTheory/RatFunc/Valuation`, `NumberTheory/FunctionField` (with S14), `RingTheory/DedekindDomain/SInteger` (with S8) | `thm:ff-units` (proved here, gcft-130) | proposed (→ `TechDebt.md` M27, numbered at the gcft-130 review; filed by the gcft-130 worker, 2026-11-22; proofs ready, axiom-clean; numbered S37 on the branch, S38 after the worker's merge with `main` @ `5a5fbf8` (gcft-196 took S37), **S39** after its merge with `main` @ `6d6d9f0` (gcft-132 took S38) — the three "S39" tokens in the `Foundations/SUnits.lean` docstrings are correct at this numbering; the not-in-Mathlib greps re-run by the reviewer at `6c9a0a07`, 2026-11-22 — genuine gaps, see the S39 section) |
| S40 | Characters into `μ_n`: `#Hom(G, μ_n) = #G` for `G` finite abelian of exponent dividing `n`; a nondegenerate pairing into `μ_n` is perfect; `G ⧸ N` has exponent dividing `n` when every `gⁿ ∈ N` | `GroupTheory/FiniteAbelian/Duality`, `GroupTheory/Exponent` | nothing sorried; the counting step of `thm:kummer-correspondence` (d) (`Field.kummerGalEquiv`, `Field.finrank_kummerExtension`, proved here, gcft-224) | proposed (→ `TechDebt.md` M28 (M22 until the worker's merge with `main` @ `6d6d9f0`, where gcft-126, gcft-115, gcft-117, gcft-196 and gcft-132 had meanwhile taken M22–M26); proofs ready; both import-minimal probes run by the worker and re-run by the reviewer at the gcft-224 review, 2026-11-22; S29 on the branch, S32 at the worker's merge with `main` @ `d21ac13`, where gcft-142, gcft-116 and gcft-194 had meanwhile taken S29–S31, renumbered S33 at its merge with `main` @ `b04818c`, where gcft-129 had taken S32, S34 at the reviewer's merge with `main` @ `9e1c1d8` at the gcft-224 approval review, where gcft-333 had meanwhile taken S33, and **S40** since the worker's merge with `main` @ `6d6d9f0` after that approval, where gcft-126, gcft-115, gcft-117, gcft-196 and gcft-132 had meanwhile taken S34–S38 — the gcft-224 task notes ("S33") and its `TechDebt.md` entries ("S33" / "S34", "M22"), kept verbatim, mean this row and M28; **S40** / **M28** since the second gcft-224 review's merge with `main` @ `7d997b2` (2026-11-22), where gcft-130 had meanwhile taken S39 and M27) |
| S41 | Principal units of `ℤ_[p]` as `p`-th and `(p − 1)`-th powers (`PadicInt.exists_one_add_pow_mul_pow_eq`, `PadicInt.exists_pow_pred_eq`, `PadicInt.exists_pow_totient_eq`, `PadicInt.exists_pow_two_pow_eq`); `[ℤ_pˣ : 1 + p^r ℤ_p] = φ(p^r)` (`PadicInt.units_map_toZModPow_surjective`, `PadicInt.card_quotient_ker_units_map_toZModPow`); `ℚ_pˣ = p^ℤ ℤ_pˣ` (`Padic.exists_eq_zpow_mul_units`); `Φ_{p^r}` irreducible over `ℚ_[p]` (`Padic.irreducible_cyclotomic_prime_pow`); `(1 + c y)^p` with `p ∣ C(p, j)` factored out (`Nat.Prime.one_add_mul_pow_eq`) (proofs ready) | `NumberTheory/Padics/RingHoms` (or a new `NumberTheory/Padics/PrincipalUnits`), `NumberTheory/Padics/PadicIntegers`, `RingTheory/Polynomial/Cyclotomic/Eisenstein`, `Data/Nat/Choose/Dvd` | nothing sorried; the `ℚ_[p]` half of `thm:cyclotomic-norm-group` (proved at gcft-282; PR = move) | proposed (→ `TechDebt.md` M29, numbered at the gcft-282 review; filed by the gcft-282 worker, 2026-11-22; three import-minimal probes run by the worker and re-run by the reviewer at the gcft-282 review under `-DmaxSynthPendingDepth=3`, all clean and axiom-clean; the not-in-Mathlib greps re-run at `6c9a0a07` — genuine gaps) |
| S42 | The product formula's norm form over Dedekind domains: `∏_v |x|_v = #(R ⧸ x)⁻¹` for any Dedekind `R` with finite quotients; `#(S ⧸ I) = #(R ⧸ relNorm I)` for separable extensions (Mathlib has only the `ℤ`-free case); `∏_w |x|_w = ∏_v |N_{L/K} x|_v`; for `𝔽_q(t)`: `v_∞` is surjective, `𝒪_∞` has residue field `𝔽_q`, `#(𝔽_q[t] ⧸ f) = q ^ deg f`, the product formula; `finprod` over a sum type | `RingTheory/Ideal/Norm/RelNorm`, `NumberTheory/NumberField/ProductFormula` (generalised to Dedekind domains), `FieldTheory/RatFunc/Valuation`, `RingTheory/Polynomial/…` (or `AdjoinRoot`), `Algebra/BigOperators/Finprod` | `thm:product-formula` (sorry-free since gcft-123) | proposed (→ `TechDebt.md` M30, numbered at the gcft-123 review; filed by the gcft-123 worker, 2026-11-22, as S41 on the branch (merged tree `main` @ `6af1996` + gcft-123); **S42** since the reviewer's merge with `main` @ `908975e` at the gcft-123 review, where gcft-282 had meanwhile taken S41 and M29 — the gcft-123 task notes ("S41"), kept verbatim, mean this row; proofs ready, all 24 names axiom-clean by the reviewer's own `#print axioms`) |
| S43 | Valuations of fractional ideals of a Dedekind domain: nonzero fractional ideals with the same valuations are equal (`FractionalIdeal.eq_of_count_eq`), `z ∈ I ↔ ∀ v, v(z) ≥ v(I)` (`IsDedekindDomain.mem_iff_forall_intValuation_le`); the fractional ideal `∏_P P^{v_P(x_P)}` of a finite idèle (`IsGlobalField.IdeleGroup.toFractionalIdeal`; proofs ready) | `RingTheory/DedekindDomain/Factorization` (with the import of `…/AdicValuation/Valuation` that S38 adds), `RingTheory/DedekindDomain/FiniteAdeleRing` (the idèle map, restated on `(FiniteAdeleRing R K)ˣ`) | nothing sorried; the Dedekind arithmetic and the map `J_K → I_K` of `thm:idele-class-ray-class` (proved at gcft-335; PR = move, the idèle map restated in Mathlib's vocabulary) | proposed (→ `TechDebt.md` **M33**, numbered at the gcft-335 review, 2026-11-22; filed by the gcft-335 worker, 2026-11-22; numbered S36 on the branch, S41 at the worker's merge with `main` @ `6af1996`, where gcft-117, gcft-196, gcft-132, gcft-130 and gcft-224 had meanwhile taken S36–S40, S42 at its merge with `main` @ `908975e`, where gcft-282 had meanwhile taken S41, **S43** since its merge with `main` @ `52d07e1`, where gcft-123 had meanwhile taken S42 — the branch commit messages and the gcft-335 task notes say S36, S41 or S42 and mean this row; S38 (gcft-132) already carries the valuation of a principal fractional ideal, which the branch had proved under the same name and now uses from `main`; import-minimal `module` probe and the not-in-Mathlib greps / `exact?` under `import Mathlib` run by the worker) |
| S44 | A continuous homomorphism of commutative topological groups with a continuous homomorphic section splits off its kernel (`ContinuousMulEquiv.kerProdOfRightInverse` and its four projection lemmas); `RestrictedProduct.mulSingle` is continuous (`RestrictedProduct.continuous_mulSingle`); the isometric embedding `ℝ → K_v` at an infinite place (`NumberField.InfinitePlace.Completion.ofReal`, `norm_ofReal`, `isometry_ofReal`) (proofs ready) | `Topology/Algebra/ContinuousMonoidHom` (or a new `Topology/Algebra/Group/Splitting`), `Topology/Algebra/RestrictedProduct/TopologicalSpace`, `NumberTheory/NumberField/Completion/InfinitePlace` | nothing sorried; the general inputs of `thm:idele-class-one-split` (`IsGlobalField.IdeleClassGroup.absValueOneProdEquiv`, proved at gcft-125; PR = move) | proposed (→ `TechDebt.md` M34, numbered at the gcft-125 review; filed by the gcft-125 worker, 2026-11-22, on `main` @ `ebd4ea2` + gcft-125 as S43 (still S43 on the worker's merged tree `main` @ `2bef5b2` + gcft-125); **S44** since the reviewer's merge with `main` @ `9c8d125` at the gcft-125 review, where gcft-335 had meanwhile taken S43 and M33 — the gcft-125 task notes ("S43") and its Part III entry's branch figures, kept verbatim, mean this row and M34; `exact?` under `import Mathlib` fails on all three, see the S44 section; the not-in-Mathlib greps re-run by the reviewer at `6c9a0a07` — genuine gaps; all 22 `\lean{}` names of the node axiom-clean by the reviewer's own `#print axioms`) |
| S45 | The index of the `n`-th powers in a finitely generated abelian group, `[M : nM] = n ^ rank M · #M[n]` (additive and multiplicative; Mathlib has only the free case `AddSubgroup.index_range_nsmul`); `xⁿ` is a unit of a valuation subring iff `x` is | `GroupTheory/IndexNSmul` (next to `index_range_nsmul`), `RingTheory/Valuation/ValuationSubring` (next to `mem_unitGroup_iff`) | nothing sorried; the group-theoretic and valuation steps of `IsGlobalField.index_range_powMonoidHom_sUnits` (`[K_Sˣ : K_Sˣⁿ] = n ^ #S`) and `IsGlobalField.finrank_chevalleyField` (`def:second-inequality-setup`, proved at gcft-230; PR = move) | proposed (→ `TechDebt.md` **M35**, numbered at the gcft-230 review, 2026-11-22; filed by the gcft-230 worker, 2026-11-22; S43 on the branch, S44 since the worker's merge with `main` @ `9c8d125`, where gcft-335 had meanwhile taken S43, **S45** since the reviewer's merge with `main` @ `20f1729` at the gcft-230 review, where gcft-125 had meanwhile taken S44 — the gcft-230 task notes / commit messages ("S43"/"S44") mean this row; the four "upstream suggestion S44" docstring tokens of `SecondInequality/Chevalley.lean` were retargeted to "upstream suggestion in `dashboard/upstream-suggestions.md`" (by lemma name) at gcft-232, 2026-11-23 — no S-number token remains in the Lean sources; proofs ready, axiom-clean; both import-minimal probes and the `exact?` gaps under `import Mathlib` run by the worker) |
| S46 | Valuation rings are preserved by homeomorphic ring isomorphisms of valued fields (the converse `Valued.v_lt_one_of_tendsto_zero_pow` of Mathlib's `tendsto_zero_pow_of_v_lt_one`: topologically nilpotent = valuation `< 1`; `v_map_lt_one_of_continuous`, `v_map_le_one_of_continuous_symm`, `v_map_le_one_iff_of_continuous`); linear maps out of finite-dimensional Hausdorff topological vector spaces over `adicCompletion K v` are continuous (`adicCompletion.continuous_linearMap_of_finiteDimensional`) (proofs ready) | `Topology/Algebra/Valued/WithZeroMulInt` (next to `tendsto_zero_pow_of_v_lt_one`); `RingTheory/DedekindDomain/AdicValuation/Completion` (with S10's relocation of the `IsRankOneDiscrete` instance) | nothing sorried; the topological steps of `IsGlobalField.FinitePlace.restrictDecompositionGroup` and `restrictDecompositionGroup_injective` (`thm:decomposition-restrict`, proved at gcft-146: every `τ ∈ Gal(L_w/K_v)` is continuous and preserves `𝒪_w`; PR = move) | proposed (→ `TechDebt.md` **M37**, numbered at the gcft-146 review, 2026-11-23; filed by the gcft-146 worker, 2026-11-22, on `main` @ `ae57920` + gcft-146; both import-minimal probes and the `exact?` gaps under `import Mathlib` run by the worker, the `exact?` probe and the (a) import-minimal probe re-run by the reviewer at `6c9a0a07`; all 11 `\lean{}` names of the node axiom-clean by the reviewer's own `#print axioms`) |
| S47 | Three generic lemmas behind `[Kˣ : Kˣⁿ]` (finite-index invariance of `[G : f(G)]·#ker f⁻¹`, `#(R/xR) = #𝓀^{v(x)}` in a DVR, the binomial theorem in Hensel form) — landing in local-cft via `upstream/local-cft/0003-local-pow-index` | `GroupTheory/Index`, `RingTheory/DiscreteValuationRing/Basic`, `Algebra/Polynomial/…` | nothing here directly (shortens local-cft's `Existence/Kummer.lean`; `thm:local-pow-index` after the pin bump) | proposed (owner: local-cft's UPSTREAM list once the proposal merges) |
| S48 | The integers `𝒪[F]` of a valuative relation through any compatible valuation `u` (`ValuativeRel.mem_integer_iff_le_one`, `mem_maximalIdeal_iff_lt_one`, `integer_dvd_iff_le`); for `u` surjective onto `ℤᵐ⁰`: `𝓂[F] = (ϖ)` for `u ϖ = exp (-1)`, `x ∈ 𝓂[F] ^ n ↔ u x ≤ exp (-n)`, `𝒪[F]` is a discrete valuation ring (`maximalIdeal_eq_span_singleton`, `exists_valuation_eq_exp_neg_one`, `mem_maximalIdeal_pow_iff`, `isDiscreteValuationRing_integer`), and the ramification index of `𝓂[E]` over `𝒪[F]` is `n` when `u_E|_F = u ^ n` (`ramificationIdx_maximalIdeal_integer_eq`); Dedekind form: the residue field of `𝒪[K_v]` is `R ⧸ v` (`HeightOneSpectrum.residueFieldEquivIntegerAdicCompletion`) and completion does not change `e`, `f` (`HeightOneSpectrum.ramificationIdx_adicCompletion_eq`, `inertiaDeg_adicCompletion_eq`) (proofs ready) | `RingTheory/Valuation/DiscreteValuativeRel` (or `Topology/Algebra/Valued/ValuativeRel`, next to the `𝒪[·]` notation); `RingTheory/DedekindDomain/AdicValuation/Completion` (residue field, with S2) and `…/AdicValuation/Ramification` (`e`, `f`, with S10) | nothing sorried; the comparison of the ramification vocabularies `thm:isUnramified-compare` (`IsGlobalField.FinitePlace.ramificationIdx_eq_localField`, `inertiaDeg_eq_localField`, proved at gcft-149, gateway-free; PR = move) | proposed (→ `TechDebt.md` **M38**, numbered at the gcft-149 review, 2026-11-23; filed by the gcft-149 worker, 2026-11-23, on `main` @ `5eec133` + gcft-149 as S47, still S47 on the reviewed tree `main` @ `aeb0081` + gcft-149, **S48** since the reviewer's merge with `main` @ `65b527a` at the gcft-149 review, where gcft-227's third review had meanwhile taken S47 — the one "S47" token in the `## Implementation notes` of `GlobalClassFieldTheory/Galois/DecompositionGroup.lean` (updated to S48 by gcft-151), the gcft-149 task notes and commit messages, kept verbatim, mean this row; the import-minimal `module` probe and the `exact?` gaps under `import Mathlib` run by the worker, the (a) `module` probe (`S47a.lean`, five imports, 0 warnings, 8/8 axiom-clean) and the not-in-Mathlib greps re-run by the reviewer at `6c9a0a07` — one precision: Mathlib's `IsDiscreteValuationRing 𝒪[K]` also comes from `CompactSpace 𝒪[K]` (`Topology/Algebra/Valued/LocallyCompact.lean`), still a topological hypothesis, so the purely algebraic (a) is a genuine gap; 19 of the node's 20 `\lean{}` names axiom-clean by the reviewer's own `#print axioms`, the 20th (`isUnramified_completion_iff`) `sorryAx` through the gateway `local-cft/0001` only) |
| S49 | Compactness inputs of `C_K^0` compact: compact boxes `{a : ∀ i, a i ∈ B i}` in a restricted product (`RestrictedProduct.isCompact_forall_mem`); units with `u, u⁻¹` in a compact set form a compact set (`Units.isCompact_setOf_val_mem_and_val_inv_mem`); a discrete subgroup of full rank is a lattice (`IsZLattice.of_finrank_eq`); a lattice is cocompact, every vector within a bounded distance of it (`ZLattice.exists_forall_exists_norm_sub_le`) (proofs ready) | `Topology/Algebra/RestrictedProduct/TopologicalSpace`, `Topology/Algebra/Group/Units` (next to `Submonoid.units_isCompact`), `Algebra/Module/ZLattice/Basic` (next to `Real.finrank_eq_int_finrank_of_discrete`, resp. `IsZLattice.isCompact_range_of_periodic`) | nothing sorried; the general inputs of `thm:idele-class-one-compact` (`IsGlobalField.IdeleClassGroup.compactSpace_absValueOne`, proved at gcft-124; PR = move) | proposed (→ `TechDebt.md` **M39**, numbered at the gcft-124 review, 2026-11-23; filed by the gcft-124 worker, 2026-11-23, on `main` @ `5b3436a` + gcft-124 as S48, **S49** since its merge with `main` @ `01db45a`, where gcft-149 had meanwhile taken S48; proofs ready, axiom-clean; the four import-minimal probes and the `exact?` gaps under `import Mathlib` run by the worker, the not-in-Mathlib greps (`RestrictedProduct/TopologicalSpace.lean`, `Group/Units.lean`, `ZLattice/Basic.lean`) re-run and all 20 `\lean{}` names of the node `#print axioms`-clean by the reviewer at `6c9a0a07`; for the PR, (a) in the reviewer's `rw` form — two named set equalities instead of the two `convert … using 1`, compiled at the review) |
| S50 | `ℝ_{>0} = ℝ≥0ˣ` is connected (`NNReal.instConnectedSpaceUnits`; proof ready) | `Topology/Instances/NNReal/Lemmas` (no new import) | nothing sorried; the connectedness step of `IsGlobalField.IdeleClassGroup.finiteIndex_of_isOpen_of_charZero` (`thm:existence-compact`, proved at gcft-325; PR = move) | proposed (→ `TechDebt.md` **M41**, numbered at the gcft-325 review, 2026-11-23, on the merged tree with `main` @ `7b7a932`, whose latest is M40; filed by the gcft-325 worker, 2026-11-23, on `main` @ `e5f6962` + gcft-325 — still S50 after the reviewer's merge, `main`'s latest being S49; the import-minimal `module` probe and the `inferInstance` / `exact?` gaps under `import Mathlib` run by the worker, the gap re-run by the reviewer at `6c9a0a07` (`#synth ConnectedSpace ℝ≥0ˣ` / `PreconnectedSpace ℝ≥0ˣ` fail, `ConnectedSpace ℂˣ` resolves) and the instance `#print axioms`-clean by the reviewer; see the S50 section) |
| S51 | Almost all primes are unramified: for a finite extension `B / A` of Dedekind domains with separable fraction fields, only finitely many height-one primes of `B` are ramified over `A` (`IsDedekindDomain.HeightOneSpectrum.finite_setOf_not_isUnramifiedAt`: they divide the nonzero different ideal; proof ready) | `RingTheory/DedekindDomain/Different` (next to `dvd_differentIdeal_iff`; needs the new import `RingTheory/DedekindDomain/Factorization` for `Ideal.finite_factors`) | nothing sorried; the Mathlib-shaped core of `thm:almost-all-unramified` (`IsGlobalField.FinitePlace.finite_setOf_not_isUnramifiedIn`, proved at gcft-151, axiom-clean, gateway-free; PR = move) | proposed (→ `TechDebt.md` **M42**, numbered M41 at the gcft-151 review, 2026-11-23, **M42** since the gcft-151 worker's merge with `main` @ `75c38fe` after the approval, where the gcft-325 review had meanwhile taken M41; filed by the gcft-151 worker, 2026-11-23, on `main` @ `01db45a` + gcft-151 as S49, S50 since the worker's merge with `main` @ `e5f6962`, where gcft-124 had meanwhile taken S49, **S51** since the worker's merge with `main` @ `75c38fe`, where gcft-325 had meanwhile taken S50 — the branch commit `f89c4a5` message ("upstream suggestion S49"), "S50" in the commits `e72ff18`/`37383ef`, in the gcft-151 Part III entry of `TechDebt.md` and in its review verdict, and "M41" in that verdict, mean this row (the gcft-151 task notes record the renumbering); import-minimal `module` probe with two imports, 0 warnings, axiom-clean, re-run by the reviewer at `6c9a0a07` (`/tmp/gcft151-review/probe/S50a.lean`); `exact?` under `import Mathlib` fails on the `IsUnramifiedAt` and the `ramificationIdx ≠ 1` forms — a genuine gap; the node's five Lean names `#print axioms`-clean by the reviewer) |
| S52 | Open subgroups of `K_wˣ` at an infinite place contain the identity component: every `x > 0` at a real place, all of `K_wˣ ≅ ℂˣ` at a complex place (`NumberField.InfinitePlace.Completion.mem_of_isOpen`; proof ready) | `NumberTheory/NumberField/Completion/InfinitePlace` (with the imports `Analysis/Complex/Convex` for `PathConnectedSpace ℂˣ` and, through S50, `Topology/Instances/NNReal/Lemmas`) | nothing sorried; the archimedean step of `NumberField.Modulus.exists_congruenceSubgroup_le` (`thm:congruence-subgroups-basis`, proved at gcft-334; PR = move, after S50) | proposed (→ `TechDebt.md` **M43**, numbered at the gcft-334 review, 2026-11-23 — M42 on the reviewed HEAD `e9b4918`, whose `main` @ `75c38fe` had M41 as its latest, **M43** since the reviewer's merge of `main` @ `77eae64`, where gcft-151's merge-race merge had meanwhile taken S51 and M42; filed by the gcft-334 worker, 2026-11-23, on `main` @ `75c38fe` + gcft-334 as S51, **S52** since that merge — the "S51" / "M42" tokens in the gcft-334 task notes, its commit messages and its ledger commit `23f5c68` mean this row; the import-minimal `module` probe and the `exact?` gaps under `import Mathlib` run by the worker, the `module` probe (three imports + S50 restated, `/tmp/gcft334-review/S51.lean`: 0 warnings, axiom-clean) and the not-in-Mathlib greps re-run by the reviewer at `6c9a0a07`, see the S52 section) |
| S53 | Norms along a base change and on finite products: `N_{E/F}(x) = N_{L/K}(x)` when the images of a `K`-basis of `L` span `E` over `F` and `[E : F] = [L : K]` (`Algebra.norm_algebraMap_eq_of_span_eq_top`); the norm on a finite product of algebras is the product of the norms (`Algebra.norm_pi`), from the dependent block diagonal determinant (`LinearMap.det_piMap`, `Matrix.det_blockDiagonal'`); local norms preserve the integers (`HeightOneSpectrum.adicCompletion.norm_mem_adicCompletionIntegers`; proofs ready) | `LinearAlgebra/Matrix/Block` (next to `Matrix.BlockTriangular.det_fintype`), `LinearAlgebra/Determinant` (next to `LinearMap.det_pi`), `RingTheory/Norm/Defs` (next to `Algebra.norm_eq_matrix_det`; with `LinearAlgebra/Dimension/OrzechProperty`), `RingTheory/DedekindDomain/AdicValuation/…` (with S10) | `def:idele-norm-map` (sorry-free and `\leanok` since gcft-180: `IsGlobalField.IdeleGroup.norm`, `IdeleGroup.norm_unitEmbedding`, `IdeleClassGroup.norm`) | proposed (→ `TechDebt.md` **M44**, numbered at the gcft-180 review, 2026-11-23, on the merged tree = the reviewed HEAD `f379647` + the reviewer's merge `3893546` of `main` @ `1c6c9db`, whose latest is M43; filed by the gcft-180 worker, 2026-11-23, on `main` @ `d6963b1` + gcft-180; import-minimal `module` probes and `exact?` gaps under `import Mathlib` run by the worker, the six-lemma `module` probe (`/tmp/gcft180-review/S53.lean`: 0 warnings, 6/6 axiom-clean) and the not-in-Mathlib greps re-run by the reviewer at `6c9a0a07`; see the S53 section) |
| S54 | Krasner's lemma against a dense subfield: over a complete nonarchimedean `F` with `K → F` dense, every `α` separable over `F` lies in `F⟮β⟯` for some `β` separable over `K` (`IsSeparable.exists_isSeparable_mem_adjoin_of_denseRange`), so any `K`-embedding `Kˢᵉᵖ → Fˢᵉᵖ` generates `Fˢᵉᵖ` (`SeparableClosure.adjoin_range_eq_top_of_denseRange`; at infinite places `NumberField.InfinitePlace.Completion.adjoin_range_separableClosure_eq_top`); the spectral norm is `≤ 1` exactly on the elements integral over the unit ball (`spectralNorm_le_one_iff_isIntegral`); embeddings inducing the same absolute value are conjugate (`minpoly.aeval_eq_zero_of_forall_norm_le_one_imp`); with `Polynomial.norm_aeval_le_of_forall_norm_coeff_le`, `isClosed_setOf_apply_eq_of_isIntegral` (Krull topology), `IntermediateField.eqOn_adjoin`, `IntermediateField.exists_primitive_element` (proofs ready) | `Analysis/Normed/Field/Dense` (next to `IsAlgClosed.of_denseRange`), `Analysis/Normed/Unbundled/SpectralNorm` (with `RingTheory/Valuation/LocalSubring`), `Analysis/Normed/Field/Approximation`, `FieldTheory/KrullTopology` (next to `stabilizer_isOpen_of_isIntegral`), `FieldTheory/IntermediateField/Adjoin/Defs` (next to `adjoin_algHom_ext`), `FieldTheory/PrimitiveElement`, `NumberTheory/NumberField/Completion/InfinitePlace` | nothing sorried; the general inputs of `def:decomposition-embedding` (`IsGlobalField.Place.absoluteGaloisEmbedding`, its injectivity and its image at finite places, proved at gcft-316, axiom-clean, gateway-free; PR = move) | proposed (→ `TechDebt.md` **M48**, numbered at the gcft-316 review, 2026-11-23, on the merged tree `c078c8d` = the reviewed HEAD `cb9b9c9` + the reviewer's merge of `main` @ `31df640`, whose latest is M47; filed by the gcft-316 worker, 2026-11-23, on `main` @ `f26eedc` + gcft-316; import-minimal `module` probe and `exact?` gaps under `import Mathlib` run by the worker, the not-in-Mathlib greps and the `#print axioms` (15/15 clean, kernel closure `CFT` 0 / local-cft 0, `sorryAx` not reached) re-run by the reviewer at `6c9a0a07`, see the S54 section) |
| S55 | The `n`-th powers of `ℝˣ`, `ℂˣ` and of the completions at infinite places: `[Gˣ : Gˣⁿ]` is invariant under `G ≃* H` (`MulEquiv.index_range_powMonoidHom`); `μ_n(ℝ) ≤ μ_2(ℝ)`, `#μ_n(ℝ) = gcd(n, 2)` and `[ℝˣ : ℝˣⁿ] = gcd(n, 2)` (`Real.rootsOfUnity_le_rootsOfUnity_two`, `Real.natCard_rootsOfUnity`, `Real.index_range_powMonoidHom`); `kˣⁿ = kˣ` for `k` algebraically closed (`IsAlgClosed.range_powMonoidHom_eq_top`); `‖n‖ = n` in `K_w` (`NumberField.InfinitePlace.Completion.norm_natCast`) and the index formula at an infinite place (`NumberField.InfinitePlace.Completion.index_range_powMonoidHom`) (proofs ready) | `GroupTheory/Index` (next to `Subgroup.index_map_equiv`); a new `RingTheory/RootsOfUnity/Real` (beside `RootsOfUnity/Complex`), the index with `Analysis/SpecialFunctions/Pow/Real` (or for real closed fields, `FieldTheory/IsRealClosed/Basic`); `FieldTheory/IsAlgClosed/Basic` (next to `IsAlgClosed.exists_pow_nat_eq`); `NumberTheory/NumberField/Completion/InfinitePlace` | nothing sorried; the infinite-place half of `IsGlobalField.Place.index_range_powMonoidHom` (`thm:local-pow-index`, proved at gcft-228; PR = move) | proposed (→ `TechDebt.md` **M49**, numbered M41 at the gcft-228 review, 2026-11-23, renumbered M43 at the worker's merge with `main` @ `77eae64` after that review, where gcft-325 had meanwhile taken S50 and M41 and gcft-151 S51 and M42, M44 at its merge with `main` @ `d6963b1`, where gcft-334 had meanwhile taken S52 and M43, M48 at its merge with `main` @ `15036b2` after the gcft-228 re-review, where gcft-180 had meanwhile taken S53 and M44, gcft-206 M45, gcft-148 M46 and gcft-169 M47, and **M49** at the reviewer's merge of `main` @ `227eb54` at the gcft-228 third review (2026-11-23), where gcft-316 had meanwhile taken S54 and M48; filed by the gcft-228 worker, 2026-11-23, on `main` @ `01db45a` + gcft-228; import-minimal `module` probe and the `exact?` gaps under `import Mathlib` run by the worker, see the S55 section; the not-in-Mathlib greps re-run and all eleven `\lean{}` names of the node `#print axioms`-clean by the reviewer on the tree merged with `main` @ `7b7a932` (the pin bump); S49 on the branch, S50 since the worker's merge with `main` @ `e5f6962`, where gcft-124 had meanwhile taken S49, S52 since the worker's merge with `main` @ `77eae64`, where gcft-325 and gcft-151 had meanwhile taken S50 and S51, S53 since its merge with `main` @ `d6963b1`, where gcft-334 had meanwhile taken S52, S54 since its merge with `main` @ `15036b2` after the gcft-228 re-review, where gcft-180 had meanwhile taken S53, **S55** since the reviewer's merge of `main` @ `227eb54` at the gcft-228 third review, where gcft-316 had meanwhile taken S54 — the gcft-228 commit message `b71204c` ("S49"), the merge commit `baf8798`, the gcft-228 review entry in `TechDebt.md` ("S50", "M41"), the branch commit `f70ca9b` and the merge commit `273075f` ("S52", "M43"), the merge commits `414fc09`, `13717a0`, `75443e0`, the gcft-228 merge entries and re-review entry in `TechDebt.md` and the re-review's ledger commit `e83d716` ("S53", "M44"), and the worker's merge commit `0b92cdb`, the fourth gcft-228 merge entry in `TechDebt.md` and the gcft-228 task file's `notes:` ("S54", "M48"), kept verbatim, mean this row and M49) |
| S56 | `0 → W → A → A ⧸ W → 0` is short exact for a subrepresentation `W` of `A : Rep k G` (`Rep.subtype_comp_mkQ`, `Rep.shortExact_subtype_mkQ`; proofs ready) | `RepresentationTheory/Rep/Basic` (next to `Rep.subtype` / `Rep.mkQ`; with the imports `Algebra/Homology/ShortComplex/ModuleCat`, `…/ShortExact`) | nothing sorried; the short exact sequence of `groupCohomology.herbrandG_quotient_of_finite` (`thm:herbrand-s-units`, proved at gcft-208; PR = move) | proposed (→ `TechDebt.md` **M50**, numbered at the gcft-208 review, 2026-11-23, on the merged tree = the reviewed HEAD `1ba73a8` + the reviewer's merge of `main` @ `2df8545`, whose Part IV ends at M49; filed by the gcft-208 worker, 2026-11-23, on `main` @ `271cc83` + gcft-208 as S54, S55 after its merge with `main` @ `227eb54`, **S56** since that review merge, where gcft-228 had taken S55 — the "S55" tokens in the module's docstrings mean this row; import-minimal `module` probe and `exact?` gaps under `import Mathlib` run by the worker, the `module` probe (three imports, the two theorems verbatim, `/tmp/gcft208-review/probe/S55.lean`: 0 warnings, axiom-clean) and the not-in-Mathlib grep re-run by the reviewer at `6c9a0a07`; see the S56 section) |
| S57 | Mackey's decomposition of a coinduced representation: restricted to a subgroup `H`, `Coind_φ B` (`φ : G' →* G`) is the sum over the double cosets `φ(G') g H` of the coinductions from `H ∩ g⁻¹ φ(G') g` to `H` (`Rep.sum_resCoindToCoindMackey_comp_coindMackeyToResCoind`, with `Rep.mackeySubgroup`, `Rep.mackeyHom`, `Rep.resCoindToCoindMackey`, `Rep.coindMackeyToResCoind`, `DoubleCoset.exists_eq_mul_out_mul_iff`; proofs ready); its CFT_clean-shaped corollary, coinduction along an injective homomorphism preserves cohomological triviality (`groupCohomology.TateTrivial.coind`) | `RepresentationTheory/Coinduced` (or a new `RepresentationTheory/Mackey`), `GroupTheory/DoubleCoset` (next to `mem_quotToDoubleCoset_iff`); the corollary next to CFT_clean's `groupCohomology.tateTrivial_of_isInduced` | nothing sorried; the cohomological triviality of `U_L(v)` for unramified `v` (`IsGlobalField.IdeleGroup.tateTrivial_localUnitsRep_of_isUnramifiedIn`, `thm:local-units-unramified-trivial`, proved at gcft-171; PR = move) | proposed (→ `TechDebt.md` **M51**, numbered at the gcft-171 review, 2026-11-23, on the merged tree `e2485d9` = the reviewed HEAD `8299dbc` + the reviewer's merge of `main` @ `f5946b9`, whose Part IV ended at M50; filed by the gcft-171 worker, 2026-11-23, on `main` @ `3f808a3` + gcft-171 as S54, **S57** since the worker's merge with `main` @ `7e109a0`, where gcft-316, gcft-228 and gcft-208 had taken S54–S56 — the branch commit message `9ed9016` ("S54") means this row; import-minimal `module` probe for the Mathlib half run by the worker and RE-RUN by the reviewer (`/tmp/gcft171-review/probe/S57a.lean`, (a)+(b) byte-identical to the module's sections: 0 warnings, axiom-clean), the not-in-Mathlib / not-in-dependency greps re-run at `6c9a0a07` / the pins, all 22 `\lean{}` names of the node `#print axioms`-clean on the reviewed HEAD and the merged tree; reviewer note for the PR: define `coindMackeyExtend` as `Function.extend` and derive the two pins from `Function.FactorsThrough.extend_apply` / `extend_apply'` — see the S57 section) |
| S58 | The norm is the product of the conjugates over a left transversal: `algebraMap K L (N_{K'/K} x) = ∏_{σ ∈ T} σ x` for `K ⊆ K' ⊆ L`, `L / K` finite Galois, `T` a left transversal of `Gal(L/K')` in `Gal(L/K)` (`Algebra.algebraMap_norm_eq_prod_of_isComplement`); the norm of a finite-dimensional Hausdorff topological algebra over a complete nontrivially normed field is continuous (`Algebra.continuous_norm_of_finiteDimensional`) (proofs ready) | `RingTheory/Norm/Transitivity` (next to `Algebra.norm_eq_prod_automorphisms`; with the import `GroupTheory/Complement`); `Topology/Algebra/Module/FiniteDimension` (next to `LinearMap.continuous_of_finiteDimensional`; with the imports `Topology/Instances/Matrix`, `RingTheory/Norm/Defs`, or a small new file) | nothing sorried; the generic steps of `IsGlobalField.IdeleGroup.norm_map_eq_prod_smul` (`thm:idele-class-base-change`, proved at gcft-240; PR = move) | proposed (filed by the gcft-240 worker, 2026-11-23, on `main` @ `f5946b9` + gcft-240 as S57, **S58** since its merge with `main` @ `636fc23`, where gcft-171 had meanwhile taken S57; import-minimal `module` probes and the `exact?` gaps under `import Mathlib` run by the worker, see the S58 section) |
| S59 | Linear disjointness along a base change: if the image of `L` spans `E` over `F` and `[E : F] = [L : K]` (i.e. `F ⊗_K L ≅ E`), an element of `L` whose image in `E` comes from `F` lies in `K` (`Algebra.mem_range_algebraMap_of_span_eq_top`; proof ready) | `LinearAlgebra/Dimension/OrzechProperty` (next to `basisOfTopLeSpanOfCardEqFinrank`) or `RingTheory/Norm/Defs` with S53's `Algebra.norm_algebraMap_eq_of_span_eq_top`, which has the same hypotheses; ships with S53's `Module.Basis.algebraMap_eq_sum_smul` | nothing sorried; the generic step of `IsGlobalField.IdeleClassGroup.map_injective` (`def:idele-class-transition`, proved at gcft-291: `K_v` and `L` are linearly disjoint over `K`, `IsGlobalField.Place.mem_range_algebraMap_of_forall_algebraMap_eq`; PR = move) | proposed (→ `TechDebt.md` **M53**, numbered at the gcft-291 review, 2026-11-23, on the reviewed HEAD `8e130d6`, which contained `main` @ `41f72bb`, whose Part IV ended at M52; filed by the gcft-291 worker, 2026-11-23, on `main` @ `16bd07f` + gcft-291; import-minimal `module` probe and the `exact?` gap under `import Mathlib` run by the worker, the `module` probe (two imports, the two declarations verbatim, `/tmp/gcft291-review/probe/S59.lean`: 0 warnings, axiom-clean) and the not-in-Mathlib grep re-run by the reviewer at `6c9a0a07`; see the S59 section; the Lean docstrings cite it by lemma name only) |
| S60 | Finite fields inside fields: `X ^ N - X` has exactly `N` roots in a separably closed field of characteristic `p ∣ N` (`IsSepClosed.natCard_pow_eq_self`); `N` distinct roots of `X ^ N - X` are all of them (`exists_apply_eq_of_pow_eq_self`); roots of `X ^ N - X` are integral (`isIntegral_of_pow_eq_self`) and algebraic over the prime field (`mem_algebraicClosure_bot_of_pow_eq_self`); `x ^ q ^ a = x`, `a ∣ b` ⇒ `x ^ q ^ b = x` (`pow_pow_eq_self_of_dvd`); in characteristic `p` every valuation subring contains the algebraic closure of the prime field, and a finite residue field is a vector space over it (`ValuationSubring.mem_of_isAlgebraic_bot`, `ValuationSubring.exists_natCard_residueField_eq_pow`); `[B : A] ≤ [R : F]` for a field `R` mapping into an `A`-algebra `B` with spanning image and a subfield `F ⊆ R` mapping into `A` (`Module.finrank_le_finrank_of_span_range_eq_top`); proofs ready | `FieldTheory/Finite/GaloisField` (the root counts), `RingTheory/IntegralClosure/IsIntegral/Basic`, `Algebra/Group/Basic` (next to `pow_iterate`), `FieldTheory/AlgebraicClosure` (next to `mem_algebraicClosure_iff`), `RingTheory/Valuation/ValuationSubring` (+ `RingTheory/LocalRing/ResidueField/Basic`), `LinearAlgebra/Dimension/Constructions` (next to `finrank_le_of_span_eq_top`) | nothing sorried; the finite-field and constant-field steps of `def:ff-constant-extension` (`FunctionField.isCyclic_constantFieldExtension`, `isUnramifiedIn_constantFieldExtension`, `localDegree_constantFieldExtension`, proved at gcft-342; PR = move). The two `LocalField` lemmas of the same node (`LocalField.mem_range_algebraMap_of_pow_eq_self`, the Teichmüller lifts; `LocalField.exists_natCard_residueField_eq_pow`) are local-cft dependency-change candidates, not Mathlib ones | proposed (→ `TechDebt.md` **M54**, numbered M46 at the gcft-342 review, 2026-11-23, on the reviewed HEAD `16d1531`, which already contained `main` @ `cc3a56c`, whose latest is M45, M51 since the gcft-342 worker's merge with `main` @ `7e109a0` after the approval, where gcft-148 M46, gcft-169 M47, gcft-316 M48, gcft-228 M49 and gcft-208 M50 had meanwhile been taken, **M54** since the gcft-342 worker's merge with `main` @ `7a0be5c` after the re-review, where gcft-171 M51, gcft-240 M52 and gcft-291 M53 had meanwhile been taken; filed by the gcft-342 worker, 2026-11-23, on `main` @ `d6963b1` + gcft-342 as S53, S54 since the worker's merge with `main` @ `aee7c6e`, where gcft-180 had meanwhile taken S53, S57 since the worker's merge with `main` @ `7e109a0` after the approval, where gcft-316 S54, gcft-228 S55 and gcft-208 S56 had meanwhile been taken, **S60** since the worker's merge with `main` @ `7a0be5c` after the re-review, where gcft-171 S57, gcft-240 S58 and gcft-291 S59 had meanwhile been taken — the "S53" tokens in the gcft-342 branch commit `2296b18` message, and "S54" in the gcft-342 review verdict, in its `TechDebt.md` Part III entry, in the task notes' history and in the branch commits `75561f4`, `ca9a20b` and `b096cb4`, and "S57" / "M51" in the worker's merge `fdb4c66` and the reviewer's merge `bb93ceb`, in the gcft-342 re-review verdict, in their `TechDebt.md` Part III entries and in the task notes' history, mean this row; the not-in-Mathlib greps and five `exact?` gaps under `import Mathlib` run by the worker, four of the `exact?` gaps (`isIntegral_of_pow_eq_self`, `pow_pow_eq_self_of_dvd`, `IsSepClosed.natCard_pow_eq_self`, `ValuationSubring.mem_of_isAlgebraic_bot`) and the greps re-run by the reviewer at `6c9a0a07` (`/tmp/gcft342-review-edison/probe.lean`); all eight statements `#print axioms`-clean and `#lint`-clean by the reviewer; see the S60 section) |
| S61 | Cyclic extensions of every degree: a finite Galois `L / K` with cyclic group has, for every `n ∣ [L : K]`, a subextension `M ≤ L` cyclic of degree `n` over `K`, the fixed field of the `n`-th powers (`IntermediateField.exists_le_isCyclic_finrank_eq_of_dvd`); a number field `K` has a cyclic extension of every degree `n` inside `Kˢᵉᵖ`, a layer of `K(ζ_ℓ)` for a prime `ℓ ≡ 1 mod n [K : ℚ]` (`NumberField.exists_isCyclic_finrank_eq`) (proofs ready) | `FieldTheory/Galois/Basic` (next to `IsGalois.normalAutEquivQuotient`; no new import); `NumberTheory/Cyclotomic/Gal` (next to `IsPrimitiveRoot.autToPow_injective`; with the imports `NumberTheory/NumberField/Basic`, `NumberTheory/PrimesCongruentOne`, `RingTheory/RootsOfUnity/AlgebraicallyClosed`, `RingTheory/ZMod/UnitsCyclic`) | nothing sorried; the Galois-theoretic step and the number-field case of `IsGlobalField.exists_isCyclic_finrank_eq` (`thm:exists-cyclic-of-degree`, proved at gcft-263; PR = move) | proposed (→ `TechDebt.md` **M55**, numbered at the gcft-263 review, 2026-11-23, on the reviewed HEAD `ec0a705`, which contained `main` @ `033e900`, whose Part IV ends at M54 — no S/M collision; filed by the gcft-263 worker, 2026-11-23, on `main` @ `89e0b4e` + gcft-263; import-minimal `module` probes and the `exact?` gaps under `import Mathlib` run by the worker; the not-in-Mathlib greps, `#print axioms` (both `[propext, Classical.choice, Quot.sound]`) and `#lint` (0 findings) re-run by the reviewer at `6c9a0a07`; see the S61 section) |
| S62 | `∏ᶠ i, a ^ f i = a ^ ∑ᶠ i, f i` for finitely supported integer exponents in a commutative group (`finprod_zpow_eq_zpow_finsum`; proof ready) | `Algebra/BigOperators/Finprod` (next to `finprod_pow`) | nothing sorried; the `finprod` step of `FunctionField.normResidueSymbol_eq_one_constantFieldExtension` and `IsGlobalField.IdeleGroup.degree_unitEmbedding` (`thm:reciprocity-constant-field`, proved at gcft-270; PR = move) | proposed (→ `TechDebt.md` **M56**, numbered at the gcft-270 review, 2026-11-23, on the reviewed HEAD `4cd07c0`, which already contained `main` @ `d21bcf3`, whose Part IV ends at M55 — no S/M collision; filed by the gcft-270 worker, 2026-11-23, on `main` @ `89e0b4e` + gcft-270 as S61, **S62** since the worker's merge with `main` @ `309ca63`, where gcft-263 had taken S61; the import-minimal `module` probe (`/tmp/gcft270-review/S62.lean`: the declaration verbatim over `Mathlib.Algebra.BigOperators.Finprod` alone, 0 warnings, axiom-clean), the not-in-Mathlib grep and `#print axioms` re-run by the reviewer at `6c9a0a07`; see the S62 section) |
| S63 | Injective directed systems of modules embed in their direct limit: the canonical maps `of R ι G f i` are injective when the transition maps are (`Module.DirectLimit.of_injective`, the module analogue of `Ring.DirectLimit.of_injective`; proof ready) | `Algebra/Colimit/Module` (next to `Module.DirectLimit.exists_eq_of_of_eq`) | nothing sorried; the embedding of the layers `C_{F_U}` in the idèle class module `C` of `Kˢᵉᵖ` (`def:idele-class-rep`, used by `thm:idele-class-rep-invariants`, proved at gcft-294; PR = move) | proposed (filed by the gcft-294 worker, 2026-11-23, on `main` @ `0b05893` + gcft-294; import-minimal `module` probe and the `exact?` gap under `import Mathlib` run by the worker, see the S63 section; the Lean docstring cites it by lemma name only) |
| S64 | Shapiro's lemma along an injective group homomorphism `φ : S →* G`: coinduction along `φ` is coinduction along `φ.range ≤ G` of the transported module (`Rep.coindIsoCoindRange`), so `Hⁿ(G, Coind_φ A) ≅ Hⁿ(S, A)` (`groupCohomology.coindIsoOfInjective`); Shapiro's isomorphism is restriction followed by evaluation at `1` (`groupCohomology.coindIso_hom_eq_map`, `groupCohomology.coindIsoOfInjective_hom_eq_map`); the Tate form (`TateCohomology.tateCohomologyCoindIsoOfInjective`, with `TateCohomology.tateCohomologyFintypeIso`) is a CFT_clean candidate, not a Mathlib ask (proofs ready) | `RepresentationTheory/Coinduced` (next to `Rep.coindIso`), `RepresentationTheory/Homological/GroupCohomology/Shapiro` (next to `groupCohomology.coindIso`); CFT_clean `CFT/RepresentationTheory/Homological/TateCohomology/Shapiro.lean` (next to `TateCohomology.tateSh`) | `thm:local-factor-shapiro` (sorry-free and `\leanok` since gcft-170: `IsGlobalField.IdeleGroup.groupCohomologyLocalFactorIso`, `tateCohomologyLocalFactorIso`, `groupCohomologyLocalFactorIso_hom`) | proposed (→ `TechDebt.md` **M57** — M51 at the gcft-170 review, 2026-11-23, on the merged tree = the reviewed HEAD `578a2d5` + the reviewer's merge of `main` @ `7e109a0`, whose Part IV ended at M50; M53 since the gcft-170 worker's merge `ba25cf9` of `main` @ `41f72bb` after the approval, where gcft-171 and gcft-240 had meanwhile taken M51 and M52; **M57** since the worker's second merge, of `main` @ `0b05893` (2026-11-23), where gcft-291, gcft-342, gcft-263 and gcft-270 had meanwhile taken M53, M54, M55 and M56; filed by the gcft-170 worker, 2026-11-23, on `main` @ `227eb54` + gcft-170 as S55, S56 since the worker's merge with `main` @ `2df8545`, where gcft-228 had meanwhile taken S55, S57 since the reviewer's merge of `main` @ `7e109a0` at the gcft-170 review, where gcft-208 had meanwhile taken S56, S59 since the worker's merge `ba25cf9` of `main` @ `41f72bb` after the approval, where gcft-171 and gcft-240 had meanwhile taken S57 and S58, **S63** since the worker's second merge, of `main` @ `0b05893`, where gcft-291, gcft-342, gcft-263 and gcft-270 had meanwhile taken S59, S60, S61 and S62 — the gcft-170 commits `197207a` ("S55") and `c7e0069` / the task file's earlier `notes:` ("S56"), the gcft-170 review's ledger text in `TechDebt.md` ("S57", "M51"), and the merge commit `ba25cf9` with its `TechDebt.md` merge entry ("S59", "M53"), mean this row and M58 (M57 until the gcft-170 reviewer's merge of `main` @ `d71523e`, where gcft-294 had taken M57); import-minimal `module` probe of (a)–(b) run by the worker and re-run by the reviewer, see the S64 section) — S64 since the gcft-170 reviewer's merge of `main` @ `d71523e` (2026-11-23), where gcft-294 had taken S63 |
| S65 | A product of objects that are zero outside a set of indices is the product over that set (`CategoryTheory.Limits.Pi.isoSubtypeOfIsZero`, with its component lemma `Pi.isoSubtypeOfIsZero_hom_comp_π`; proof ready) | `CategoryTheory/Limits/Shapes/Products` (next to `Pi.mapIso`; with the import of `CategoryTheory/Limits/Shapes/ZeroObjects` for `IsZero`) | nothing sorried; the omission of the cohomologically trivial factors `v ∉ S` in `IsGlobalField.IdeleGroup.tateCohomologySIdelesIso` (`thm:s-idele-cohomology`, proved at gcft-174; PR = move) | proposed (→ `TechDebt.md` **M59**, numbered at the gcft-174 review, 2026-11-23, on the reviewed HEAD `1bea3a6`, which already contained `main` @ `8c800c1`, whose Part IV ends at M58 — no S/M collision; filed by the gcft-174 worker, 2026-11-23, on `main` @ `76c6a8e` + gcft-174; the import-minimal `module` probe (`/tmp/gcft174-review/S65.lean`: both declarations verbatim over `Mathlib.CategoryTheory.Limits.Shapes.Products` + `…/ZeroObjects` alone, 0 warnings, both axiom-clean) and the not-in-Mathlib greps re-run by the reviewer at `6c9a0a07`; the `exact?` gap under `import Mathlib` run by the worker; see the S65 section) |
| S66 | Cyclotomic and archimedean steps of a cyclic extension with prescribed local degrees: the cyclic quotient `(ZMod (2 ^ n))ˣ ⧸ ⟨τ⟩` for a unit `τ` of order `2` with `τ ≡ -1 mod 4` (`ZMod.isCyclic_units_two_pow_quotient_zpowers`), and its instance `τ = 2 ^ k - 1` (`ZMod.exists_isCyclic_units_two_pow_quotient_zpowers`); `q ^ d ≡ 1 mod ℓ ^ r` forces `ℓ ^ a ∣ d` once `q ^ ℓ ^ a ≤ ℓ ^ r` (`ZMod.pow_dvd_of_natCast_pow_eq_one`); `ℓ ^ b ∣ d c`, `0 < c ≤ D`, `a + D ≤ b` ⇒ `ℓ ^ a ∣ d` (`Nat.Prime.pow_dvd_of_pow_dvd_mul_of_le`); `ζ ^ (2 ^ k - 1) = -ζ⁻¹` for a primitive `2 ^ (k + 1)`-th root of unity (`IsPrimitiveRoot.pow_two_pow_sub_one_eq_neg_inv`); the fixed field of the kernel of `Gal(L/K) →* Q`, `Q` cyclic, is a cyclic subextension of degree `[L : K] / #ker` (`IntermediateField.exists_le_isCyclic_of_monoidHom`); a field containing `z - z⁻¹` for a root of unity `z` of order `N > 2` in an algebraic extension has only complex infinite places (`NumberField.InfinitePlace.isComplex_of_algebraMap_eq_sub_inv`); for an odd prime `ℓ`, `K(ζ_{ℓ^{k+1}}) / K` has a cyclic subextension of `ℓ`-power degree and index prime to `ℓ` (`IsPrimitiveRoot.exists_le_isCyclic_prime_pow`, on top of S61) (proofs ready) | `RingTheory/ZMod/UnitsCyclic` (next to `ZMod.isCyclic_units_two_pow_quotient_neg_one`), `FieldTheory/Finite/Basic` or `Data/ZMod/Units` (the order bound), `Data/Nat/Factorization/Basic`, `RingTheory/RootsOfUnity/PrimitiveRoots`, `FieldTheory/Galois/Basic` (next to `IntermediateField.exists_le_isCyclic_finrank_eq_of_dvd`, S61), `NumberTheory/NumberField/InfinitePlace/Ramification`, `NumberTheory/Cyclotomic/Gal` (the odd cyclotomic step, with S61's part) | nothing sorried; the Galois-theoretic, `2`-power and archimedean steps of `IsGlobalField.exists_isCyclic_forall_dvd_localDegree` (`thm:cyclotomic-local-degrees`, proved at gcft-264; PR = move) | proposed (→ `TechDebt.md` **M60** — M57 at the gcft-264 review, 2026-11-23, on the reviewed HEAD `c3764f5`, which already contained `main` @ `0b05893`, whose Part IV ended at M56 (no S/M collision then); **M60** since the gcft-264 worker's merge of `main` @ `91f45ed` after the review (2026-11-23), where gcft-294, gcft-170 and gcft-174 had meanwhile taken M57, M58 and M59; filed by the gcft-264 worker, 2026-11-23, on `main` @ `0b05893` + gcft-264 as S63, **S66** since the same merge, where gcft-294, gcft-170 and gcft-174 had meanwhile taken S63, S64 and S65 — the gcft-264 commits `b3df284`, `6a13e77`, `c3764f5` and the task file's `notes:` as of the review ("S63"), and the gcft-264 review's ledger text in `TechDebt.md` with its commit `ae498b2` ("S63", "M57"), mean this row and M60; the nine statements verbatim in an import-minimal `module` probe over seven Mathlib imports (with S61's lemma as the only non-Mathlib prerequisite), `#print axioms` `[propext, Classical.choice, Quot.sound]`; not-in-Mathlib greps at `6c9a0a07`; the probe (`/tmp/gcft264-review/S63probe.{lean,out}`, named in its S63 days: 9/9 axiom-clean, the only warning the long line of the probe's copy of S61's lemma), the greps and the `#print axioms` of all 23 node names re-run by the reviewer at `6c9a0a07`; see the S66 section) |
| S67 | Tate cohomology functors are additive: `(tateCohomologyFunctor n).Additive` (Mathlib has `(tateComplexFunctor R G).Additive` but not the composite with the homology functor, `tateCohomologyFunctor` being a plain `def`; one-line instance, proof ready) | `RepresentationTheory/Homological/TateCohomology/Basic` (next to the `Additive` instance of `tateComplexFunctor`) | nothing sorried; the local `have : (tateCohomologyFunctor n).Additive := by unfold tateCohomologyFunctor; infer_instance` in `IsGlobalField.IdeleGroup.tateCohomologyLocalFactorIso_inv_comp_tateCohomologySIdelesToSigma` (`thm:idele-cohomology`, proved at gcft-176), and the three identical local `have`s in CFT_clean (`TateCohomology/Annihilation.lean`, `GroupCohomology/Triviality/HomVanish.lean`, `TateCohomology/Duality/HomRepLayerPPartIso.lean`) | proposed (→ `TechDebt.md` **M61** — M60 at the gcft-176 review's first ledger commit `47b6da8`, 2026-11-24, on the merged tree `7accafc` = the reviewed HEAD `bf16995` + the reviewer's merge of `main` @ `84da5d4`, whose Part IV ended at M59; **M61** since the reviewer's second merge, of `main` @ `841f342`, where gcft-264 had meanwhile taken S66 and M60 — so this row is **S67** since that merge (S66 on the branch: the worker's commits `bee045a` / `bf16995`, the gcft-176 task file's `notes:` and the first ledger commit say S66 and mean this row); filed by the gcft-176 worker, 2026-11-23, on `main` @ `91f45ed` + gcft-176; the import-minimal `module` probe (`/tmp/gcft176-review/S66b.lean`: the instance verbatim over `Mathlib.RepresentationTheory.Homological.TateCohomology.Basic` alone, 0 warnings, axiom-clean) and the instance-search gap (`/tmp/gcft176-review/S66.lean`: `inferInstance` fails) re-run by the reviewer at `6c9a0a07`, with the not-in-Mathlib grep (`tateCohomologyFunctor` occurs in that one file only, whose `Additive` instance is `tateComplexFunctor`'s); the reviewer notes that the same instance also retires CFT_clean's `unfold tateCohomologyFunctor` in PR #65's `preservesColimitsOfShape_tateCohomologyFunctor` (`FilteredColimit.lean` l. 140) and two further CFT_clean `have` sites beyond the three the section lists (`ContCohomology/PrimeToOrderVanishing.lean` l. 121, `ClassFormations/TateLESLimitExactInput.lean` l. 178); see the S67 section) |
| S68 | A coproduct / product of zero objects is zero: `CategoryTheory.Limits.isZero_sigma : (∀ i, IsZero (f i)) → IsZero (∐ f)`, `isZero_pi : (∀ i, IsZero (f i)) → IsZero (∏ᶜ f)` in a category with zero morphisms (two-line proofs via `IsZero.iff_id_eq_zero` + `Sigma.hom_ext` / `Pi.hom_ext`, probe-compiled) | `CategoryTheory/Limits/Shapes/ZeroMorphisms` | the inline `Sigma.hom_ext` argument of `IsGlobalField.IdeleGroup.isZero_groupCohomology_one` (`thm:idele-h1`, proved at gcft-177); prospective: every "direct sum of vanishing local groups vanishes" step of Ch2–Ch7 | proposed (filed by the gcft-177 reviewer, 2026-11-24 → `TechDebt.md` M62, PR-ready) |
| S69 | Elements of a coproduct of modules are the finite sums of their components: `x = ∑ᶠ i, ι_i(π_i x)` in `∐ Z` (`ModuleCat.finsum_ι_π_apply`), the projections `Sigma.π` being `DirectSum.component` on the direct sum (`ModuleCat.coprodIsoDirectSum_inv_comp_π`); the components of `Sigma.mapIso` under the projections `Sigma.π` of a category with zero morphisms (`CategoryTheory.Limits.Sigma.mapIso_hom_comp_π`) (proofs ready; no new import). The Tate/ordinary comparison of S64 (d)'s `TateCohomology.tateCohomologyCoindIsoOfInjective` (`TateCohomology.tateCohomologyCoindIsoOfInjective_hom_comp_isoGroupCohomology`, with the `Fintype` bridge `TateCohomology.tateCohomologyFintypeIso_hom_comp_isoGroupCohomology`) travels with S64 (d) to CFT_clean, not a Mathlib ask | `Algebra/Category/ModuleCat/Products` (after `lof_coprodIsoDirectSum_inv`), `CategoryTheory/Limits/Shapes/ZeroMorphisms` (section `SigmaPi`, after `Sigma.ι_π`) | nothing sorried; the read-off of the pin `IsGlobalField.IdeleGroup.groupCohomologyTwoIso_hom_apply` (`c ↦ ∑ᶠ v, ι_v(c_v)`) from its components `groupCohomologyTwoIso_hom_comp_π`, and those components through the `Sigma.mapIso` of the comparison isomorphisms `Ĥ² ≅ H²` (`thm:idele-h2-local-brauer`, proved at gcft-178; PR = move) | proposed (→ `TechDebt.md` **M63**, numbered at the gcft-178 review, 2026-11-24, on the reviewed HEAD `f0cd99b` (on `main` @ `32d5bf2`), after `main` @ `be716bf`'s M62; filed by the gcft-178 worker, 2026-11-24, on `main` @ `32d5bf2` + gcft-178 as **S68** — renumbered **S69** at the gcft-178 review because `main` @ `be716bf`'s gcft-177 review had meanwhile filed S68 / M62 (the gcft-178 commits `3d2ef49` / `34e4c3f` / `f0cd99b` and the task file's `notes:` say "S68" and mean this row); the import-minimal `module` probes re-run by the reviewer from the committed text (`/tmp/gcft178-review/probe/S68b.lean` over `Mathlib.Algebra.Category.ModuleCat.Products` alone, `S68c.lean` over `Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms` alone: 0 warnings, 3/3 axiom-clean), the `exact?` gaps for the `Sigma.mapIso` and `coprodIsoDirectSum` statements (`probe/gap.lean`: both fail) and the not-in-Mathlib greps re-run by the reviewer at `6c9a0a07`; see the S69 section) |
| S70 | Artin–Schreier theory, generation half: a cyclic extension `L / K` of degree `p = char K` is `K⟮γ⟯` with `γ ^ p - γ ∈ K` (`exists_pow_sub_self_mem_range_adjoin_eq_top_of_isCyclic`; proof ready) | `FieldTheory/KummerExtension` (whose module docstring lists Artin–Schreier theory as a TODO), next to `exists_root_adjoin_eq_top_of_isCyclic` | nothing sorried; the first step of `thm:second-inequality-artin-schreier` (the node itself stays open, gcft-239 assessment) | proposed (→ `TechDebt.md` **M64**, numbered at the gcft-239 review, 2026-11-24, on the reviewed HEAD `8bedaad` ⊇ `main` @ `8ba5ccd`, whose Part IV ends at M63 and whose list here ends at S69 — no S/M collision; filed by the gcft-239 worker, 2026-11-23; import-minimal `module` probe over `Mathlib.FieldTheory.Galois.Basic` alone, 0 warnings, axiom-clean — re-run by the reviewer from the committed theorem text (`diff`-identical to the worker's `.lake/scratch/probe/S70.lean`; `/tmp/gcft239-review/S70probe.lean`), with the not-in-Mathlib grep and `#lint` (15 linters pass) at `6c9a0a07`; see the S70 section) |
| S71 | In an extension of degree one every unit is a norm: `(Units.map (Algebra.norm F : E →* F)).range = ⊤` when `Module.finrank F E = 1` (`Algebra.range_unitsMap_norm_eq_top_of_finrank_eq_one`; proof ready). Riding along, not Mathlib asks: the openness of local norm groups at finite places, `LocalField.isOpen_range_units_map_norm` with `LocalField.norm_mem_integer_iff` (local-cft dependency-change candidates, no proposal filed, nothing sorried on them), and at infinite places `NumberField.InfinitePlace.isOpen_range_unitsMap_norm` (Mathlib-shaped once its input `NumberField.InfinitePlace.IsRamified.mem_range_norm_iff`, `thm:arch-norm-index`, is upstream) | `RingTheory/Norm/Defs` (next to `Algebra.norm_algebraMap`; no new import); local-cft `LocalClassFieldTheory/Existence/NormSubgroup.lean` (next to `LocalField.continuous_units_map_norm`) for the two `LocalField` lemmas | nothing sorried; the degree-one steps of `IsGlobalField.closure_frobenius_eq_top` (`thm:frobenius-generate`, proved at gcft-229: the places outside `S` split completely in the cyclic subextension, so their units are local norms) and of `NumberField.InfinitePlace.isOpen_range_unitsMap_norm` (unramified infinite places); the two local-cft candidates are the finite-place half of `IsGlobalField.Place.isOpen_range_unitsMap_norm` (PR = move) | proposed (filed by the gcft-229 worker, 2026-11-24, on `main` @ `c9e60e0` + gcft-229 as S70, **S71** since the worker's merge with `main` @ `71bffc3`, where gcft-239 had meanwhile taken S70 — the gcft-229 commit `481f3f4` says "S70" and means this row; import-minimal `module` probe and the `exact?` gap under `import Mathlib` run by the worker, see the S71 section; the Lean docstrings cite the lemmas by name only; → `TechDebt.md` **M65**, numbered at the gcft-229 review, 2026-11-24, on the merged tree `5290cb0` = the reviewed HEAD `be63413` + the reviewer's merge of `main` @ `68f9311`, whose Part IV ends at M64 and whose list here ends at S70 — no S/M collision; the import-minimal `module` probe, the `exact?` gap under `import Mathlib` and the not-in-Mathlib grep re-run by the reviewer at `6c9a0a07`, see the reviewer paragraph of the S71 section — which also corrects the home of `LocalField.isOpen_range_units_map_norm` to local-cft's `Reciprocity.lean`) |
| S73 | A generating set of an elementary abelian `p`-group contains a basis: a commutative subgroup `H` of exponent dividing a prime `p` and order `p ^ n` generated by `f '' s` is generated by `f '' t` for a finite `t ⊆ s` with `#t = n` (`Subgroup.exists_finset_card_eq_closure_image_eq`; proof ready) | `GroupTheory/…` or `Algebra/Module/ZMod` (next to `AddCommGroup.zmodModule`; the probe needs `FieldTheory/Finiteness`, `Algebra/Module/ZMod`, `Algebra/Field/ZMod`) | nothing sorried; the basis step of `IsGlobalField.exists_finset_closure_frobenius_eq_fixingSubgroup` (`thm:chevalley-places`, proved at gcft-231: the Frobenius elements of the split places generate the `𝔽_p`-vector space `Gal(T/L)`, and `s - 1` of them, from distinct places, already do) | proposed (filed by the gcft-231 worker, 2026-11-24, on `main` @ `e44a4ef` + gcft-231 as S72, **S73** since the worker's merge with `main` @ `6c7ff7e`, where gcft-179 had meanwhile taken S72 (a section without an index row) — the gcft-231 commit `9caa194` says "S72" and means this row; import-minimal `module` probe and the `exact?` gap under `import Mathlib` run by the worker, see the S73 section; the Lean docstrings cite the suggestion without its number; → `TechDebt.md` **M66**, numbered at the gcft-231 review, 2026-11-24, on the reviewed HEAD `c1c1055` ⊇ `main` @ `6c7ff7e`, whose Part IV ends at M65 and whose list here ends at S72 (a CFT_clean candidate without an M-number) — no S/M collision; the import-minimal `module` probe re-run by the reviewer from the committed theorem text (`/tmp/review-231/probe/S73.lean` over `Mathlib.FieldTheory.Finiteness` + `Mathlib.Algebra.Module.ZMod` + `Mathlib.Algebra.Field.ZMod` alone: 0 warnings, axiom-clean) and the not-in-Mathlib grep re-run at `6c9a0a07` (the only "elementary abelian" lemma, `ZModModule.exists_submodule_subset_card_le`, is a Sylow-type cardinality bound); see the reviewer paragraph of the S73 section) |
| S74 | Fibrewise products / sums of a finitely supported function: `∏ᶠ b, ∏ᶠ (a) (_ : g a = b), f a = ∏ᶠ a, f a` for `g : α → β` and `f` with finite (multiplicative) support (`finprod_fiberwise`, `@[to_additive] finsum_fiberwise`; proof ready) — the `finprod` form of `Finset.prod_fiberwise_of_maps_to` | `Algebra/BigOperators/Finprod` (next to `finprod_mem_finset_product'`, which already uses `Finset.prod_fiberwise_of_maps_to` and `Finset.mulSupport_of_fiberwise_prod_subset_image`; no new import) | nothing sorried; the regrouping of the places `v'` of `K'` by `v = v'|_K` in `IsGlobalField.IdeleGroup.inv_res` and `IsGlobalField.IdeleGroup.inv_cor` (`thm:sum-local-inv-inf-res`, proved at gcft-262; PR = move) | proposed (→ `TechDebt.md` **M67** (M66 on the branch, **M67** since the same merge), numbered at the gcft-262 review, 2026-11-24, on the reviewed HEAD `2ca70d7` ⊇ `main` @ `6c7ff7e`, whose Part IV ended at M65 and whose list here ended at S71 in the table / S72 in the sections; `main` @ `49f7eba` (gcft-231) took S73 / M66 during the review, hence the renumbering; filed by the gcft-262 worker, 2026-11-24, on `main` @ `df6d01a` + gcft-262 as S73, **S74** since the reviewer's sync merge of `main` @ `49f7eba` at the gcft-262 review, where gcft-231's review had meanwhile taken S73 / M66 — the gcft-262 commits `e11f61c` / `2ca70d7`, the task file's `notes:` and the module docstring of `InvariantMap/SumLocal.lean` say "S73" and mean this row; import-minimal `module` probe and the `exact?` gap under `import Mathlib` run by the worker and RE-RUN by the reviewer from the committed text (`/tmp/review-262/S73probe.lean`: 0 warnings, 2/2 axiom-clean; `/tmp/review-262/gap.lean`: `exact?` fails on both forms), the not-in-Mathlib greps re-run at `6c9a0a07`, see the S74 section; the module docstring of `InvariantMap/SumLocal.lean` cites it as "S73" (meaning this row; a one-word follow-up for the next task touching that module, gcft-266), the declaration docstrings by lemma name only) |
| S75 | Adèles with bounded poles `IsGlobalField.AdeleRing.poleSubgroup (n : FinitePlace K → ℕ)` (`𝔸(D)`, open, exhausting `𝔸_K`), the adelic vanishing of `H¹` — `K + 𝔸(n) = 𝔸_K` for all `n ≥ n₀` with `n₀` finitely supported (`exists_sup_poleSubgroup_eq_top`, from the compactness of `𝔸_K/K`) — and the index formula `[K ∩ 𝔸(n') : K ∩ 𝔸(n)] = [𝔸(n') : 𝔸(n)]` there (`relIndex_comap_poleSubgroup`; all proved). Riding along, not Mathlib asks: the eight `LocalField.*` Artin–Schreier lemmas of gcft-239 session 2 (local-cft dependency-change candidates, no proposal filed, nothing sorried on them) and (U), the unramified normalisation of `LocalField.localReciprocityMap` — the local-cft dependency CHANGE the node needs (N1) | `NumberTheory/NumberField/AdeleRing` (after S6's cocompactness of `K`), or the future uniform `IsGlobalField` adèle ring; local-cft `Existence/ArtinSchreier{,Counting,Symbol}.lean` and `Reciprocity.lean` for the candidates | nothing sorried; Step 4 (a), (b) of `thm:second-inequality-artin-schreier` (gcft-239 session 2) — the replacement of the Riemann–Roch theorem in the count of global Artin–Schreier classes of bounded conductor; prospective: the FF genus / constant-field nodes | proposed (→ `TechDebt.md` **M68**, numbered at the gcft-239 second review, 2026-11-24, on the merged tree `57fdfb6` ⊇ `main` @ `f97849e`, whose Part IV ends at M67 and whose list here ends at S74 — no S/M collision; filed by the REVIEWER at that review (the gcft-239 session-2 commits `c069f51` / `e43fd30` record the local-cft candidates in the declaration docstrings and the task `notes:` Q10–Q11 but add no row here); the declarations proved axiom-clean in-repo, `#lint` clean, 0 warnings — my probes `/tmp/gcft239-review2/{axioms,lint}.out`; the not-in-Mathlib greps at `6c9a0a07`, see the S75 section) |
| S76 | The trace of a root of a monic irreducible polynomial (`Algebra.trace_eq_neg_finrank_mul_nextCoeff_of_aeval_eq_zero`: `Tr_{L/F}(β) = -[L : F(β)] · nextCoeff Q` and `deg Q · [L : F(β)] = [L : F]`) and Artin–Schreier theory's `℘(L) ∩ K = 𝔽_p a + ℘(K)` (`exists_eq_mul_add_pow_sub_of_pow_sub_eq`, the companion of S70); both proved. Riding along, not Mathlib asks: the local-cft dependency-change candidates of gcft-239 sessions 3–5 (`LocalField.artinSchreierHom`, `artinSchreierRange_inf_poleSubgroup_eq_map`, `relIndex_artinSchreierRange_poleSubgroup(_zero)`, `exists_eval_eq_pow_mul_one_add`, `addVal_eval_of_one_lt_valuation`, `artinSchreierSymbol_eval_of_one_lt_valuation`, `artinSchreierSymbol_inv_one_add_mul`, `artinSchreierSymbol_norm`) | `RingTheory/Trace/Basic` (next to `trace_eq_finrank_mul_minpoly_nextCoeff`); `FieldTheory/KummerExtension` or a new `FieldTheory/ArtinSchreier` (with S70); local-cft `Existence/ArtinSchreier{,Counting}.lean` for the candidates | nothing sorried; Steps 3 and 4 (e) of `thm:second-inequality-artin-schreier` (the reciprocity law, the local count) and the planned Step 5 | proposed (filed by the gcft-239 worker, session 5, 2026-11-24, on the branch merged with `main` @ `a66c944`; proved axiom-clean in-repo, 0 warnings; the not-in-Mathlib greps at `6c9a0a07`, see the S76 section; → `TechDebt.md` **M69**, numbered at the gcft-239 THIRD review, 2026-11-25, on the reviewed HEAD `1e4d118` ⊇ `main` @ `a66c944`, whose Part IV ends at M68 and whose list here ends at S75 — no S/M collision; `#print axioms` of both lemmas and the not-in-Mathlib greps re-run by the reviewer at `6c9a0a07`) |
| S77 | Characters to `𝔽_p` separate the points of a commutative group modulo a subgroup containing the `p`-th powers (`Subgroup.exists_monoidHom_zmod_ne_one_of_notMem`, no finiteness), a counting criterion for a map onto the `𝔽_p`-characters of a finite group (`AddMonoidHom.surjective_of_ker_le_of_card_le`), and the `p`-basis `K = Kᵖ(t)` of a global function field of characteristic `p` for any `t ∉ Kᵖ` (`IsGlobalField.exists_eq_sum_pow_mul_pow`); all proved. Riding along, not Mathlib asks: the adelic count of gcft-239 session 6 (with S75) and the local-cft dependency-change candidates of sessions 6–8 (`LocalField.mem_range_norm_of_artinSchreierSymbol_eq_one`, the local norm criterion, and the bookkeeping listed in the S77 section) | `GroupTheory/FiniteAbelian/Duality` (next to `CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity`); `NumberTheory/FunctionField` for the `p`-basis; with S75 for the adelic part; local-cft `Existence/ArtinSchreier{,Counting}.lean` for the candidates | nothing sorried; Step 5 of `thm:second-inequality-artin-schreier` (the assembly, the local and the global duality, (Δ)) | proposed (filed by the gcft-239 worker, session 8, 2026-11-25, on the branch ⊇ `main` @ `a66c944`; proved axiom-clean in-repo, 0 warnings, `#lint` clean in the six `SecondInequality/ArtinSchreier*` modules; the not-in-Mathlib greps at `6c9a0a07`, see the S77 section; → `TechDebt.md` **M70**, numbered at the gcft-239 THIRD review, 2026-11-25, on the reviewed HEAD `1e4d118` ⊇ `main` @ `a66c944` — no S/M collision; `#print axioms` of the three lemmas, `#lint` in the six modules (0 findings) and the not-in-Mathlib greps re-run by the reviewer at `6c9a0a07` — the `pBasis|p-basis` hits are substring false positives, `expMapBasis` / `GroupBasis`) |
| S78 | The exactness of `Ĥ⁻¹(G, C) → Ĥ⁰(G, A) → Ĥ⁰(G, B)` at `Ĥ⁰(G, A)` when `Ĥ⁻¹(G, C) = 0`, on elements: for `0 → A → B → C → 0` short exact in `Rep k G` (`G` finite), an element of `A` whose image in `B` is a norm `N_G b` is a norm (`TateCohomology.mem_range_norm_of_isZero_tateCohomology_neg_one`; proved). Riding along, not an upstream ask: the idèlic `IsGlobalField.IdeleGroup.map_norm_eq_prod_automorphisms` (`N_{L/K} : J_L → J_K` followed by `J_K → J_L` is `α ↦ ∏_σ σ α`), in-repo vocabulary, with S12 / S58 | CFT_clean, not Mathlib: `CFT/RepresentationTheory/Homological/TateCohomology/TateConnectingReprNeg.lean`, after `negSeam_pullback_diff_mem_norm_range` (+ `LongExactSequence`) — a dependency-change CANDIDATE, so no Part IV M-number | nothing sorried; the Tate step of `thm:hasse-norm` (`IsGlobalField.exists_norm_eq_of_forall_isLocalNorm`, proved at gcft-281) | proposed (proved axiom-clean in-repo at gcft-281, 0 warnings; import-minimal `module` probe over the two CFT_clean modules alone compiles, see the S78 section) |
| S79 | The relative Galois correspondence: for subgroups `N ⊴ H ≤ Gal(L/K)` of a finite Galois extension, `L^N / L^H` is Galois and restriction is an isomorphism `H/N ≃* Gal(L^N/L^H)` (`IsGalois.exists_mulEquiv_quotient_subgroupOf`, the relative form of `IsGalois.normalAutEquivQuotient`); the cyclic-layers criterion for the vanishing of `H¹` of a finite group: `H¹(H/N, A^N) = 0` on all cyclic layers `N ⊴ H ≤ G` gives `H¹(G, A) = 0` (`groupCohomology.isZero_H1_of_cyclic_layers`), with its `p`-group case by inflation–restriction (`groupCohomology.isZero_H1_of_isPGroup_of_cyclic_layers`); all proved | `FieldTheory/Galois/Basic` (after `IsGalois.normalAutEquivQuotient`); `RepresentationTheory/Homological/GroupCohomology/Functoriality` (after `groupCohomology.H1InfRes_exact`) for the `p`-group case; the general case needs CFT_clean's Sylow criterion `TateCohomology.isZero_tateCohomology_of_sylow_vanish` and is a CFT_clean CANDIDATE (with local-cft's `groupCohomology.natCard_H2_dvd_of_cyclic_layers` when that migrates) | nothing sorried; the three steps of `IsGlobalField.IdeleClassGroup.isZero_groupCohomology_one` (`thm:h1-idele-class-trivial`, proved at gcft-252: the cyclic layers of `C_L`, the `p`-group induction, the Sylow reduction); the cyclic layers of `thm:h2-idele-class-dvd` (proved at gcft-253, through the Galois lemma) | proposed (filed by the gcft-252 worker, 2026-11-25, on `main` @ `ea21adf` + gcft-252; import-minimal `module` probes of the three lemmas 0 warnings, axiom-clean; `exact?` fails on all three statements under `import Mathlib`; see the S79 section; the Lean docstrings cite the lemmas by name only; **S79** (S78 on the branch; **S79** since the reviewer's sync merge of `main` @ `908c8a3` at the gcft-252 review, where gcft-281 had meanwhile taken S78 — a CFT_clean candidate without an M-number); → `TechDebt.md` **M71** — the Mathlib half (the Galois lemma, the `p`-group case), numbered at the gcft-252 review, 2026-11-25, on the merged tree, whose Part IV ends at M70 — no M collision; the Sylow half stays a CFT_clean CANDIDATE without an M-number; `#print axioms` of the three lemmas, `#lint` in the module (0 errors in 11 declarations) and the kernel-closure measurement (CFT_clean / local-cft constant set identical to gcft-243's, +0 inherited) re-run by the reviewer) |
| S80 | Cyclotomic and cohomological facts used by the reciprocity law over `ℚ`: the Frobenius of `ℚ(ζ_m)` at a place over `p ∤ m` is `σ_p` (`IsCyclotomicExtension.Rat.galEquivZMod_frobenius`); the completion of `ℚ(ζ_n)` at a finite place is cyclotomic over `ℚ_v` (`IsCyclotomicExtension.completion`); a prime `q` with `ℓ` of order exactly `ℓ^k` modulo `q`, from `q ∣ Φ_{ℓ^k}(ℓ)` (`Nat.exists_prime_orderOf_eq_pow`); explicit periodicity for finite cyclic groups, every class of `H²(G, A)` being `a ∪ δχ` for a faithful character `χ` (`groupCohomology.exists_forall_eq_map_intHomOfInvariant_of_isCyclic`); all proved. Riding along, not a Mathlib ask: the naturality of local-cft's `Rep.intHomOfInvariant` (`m ↦ m • a`) in the coefficients (`Rep.intHomOfInvariant_comp`). Seam, NOT built (gcft-283 session 4), a local-cft CANDIDATE: local-cft's `groupCohomology.galoisUnitsMap` elaborates `groupCohomology.map` with the implicit target `B := Rep.of (Representation.ofMulDistribMulAction Gal(N/L) Nˣ)` (the unfolded `Rep.ofAlgebraAutOnUnits L N`, inferred from its anonymous `Rep.ofHom` coefficient over the carrier `Additive Mˣ`), so coefficient identities against it typecheck only at default transparency; stating `B` explicitly and naming the coefficient morphism at `Rep.res (galoisRestrictHom K L M N) (Rep.ofAlgebraAutOnUnits K M) ⟶ Rep.ofAlgebraAutOnUnits L N` with a `@[simp]` apply lemma is what a rewrite proof of the coefficient step of `groupCohomology.galoisUnitsMap_map_intHomOfInvariant` needs | `NumberTheory/NumberField/Cyclotomic/Galois` (Frobenius, next to `galEquivZMod_stabilizer`; Mathlib states it through `arithFrobAt`); `NumberTheory/Cyclotomic/Basic` or the completion files (completion); `RingTheory/Polynomial/Cyclotomic/Basic` (after `orderOf_root_cyclotomic_dvd`); the periodicity statement is a CFT_clean CANDIDATE (`FiniteCyclic/Periodicity.lean`, after `cyclic_periodicity`); the naturality lemma a local-cft CANDIDATE (`LocalClassFieldTheory/Reciprocity.lean`, after `Rep.intHomOfInvariant`); the `galoisUnitsMap` seam in local-cft's `Foundations/GaloisUnitsMap.lean` | nothing sorried; the steps of `Rat.inv_map_units_eq_zero` (`thm:sum-inv-zero-rat`, gcft-283); the seam: the one soft `change` of `groupCohomology.galoisUnitsMap_map_intHomOfInvariant` | proposed (filed by the gcft-283 worker, 2026-11-26; axiom-clean `[propext, Classical.choice, Quot.sound]`; → `TechDebt.md` **M72** — the Mathlib half (`galEquivZMod_frobenius`, `IsCyclotomicExtension.completion`, `Nat.exists_prime_orderOf_eq_pow`, `NumberField.InfinitePlace.apply_eq_or_eq_inv_of_mem_stabilizer`, `Group.Abelianization.map_injective_of_injective`), numbered at the gcft-283 review, 2026-11-27, on the reviewed HEAD `aed743a` ⊇ `main` @ `02005da`, whose Part IV ends at M71 — no S/M collision; the periodicity statement stays a CFT_clean CANDIDATE and `Rep.intHomOfInvariant_comp` + the `galoisUnitsMap` re-elaboration local-cft CANDIDATES, without M-numbers; `#print axioms` of the five Mathlib-half names and of `Rep.intHomOfInvariant_comp` re-run by the reviewer (`[propext, Classical.choice, Quot.sound]`; the latter `[propext, Quot.sound]`), the not-in-Mathlib greps at `6c9a0a07` re-run (`Cyclotomic/Galois.lean` has the decomposition group `galEquivZMod_stabilizer` but no pointwise Frobenius; no `IsCyclotomicExtension … adicCompletion`; no exact-order prime next to `orderOf_root_cyclotomic_dvd`; no `Abelianization.map_injective`); the `galoisUnitsMap` seam confirmed by the reviewer in local-cft's `Foundations/GaloisUnitsMap.lean` ll. 60–68 (implicit `B`, anonymous `Rep.ofHom`), a file carrying no marker of its own) |
| S81 | The corestriction of the Galois cohomology of units along a tower `K ⊆ K' ⊆ L` (`groupCohomology.galoisUnitsCor K L K' n : Hⁿ(Gal(L/K'), Lˣ) ⟶ Hⁿ(Gal(L/K), Lˣ)`: CFT_clean's `TateCohomology.cor` for the subgroup `Gal(L/K') ≤ Gal(L/K)`, the image of the injective `AlgEquiv.restrictScalarsHom`, after relabelling the group along `MonoidHom.ofInjective`; the coefficient map is the identity of `Lˣ`), the units analogue of the idèlic `IsGlobalField.IdeleGroup.cor`; defined, nothing proved about it beyond its commutation with `Lˣ → J_L` (in-repo vocabulary, `IsGlobalField.IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_cor`, by CFT_clean's `TateCohomology.cor_naturality`) | a local-cft CANDIDATE, not a Mathlib ask (`LocalClassFieldTheory/Foundations/GaloisUnitsMap.lean`, next to `groupCohomology.galoisUnitsMap`; field-generic, it needs only CFT_clean's `TateCohomology.cor`) | nothing sorried; the corestriction step of `NumberField.inv_map_units_eq_zero` (`thm:sum-inv-zero-cyclic`, gcft-273), the reduction of NSW (8.1.15) to `ℚ` | proposed (filed by the gcft-273 worker, 2026-11-27, on `main` @ `2d5d6f7` + gcft-273; axiom-clean `[propext, Classical.choice, Quot.sound]`; no Mathlib half, so no Part IV M-number; the honest route if local-cft wants it is an `upstream/local-cft/` series moving the definition verbatim; **reviewer addendum (gcft-273 review, 2026-11-27, on the merged tree `aafd0f6` ⊇ `main` @ `bf520f3`)**: `#print axioms` of `galoisUnitsCor`, the commutation square `IsGlobalField.IdeleClassGroup.groupCohomologyFunctor_map_shortComplex_f_comp_cor` (+ `_apply`) and `IsGlobalField.inv_galoisUnitsCor` re-run — all `[propext, Classical.choice, Quot.sound]`; the Mathlib grep at `6c9a0a07` confirms no group-COHOMOLOGY corestriction there (only group homology's, `GroupHomology/Functoriality.lean`), so no Part IV M-number; classification refined: the definition is as CFT_clean-shaped as local-cft-shaped — it is `TateCohomology.cor` along the injective `AlgEquiv.restrictScalarsHom K` after `MonoidHom.ofInjective`, the SAME block as gcft-179's `IdeleGroup.cor`, so the honest upstream form is the general `TateCohomology.corOfInjective (f : G' →* G) (hf : Function.Injective f) [Fintype (G ⧸ f.range)] (A : Rep k G) (A' : Rep k G') (φ : Rep.res (MonoidHom.ofInjective hf).symm.toMonoidHom A' ⟶ Rep.res f.range.subtype A) n : Hⁿ(G', A') ⟶ Hⁿ(G, A)` with its naturality in `φ` (a CFT_clean CANDIDATE, `TateCohomology/Corestriction.lean` after `cor`), of which both in-repo corestrictions are instances; carrier: the first task needing a third corestriction (none scheduled; `thm:global-inv-inf-res` is inflation / restriction only), else the PR cut — `TechDebt.md`, the gcft-273 Part III entry, **Where the difficulty lies** (2)) |
| S82 | The odd-degree Galois cohomology of the units of a cyclic extension vanishes: for a finite extension `E / F` of fields with cyclic automorphism group, `Hⁱ(Aut(E/F), Eˣ) = 0` for every odd `i` (`groupCohomology.isZero_groupCohomology_ofAlgebraAutOnUnits_of_odd`: Mathlib's periodic resolution of a finite cyclic group, `Rep.FiniteCyclicGroup.groupCohomologyIsoOdd`, gives `Hⁱ ≅ H¹`, which vanishes by Hilbert 90, `groupCohomology.H1ofAutOnUnitsUnique`; proved) | `RepresentationTheory/Homological/GroupCohomology/Hilbert90` (after `H1ofAutOnUnitsUnique`; it needs `…/GroupCohomology/FiniteCyclic` besides) | nothing sorried; `H³(G, Lˣ) = 0` is the right-exactness of the Brauer sequence of a cyclic layer (`IsGlobalField.IdeleClassGroup.groupCohomologyTwo_shortExact_of_isCyclic`), through which `IsGlobalField.IdeleClassGroup.invOfIsCyclic` is the map induced by the idèlic invariant map (`def:global-inv-cyclic`, proved at gcft-275) | proposed (filed by the gcft-275 worker, 2026-11-27, on `main` @ `5c8d41a` + gcft-275; axiom-clean `[propext, Classical.choice, Quot.sound]`; import-minimal `module` probe over the two Mathlib files 0 warnings; `exact?` fails under `import Mathlib`; see the S82 section; Mathlib-only, so a Part IV M-number is the reviewer's to assign); **reviewer addendum (gcft-275 review, 2026-11-27, on the reviewed HEAD `719a3bd` ⊇ `main` @ `027aff4`)**: → `TechDebt.md` **M73**, numbered on that tree, whose Part IV ends at M72 and whose `upstream-suggestions.md` ends at S81 on `main` — no S/M collision; `#print axioms` re-run by the reviewer (`[propext, Classical.choice, Quot.sound]`); the not-in-Mathlib greps at `6c9a0a07` re-run (`ofAlgebraAutOnUnits` only in `Rep/Basic.lean` and `Hilbert90.lean`; `groupCohomologyIsoOdd` only in `FiniteCyclic.lean`; no `IsZero (groupCohomology (Rep.ofAlgebraAutOnUnits …` anywhere); import-minimal `module` probe re-run by the reviewer over `Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90` ALONE — 0 warnings, axiom-clean; ONE CORRECTION to the row: at `6c9a0a07` `Hilbert90.lean` already `public import`s `GroupCohomology.FiniteCyclic` (l. 8) and uses `FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff` in `exists_div_of_norm_eq_one`, so the target needs NO new import — the lemma goes into `Hilbert90.lean` after `H1ofAutOnUnitsUnique` and before `variable {K L} [IsGalois K L]` (l. 114), with its own `[IsCyclic Gal(L/K)]`; see M73) |
| S83 | Norm residue symbols in towers: for `F ⊆ E ⊆ E'` with `E / F`, `E' / F` finite Galois over a nonarchimedean local field `F` and `x ∈ Fˣ`, `Group.Abelianization.map (groupCohomology.galoisRestrictHom F F E E') (LocalField.normResidueMulEquiv F E' (QuotientGroup.mk x)) = LocalField.normResidueMulEquiv F E (QuotientGroup.mk x)` (`LocalField.map_galoisRestrictHom_normResidueMulEquiv`; proved — NSW (3.1.8) Remark 5 for local-cft's class formation; for an isomorphism `E ≃ E'` over `F` it is the invariance of the symbol under isomorphisms of extensions) | a local-cft CANDIDATE, not a Mathlib ask (`LocalClassFieldTheory/Reciprocity.lean`, after `LocalField.normResidueMulEquiv_unramified`); its proof uses the in-repo cup-product formula `LocalField.char_normResidueMulEquiv_eq_inv_cup` (NSW (7.2.12), already a local-cft candidate) and the inflation of cup classes `groupCohomology.galoisUnitsMap_map_intHomOfInvariant` (S80), so it would move with them | nothing sorried; the transport step of `Padic.normResidueMulEquiv_cyclotomic` (`thm:local-symbol-cyclotomic`, gcft-271): the symbol of an abstract `ℚ_p(ζ_{p^r})` from that of the completion `ℚ(ζ_{p^r})_w` | proposed (filed by the gcft-271 worker, 2026-11-27, on `main` @ `027aff4` + gcft-271 as S82, **S83** since the worker's merge with `main` @ `a427bb2`, where gcft-275 had meanwhile taken S82 — the gcft-271 commits `6752f3a` / `0254926` say "S82" and mean this row; the Lean docstrings cite the suggestion without its number; axiom-clean `[propext, Classical.choice, Quot.sound]`; no Mathlib half, so no Part IV M-number; the honest route if local-cft wants it is an `upstream/local-cft/` series moving it together with its two inputs); **reviewer addendum (gcft-271 review, 2026-11-27, on the reviewed HEAD `fe56e15` ⊇ `main` @ `a427bb2`)**: re-verified — `#print axioms` of `LocalField.map_galoisRestrictHom_normResidueMulEquiv` re-run (`[propext, Classical.choice, Quot.sound]`); `grep` of local-cft at the pin `06df5981` confirms the gap (`LocalClassFieldTheory/Reciprocity.lean`: `def normResidueMulEquiv` l. 246, `normResidueMulEquiv_unramified` l. 452, no `galoisRestrictHom` / tower statement about the symbol anywhere); NSW (3.1.8) Remark 5 re-read (`/tmp/nsw_dl/nsw.txt` ll. 9862–9870: "recG/U is the composition of recG/V with the natural projection (G/V)ab → (G/U)ab") — the row's citation is exact; classification confirmed: a local-cft dependency-change CANDIDATE with no Mathlib half, hence NO Part IV M-number (the S81 precedent); its kernel closure's CFT_clean constants are a subset of the law-over-`ℚ`'s (the two `@[implicit_reducible]` wrappers `hTwoZInduced` / `hOneQZInduced` of CFT_clean's `HMinusTwoNaturality.lean` are used directly — inherited seams already in the closure since gcft-269, recorded in `TechDebt.md`, the gcft-271 Part III entry, **Inherited**); the natural carrier for the ONE `upstream/local-cft/` series (this lemma + gcft-269's `char_normResidueMulEquiv_eq_inv_cup` + S80's `galoisUnitsMap_map_intHomOfInvariant`) is the first Ch9 task that needs the symbol's functoriality in local-cft's vocabulary (`thm:artin-map-local` / `thm:finite-artin-local`); row-only like S80 / S81, no section) |
| S84 | Degree-two inflation–restriction along a Galois tower, generic in the coefficients: for `k ⊆ F ⊆ E` with `E / k` finite Galois and `F / k` normal, a `Gal(E/k)`-module `A` with `H¹(Gal(E/F), A) = 0` and a `Gal(F/k)`-module `B` mapping bijectively onto the `Gal(E/F)`-invariants of `A`, the inflation `H²(Gal(F/k), B) → H²(Gal(E/k), A)` (`groupCohomology.map` along `groupCohomology.galoisRestrictHom k k F E`) is injective with image the kernel of the restriction to `Gal(E/F)` — CFT_clean's `TateCohomology.infResComplexHigher` for `ker(Gal(E/k) → Gal(F/k))`, transported along `Gal(E/k)/ker ≅ Gal(F/k)` and `Gal(E/F) ≅ ker`. NOT built: the in-repo idèle-class instance `IsGlobalField.IdeleClassGroup.injective_galoisMap_two_and_range_eq_ker` (proved) follows line by line the proof of local-cft's PRIVATE units instance `groupCohomology.injective_galoisUnitsMap_two_and_range_eq_ker` (behind the public `injective_galoisUnitsMap_two` / `range_galoisUnitsMap_two_eq_ker`); the generic lemma would serve both | a local-cft CANDIDATE, not a Mathlib ask (`LocalClassFieldTheory/InvariantMap/Basic.lean`, generalising the private core; or `Foundations/GaloisUnitsMap.lean` next to `groupCohomology.galoisRestrictHom`, the lemma being field-generic and needing only CFT_clean) | nothing sorried; the inflation–restriction step of `IsGlobalField.IdeleClassGroup.range_inflation_eq_of_isCyclic` (`thm:h2-cyclic-comparison`, NSW (8.1.20), proved at gcft-276); prospective: `def:global-inv` (the independence of the cyclic choice) | proposed (filed by the gcft-276 worker, 2026-11-27, on `main` @ `a427bb2` + gcft-276 as S83, **S84** since the worker's merge with `main` @ `5f27284`, where gcft-271 had meanwhile taken S83 — the gcft-276 commits `6839f8e` / `bf39f81` and the task file's earlier `notes:` say "S83" and mean this row; the in-repo instance axiom-clean `[propext, Classical.choice, Quot.sound]`; no Mathlib half, so no Part IV M-number; see the S84 section); **reviewer addendum (gcft-276 review, 2026-11-27, on the reviewed HEAD `b95c245` ⊇ `main` @ `0022530`)**: re-verified — `#print axioms` of `IsGlobalField.IdeleClassGroup.injective_galoisMap_two_and_range_eq_ker` re-run (`[propext, Classical.choice, Quot.sound]`); the local-cft greps at the pin `06df598` re-run (`InvariantMap/Basic.lean`: `private theorem injective_galoisUnitsMap_two_and_range_eq_ker` l. 122 behind the public `injective_galoisUnitsMap_two` l. 243 / `range_galoisUnitsMap_two_eq_ker` l. 253; `infResComplexHigher_mono` hits exactly `InvariantMap/Basic.lean` l. 149 and `GroupCohomology/OrderBound.lean` l. 135) and the in-repo proof read side by side with the private core — the same `set A / r / H`, `hrs`, `hH`, `hvanish`, `hinf`, `hinfres`, `f` / `φ`, `j` / `ψ`, `hinfl` / `hres` skeleton, with exactly the three coefficient facts replaced (the units' Hilbert 90 → (8.1.12); `Fˣ ≅ (Eˣ)^H` → `C_L ≅ C_N^H` by `thm:idele-class-invariants`; `Eˣ → Eˣ` the inclusion → `map N N = id` by `map_comp` + injectivity) — so the measured duplication is real and the generic statement in the S84 section is the right shape; ONE PRECISION on the Mathlib clause: at `6c9a0a07` `GroupCohomology/Functoriality.lean` ll. 357–427 has the inflation–restriction COMPLEX `groupCohomology.HInfRes A S n` for every `n` with `[NeZero n]`, but `Mono (H1InfRes A S).f` and `H1InfRes_exact` are proved for `n = 1` only — the degree-two exactness is still CFT_clean's `TateCohomology.infResComplexHigher` alone, as the row says; classification confirmed (a local-cft dependency-change CANDIDATE with no Mathlib half, hence no Part IV M-number — the S81 / S83 precedent); ADDENDUM TO THE SERIES SHAPE: the group-side half of the functoriality lemma — `(groupCohomology.galoisRestrictHom K L M N).comp (groupCohomology.galoisRestrictHom L L' N N') = groupCohomology.galoisRestrictHom K L' M N'` under `[IsScalarTower M N N']` — is the same 10-line `ext σ x; apply (algebraMap M N').injective; simp only [MonoidHom.comp_apply, AlgEquiv.restrictNormalHom, MonoidHom.mk'_apply, AlgEquiv.restrictScalarsHom_apply]; rw [AlgEquiv.restrictNormal_commutes, …]` block in local-cft's `galoisUnitsMap_comp` (`Foundations/GaloisUnitsMap.lean` ll. 83–91) and in both in-repo `IsGlobalField.IdeleGroup.galoisMap_comp` / `IsGlobalField.IdeleClassGroup.galoisMap_comp` (gcft-276) — a public `groupCohomology.galoisRestrictHom_comp` next to `galoisRestrictHom` would factor all three and belongs in the same `upstream/local-cft/` series when it is cut; carrier unchanged (the first task needing the generic inflation–restriction in local-cft's vocabulary — candidates: `thm:layer-coeff-iso-inf-res`'s profinite layers, or `def:global-inv` if its independence argument needs the injectivity in a second shape — else the PR-cut sweep); `TechDebt.md`, the gcft-276 Part III entry, **Where the difficulty lies** (1)) |
| S85 | The order of CFT_clean's cyclic target `(1/n)ℤ/ℤ`: `ClassFieldTheory.natCard_cyclicTarget : n ≠ 0 → Nat.card (cyclicTarget n) = n` (one `rw [cyclicTarget, Nat.card_zmultiples, addOrderOf_cyclicGen hn]`, inlined today in CFT_clean's own `cyclicTargetAddEquivZMod` and three times in this repo) | a CFT_clean CANDIDATE, not a Mathlib ask (`CFT/NumberTheory/ClassFieldTheory/ClassFormations/FiniteLayerClassModule.lean`, next to `addOrderOf_cyclicGen`) | nothing sorried: the `rw` chains of `IsGlobalField.IdeleClassGroup.natCard_groupCohomology_two` (`thm:global-inv-iso`), `IsGlobalField.IdeleClassGroup.invOfIsCyclic` (`def:global-inv-cyclic`) and `ClassFieldTheory.exists_zsmul_eq_of_addOrderOf_eq` (`thm:sum-inv-zero-rat`, which goes through `cyclicTargetAddEquivZMod` + `Nat.card_zmod` instead) | proposed (filed by the reviewer at the gcft-278 review, 2026-11-27; the honest route is an `upstream/cft/` series with CFT_clean's own bookkeeping by the first task that needs it beyond a `rw`, or the operator at a CFT_clean PR-cut — worker brief rule 8) |
| S86 | The norm-residue isomorphism of a class module over an ABSTRACT surjection `f : H⁰(G, C) ⟶ Additive A` with `ker f = normSubmodule C` (the `IsGlobalField.IdeleClassGroup.quotientRangeNormMulEquiv` shape of gcft-313), instantiated once at CFT_clean's `finiteRec` / `finiteRec_ker` / `finiteRec_surjective`: the one-piece definition (local-cft's `LocalField.normResidueMulEquiv`, this repo's `ClassFieldTheory.unitsNormResidueMulEquiv`) costs ~46 s of kernel type checking per definition (worker measured, reviewer reproduced), the abstract-`f` shape 1 379 heartbeats | a CFT_clean / local-cft CANDIDATE, not a Mathlib ask (`CFT/NumberTheory/ClassFieldTheory/FiniteReciprocity/Reciprocity.lean` next to `finiteRec_ker`; then `LocalClassFieldTheory/Reciprocity.lean`) | nothing sorried: the ~46 s of `ClassFieldTheory.unitsNormResidueMulEquiv` (`Archimedean/InvariantMap.lean`, `thm:arch-norm-index`) and, upstream, of `LocalField.normResidueMulEquiv`; `LocalField.normResidueMulEquiv_mk_eq_finiteRec` (`SecondInequality/ArtinSchreierSymbol.lean`) would become a two-liner | proposed (filed by the reviewer at the gcft-313 review, 2026-11-27; a performance refactor with every existing header unchanged — travels with the next `upstream/cft/` or `upstream/local-cft/` series, or the operator at a PR-cut — worker brief rule 8) |
| S87 | An abelian extension of nonarchimedean local fields in which every unit is a norm is unramified: `LocalField.isUnramified_of_forall_addVal_eq_zero_mem_range_norm` (for `E / F` finite Galois with `[IsMulCommutative Gal(E/F)]`, `(∀ u : Fˣ, addVal F (ofMul u) = 0 → u ∈ (Units.map (Algebra.norm F : E →* F)).range) → IsUnramified F E`; proved by counting: `[Fˣ : N(Eˣ)] = #Gal(E/F)ᵃᵇ = [E : F] = e f` by local reciprocity, and the norm group contains the units and `N(π_E)`, of valuation `f`, so its index is at most `f`) — the converse of local-cft's `LocalField.IsUnramified.norm_units_surjective`; for an abelian extension, the fact NSW uses in the proof of (8.3.13) (the units map onto the inertia group) | a local-cft CANDIDATE, not a Mathlib ask (`LocalClassFieldTheory/Reciprocity.lean`, after `LocalField.normResidueMulEquiv_unramified`; its input `LocalField.addVal_norm` (`SecondInequality/ArtinSchreierSymbol.lean`, gcft-239, already a candidate) would move with it) | nothing sorried; the unramifiedness step of `NumberField.artinMapIdeal_prime_eq_frobenius` (`def:artin-map-ideals`, gcft-338), through `NumberField.Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm` (`C_K^𝔪 ≤ N_{L/K} C_L` ⇒ every `P ∤ 𝔪_f` unramified in `L`); prospective: the `⇐` half of `NumberField.dvd_conductor_iff_isRamified` at finite places (`thm:conductor-ramified`, gcft-337) | proposed (filed by the gcft-338 worker, 2026-11-27, on `main` @ `3445860` + gcft-338; axiom-clean `[propext, Classical.choice, Quot.sound]`; no Mathlib half, so no Part IV M-number; the honest route if local-cft wants it is an `upstream/local-cft/` series moving it together with `LocalField.addVal_norm`; row-only like S83, no section); **reviewer addendum (gcft-338 review, 2026-11-27, on the reviewed HEAD `3f96585` ⊇ `main` @ `d067d75`)**: re-verified — `#print axioms` of the lemma and of its consumer `NumberField.Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm` re-run (`[propext, Classical.choice, Quot.sound]`); local-cft at the pin `06df598` has no converse of `IsUnramified.norm_units_surjective` (`UnitsCohomology/Basic.lean` l. 766 is the only `norm_units` theorem; the `isUnramified_of_*` family — `Unramified/Basic.lean` l. 409 `isUnramified_of_isSplittingField`, `Unramified/Kummer.lean` l. 140 `isUnramified_of_pow_eq_of_adjoin_eq_top`, `InvariantMap/Basic.lean` l. 851 `isUnramified_of_eq_unramifiedOfDegree` — has no norm-group criterion); the lemma's inputs are all public local-cft API (`normResidueMulEquiv` l. 246 of `Reciprocity.lean`, `addVal` / `ramificationIdx_mul_inertiaDeg` / `isUnramified_iff_ramificationIdx_eq_one` of `Foundations/Basic.lean`, `uniformizerUnit` / `addVal_uniformizerUnit` of `UnitsCohomology/Basic.lean`) plus the in-repo `LocalField.addVal_norm` and `Group.Abelianization.equivOfIsMulCommutative` (S37's `IsMulCommutative` abelianisation, Mathlib has only `Group.Abelianization.equivOfComm` for `[CommGroup]`) — so the series is three declarations; the abelian hypothesis is genuinely needed (for general Galois `E / F` the count shows only the maximal abelian subextension unramified); classification confirmed (a local-cft dependency-change CANDIDATE with no Mathlib half, hence no Part IV M-number — the S83 / S85 / S86 precedent); carrier unchanged: the first task needing it in local-cft's vocabulary (gcft-337's finite `⇐` half is served in-repo by the consumer above and does not), else the PR-cut sweep; `TechDebt.md`, the gcft-338 Part III entry, **Where the difficulty lies** (1)); **worker addendum (gcft-337, 2026-11-28, on `main` @ `8462ba9` + gcft-337)**: the lemma and its consumer `NumberField.Modulus.isUnramifiedIn_of_congruenceSubgroup_le_range_norm` moved VERBATIM (same names, statements, proofs, docstrings and `-- blueprint: def:artin-map-ideals` anchors; the removed hunk of `ArtinMapIdeals.lean` is a byte-identical substring of the new `IdealTheoretic/Conductor.lean`) from `IdealTheoretic/ArtinMapIdeals.lean` to `IdealTheoretic/Conductor.lean`, right above their new consumer `NumberField.dvd_conductor_iff_isRamified` (`thm:conductor-ramified`, its finite `⇐` half), which that upstream module could not import from `ArtinMapIdeals.lean`; `#print axioms` unchanged `[propext, Classical.choice, Quot.sound]`; classification and carrier unchanged (the target is still local-cft's `Reciprocity.lean`), nothing sorried on it |
| S88 | A separability-free `Ideal.relNorm_eq_pow_of_isMaximal`: for Dedekind domains `R ⊆ S` with `[Module.Free ℤ R] [Module.Free ℤ S] [Module.Finite ℤ S]` (the hypotheses of Mathlib's `Ideal.absNorm_relNorm`), `P` maximal over `p` maximal, `Ideal.relNorm R P = p ^ P.inertiaDeg R` WITHOUT `[Algebra.IsSeparable (FractionRing R) (FractionRing S)]` — by comparing absolute norms (`absNorm_relNorm`, `absNorm_pow_inertiaDeg`, `exists_relNorm_eq_pow_of_isPrime`, `Nat.pow_right_injective` with `2 ≤ absNorm p`); alternatively an `Algebra.IsSeparable (FractionRing (𝓞 K)) (FractionRing (𝓞 L))` pathway for number fields (today even `Algebra (FractionRing (𝓞 K)) (FractionRing (𝓞 L))` does not synthesise) | `RingTheory/Ideal/Norm/RelNorm.lean` (`section absNorm`, after `absNorm_relNorm`) | the residue-field detour of `NumberField.relNorm_eq_pow_inertiaDeg_completion` (`thm:artin-reciprocity-ideals`, gcft-339; stated with local-cft's `LocalField.inertiaDeg` of the completions, which `LocalField.addVal_norm` produces — would become Mathlib's lemma + `FinitePlace.inertiaDeg_eq_localField` + a localisation comparison of `Ideal.inertiaDeg`); nothing sorried | proposed (filed by the reviewer at the gcft-339 review, 2026-11-27, on the reviewed HEAD `c2822df` ⊇ `main` @ `9ad08ae`; the argument proved in-repo in local-cft vocabulary — axiom-clean `[propext, Classical.choice, Quot.sound]` by the reviewer's `#print axioms`; not PR-ready verbatim, so no Part IV M-number; the `Algebra (FractionRing (𝓞 K)) (FractionRing (𝓞 L))` synthesis failure reproduced by the reviewer at `6c9a0a07`, `/tmp/rev339/probe.lean`) |
| S89 | The connected component of `1` of a compact Hausdorff group is the intersection of its open subgroups (`IsTopologicalGroup.connectedComponent_one_eq_iInter_openSubgroup`); splitting off a compact kernel along a continuous homomorphism with a continuous homomorphic section preserves "every element lying in all open subgroups of finite index lies in the connected component of `1`" (`ContinuousMonoidHom.mem_connectedComponent_one_of_rightInverse`); the closed balls `{x : ‖x‖^{m_w} ≤ c}` of `K_w` at an infinite place are compact (`NumberField.InfinitePlace.Completion.isCompact_setOf_nnnorm_pow_mult_le`) (proofs ready) | `Topology/Algebra/OpenSubgroup` (after `IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one`, no new import); with S44's `ContinuousMulEquiv.kerProdOfRightInverse`; `NumberTheory/NumberField/Completion/InfinitePlace` (no new import) | nothing sorried; the general inputs of `IsGlobalField.IdeleClassGroup.connectedComponent_one_eq_iInter_finiteIndex` (`thm:norm-group-connected-component`, NSW (8.2.1)(ii), proved at gcft-326; PR = move) and the soft-site retirement of `IsGlobalField.Place.isCompact_setOf_normalizedAbs_le` (`thm:idele-class-one-compact`, gcft-326) | proposed (filed by the gcft-326 worker, 2026-11-28, on `main` @ `9ad08ae` + gcft-326 as S88; **S89** since the worker's merge with `main` @ `fd26c04`, where the gcft-339 review had meanwhile taken S88 — the gcft-326 branch commit `5c8a6ff` and its probe file names `S88{a,b,c}.lean` ("S88") mean this entry; `exact?` under `import Mathlib` fails on all three, the import-minimal `module` probes elaborate verbatim, axiom-clean — see the S89 section); **reviewer addendum (gcft-326 review, 2026-11-28, on the reviewed HEAD `219c680` ⊇ `main` @ `fd26c04`)**: re-verified — the three probes `/tmp/gcft326/probe/S88{a,b,c}.lean` RE-RUN under the lakefile's options (`-DmaxSynthPendingDepth=3 -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`): all three elaborate, (a) and (c) with 0 warnings from a single import each, (b)'s two style warnings in its restated S44 scaffold; `#print axioms` `[propext, Classical.choice, Quot.sound]` ×3; Mathlib at `6c9a0a07` grepped by the reviewer: `connectedComponent` in `Topology/Algebra/` only in `Group/Subgroup.lean` / `Group/Basic.lean` / `Ring/Ideal.lean`, `exist_openSubgroup_sub_clopen_nhds_of_one` consumed only by `ClopenNhdofOne.lean` — the gap confirmed; the in-repo copies and the three names in the two nodes' `\lean{}` cross-checked; numbered **M74** (TechDebt.md Part IV; (b) stacks on S44 / M34); prospective consumer: gcft-327's FF half (`D_K = 1`) wants (a) on `C_K^0` with a basis of open subgroups — TechDebt.md, the gcft-326 Part III entry, **Where the difficulty lies** (1) |
| S90 | The separable closure of a real completion: at a real place `v`, `K_vˢᵉᵖ = K_v(j)` for a square root `j` of `-1` (`NumberField.InfinitePlace.Completion.exists_eq_algebraMap_add_algebraMap_mul`), and every `τ ≠ 1` in `Gal(K_vˢᵉᵖ/K_v)` acts as complex conjugation through every ring homomorphism `K_vˢᵉᵖ → ℂ` extending `K_v → ℂ` (`NumberField.InfinitePlace.Completion.apply_algEquiv_eq_conj_of_isReal`) | `NumberTheory/NumberField/Completion/InfinitePlace` | `thm:artin-map-local` (real places, gcft-318; nothing sorried on it) | proposed (filed by the gcft-318 worker, 2026-11-27, on `main` @ `6afdb4a` + gcft-318 as S87, S89 since the gcft-318 worker's merge with `main` @ `fd26c04` after the gcft-318 review (2026-11-27), where gcft-338 and gcft-339 had meanwhile taken S87 and S88 (the two rows above), **S90** since the gcft-318 reviewer's merge of `main` @ `c0c86e6` at the merge-race re-review (2026-11-28), where gcft-326 had meanwhile taken S89 (the row above) and M74 — the gcft-318 commit `069f249`, the task file's `notes:` as of the review, and the gcft-318 review's ledger text in `TechDebt.md` with its commit `c2bdfbc` ("S87") mean this row; the Lean docstrings cite the lemmas by name only; proved axiom-clean `[propext, Classical.choice, Quot.sound]` at gcft-318; → `TechDebt.md` **M75** (M74 at the gcft-318 review, 2026-11-27, on the reviewed HEAD `71f2381` ⊇ `main` @ `d067d75`, whose Part IV ended at M73; **M75** since the gcft-318 reviewer's merge of `main` @ `c0c86e6` at the merge-race re-review, 2026-11-28, where gcft-326's M74 had landed; "M74" in the gcft-318 texts means this entry); see the S90 section) |
| S91 | Nonarchimedean topological groups (every neighbourhood of `1` contains an open subgroup): the units of a field with a valuative topology (`IsValuativeTopology.instNonarchimedeanGroupUnits`), a restricted product of nonarchimedean groups along open subgroups (`RestrictedProduct.instNonarchimedeanGroup`, `@[to_additive]`) and a quotient of a nonarchimedean group (`QuotientGroup.instNonarchimedeanGroup`, `@[to_additive]`) are nonarchimedean (proofs ready) | `Topology/Algebra/ValuativeRel/Completion` (next to its `IsTopologicalDivisionRing` instance; + `Topology/Algebra/Group/Units`); `Topology/Algebra/RestrictedProduct/TopologicalSpace` (cofinite section, after the `IsTopologicalGroup` instance; + `Topology/Algebra/Nonarchimedean/Basic`); `Topology/Algebra/Nonarchimedean/Basic` (after `Prod.instNonarchimedeanGroup`, no new import) | nothing sorried; the general inputs of `IsGlobalField.IdeleGroup.nonarchimedeanGroup_of_charP` and `IsGlobalField.IdeleClassGroup.totallyDisconnectedSpace_of_charP` (`C_K` totally disconnected for a function field, hence `D_K = 1`), on which `IsGlobalField.injective_artinMap_of_charP` rests (`thm:artin-map-injective-mod-D`, NSW (8.1.26), proved at gcft-327; PR = move) | proposed (filed by the gcft-327 worker, 2026-11-28, on `main` @ `c0c86e6` + gcft-327 as S90; **S91** since the worker's merge with `main` @ `d769013`, where the gcft-318 merge-race re-review had meanwhile taken S90 — the gcft-327 branch commit `4e525bf` and the probe file names `S90{a,b,c}.lean` ("S90") mean this entry; axiom-clean `[propext, Classical.choice, Quot.sound]`; under `import Mathlib` `infer_instance` fails on all three and `exact?` on (a) and (c); import-minimal `module` probes elaborate verbatim with 0 warnings — see the S91 section; Mathlib-only, so a Part IV M-number is the reviewer's to assign); **reviewer addendum (gcft-327 review, 2026-11-28, on the reviewed HEAD `960020f` ⊇ `main` @ `d769013`)**: re-verified — the three probes `/tmp/gcft327/probe/S90{a,b,c}.lean` RE-RUN under the lakefile's options (`-DmaxSynthPendingDepth=3 -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`): all three elaborate with 0 warnings from their import-minimal headers, and their text is byte-identical to the in-repo declarations modulo the `_root_.` prefixes (Python `diff` by the reviewer); the gap probe `gap.lean` under `import Mathlib` RE-RUN: `infer_instance` fails on all three, `exact?` on (a) and (c); `#print axioms` `[propext, Classical.choice, Quot.sound]` ×5 incl. the two `@[to_additive]` companions; Mathlib at `6c9a0a07` grepped by the reviewer: `instance.*NonarchimedeanGroup` only in `Nonarchimedean/Basic.lean` (`Prod`) and `Analysis/Normed/Group/Ultra.lean` — the gap confirmed; numbered **M76** (TechDebt.md Part IV); two generality remarks for the PR recorded there — (b) over `SubgroupClass` like the rest of Mathlib's `section cofinite`, (a) possibly for any nonarchimedean topological division ring |
| S92 | The ring of integers of `ℚ` as `ℤ` and the ray class groups `Cl_{(m)∞}(ℚ)`: `𝓞 ℚ` is a principal ideal ring (`Rat.isPrincipalIdealRing_ringOfIntegers`, the term Mathlib's `Rat.classNumber_eq` inlines — upstream it would be an `instance`); its norm is `Rat.ringOfIntegersEquiv` (`Rat.norm_eq_ringOfIntegersEquiv`, `Rat.intCast_ringOfIntegersEquiv`), `#(𝓞 ℚ ⧸ (b)) = |b|` (`Rat.absNorm_span_singleton`), every ideal is generated by its absolute norm (`Rat.span_absNorm`, `Rat.span_natAbs`), coprimality and primality read on absolute norms (`Rat.isCoprime_span_natCast_iff`, `Rat.isCoprime_iff_coprime_absNorm`, `Rat.prime_absNorm`); two integers of the same sign congruent mod `m` have congruent absolute values (`ZMod.natCast_natAbs_eq_of_dvd_sub_of_mul_pos`); and, once ray class groups are in Mathlib (S-rows of `def:ray-class-group`), the explicit `Cl_{(m)∞}(ℚ) ≃* (ℤ/m)ˣ` (`Rat.fractionalIdealToZModUnits`, `Rat.rayClassGroupEquivZModUnits` with its pin `_apply`; proved) | `NumberTheory/NumberField/Basic` (next to `Rat.ringOfIntegersEquiv`; the `absNorm` lemmas need `RingTheory/Ideal/Norm/AbsNorm`), `Data/ZMod/Basic`; the ray class half with the ray class groups | nothing sorried; `thm:kronecker-weber` (gcft-340): the definition of `Rat.rayClassGroupEquivZModUnits` and the norm group `IsCyclotomicExtension.Rat.range_norm_eq_congruenceSubgroup` | proposed (*Renumbered S91 → **S92** and M76 → **M77** at the gcft-340 merge-race re-review's merge of `main` @ `800f39a`, 2026-11-28, where gcft-327 had meanwhile taken S91 (the row above) and M76; the gcft-340 worker's merge commit `396a5f7`, the gcft-340 task file's `notes:` and the gcft-340 texts in `TechDebt.md` as of that merge ("S91", "M76") mean this row and M77.* → `TechDebt.md` **M77** — M74 at the gcft-340 review, 2026-11-27, on the reviewed HEAD `496ca57` ⊇ `main` @ `fd26c04`, whose Part IV ended at M73 (no S/M collision then); **M76** since the gcft-340 worker's merge of `main` @ `d769013` after the review (2026-11-28), where gcft-326 and gcft-318 had meanwhile taken M74 and M75; filed by the gcft-340 worker, 2026-11-27, on `main` @ `fd26c04` + gcft-340 as S89, **S91** since the same merge, where gcft-326 and gcft-318 had meanwhile taken S89 and S90 (the two rows above) — the gcft-340 commits `f05d8eb`, `496ca57` and the task file's `notes:` as of the review ("S89"), and the gcft-340 review's ledger text in `TechDebt.md` with its commit `10014e9` ("S89", "M74", including the reviewer addendum below), mean this row and M76; axiom-clean `[propext, Classical.choice, Quot.sound]`; the name greps at `6c9a0a07` find none of the names, and under `import Mathlib` there `#synth IsPrincipalIdealRing (𝓞 ℚ)` fails and `exact?` does not close `Rat.absNorm_span_singleton` (worker's probe `/tmp/kw_scratch/M.lean`); the Lean docstrings cite the lemmas by name only; a Part IV M-number is the reviewer's to assign); **reviewer addendum (gcft-340 review, 2026-11-27, on the reviewed HEAD `496ca57` ⊇ `main` @ `fd26c04`)**: numbered **M74** (`TechDebt.md` Part IV) for the PR-ready `𝓞 ℚ ≃+* ℤ` half; `#synth IsPrincipalIdealRing (𝓞 ℚ)` re-probed by the reviewer under `import Mathlib.NumberTheory.NumberField.ClassNumber` at `6c9a0a07` — FAILS, as the worker says; `#print axioms` of all 24 names re-run (`[propext, Classical.choice, Quot.sound]`); CORRECTION to "the name greps find none of the names": the names are indeed absent, but Mathlib ALREADY has the CONTENT of the prime-ideal half — `Rat.HeightOneSpectrum.natGenerator (v : HeightOneSpectrum R) : ℕ`, `span_natGenerator`, `natGenerator_dvd_iff`, `prime_natGenerator`, `primesEquiv : HeightOneSpectrum R ≃ Nat.Primes` and `valuation_equiv_padicValuation` for `[IsIntegralClosure R ℤ ℚ]` (`Mathlib/NumberTheory/Padics/HeightOneSpectrum.lean` ll. 90–130, `#check`ed by the reviewer) — so `Rat.prime_absNorm` is the `absNorm` twin of `prime_natGenerator` and the upstream form is the bridge `Ideal.absNorm Q.asIdeal = Rat.HeightOneSpectrum.natGenerator Q` (`heightOneSpectrumToZModUnits` would then be `ZMod.unitOfCoprime (natGenerator P)`); the ray-class half (`fractionalIdealToZModUnits`, `rayClassGroupEquivZModUnits` + `_apply`) is NOT in M74 — it rests on the in-repo `NumberField.RayClassGroup` and waits for the S-rows of `def:ray-class-group`; two PR-time style points for the carrier: `isPrincipalIdealRing_ringOfIntegers` as an `instance`, and `range_norm_eq_congruenceSubgroup` without the redundant `[NumberField F]` (derivable by `NumberField.of_module_finite`) |
| S93 | The local reciprocity map on a finite Galois extension, along an embedding: for a finite Galois `E / F` over a nonarchimedean local field `F`, `x ∈ Fˣ`, a lift `τ ∈ G_F` of `rec_F(x) ∈ G_Fᵃᵇ` (`LocalField.localReciprocityMap`) and an `F`-embedding `j : E → Fˢᵉᵖ`, `LocalField.normResidueMulEquiv F E (QuotientGroup.mk x) = Group.Abelianization.of ρ` for `ρ = j⁻¹ τ j ∈ Gal(E/F)` (`LocalField.normResidueMulEquiv_eq_of_mk_eq_localReciprocityMap`; proved — NSW (7.2.11) with (3.1.8) Remark 5: the profinite symbol `( , k)` restricts to the finite symbols `( , K|k)`, here for an abstract `E` embedded in `Fˢᵉᵖ`; the fixing group `U` of `j(E)` is open normal, `rec_F` on the layer `G_F/U` is the symbol of `F_U / F`, and `E ⊆ F_U` along `j` is a tower) | a local-cft CANDIDATE, not a Mathlib ask (`LocalClassFieldTheory/Reciprocity.lean`, after `LocalField.localReciprocityMap_injective`); its two inputs are S83's tower lemma `LocalField.map_galoisRestrictHom_normResidueMulEquiv` and the layer comparison `LocalField.map_abelianizedProj_localReciprocityMap` (`SecondInequality/ArtinSchreierSymbol.lean`, gcft-239, itself a local-cft candidate), so it would travel with S83's one `upstream/local-cft/` series | nothing sorried; the local step of `IsGlobalField.artinMap_ofCompletion` (`thm:artin-map-local`, finite places, gcft-317), through the in-repo `IsGlobalField.Place.map_restrictGal_localSymbol_inl_of_mk_eq_localReciprocityMap` (the local symbol at a finite place is a lift of `rec_{K_v}(x)` restricted along any `K`-embedding `L → K_vˢᵉᵖ`, the counterpart of gcft-318's real-place `IsGlobalField.Place.map_restrictGal_localSymbol_of_isReal`) | proposed (filed by the gcft-317 worker, 2026-11-28, on `main` @ `fd26c04` + gcft-318 (its merge `4d3c3b8`) + gcft-317 as S90, S91 since the gcft-317 worker's merge with `main` @ `d769013`, where gcft-326 had meanwhile taken S89 and gcft-318's real-completion row had become S90, S92 since the gcft-317 worker's merge `3577af5` with `main` @ `800f39a`, where gcft-327 had meanwhile taken S91, **S93** since the gcft-317 worker's merge with `main` @ `b65a1c8`, where gcft-340 had meanwhile taken S92 — the gcft-317 commits `207e96a` / `1c0cb71` say "S90", its merge `d8026ac` and the task notes written up to it say "S91", its merge `3577af5` and the notes commit `5ef8d3c` say "S92", and all mean this row; axiom-clean `[propext, Classical.choice, Quot.sound]`; no Mathlib half, so no Part IV M-number; the Lean docstring cites it as a local-cft candidate without its number; row-only like S83 / S87, no section; carrier: the S83 series when it is cut, else the PR-cut sweep); **reviewer addendum (gcft-317 review, 2026-11-28, on the reviewed HEAD `4b08880` ⊇ `main` @ `b65a1c8`)**: re-verified — `#print axioms` of `LocalField.normResidueMulEquiv_eq_of_mk_eq_localReciprocityMap`, of its consumer `IsGlobalField.Place.map_restrictGal_localSymbol_inl_of_mk_eq_localReciprocityMap` and of `IsGlobalField.artinMap_ofCompletion` `[propext, Classical.choice, Quot.sound]` (×6 with the node's three other probed names); local-cft's `Reciprocity.lean` at the pin `06df5981` has NO such lemma (its `localReciprocityMap` API is `_apply`, `denseRange_`, `_eq_one_iff`, `abelianizedProj_…_eq_one_iff`, `_injective` — grepped by the reviewer), so the row is a genuine addition; its two inputs are in-repo local-cft candidates too (S83's tower lemma and gcft-239's `map_abelianizedProj_localReciprocityMap`, `thm:second-inequality-artin-schreier`'s `\lean{}`), so the carrier is ONE `upstream/local-cft/` series for the three; the worker's kernel-time finding (inlined `haveI` instances 0.1 s vs `have`-bound 8 s) RE-MEASURED by the reviewer (`/tmp/rev317/probe_kernel.lean`: type checking 90–112 ms vs 8.02 s) and recorded as a Part II field note; a local-cft candidate, so no Part IV M-number (the S83 / S87 precedent) |
| S94 | `Ẑ` as the Galois group of a procyclic tower: for a profinite group `P` and `g : P` with `Dense (Subgroup.zpowers g : Set P)` and an open normal `U` with `orderOf (QuotientGroup.mk g : P ⧸ U) = n` for every `n ≥ 1`, `ProfiniteGrp.ProfiniteCompletion.lift (GrpCat.ofHom (zpowersHom P g))` is an isomorphism, packaged as `completion (GrpCat.of (Multiplicative ℤ)) ≃ₜ* P` with `etaFn _ (Multiplicative.ofAdd (1 : ℤ)) ↦ g` — the generic form of local-cft's `galMaximalUnramifiedEquivZHat` and of this repository's `zHatEquivGalMaximalConstantExtension` (`FunctionField/ArtinMap.lean`, gcft-344), the same ≈ 95-line argument written twice | `Topology/Algebra/Category/ProfiniteGrp/Completion` (after `lift_unique`) or a new `…/ProfiniteGrp/Procyclic` | nothing sorried; `zHatToGalMaximalConstantExtension_surjective` / `_injective` / `zHatEquivGalMaximalConstantExtension` here and local-cft's `zHatToGalMaximalUnramified_surjective` / `_injective` / `galMaximalUnramifiedEquivZHat` become one application each | proposed (filed by the reviewer at the gcft-344 review, 2026-11-28 → `TechDebt.md` **M78**; not drafted in-repo in its generic form — the two instances are proved axiom-clean); **reviewer addendum (gcft-344 REVISION review, 2026-11-28, on the reviewed HEAD `4adf16c` ⊇ `main` @ `8e06742`)**: the in-repo instance is now COMPLETE — all 32 `\lean{}` names of `thm:ff-hilbert-class-field` `[propext, Classical.choice, Quot.sound]` (the pin `galMaximalConstantExtensionEquivZHat_frobenius` restated with `(Multiplicative.ofAdd (1 : ℤ))` and proved), `\leanok` on the node; the Mathlib statement above should carry the same ascription in its `_etaFn_ofAdd_one` pin (a bare `Multiplicative.ofAdd 1` against the carrier `↑(GrpCat.of (Multiplicative ℤ))` elaborates as the identity — TechDebt.md Part II, **A pinned statement can be FALSE by elaboration alone …**); status unchanged |
| S95 | Euler products over the ideals of a Dedekind domain: a completely multiplicative, absolutely summable `f : Ideal R →*₀ F` (`F` a complete normed field) has `HasProd (fun P : HeightOneSpectrum R ↦ (1 - f P.asIdeal)⁻¹) (∑' I, f I)` (`IsDedekindDomain.eulerProduct_completely_multiplicative_hasProd`), with the finite version over the ideals factored over a finite set of primes (`IsDedekindDomain.summable_and_hasSum_factoredIdeals_prod_geometric`, through the one-prime-at-a-time factorisation `IsDedekindDomain.bijective_pow_mul_factoredIdeals`); and the absolute convergence of the Dedekind zeta series, `Summable fun I : Ideal (𝓞 K) ↦ (Ideal.absNorm I : ℝ) ^ (-σ)` for `1 < σ` (`NumberField.summable_absNorm_rpow_neg`; proofs ready) | a new `NumberTheory/EulerProduct/DedekindDomain` (next to `Basic`, the `ℕ` version); `NumberTheory/NumberField/DedekindZeta` | nothing sorried; `thm:hecke-l-convergence` (proved here, gcft-352: absolute convergence and the Euler product of `L(s, χ)`; PR = move of the generic half, ≈ 200 lines of `Analytic/RayClassCharacter.lean`) | proposed (filed by the gcft-352 worker, 2026-11-28, on `main` @ `c7f0fb3` + gcft-352; axiom-clean `[propext, Classical.choice, Quot.sound]`; the not-in-Mathlib greps run by the worker, see the S95 section; a Part IV M-number is the reviewer's to assign); **reviewer addendum (gcft-352 review, 2026-11-28, on the reviewed HEAD `7ba1aa0` ⊇ `main` @ `c7f0fb3`)**: numbered **M79** (`TechDebt.md` Part IV; Part IV ended at M78 and this file at S94 on `main` — no S/M collision); `#print axioms` of all 18 `\lean{}` names of `thm:hecke-l-convergence` re-run (18 × `[propext, Classical.choice, Quot.sound]`); the not-in-Mathlib greps re-run at `6c9a0a07` — `factoredIdeals` / `absNorm.*rpow` / `rpow.*absNorm` nowhere, `EulerProduct/` `ℕ`-only, and the one `Summable` of `NumberTheory/NumberField/` (`DirichletDensity.lean` l. 134) is a `by_cases` hypothesis over PRIMES inside a proof, not a theorem; the kernel closure of the 18 names (66 717 constants) has 0 CFT_clean / 0 local-cft constants, so the ask is pure Mathlib; two cut-time cosmetics recorded in M79: `K` EXPLICIT in `summable_absNorm_rpow_neg` (it occurs only in the conclusion — the in-repo copy takes it from a section `variable {K : Type}`), and the copied first step of `tendsto_sub_one_mul_dedekindZeta_nhdsGT` split off as its own lemma with the companion `LSeriesSummable (fun n ↦ (Nat.card {I // absNorm I = n} : ℂ)) s` for `1 < s.re` (the proof's local `hL`); status unchanged |
| S96 | The factorisation of `ζ_L` and its generic inputs: regrouping an unconditional product along a map with finite fibres (`HasProd.finprod_fiberwise`, the finite-fibre companion of `HasProd.tprod_fiberwise`, valid in any regular commutative topological monoid); a product over the homomorphisms trivial on the kernel of a surjection is a product over the homomorphisms of its target (`MonoidHom.finprod_ker_le_ker_eq_finprod_comp`, through `MonoidHom.liftOfSurjective`); `∏_{η ^ n = 1} (1 - η X) = 1 - X ^ n` (`IsPrimitiveRoot.prod_nthRootsFinset_one_sub_mul`); `∏_{ψ : A →* ℂˣ} (1 - ψ(τ) X) = (1 - X ^ orderOf τ) ^ (#A / orderOf τ)` for a finite commutative group `A` (`CommGroup.finprod_one_sub_apply_mul`); finitely many height-one primes over a given one (`IsDedekindDomain.HeightOneSpectrum.finite_setOf_under_eq`); and, on top of S95, `ζ_K(s) = ∑_𝔞 N𝔞^{-s} = ∏_𝔭 (1 - N𝔭^{-s})⁻¹` for `Re s > 1` (`NumberField.summable_norm_absNorm_cpow_neg`, `NumberField.dedekindZeta_eq_tsum_absNorm_cpow_neg`, `NumberField.dedekindZeta_eulerProduct_hasProd`) (proofs ready) | `Topology/Algebra/InfiniteSum/Constructions`; `Algebra/Group/Subgroup/Basic` (or `Algebra/BigOperators/Finprod`); `RingTheory/Polynomial/Cyclotomic/Basic`; `GroupTheory/FiniteAbelian/Duality`; `RingTheory/DedekindDomain/Ideal/Lemmas`; `NumberTheory/NumberField/DedekindZeta` (after S95) | nothing sorried; `thm:zeta-factorisation` (proved here, gcft-355; PR = move of the eight generic / zeta declarations, ≈ 200 lines of `Analytic/Nonvanishing.lean`) | proposed (filed by the gcft-355 worker, 2026-11-28, on `main` @ `b37ed3a` + gcft-355; axiom-clean `[propext, Classical.choice, Quot.sound]`; the not-in-Mathlib greps run by the worker, see the S96 section; a Part IV M-number is the reviewer's to assign); **reviewer addendum (gcft-355 review, 2026-11-28, on the reviewed HEAD `71e9bc1` ⊇ `main` @ `b37ed3a`)**: numbered **M80** (`TechDebt.md` Part IV; Part IV ended at M79 and this file at S95 on `main` — no S/M collision); `#print axioms` of all 13 `\lean{}` names of `thm:zeta-factorisation` re-run (13 × `[propext, Classical.choice, Quot.sound]`); the not-in-Mathlib greps re-run at `6c9a0a07` — `finprod_fiber*` nowhere, `liftOfSurjective` only inside `DirichletCharacter/Basic.lean`'s proofs, `nthRootsFinset` ∧ `one_sub` only `CyclotomicUnits.lean`'s associated-differences lemma, `FiniteAbelian/Duality.lean` without any product over characters, no finiteness of the fibres of `HeightOneSpectrum.under`, `DedekindZeta.lean` without `tsum` / `HasProd` / `eulerProduct`; the kernel closure of the five generic lemmas and the three zeta lemmas (71 351 constants, walked by the reviewer) has 0 local-cft constants and EXACTLY ONE CFT_clean constant, `ContinuousCohomology.instFintypeSubtypeMemSubgroup_cFT_4` — CFT_clean's GLOBAL `noncomputable instance : Fintype V := Fintype.ofFinite _` for `[Finite G] (V : Subgroup G)` (`ContCohomology/Deflation.lean`), captured by instance synthesis at the `Nat.card_eq_fintype_card` step of `CommGroup.finprod_one_sub_apply_mul` on `↥(domRestrictHom (zpowers τ) ℂˣ).ker`, marker-free, a `Subsingleton` datum (the gcft-233 `layerBridge_subgroupOf_normal` pattern, TechDebt.md Part II) — while the node's 5486 / 756 enter only through the arithmetic layer's `artinMapIdeal`; the worker's import-minimal probe `/tmp/gcft355/ProbeS96.lean` RE-RUN by the reviewer under the lakefile's options: the five generic lemmas byte-identical to the in-repo text (Python `re`), elaborate with 0 warnings under Mathlib-only imports and `#print axioms` `[propext, Classical.choice, Quot.sound]` ×5 there — Mathlib's own `Fintype` instance closes the same goal, so the ask is pure Mathlib; three cut-time cosmetics recorded in M80: `CommGroup.finprod_one_sub_apply_mul` for any field with `HasEnoughRootsOfUnity F (Monoid.exponent A)` in place of `ℂ`, `K` EXPLICIT in the three zeta lemmas (M79's cosmetic (a) again), and a `Finite {Q // Q.under A = P}` instance companion to `finite_setOf_under_eq`; status unchanged |
| S97 | Lattice points of a translated lattice: for a lattice `L`, `β : E`, a cone `X` and `F` homogeneous of degree `dim E` with `{x ∈ X | F x ≤ 1}` bounded, measurable, of null frontier, `#({x ∈ X | F x ≤ c} ∩ (β +ᵥ L)) / c → vol {x ∈ X | F x ≤ 1} / covolume L` (`ZLattice.covolume.tendsto_card_le_div_vadd'`, `''`; via the translated-grid Riemann sums `BoxIntegral.unitPartition.shiftedPrepartition`, `tendsto_card_vadd_div_pow_atTop_volume'`); the same in the orthants of the fundamental cone (`NumberField.mixedEmbedding.realOrthant`, `tendsto_card_le_div_vadd_realOrthant`), and `card_isPrincipal_dvd_norm_le` with a unit-invariant condition on the generators (`fundamentalCone.card_isPrincipal_dvd_norm_le_and`); three generic `Ideal` lemmas (`Ideal.isUnit_quotient_mk_iff_isCoprime`, ...; proofs ready) | `Analysis/BoxIntegral/UnitPartition`, `Algebra/Module/ZLattice/Covolume`; `NumberTheory/NumberField/CanonicalEmbedding/{Basic,FundamentalCone}`; `RingTheory/Ideal/Quotient/Operations` | nothing sorried; `thm:lattice-translate-count`, `thm:fundamental-cone-count` (proved here, gcft-353) and through them `thm:ray-class-ideal-count`, `NumberField.partialZeta_residue` (PR = move of `Analytic/LatticeCount.lean`, `Analytic/FundamentalConeCount.lean`, ≈ 750 lines) | proposed (filed by the gcft-353 worker, 2026-11-28, on `main` @ `b37ed3a` + gcft-353 as S96; **S97** since the worker's merge of `main` @ `0778605`, where gcft-355 had meanwhile taken S96; axiom-clean `[propext, Classical.choice, Quot.sound]`; the not-in-Mathlib greps run by the worker, see the S97 section; a Part IV M-number is the reviewer's to assign); **reviewer addendum (gcft-353 review, 2026-11-28, on the reviewed HEAD `3d0ea77` ⊇ `main` @ `0778605`)**: numbered **M81** (`TechDebt.md` Part IV; Part IV ended at M80 and this file at S97 on the merged tree — no S/M collision); `#print axioms` of the pinned theorem and the seven node heads re-run (`[propext, Classical.choice, Quot.sound]`), and the kernel closure of ALL 56 names of the three nodes + `partialZeta_residue` walked by the reviewer (66 843 constants, axioms exactly the three, **0 CFT_clean / 0 local-cft constants** — the ask is pure Mathlib); the two Mathlib-only modules RE-COMPILED from source under the lakefile's options: 0 warnings; the not-in-Mathlib greps re-run at `6c9a0a07` — `shiftedTag` / `shiftedPrepartition` / `realOrthant` / `vaddEquiv` / `tendsto_card_le_div_vadd*` / `tendsto_card_vadd_div_pow*` / `card_isPrincipal_dvd_norm_le_and` / `isUnit_quotient_mk_iff_isCoprime` / `isCoprime_span_singleton_of_sub_one_mem` / `mem_of_mul_mem_of_isCoprime` / `card_le_eq_sum_Icc_card_eq` / `finite_integerSet_norm_le` / `smul_setOf_le_one` / `vadd_mem_smul_iff` nowhere (0 declaration hits each), and the four Mathlib helpers re-proved here as public lemmas confirmed `private` upstream (`tendsto_card_le_div''_aux` `Covolume.lean` l. 249, `frontier_equivFun` l. 307, `tendsto_card_div_pow₁–₆` `UnitPartition.lean` ll. 360–487); two cut-time cosmetics recorded in M81: `realOrthant` may be stated through Mathlib's `negAt s '' plusPart`, and the modules' three `convert` closers + one deletable `change` (soft sites, annotated in `dashboard/annotations.json` with measured alternatives — Mathlib's own `tendsto_card_le_div'` closes with the same `convert`) are cleaned at the move; a note for the second PR: gcft-354's continuation needs the same count WITH A RATE (`O(x^{1 − 1/[K:ℚ]})`, a Lipschitz-parametrised frontier of `normLeOne ∩ realOrthant`), which neither this ask nor Mathlib provides; status unchanged |
| S98 | The Lipschitz principle for translated lattices: if the frontier of `{x ∈ X | F x ≤ 1}` (`X` a cone, `F` homogeneous of degree `d = dim E`) is covered by the images of the frontier of the unit cube of `ℝ^d` under finitely many Lipschitz maps, `#({x ∈ X | F x ≤ c} ∩ (β +ᵥ L)) = c · vol {x ∈ X | F x ≤ 1} / covolume L + O(c ^ (1 - 1 / d))` (`ZLattice.covolume.isBigO_card_le_sub_vadd'`, `''`; on the grid, `BoxIntegral.unitPartition.abs_card_shiftedTag_mem_sub_le` (the error is at most the number of boxes meeting the frontier) and `exists_finset_index_mem_of_lipschitzOnWith` (a Lipschitz image of the unit cube of `ℝ^k` meets `O(n^k)` boxes of side `1/n`), `isBigO_card_vadd_div_mem_sub`; with `IsPreconnected.inter_frontier_nonempty`); the frontier of `normLeOne K` (and of its parts in the orthants) is covered by the images of the frontier of the unit cube of `ℝ^{[K:ℚ]}` under the smooth maps `fundamentalCone.mixedParam η` (`frontier_normLeOne_subset`, `frontier_normLeOne_inter_realOrthant_subset`), whence `NumberField.mixedEmbedding.isBigO_card_le_sub_vadd_realOrthant` (proofs ready) | `Analysis/BoxIntegral/UnitPartition`, `Algebra/Module/ZLattice/Covolume`; `NumberTheory/NumberField/CanonicalEmbedding/NormLeOne`; `Topology/Connected/Basic` | nothing sorried; `thm:lattice-translate-count-error`, `thm:fundamental-cone-count-error` (proved here, gcft-354) and through them `thm:ray-class-ideal-count-error`, `NumberField.RayClassCharacter.LSeries_differentiableAt_of_ne_one` (PR = move of `Analytic/LatticeCountError.lean`, `Analytic/FundamentalConeCountError.lean`, ≈ 1000 lines, after S97) | proposed (filed by the gcft-354 worker, 2026-11-28, on `main` @ `f4ae756` + gcft-354; axiom-clean `[propext, Classical.choice, Quot.sound]`; the not-in-Mathlib greps run by the worker, see the S98 section; a Part IV M-number is the reviewer's to assign); **reviewer addendum (gcft-354 review, 2026-11-28, on the reviewed HEAD `52c79f8` ⊇ `main` @ `f4ae756`, no reviewer merge)**: numbered **M82** (`TechDebt.md` Part IV; Part IV ended at M81 and this file at S97 on `main` — no S/M collision); `#print axioms` of the pinned theorem and the heads `isBigO_card_le_sub_vadd'`, `isBigO_card_le_sub_vadd_realOrthant`, `RayClassGroup.isBigO_card_ofIdeal_sub`, `partialZeta_LSeriesHasSum`, `LSeries_eq_sum_partialZeta`, `isBigO_sum_partialZetaCoeff` re-run (7 × `[propext, Classical.choice, Quot.sound]`); the kernel closure of ALL 36 names of the four nodes (the 33 new + `partialZeta`, `partialZeta_residue`, `LSeries_differentiableAt_of_ne_one`) walked by the reviewer (68 853 constants, axioms exactly the three; positive control rooted at the sorried `LSeries_one_ne_zero` reaches `sorryAx`): **0 CFT_clean / 0 local-cft constants** — the ask is pure Mathlib; the two Mathlib-only modules (and the two others) RE-COMPILED from source under the lakefile's options: NO output; `#lint in` 0 errors in 12 / 11 declarations; the not-in-Mathlib greps re-run at `6c9a0a07` — `isBigO` / `IsBigO` in NO file under `Analysis/BoxIntegral/`, `Algebra/Module/ZLattice/`, `NumberTheory/NumberField/CanonicalEmbedding/`, `NumberTheory/NumberField/Ideal/`; `IsPreconnected` ∧ `frontier` nowhere; `normLeOneParam` / `mixedParam` / `inter_frontier_nonempty` / `abs_card_shiftedTag` / `isBigO_card` nowhere; `volume_frontier_normLeOne` (`NormLeOne.lean` l. 875) the only frontier statement, with no rate; the consumed Mathlib API confirmed present at the pin (`expMapBasis_apply''` l. 508, `subset_interior_normLeOne` l. 684, `compactSet_eq_union` l. 787, `closure_normLeOne_subset` l. 801; `mellin_differentiableAt_of_isBigO_rpow`, `MellinTransform.lean` l. 400; `LSeries_eq_mul_integral`, `LSeries/SumCoeff.lean` l. 137); three cut-time cosmetics recorded in M82: the one `convert` closer (soft, annotated with its measured alternative) cleaned with M81's twin, `mem_frontier_Icc_zero_one_iff` / `frontier_Icc_subset_iUnion_image` overlap (state one through the other), the common Lipschitz constant `∑ η, L η` → `⨆ η, L η`; status unchanged |
| S99 | The nonvanishing of ray class `L`-series at `s = 1` and its analytic inputs: finitely many Euler factors `z ↦ ∏_{p 𝔭} (1 - N𝔭^{-z})⁻¹` (for a predicate `p` with finitely many solutions among the height-one primes of `𝓞 K`) are continuous on `Re z > 0` (`NumberField.continuousAt_finprod_one_sub_absNorm_cpow_neg_inv`, Mathlib-only); on top of the ray class groups (S13) and S97 / S98, `L(s, χ)` has a limit as `s → 1⁺` for `χ ≠ 1` (`NumberField.RayClassCharacter.exists_tendsto_LSeries_nhdsGT_one`, from the continuation) and `(s - 1) L(s, 1) → κ_K φ(𝔪_f) / N𝔪_f` (`NumberField.RayClassCharacter.tendsto_sub_one_mul_LSeries_one_nhdsGT`, from the partial-zeta residues); with the class field theory it rests on, the Artin map on ideals of a class field of `C_K^𝔪` is injective (`NumberField.artinMapIdeal_injective_of_range_norm_le`) and `L(s, χ)` tends to a nonzero limit for `χ ≠ 1` (`NumberField.RayClassCharacter.LSeries_one_ne_zero`, from the simple pole of `ζ_L` for the ray class field `L` of `𝔪`) (proofs ready) | `NumberTheory/NumberField/DedekindZeta` (the Euler factors, after S95 / S96); the ray class half with S13 and S97 / S98; the nonvanishing with the existence theorem and the Artin map on ideals | nothing sorried; `thm:hecke-l-nonvanishing` (proved here, gcft-356), the analytic input of `thm:density-ray-classes` | proposed (filed by the gcft-356 worker, 2026-11-28, on `main` @ `2caa716` + gcft-356; axiom-clean `[propext, Classical.choice, Quot.sound]`; the not-in-Mathlib greps run by the worker, see the S99 section; a Part IV M-number is the reviewer's to assign); **reviewer addendum (gcft-356 review, 2026-11-28, on the reviewed HEAD `1cc7aad` ⊇ `main` @ `2caa716`, no reviewer merge)**: numbered **M83** (`TechDebt.md` Part IV; Part IV ended at M82 and this file at S98 on `main` — no S/M collision); `#print axioms` of all 5 `\lean{}` names of `thm:hecke-l-nonvanishing` re-run (5 × `[propext, Classical.choice, Quot.sound]`); the worker's import-minimal probe `/tmp/gcft356/ProbeS99.lean` RE-RUN by the reviewer under the lakefile's options: the generic lemma byte-identical to the in-repo text (Python), elaborates with 0 warnings under `Mathlib.NumberTheory.NumberField.DedekindZeta` + `Mathlib.Analysis.SpecialFunctions.Pow.Continuity` only, `#print axioms` clean there; its in-repo kernel closure walked alone (35 218 constants) has **0 CFT_clean / 0 local-cft constants** — (a) is pure Mathlib, with no global-instance leak of the S96 `Fintype` kind; the node's full closure (114 511 constants) enters the dependencies only through the in-repo `exists_range_norm_eq` / `artinMapIdeal`, its dependency footprint `diff`-identical to S96's; the not-in-Mathlib greps re-run at `6c9a0a07` — `HeckeLFunction.lean` has six `restrict` / `IsUnramifiedAt` theorems and no analytic statement, `DirichletCharacter.LFunction_apply_one_ne_zero` at `LSeries/Nonvanishing.lean` l. 412 (the `3-4-1` / quadratic-positivity route over `ℚ`, no class field theory), `continuousAt_finprod` / `finprod…cpow` / `absNorm…cpow` nowhere, `DedekindZeta.lean` without Euler factor / `HasProd` / `tsum`, no `RayClass*` anywhere; two cut-time cosmetics recorded in M83: `K : Type*` for (a), and the in-repo de-duplication — `artinMapIdeal_injective_of_range_norm_le` to `IdealTheoretic/ArtinMapIdeals.lean` with `artinMapIdeal_hilbertClassField_bijective`'s injectivity half becoming its application to the trivial modulus (its 8-line proof is currently a verbatim copy; TechDebt.md Part III, the gcft-356 entry, **Where the difficulty lies** (1)); status unchanged |
| S100 | Primes in ray classes and their generic inputs: Mathlib's `NumberField.Set.HasDirichletDensity` is declared in a `public section` WITHOUT `@[expose]` and has no introduction lemma, so no importing module can prove a density (`@[expose]` there, or a `hasDirichletDensity_iff` lemma, a one-line ask); the prime zeta sum of a number field diverges at `s = 1` (`NumberField.Set.tendsto_primeIdealZetaSum_univ_atTop`); a continuous function with values in `ker exp` on a preconnected set is constant (`IsPreconnected.eq_of_cexp_eq_one`) and a continuous logarithm of a function with a nonzero limit has a limit (`Complex.exists_tendsto_nhdsGT_of_tendsto_exp`); orthogonality of the characters `A →* Mˣ` of a finite commutative group (`CommGroup.sum_apply_eq_ite`, the analogue of `AddChar.sum_apply_eq_ite`); on top of S95 / S99, the logarithm of the Euler product of `L(s, χ)` (`NumberField.RayClassCharacter.exp_tsum_primes_log_eq_LSeries`, `…norm_tsum_neg_log_one_sub_sub_tsum_le`, `…continuousOn_tsum_neg_log_one_sub`), the boundedness of the prime sum of `χ ≠ 1` at `s = 1` (`…isBigO_tsum_primes_nhdsGT_one`) and `NumberField.hasDirichletDensity_rayClass` (proofs ready) | `NumberTheory/NumberField/DirichletDensity` (the `@[expose]` / iff ask, the divergence); `Analysis/SpecialFunctions/Complex/Log` (the two lifting lemmas); `GroupTheory/FiniteAbelian/Duality` (orthogonality); the ray class half with S13 / S95–S99 | nothing sorried; `thm:density-ray-classes` (proved here, gcft-357); the `import all Mathlib.NumberTheory.NumberField.DirichletDensity` of `Analytic/Density.lean` (one `rw [Set.HasDirichletDensity]`) retires with the `@[expose]` / iff ask | proposed (filed by the gcft-357 worker, 2026-11-28, on `main` @ `68256e5` + gcft-357; axiom-clean `[propext, Classical.choice, Quot.sound]`; the not-in-Mathlib greps run by the worker, see the S100 section; a Part IV M-number is the reviewer's to assign); **reviewer addendum (gcft-357 review, 2026-11-28, on the reviewed HEAD `0d2ae6a` ⊇ `main` @ `68256e5`, no reviewer merge)**: numbered **M84** (`TechDebt.md` Part IV; Part IV ended at M83 and this file at S99 on `main` — no S/M collision); `#print axioms` of all 16 `\lean{}` names of `thm:density-ray-classes` re-run (16 × `[propext, Classical.choice, Quot.sound]`); the kernel closure of the 16 names walked by the reviewer (114 636 constants, axioms exactly the three; positive control rooted at the sorried `hasDirichletDensity_splitsCompletely` reaches `sorryAx`): the CFT_clean / local-cft constant lists `diff`-identical to gcft-356's — the node enters the dependencies through `LSeries_one_ne_zero` only; the three generic lemmas (b) / (c) walked alone (33 913 constants) and the divergence (a) walked alone (67 171 constants) reach **0 CFT_clean / 0 local-cft constants** — (a)–(c) are pure Mathlib (+ the in-repo ray class theory for the divergence); the worker's probe `ProbeS100.lean` RE-RUN by the reviewer under the lakefile's options: the three lemma texts byte-identical to the in-repo ones modulo `_root_.` (Python), 0 warnings under Mathlib-only imports, `#print axioms` clean there; the `module` probe RE-RUN by the reviewer (`/tmp/gcft357-review/ModTest.lean`): `example … : S.HasDirichletDensity δ := h` FAILS without `import all` ("not unfolded because their definition is not exposed: Set.HasDirichletDensity") and compiles with it — the import is load-bearing, recorded in `dashboard/annotations.json` under `GlobalClassFieldTheory.Analytic.Density::import_all::hasDirichletDensity_rayClass` (`removable:true`, `pending-upstream`, needs S100(a)); the not-in-Mathlib greps re-run at `6c9a0a07` — `HasDirichletDensity` / `primeIdealZetaSum` in `DirichletDensity.lean` only, 0 `expose` in that file; `IsPreconnected` ∧ `exp` nowhere; no `exists_tendsto…exp`; `sum_apply_eq_ite` only as `AddChar.sum_apply_eq_ite`; the divergence only over `ℕ` (`not_summable_one_div_on_primes`); two cut-time cosmetics recorded in M84: (b)'s first lemma through `IsPreconnected.constant_of_mapsTo` with the discrete subtype `2πiℤ`, its second for a general filter; status unchanged |
| S101 | The density of the completely split primes and its generic inputs: the primes over a prime in a Galois extension of Dedekind domains as height-one primes — every height-one prime lies under one (`IsDedekindDomain.HeightOneSpectrum.exists_under_eq`), `g e f = [L : K]` for the height-one primes (`NumberField.natCard_under_mul_ramificationIdxIn_mul_inertiaDegIn`, the `HeightOneSpectrum` form of `Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`), `∑_{𝔓 ∣ 𝔭} N𝔓^{-s} = g (N𝔭 ^ f)^{-s}` (`NumberField.tsum_under_absNorm_rpow_neg`) — Mathlib-only; an introduction lemma for `HasDirichletDensity` from a comparison of prime zeta sums (`NumberField.Set.hasDirichletDensity_of_isBigO`, with S100(a)); the prime zeta sum of a number field is `log (1 / (s - 1)) + O(1)` (`NumberField.Set.isBigO_primeIdealZetaSum_univ_add_log`, here through `L(s, 1)` of the trivial modulus, in Mathlib through the Euler product of `ζ_K` of S95 and its residue); and, for `L / K` finite Galois, the primes of `K` splitting completely in `L` have Dirichlet density `1 / [L : K]` (`NumberField.hasDirichletDensity_splitsCompletely`, NSW's relation `δ_Ω(S) = δ_k(S ∩ cs(Ω|k)) [Ω : k]` for all primes; no Artin reciprocity) (proofs ready) | `RingTheory/DedekindDomain/Ideal/Lemmas` + `NumberTheory/RamificationInertia/Galois` (the primes over a prime); `NumberTheory/NumberField/DirichletDensity` (the introduction lemma, the `log` asymptotics, the density of `cs(L/K)`, after S95 / S100(a); with S51 for the finiteness of the ramified primes) | nothing sorried; `thm:density-split-primes` (proved here, gcft-358), the input of `thm:chebotarev` / `thm:bauer`; with S100(a) the second `import all` site of `Analytic/Density.lean` (`Set.hasDirichletDensity_of_isBigO`) retires | proposed (filed by the gcft-358 worker, 2026-11-28, on `main` @ `a237fbc` + gcft-358; axiom-clean `[propext, Classical.choice, Quot.sound]`; the not-in-Mathlib greps run by the worker, see the S101 section; a Part IV M-number is the reviewer's to assign); **reviewer addendum (gcft-358 review, 2026-11-28, on the reviewed HEAD `99822f2` ⊇ `main` @ `a237fbc`, no reviewer merge)**: numbered **M85** (`TechDebt.md` Part IV; Part IV ended at M84 and this file at S100 on `main` — no S/M collision); `#print axioms` of all 11 `\lean{}` names of `thm:density-split-primes` re-run (11 × `[propext, Classical.choice, Quot.sound]`); the kernel closure of the 11 names walked by the reviewer (`/tmp/rev358/closure.out`: 75 265 constants, axioms exactly the three; positive control rooted at the sorried Čebotarev theorem reaches `sorryAx`): **0 CFT_clean / 0 local-cft constants**, own 216 in 9 modules — the whole ask is Mathlib + the in-repo ray class `L(s, 1)` / lattice-counting tower (S95–S100), with NO class field theory behind it (the node does not use `hasDirichletDensity_rayClass` or `LSeries_one_ne_zero`), so (a) is Mathlib-only as claimed and (b) / (c) wait only on S95 / S100(a) and S51; `Analytic/Density.lean` RE-COMPILED from source under the lakefile's options: no output (0 warnings); `#lint in` 0 errors in 29 declarations; the `import all` deletion test re-run on a copy: exactly the two `rw [Set.HasDirichletDensity]` errors (ll. 699 / 793) — the second site is the introduction lemma of (b), recorded in `dashboard/annotations.json` under `GlobalClassFieldTheory.Analytic.Density::import_all::Set.hasDirichletDensity_of_isBigO` (`removable:true`, `pending-upstream`, needs S100(a)), retiring with the first in one Mathlib bump; the not-in-Mathlib greps re-run at `6c9a0a07` — `splitsCompletely` / `SplitsCompletely` / "splits completely" in NO file of `Mathlib/`; `primeIdealZetaSum` in `DirichletDensity.lean` only, 0 `expose` there, `hasDirichletDensity_empty` its only density; `HeightOneSpectrum.under` (`RingTheory/DedekindDomain/Ideal/Lemmas.lean` l. 1125) with no existence / fibre-count lemma, `equivPrimesOver` (l. 1108) for `{v // v.asIdeal ∣ map p}` only; `DedekindZeta.lean` with no logarithm / Euler product / `tsum`; three cut-time cosmetics recorded in M85: the `_root_.` prefix of `exists_under_eq` goes and `B` may become explicit (every in-repo caller writes `(B := 𝓞 L)`), (a)'s second and third lemmas generalise to Dedekind `A ⊆ B` with `[IsGaloisGroup G A B]`, and (b)'s asymptotic is derived in Mathlib from the Euler product of `ζ_K` (S95) + `tendsto_sub_one_mul_dedekindZeta_nhdsGT` rather than from `L(s, 1)` of the trivial modulus; status unchanged |
| S102 | Two index / cardinality lemmas: the modular-law index identity `[U' : U] = [P ⊓ U' : P ⊓ U] · [P ⊔ U' : P ⊔ U]` for subgroups `U ≤ U'`, `P` of an abelian group (`AddSubgroup.relIndex_eq_relIndex_inf_mul_relIndex_sup` — the Euler-characteristic step of Weil's adelic Riemann–Roch, `P = K`, `U = A(D)`, `U' = A(D')`), and `#{x // x ≠ a} + 1 = #α` for a finite type (`Nat.card_subtype_ne_add_one`) | `GroupTheory/Index` (multiplicative `Subgroup` form with `@[to_additive]`, after `relIndex_sup_left`), `SetTheory/Cardinal/Finite` (next to `Set.encard_ne_add_one`'s `Nat.card` twin) | nothing sorried; two helpers of `thm:ff-chebotarev` (since the gcft-361 revision: of `thm:ff-riemann-roch` / `thm:ff-effective-divisors`) (gcft-361, session 1: `Analytic/RiemannRoch.lean`, `Analytic/EffectiveDivisors.lean`; PR = verbatim move modulo `@[to_additive]`) | proposed (*Renumbered S101 → **S102** and M85 → **M86** at the gcft-361 THIRD review's merge of `main` @ `fbf9c9b` into the gcft-361 branch, 2026-11-28, where `main` had meanwhile taken S101 / M85 for gcft-358 (the row above) — the gcft-361 texts between the revision review's ledger commit `494aef5` and the third review ("S101" / "M85": the worker's session-3 `notes:`, the merge commit `a803d1d` and the `TechDebt.md` merge entry) mean this row and M86; before that: renumbered S98 → S101 and M82 → M85 at the gcft-361 worker's merge of `main` @ `a237fbc` into the gcft-361 branch, 2026-11-28, where `main` had meanwhile taken S98 / M82 for gcft-354, S99 / M83 for gcft-356 and S100 / M84 for gcft-357 (the three rows above) — so the S99 / M83 that the gcft-361 revision review's addendum below anticipates are gcft-356's; the gcft-361 merge commit `bd2ea9e`, the gcft-361 task file's `notes:` up to commit `5777e3e` and the gcft-361 texts in `TechDebt.md` up to the revision review's ledger commit `494aef5` ("S98" / "M82", and "S99" / "M83" for the renumbering anticipated there) meant this row and the then-M85.* Filed by the reviewer at the gcft-361 review, 2026-11-28, on the reviewed HEAD `b97b86e` ⊇ `main` @ `b37ed3a` → `TechDebt.md` **M86** (M80 at that review; renumbered S98 / M82 at the gcft-361 worker's merge of `main` @ `f4ae756` into the gcft-361 branch (2026-11-28; filed as S96 / M80 on the branch, `main` having meanwhile taken S96 / M80 for gcft-355 and S97 / M81 for gcft-353); S101 / M85 since the gcft-361 worker's merge of `main` @ `a237fbc`); both proved here, axiom-clean `[propext, Classical.choice, Quot.sound]` by the reviewer's per-name axiom report; the not-in-Mathlib greps at `6c9a0a07` run by the reviewer: `Index.lean` has `relIndex_inf_mul_relIndex` / `relIndex_sup_left` / `_right` / `inf_relIndex_right` but no modular-law identity; `ne_add_one` occurs only as `Set.encard_ne_add_one`); **reviewer addendum (gcft-361 REVISION review, 2026-11-28, on the reviewed HEAD `5777e3e` ⊇ `main` @ `f4ae756`)**: numbering **S98** / **M82** held on the reviewed tree (this file ended at S98, `TechDebt.md` Part IV at M82) — but `main` moved to `2caa716` (gcft-354) during the review and took S98 / M82 for the Lipschitz-principle ask, so THIS entry becomes **S99** / **M83** at the worker's merge of `main` (the reviewer's merge attempt conflicted in `GlobalClassFieldTheory.lean` and was aborted per the brief); the two declarations re-checked `[propext, Classical.choice, Quot.sound]` and byte-identical to the first review's text (the revision touched neither); their anchors are now the `\leanok` nodes `thm:ff-riemann-roch` / `thm:ff-effective-divisors`; status unchanged |
| S103 | Bauer's theorem and its generic inputs: the elimination lemma of `HasDirichletDensity` (`NumberField.Set.hasDirichletDensity_iff`, the S100(a) ask) and the subadditivity of densities (`NumberField.Set.HasDirichletDensity.le_add_of_subset_union`); the restriction `AlgEquiv.restrictNormalHom` on rings of integers and on their ideals (`NumberField.RingOfIntegers.algebraMap_restrictNormalHom_smul`, `NumberField.RingOfIntegers.restrictNormalHom_smul_under`, the `restrictNormalHom` analogues of Mathlib's `IsGaloisGroup.algebraMap_restrictHom_smul` / `IsGaloisGroup.restrictHom_smul_under`) — Mathlib-only; above a prime splitting completely in `L` the decomposition group fixes `L` (`NumberField.stabilizer_le_ker_restrictNormalHom`); the completely split primes of a subextension and of a compositum, `cs(LL'/K) = cs(L/K) ∩ cs(L'/K)` (`NumberField.splitsCompletelySet_subset_of_isScalarTower`, `NumberField.splitsCompletelySet_sup`); Bauer's theorem, inclusion form `cs(L/K) ⊂∼ cs(L'/K) ⇒ L' ⊆ L` and equality form (`NumberField.le_of_splitsCompletelySet_diff_subset`, `NumberField.eq_of_splitsCompletely_eq`) (proofs ready) | `NumberTheory/NumberField/DirichletDensity` (the iff, the subadditivity; Bauer with S101(c)); `NumberTheory/NumberField/Basic` or `NumberTheory/RamificationInertia/Galois` (the restriction lemmas; the decomposition group with S101's `splitsCompletelySet`) | nothing sorried; `thm:bauer` (proved here, gcft-360); with S100(a) the third `import all` site of `Analytic/Density.lean` (`Set.hasDirichletDensity_iff`) retires | proposed (filed by the gcft-360 worker, 2026-11-28, on `main` @ `fbf9c9b` + gcft-360 as S102, renumbered S103 at the merge of `main` @ `d1ea077` (S102 / M86 taken by the gcft-361 review); axiom-clean `[propext, Classical.choice, Quot.sound]`; the not-in-Mathlib greps run by the worker, see the S103 section; a Part IV M-number is the reviewer's to assign); **reviewer addendum (gcft-360 review, 2026-11-28, on the reviewed HEAD `917fe95` ⊇ `main` @ `d1ea077`, no reviewer merge)**: numbered **M87** (`TechDebt.md` Part IV; Part IV ended at M86 and this file at S103 on the reviewed tree — no S/M collision; the worker's renumbering S102 → S103 at his merge of `main` @ `d1ea077` is correct, S102 / M86 being the gcft-361 review's); `#print axioms` of all 9 `\lean{}` names of `thm:bauer` re-run (9 × `[propext, Classical.choice, Quot.sound]`); the kernel closure of the 9 names walked by the reviewer (`/tmp/gcft360-review/closure.out`: 75 674 constants, axioms exactly the three; positive control rooted at the sorried Čebotarev theorem reaches `sorryAx`): **0 CFT_clean / 0 local-cft constants**, own 227 in 10 modules — the whole ask is Mathlib + the in-repo density tower of S95–S101 (through `hasDirichletDensity_splitsCompletely` only; no `hasDirichletDensity_rayClass`, no class field theory), so (b) is Mathlib-only as claimed and (a) / (c) / (d) wait only on S100(a) and S101; `Analytic/Chebotarev.lean` RE-COMPILED from source under the lakefile's options: the two anchored sorry notices only (0 warnings); `#lint in` 0 errors in 10 (`Chebotarev`) + 30 (`Density`) declarations; the `module` probe re-run (`example (h : S.HasDirichletDensity δ) : Tendsto … := h` fails: 'not unfolded because their definition is not exposed') and the `import all` deletion test re-run on a copy: exactly THREE errors (the two `rw [Set.HasDirichletDensity]` and the `Iff.rfl`, ll. 706 / 800 / 817 of the module) — the third site is recorded in `dashboard/annotations.json` under `GlobalClassFieldTheory.Analytic.Density::import_all::Set.hasDirichletDensity_iff` (`removable:true`, `pending-upstream`, needs S100(a)), retiring with the first two in one Mathlib bump; the not-in-Mathlib greps re-run at `6c9a0a07` — `HasDirichletDensity` in `DirichletDensity.lean` only (API: `dirichletDensity_eq_zero_of_not_hasDirichletDensity`, `HasDirichletDensity.dirichletDensity_eq`, `hasDirichletDensity_empty`, `HasDirichletDensity.nonneg`, `HasDirichletDensity.le_one`; no `iff`, 0 `expose`), `restrictNormalHom` in no file of `Mathlib/NumberTheory` or `Mathlib/RingTheory`, `card_stabilizer_eq` only at `RamificationInertia/Galois.lean` l. 328, `Bauer` nowhere; NSW (12.2.5) re-read on the text (Bauer over `ℚ`, 'the following application of Čebotarev's density theorem, cf. [160], chap. VII, (13.9)'); three cut-time cosmetics recorded in M87: (c)'s first lemma over Dedekind `A ⊆ B ⊆ C` with `IsGaloisGroup.restrictHom` (then (b) is Mathlib's `restrictHom_smul_under`), (d)'s inclusion form with only the smaller field Galois via `cs(L/K) = cs(L̃/K)`, (a)'s `iff` = M84's ask; status unchanged |
| S104 | Čebotarev's density theorem and its generic inputs: Frobenius elements of number fields — uniqueness at an unramified prime in Mathlib's `arithFrobAt` form (`NumberField.arithFrobAt_eq_of_isArithFrobAt`), Frobenius elements in a tower `K ⊆ M ⊆ L` (`NumberField.isArithFrobAt_restrictScalars_iff`), a Frobenius fixing `M` has a prime of `M` of degree `1` below it (`NumberField.natCard_quotient_under_eq_of_isArithFrobAt`), unramifiedness is constant on the primes over a prime (`NumberField.isUnramifiedAt_of_under_eq`), at most `[𝓞 M : 𝓞 K]` height-one primes over a prime (`NumberField.natCard_under_le_finrank`), a finite set has a bounded prime zeta sum (`NumberField.Set.isBigO_primeIdealZetaSum_of_finite`) — Mathlib-only; the order of a Frobenius is the inertia degree (`NumberField.orderOf_arithFrobAt`, here through the places); the density calculus of prime zeta sums (unions, symmetric differences, the primes of degree `≥ 2`: `NumberField.Set.isBigO_primeIdealZetaSum_union`, `…_sub_of_symmDiff_subset`, `NumberField.isBigO_primeIdealZetaSum_absNorm_ne_absNorm_under`, after S100); and, after class field theory, the abelian case (`NumberField.isBigO_finrank_mul_primeIdealZetaSum_arithFrobAt_eq_sub`), Deuring's reduction and Čebotarev (`NumberField.hasDirichletDensity_arithFrobAt_mem_conjClass`) (proofs ready) | `RingTheory/Frobenius` + `NumberTheory/RamificationInertia/Galois` (the Frobenius lemmas, the fibre count); `NumberTheory/NumberField/DirichletDensity` (the density calculus, after S100); the abelian case and Čebotarev only with global class field theory (ray class groups, the Artin map on ideals) | nothing sorried; `thm:chebotarev` (proved here, gcft-359) | proposed (filed by the gcft-359 worker, 2026-11-28, on `main` @ `fbf9c9b` + gcft-359 as S102, renumbered S103 at the sync with `main` @ `d1ea077` (S102 taken there by the gcft-361 review) and **S104** at the merge of `main` @ `582a3fe` (S103 / M87 taken there by gcft-360-bauer); axiom-clean `[propext, Classical.choice, Quot.sound]`; the not-in-Mathlib greps run by the worker, see the S104 section; a Part IV M-number is the reviewer's to assign); **reviewer addendum (gcft-359 review, 2026-11-28, on the reviewed HEAD `c85a3e4` ⊇ `main` @ `d1ea077`; verdict request_changes on the sync with `main` only)**: numbered **M87** on the reviewed tree (`TechDebt.md` Part IV; Part IV ended at M86 and this file at S102 on `main` @ `d1ea077`) — BUT `main` moved to `582a3fe` (gcft-360-bauer) before the verdict and took **S103 / M87** for Bauer, so at the worker's merge of `main` this row becomes **S104** and its Part IV entry **M88** (renumber the index row, the section heading, the task `notes:` and the gcft-359 `TechDebt.md` texts); `#print axioms` of all 17 `\lean{}` names of `thm:chebotarev` + the extracted `isBigO_natCard_mul_primeIdealZetaSum_rayClass_sub` re-run (18 × `[propext, Classical.choice, Quot.sound]`); the kernel closure of the 18 names walked by the reviewer (`/tmp/rev359/closure.out`: 114 756 constants, axioms exactly the three; positive control rooted at the sorried Bauer theorem reaches `sorryAx`): **5486 CFT_clean / 756 local-cft constants**, the lists and the 426-site CFT_clean marker attribution `diff`-identical to gcft-357's — (c) rests on global class field theory through BOTH `LSeries_one_ne_zero` and `artinMapIdeal_surjective`, as the entry says; the ten (a) / (b) lemmas walked alone (`closure_gen.out`: 73 570 constants) reach **0 CFT_clean / 0 local-cft constants** — (a) is Mathlib-only and (b) Mathlib + the in-repo `L(s, 1)` tower, as claimed; `orderOf_arithFrobAt` walked alone reaches 100 local-cft constants through the place-level Frobenius (the Mathlib-only proof via `Ideal.Quotient.stabilizerHom` recorded in M87 moves it into (a)); the worker's probe `ProbeS102.lean` RE-RUN by the reviewer under `import Mathlib` + the lakefile's options (`/tmp/rev359/ProbeS103.lean`): the six (a) texts byte-identical to the in-repo ones (Python), 0 warnings, `#print axioms` clean ×6; both modules RE-COMPILED from source (0 warnings), `#lint in` 0 errors in 19 + 30 declarations; status unchanged |
| S105 | Generic helpers of the function-field Čebotarev theorem (gcft-361 session 4): the orthogonality relations of `ℤ / m` for a primitive root (`IsPrimitiveRoot.sum_range_pow_pow_eq_ite`); linear congruences and gcd divisibility (`Nat.exists_forall_mul_modEq_iff`, `Nat.dvd_mul_iff_div_gcd_dvd`, `Nat.dvd_add_sub_one_mul_iff_modEq`, `Nat.dvd_div_gcd_of_forall_not_pow_dvd`); the `p ^ M` roots of `X ^ (p ^ M) - X` in a field (`forall_pow_pow_eq_self_iff_dvd`, `forall_pow_pow_eq_pow_pow_iff_modEq`); `‖-log (1 - w)‖ ≤ (3/2)‖w‖`, `‖-log (1 - w) - w‖ ≤ ‖w‖²` for `‖w‖ ≤ 1/2`, `1 - w ∈ slitPlane` (`Complex.norm_neg_log_one_sub_le`, `Complex.norm_neg_log_one_sub_sub_le`, `Complex.one_sub_mem_slitPlane`); the preimage of a subset under a surjective homomorphism of finite groups (`MonoidHom.card_filter_mem_mul_card`); the valuation of a translated valuation subring (`ValuationSubring.valuation_pointwise_smul_lt_one_iff`); three `𝓝[>] 1` bookkeeping lemmas (`eq_of_isBigO_sub_mul_of_tendsto_atTop`, `tendsto_atTop_of_isBigO_mul_sub`, `nonpos_of_eventually_mul_le_of_tendsto_atTop`) (proofs ready) | `RingTheory/RootsOfUnity/PrimitiveRoots` (orthogonality); `Data/Nat/ModEq`, `Data/Nat/Factorization/Basic` (the `Nat` lemmas); `FieldTheory/Finite/Basic` (the roots of `X ^ (p ^ M) - X`); `Analysis/SpecialFunctions/Complex/LogBounds` (the log bounds); `GroupTheory/Coset/Card` (preimage count); `RingTheory/Valuation/ValuationSubring` (pointwise action); `Order/Filter/AtTopBot` / `Analysis/Asymptotics` (bookkeeping) | nothing sorried; helpers of `thm:ff-constant-field-chebotarev` / `thm:ff-twisting` / `thm:frobenius-functoriality` (gcft-361 session 4: `Analytic/ConstantFieldChebotarev.lean`, `Analytic/FunctionFieldChebotarev.lean`, `Galois/FrobeniusFunctoriality.lean`; PR = verbatim move) | proposed (filed by the gcft-361 worker, session 4, 2026-11-28, on `main` @ `d1ea077` + gcft-361 as S103, renumbered **S105** at the worker's merge of `main` @ `4c7ccb0`, where gcft-360 had taken S103 / M87 and gcft-359 S104 / M88; axiom-clean `[propext, Classical.choice, Quot.sound]`; the not-in-Mathlib greps (by name, at `6c9a0a07`) return no file for any of the 15 names; a Part IV M-number is the reviewer's to assign); **reviewer addendum (gcft-361 FOURTH review, 2026-11-28, on the reviewed HEAD `bb2e88b` ⊇ `main` @ `4c7ccb0`, no reviewer merge; verdict approve)**: numbered **M89** (`TechDebt.md` Part IV; Part IV ended at M88 and this file at S105 on the reviewed tree — no S/M collision; the worker's renumbering S103 → S105 at his merge of `main` @ `4c7ccb0` is correct, S103 / M87 being gcft-360's and S104 / M88 gcft-359's); the 15 names walked alone by the reviewer (`/tmp/rev194/closure_gen.out`): kernel closure 44 111 constants (Mathlib 36 947, Init 6968, Batteries 173, Aesop 1, own 22), axioms exactly `[propext, Classical.choice, Quot.sound]`, **0 CFT_clean / 0 local-cft constants** — pure Mathlib as claimed; the three modules RE-COMPILED from source under the lakefile's options with no output and `#lint in` 0 errors (27 / 28 / 8 declarations); the not-in-Mathlib greps at `6c9a0a07` re-run by the reviewer: no file for any of the 15 names; nearest Mathlib statements: `IsPrimitiveRoot.geom_sum_eq_zero` (the `n = 1` case of the orthogonality), `Complex.norm_log_one_add_half_le_self` / `norm_log_one_add_sub_self_le` / `mem_slitPlane_of_norm_lt_one` (of which `norm_neg_log_one_sub_le` / `norm_neg_log_one_sub_sub_le` / `one_sub_mem_slitPlane` are the `1 − w` twins — one-liners, to be inlined or stated as twins at the cut), `MonoidHom.card_fiber_eq_of_mem_range` (the fibre count behind `card_filter_mem_mul_card`); cut-time cosmetics recorded in M89; status unchanged |
| S106 | The inertia subgroup of the absolute Galois group of a nonarchimedean local field: `I_K = Aut(K̄/Kⁿʳ) ≤ Field.absoluteGaloisGroup K`, the preimage of the fixing subgroup of local-cft's maximal unramified extension `LocalField.maximalUnramified K Kˢᵉᵖ` under local-cft's restriction isomorphism `Field.absoluteGaloisGroup.restrictSeparableClosure` (`Field.absoluteGaloisGroup.inertiaSubgroup`), its pointwise characterisation (`Field.absoluteGaloisGroup.mem_inertiaSubgroup_iff`: `σ ∈ I_K` iff `σ` fixes `Kⁿʳ` pointwise) and its normality (`Field.absoluteGaloisGroup.instNormalInertiaSubgroup`, from `LocalField.isGalois_maximalUnramified`) (proofs ready); (b) an observation, no ask yet: CFT_clean's continuous inflation `ContinuousCohomology.continuousInf` fixes the coefficient ring, the group and the carrier in one universe, so a definition whose carrier universe is free writes it out as `ContinuousCohomology.map (QuotientTopGroup.mk I) (TopRep.inflιapp I X) n` (the same term, `rfl` at universe `0`) | a local-cft CANDIDATE, not a Mathlib ask: `LocalClassFieldTheory/TateDuality/GaloisGroupBridge.lean` (next to `restrictSeparableClosure`) or `Unramified/MaximalUnramified.lean` (next to `maximalUnramified`); Mathlib only once the maximal unramified extension of a local field is there; (b) disappears when Mathlib #41545 (`inflApp`, universe-polymorphic) lands | nothing sorried; the inertia datum of `ContinuousCohomology.unramifiedSubgroup` (`def:pt-unramified-subgroup`, proved at gcft-402, `GlobalClassFieldTheory/PoitouTate/RestrictedProduct.lean`); prospective: `def:pt-localization-map` (a global class is unramified at almost every place) and `def:pt-global-pairing` (unramified classes annihilate each other) | proposed (filed by the gcft-402 worker, 2026-12-25, on `main` @ `e035247` + gcft-402; axiom-clean `[propext, Classical.choice, Quot.sound]`, `#lint` 0 errors; no Mathlib half, so no Part IV M-number; see the S106 section); **reviewer addendum (gcft-402 review, 2026-12-25, on the reviewed HEAD `69b5525` ⊇ `main` @ `e035247`, no reviewer merge; verdict approve)**: the three declarations re-verified by the reviewer — `#print axioms` ×3 `[propext, Classical.choice, Quot.sound]` (with the three `unramifiedSubgroup*` names and `restrictedLocalCohomology`: 7 × clean), `#lint in` the module 0 errors in 8 declarations, the module re-compiled with 0 warnings inside the gate's `lake build`; the kernel closure of the 7 names walked by the reviewer (`/tmp/gcft402_review/closure.out`): 51 996 constants, axioms exactly the three, **35 local-cft constants in 4 modules** (`TateDuality.GaloisGroupBridge` 9 = `restrictSeparableClosure` + 8 `_proof_*`, `Unramified.MaximalUnramified` 11 = `maximalUnramified` / `unramifiedOfDegree` / `isGalois_maximalUnramified` and their inputs, `Foundations.AdicCompletion` 14 = the gateway instance tower, `Unramified.Basic` 1), **40 CFT_clean constants in 3 marker-free modules** (`ContCohomology.Inflation` 37, `ContinuousInflation` 2, `Topology.Algebra.Group.Quotient` 1) — the intended two stacks, none of local-cft's 8 soft sites and none of CFT_clean's 808 strict sites reached; the not-in-dependency greps re-run at the pins (`inertiaSubgroup` absent from local-cft `d74da79` and CFT_clean `cf9c176`; Mathlib `b87ed347` has only `ValuationSubring.inertiaSubgroup` and `Subgroup.inertia`); NSW re-read on the text: (7.2.14) `H^i_nr(k, A) = im(H^i(Γ, A^T) → H^i(G_k, A))` with `T = G(k̄|k̃)` (VII §2, p. 408 / §5), the definition the global node realises — the task docstrings cite 'Chapter VII' / 'VIII §6'; the exact number (7.2.14) is a cut-time cosmetic; placement note: local-cft's `Unramified/MaximalUnramified.lean` cannot host it as is (it does not import `TateDuality/GaloisGroupBridge.lean`, where `restrictSeparableClosure` lives) — the natural home is `GaloisGroupBridge.lean` or a new `Unramified/InertiaSubgroup.lean` importing both; status unchanged **Worker addendum (gcft-407 session 4, 2026-12-26)**: carried, verbatim, by the local-cft proposal `upstream/local-cft/0004-unramified-annihilation` (with `isClosed_inertiaSubgroup`; its node `def:inertia-subgroup-sha`), whose theorem needs it for its statement; the adoption at the pin bump deletes the in-repo copies in `PoitouTate/RestrictedProduct.lean`; status: filed **Reviewer addendum (gcft-407 FOURTH review, 2026-12-26, on the reviewed HEAD `562f895` ⊇ `main` @ `5fc5174`, no reviewer merge; verdict approve)**: the series' copies verified against the in-repo declarations by me — code-identical after stripping docstrings and anchors (`variable` line included), and `pp.all`-identical elaborated TYPES of the three names plus the `def`'s VALUE between the patched local-cft scratch (`d74da79` + the series, rebuilt by me) and this repo (198 769 bytes together with S109(c), `cmp` clean); `isClosed_inertiaSubgroup` is NEW in the series (no in-repo twin); `scripts/upstream_check.sh` PASS by my run (`LOCAL-CFT GATE PASS`, 2447 decls / 0 `sorryAx`); the gcft-402 addendum's placement question is answered by the series: a new module `TateDuality/UnramifiedAnnihilation.lean` importing both `GaloisGroupBridge` (for `restrictSeparableClosure`) and `Unramified/MaximalUnramified`; status: filed (carried by `upstream/local-cft/0004`, held for Edison on the non-zero header count, adopted at the pin bump) |
| S107 | Degree-`0` continuous cohomology along a change of group: the naturality of Mathlib's `ContinuousCohomology.zeroIso` (`H⁰(G, X) ≅ Xᴳ`) along `ContinuousCohomology.map φ f` for a continuous `φ : H →ₜ* G` (`ContinuousCohomology.map_comp_zeroIso_hom`: `map φ f 0 ≫ (zeroIso Y).hom = (zeroIso X).hom ≫ TopRep.invariantsResMap φ f`, generalising CFT_clean's staged `zeroIso_naturality`, the case `φ = id`) and the surjectivity of CFT_clean's degree-`0` continuous inflation (`ContinuousCohomology.surjective_continuousInf_zero`: `H⁰(G ⧸ S, Xˢ) → H⁰(G, X)` is onto) (proofs ready) | a CFT_clean CANDIDATE first: its staged `CFT/RepresentationTheory/Homological/ContCohomology/LowDegree.lean` (next to `zeroIso_naturality`, itself staged for Mathlib's `ContCohomology/LowDegree.lean`) and `ContinuousInflation.lean` (next to `continuousInf`); Mathlib once #41545 (`inflApp`) lands | nothing sorried; `ContinuousCohomology.unramifiedSubgroup_zero` (every class of degree `0` is unramified), hence `restrictedLocalCohomologyZeroEquiv` (`P⁰(K, A)` is the full product) and `compactSpace_restrictedLocalCohomology_zero` (`def:pt-restricted-product`, gcft-403, `GlobalClassFieldTheory/PoitouTate/RestrictedProduct.lean`) | proposed (filed by the gcft-403 worker, 2026-12-25, on `main` @ `82befb4` + gcft-403; axiom-clean `[propext, Classical.choice, Quot.sound]`, `#lint` 0 errors; a dependency-change candidate, so no Part IV M-number; see the S107 section); **reviewer addendum (gcft-403 review, 2026-12-26, on the reviewed HEAD `c99e5d4` ⊇ `main` @ `82befb4`, no reviewer merge; verdict approve)**: the two declarations re-verified by the reviewer — `#print axioms` ×2 `[propext, Classical.choice, Quot.sound]` (with the node's other seven names: 9 × clean), `#lint in` the module 0 errors in 16 declarations, the module re-compiled with 0 warnings inside the gate's `lake build`; the kernel closure of the node's nine names walked by the reviewer (`/tmp/rev403/closure.out`: 53 372 constants, axioms exactly the three): the CFT_clean constants the two lemmas pull in are `ContCohomology.LowDegree` 4 (`π_zeroIso_hom`, `π_zeroIso_hom_assoc`, `cocycles₀Iso_hom_kerι`, `cocycles₀Iso.eq_1`) + `ContinuousInflation` 2 (`continuousInf`, `coeffInf`) + `Inflation` (the `relInvariantsFunctor` / `inflιapp` family) + `Topology.Algebra.Group.Quotient` 1 — all marker-free at `cf9c176e`; the not-in-dependency greps re-run at the pins (Mathlib `b87ed347`: `zeroIso` defined in `ContCohomology/LowDegree.lean` l. 86 and no lemma about it; CFT_clean `cf9c176e`: `zeroIso_naturality` is the only naturality statement, `φ = id`; no degree-`0` lemma on `continuousInf`); proof shape checked against CFT_clean's `zeroIso_naturality`: identical modulo the one `coind₁Res_apply` / `map_one φ` step, so at the cut `zeroIso_naturality` becomes the `φ = ContinuousMonoidHom.id G` corollary of (a); placement confirmed (`LowDegree.lean` for (a), `ContinuousInflation.lean` for (b); (b) needs (a), so (a) must be imported by `ContinuousInflation.lean` or both go in a new `ContCohomology/InflationLowDegree.lean`); **S-number collision warning**: the in-flight gcft-413 branch (`worktree_000002`) also files an "S107" (its reviewer's local-cft candidate: the five `sepUnitsRep` declarations) — `main` @ `82befb4` ends at S106, so whichever of the two merges SECOND renumbers to S108 (index row, section heading, task `notes:`, the `TechDebt.md` texts); status unchanged |
| S108 | NSW's `K̄ˣ` over Mathlib's absolute Galois group, and the Brauer–Sha bridge: for `K` perfect the inclusion `(Kˢᵉᵖ)ˣ ⊆ K̄ˣ` (local-cft's `Field.absoluteGaloisGroup.unitsRepHom`) is onto (`Field.absoluteGaloisGroup.unitsRepHom_surjective`) and local-cft's `unitsRepResHom` is an isomorphism of `Gal(Kˢᵉᵖ/K)`-modules (`Field.absoluteGaloisGroup.isIso_unitsRepResHom`); `(Kˢᵉᵖ)ˣ` as an `Aut(K̄/K)`-module through the restriction isomorphism (`Field.absoluteGaloisGroup.sepUnitsRep`, NSW's `K̄ˣ`, `K̄` a SEPARABLE closure — VI §1, VIII §1); and the two comparison isomorphisms `Hⁿ_cont(Aut(K̄/K), K̄ˣ) ≅ Ĥⁿ(Gal(Kˢᵉᵖ/K), (Kˢᵉᵖ)ˣ)` for `K` perfect (`ContinuousCohomology.continuousCohomologyUnitsRepIso`) and `Hⁿ_cont(Aut(K̄/K), (Kˢᵉᵖ)ˣ) ≅ Ĥⁿ(Gal(Kˢᵉᵖ/K), (Kˢᵉᵖ)ˣ)` for EVERY field (`ContinuousCohomology.continuousCohomologySepUnitsRepIso`), `n ≥ 1` — in degree `2` the target is `Br K` (NSW (6.3.4)). WARNING carried with it: `Field.absoluteGaloisGroup.unitsRep K` (the units of Mathlib's ALGEBRAIC closure) is NOT NSW's `K̄ˣ` for `K` imperfect — `x ↦ xᵖ` is an automorphism of that module, so `H²_cont(Aut(K̄/K), K̄ˣ)` is uniquely `p`-divisible (= `Br(K)(p')`, NSW (6.3.6)) while `Br K` has `p`-torsion (machine-checked for every global field of characteristic `p`, gcft-413) (proofs ready) | a local-cft CANDIDATE, not a Mathlib ask: `LocalClassFieldTheory/TateDuality/AbsoluteGaloisGroupDuality.lean`, next to `unitsRepHom_injective` / `unitsRepResHom` / `LocalField.continuousCohomologyShaIso` (the two isos are the positive-degree half of the latter with the coefficient fixed and no local-field hypothesis) | nothing sorried; the realisation of `def:pt-gm-brauer-bridge` (`ContinuousCohomology.globalBrauerShaIso`, gcft-413: its pinned coefficient `unitsRep` became `sepUnitsRep` at the gcft-413 revision, the bridge then sorry-free — see the S108 section) | proposed (filed by the reviewer at the gcft-413 review, 2026-12-25, on the reviewed HEAD `fa71c2a` merged with `main` @ `82befb4` as `a4a5906`; the five names built in-repo by the gcft-413 worker, axiom-clean `[propext, Classical.choice, Quot.sound]` ×5 by the reviewer's `#print axioms`, `#lint in` 0 errors; no Mathlib half, so no Part IV M-number) *(Renumbered S107 → **S108** at the gcft-413 worker's merge of `main` @ `6dc35aa` into the gcft-413 branch (revision session, 2026-12-26), as `main`'s S107 row prescribes: `main` had meanwhile taken S107 for gcft-403; the gcft-413 texts in `TechDebt.md` and the task `notes:` now say S108, the commit message of `9ca93fb` and the review discussion say "S107" for this row.)* **Reviewer addendum (gcft-413 SECOND review, 2026-12-26, on `5a5338d` ⊇ `main` @ `6dc35aa`; verdict approve)**: the "Retires here" clause now holds — `globalBrauerShaIso` realised over `sepUnitsRep`, axiom-clean, the node `\leanok`, census 13 → 12; the five names re-verified (`#print axioms` ×6 clean, `#lint in` 0 errors, closure re-walked: 658 CFT_clean / 68 local-cft constants); cut-time notes in the S108 section; status unchanged (one consumer) |
| S109 | The localisation of global Galois cohomology lands in the restricted product (NSW (8.6.1)) and its generic inputs: (a) over a nonarchimedean local field the roots of a monic integral polynomial with separable reduction lie in the maximal unramified extension (`LocalField.mem_maximalUnramified_of_aeval_eq_zero`); (b) the defining property of Mathlib's `Field.absoluteGaloisGroup.map` (`Field.absoluteGaloisGroup.exists_ringHom_map_apply`: restriction along an embedding `K̄ → L̄` extending `K → L`) and the fact that an open subgroup of `G_K` contains the stabiliser of finitely many separable elements of `K̄` (`Field.absoluteGaloisGroup.exists_finset_isSeparable_of_isOpen`); (c) joint surjectivity of CFT_clean's continuous inflations for a `TopRep` with the discrete topology and open stabilisers (`ContinuousCohomology.exists_layer_continuousInf_eq_of_discreteTopology`, generalising CFT_clean's `exists_layer_continuousInf_eq` from discrete models) and the commutation of inflation with restriction along a compatible change of group (`ContinuousCohomology.coeffInfRes`, `ContinuousCohomology.continuousInf_comp_map`, generalising CFT_clean's `coeffInfl` / `continuousInflationMap_comp_continuousInf` from `φ = id`) (proofs ready) | (a) a local-cft CANDIDATE: `Unramified/MaximalUnramified.lean` (next to `eq_unramifiedOfDegree`); (b) Mathlib `FieldTheory/AbsoluteGaloisGroup.lean` (next to `map`; the second needs `FieldTheory/PurelyInseparable` for the `q`-th powers); (c) CFT_clean CANDIDATES: `ContCohomology/JointSurjectivity.lean` (next to `exists_layer_continuousInf_eq`) and `ContCohomology/ContinuousInflation.lean` (next to `coeffInfl`) | nothing sorried; `ContinuousCohomology.eventually_map_mem_unramifiedSubgroup` (every class of a discrete `A` is unramified at almost all places) with its global steps `IsGlobalField.FinitePlace.eventually_map_apply_eq_of_mem_inertiaSubgroup`, `…eventually_map_mem_of_mem_inertiaSubgroup` and `ContinuousCohomology.map_continuousInf_mem_unramifiedSubgroup` (`def:pt-localization-map`, gcft-404, `GlobalClassFieldTheory/PoitouTate/Localization.lean`): the body of `ContinuousCohomology.localizationCochain` once its signature is corrected | proposed (filed by the gcft-404 worker, 2026-12-26, on `main` @ `6dc35aa` + gcft-404; axiom-clean `[propext, Classical.choice, Quot.sound]`, `#lint` 0 errors in 12 declarations; dependency-change and Mathlib candidates, no Part IV M-number yet (the reviewer's to assign for (b)); see the S109 section; numbered S108 on the branch, **S109** since the worker's merge with `main` @ `3b95bc7`, where gcft-413 had meanwhile taken S108) **Reviewer addendum (gcft-404 review, 2026-12-26, on the reviewed HEAD `b612dc8` ⊇ `main` @ `3b95bc7`, no reviewer merge; verdict request_changes — on the pinned signature of `localizationCochain`, not on these six)**: the six declarations re-verified by the reviewer — `#print axioms` ×6 `[propext, Classical.choice, Quot.sound]` (with the node's four global steps: 10 × clean), `#lint in` the module 0 errors in 12 declarations, 0 own-module warnings inside the gate's `lake build`; the kernel closure of the ten names walked by the reviewer (`/tmp/rev404/closure.out`: 65 923 constants, axioms exactly the three): **CFT_clean 345 constants in 15 marker-free modules** (`ColimitBridge` 175, `ContinuousCochain` 50, `Inflation` 38, `FunctorLimit` 16, `ContinuousInflation` 13, …; 0 strict sites, 12 soft `change` behind `exists_layer_continuousInf_eq`), **local-cft 124 constants in 7 modules** (`Unramified.Basic` 39, `Foundations.Basic` 36, `GaloisGroupBridge` 20, `AdicCompletion` 14, `MaximalUnramified` 12, …; 0 of its 8 soft sites); the not-in-dependency greps re-run at the pins (Mathlib `b87ed347`: `Field.absoluteGaloisGroup.map` has no lemma and is used only by `tateShafarevich`; `krullTopology_mem_nhds_one_iff` (`KrullTopology.lean` l. 144) is the finite-extension form; CFT_clean `cf9c176`: `exists_layer_continuousInf_eq` for `discreteModel` only, `coeffInfl` for `φ = id` only; local-cft `d74da79`: no membership criterion for `maximalUnramified`); NSW re-read on the text: (8.6.1)/(8.6.2) are for `A ∈ Mod_S(G_S)` (discrete, f.g.) or `M = A'`, and (7.2.14) is the `H^i_nr` the in-repo `unramifiedSubgroup` realises — the worker's citations exact; **(b) numbered M90** (Part IV; the Mathlib half — the two `Field.absoluteGaloisGroup` lemmas, target `FieldTheory/AbsoluteGaloisGroup.lean`); (a) and (c) stay dependency candidates without an M-number; placement note for (a): `Unramified/MaximalUnramified.lean` already imports `Unramified/Basic.lean` (`galResidueHom`, `natCard_residueGal_eq_inertiaDeg`) and needs only `Mathlib.RingTheory.Henselian` added; cut-time note for (c): `coeffInfRes` at `φ = id`, `N ≤ M` IS `coeffInfl` — state `coeffInfl` as the special case at the cut rather than keeping both; "Retires here" clause: once the gcft-404 revision lands, these six are the proof of the realised `localizationCochain` (its body `eventually_map_mem_unramifiedSubgroup`), so the trigger for `upstream/` series is unchanged (a second consumer, or the operator's cut); **Reviewer addendum (gcft-404 SECOND review, 2026-12-26, on `edd70b1` ⊇ `main` @ `3b95bc7`, no reviewer merge; verdict approve)**: the "Retires here" clause now holds — `localizationCochain` REALISED (the authorised signature `[DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A))`, body `eventually_map_mem_unramifiedSubgroup A hA i x`), `def:pt-localization-map` `\leanok` with twelve axiom-clean names (+ `continuous_localizationCochain`), census 12 → 11; the six re-verified unchanged (`#print axioms` ×12 clean, `#lint in` 0 errors in 13 declarations, closure re-walked: 356 CFT_clean constants in 18 marker-free modules / 124 local-cft constants, 0 strict); still one consumer; status unchanged **Worker addendum (gcft-407 session 4, 2026-12-26)**: (c)'s `ContinuousCohomology.exists_layer_continuousInf_eq_of_discreteTopology` is carried, verbatim, by the local-cft proposal `upstream/local-cft/0004-unramified-annihilation` (its proof of the unramified annihilation needs it on `G_F ⧸ I_F`); the adoption at the pin bump deletes the in-repo copy in `PoitouTate/Localization.lean`; `coeffInfRes` / `continuousInf_comp_map` and (a), (b) unchanged **Reviewer addendum (gcft-407 FOURTH review, 2026-12-26, on `562f895` ⊇ `main` @ `5fc5174`; verdict approve)**: (c)'s `exists_layer_continuousInf_eq_of_discreteTopology` in the series verified code-identical to the in-repo copy (its `section Discrete` `universe` / `variable` lines included) and `pp.all`-identical in elaborated type across the two repos by my probes; the series' proof uses it on `G_F ⧸ I_F` with `QuotientGroup.totallyDisconnectedSpace_of_isClosed` (S112 (a)) supplying `TotallyDisconnectedSpace`; at the cut of (c) to CFT_clean the local-cft copy becomes the one to migrate (one statement, two hosts otherwise); (a), (b), `coeffInfRes` / `continuousInf_comp_map` unchanged; status: (c)'s joint surjectivity filed with `upstream/local-cft/0004`, the rest proposed |
| S110 | The global pairing's generic ingredients (gcft-407): (a) the sum pairing of two restricted products, `RestrictedProduct.sumPairing B hB : Πʳ i, [M i, P i] →+ Πʳ i, [N i, Q i] →+ R`, `(x, y) ↦ ∑ᶠ i, B i (x i) (y i)`, for a family of pairings `B i : M i →+ N i →+ R` annihilating `P i × Q i` for almost every `i` (`RestrictedProduct.hasFiniteSupport_pairing_apply`, `RestrictedProduct.sumPairing_apply`); (b) the embedding `F̄ → L̄` of algebraic closures underlying Mathlib's `Field.absoluteGaloisGroup.map f` (`Field.absoluteGaloisGroup.mapEmbedding`), which extends `f` (`Field.absoluteGaloisGroup.mapEmbedding_algebraMap`) and is equivariant (`Field.absoluteGaloisGroup.mapEmbedding_map_apply`: `ι (map f σ x) = σ (ι x)`); (c) the Cartier dual along a field extension: the units map `F̄ˣ → L̄ˣ` as a morphism of `Aut(L̄/L)`-modules (`Field.absoluteGaloisGroup.unitsRepMap`, injective, every root of unity of `L̄` in its image, so postcomposition with it is an isomorphism on homomorphisms out of a finite module: `Field.absoluteGaloisGroup.isIso_ihom_map_unitsRepMap`), whence, for `A` finite, `LocalField.resCartierDualShaIso f A : TopRep.res (map f) (cartierDualSha F A) ≅ cartierDualSha L (TopRep.res (map f) A)` (`LocalField.resCartierDualRepIso`, `LocalField.resCartierDualShaIso_hom_apply`) (proofs ready) | (a) Mathlib `Topology/Algebra/RestrictedProduct/Basic.lean` (next to the `AddCommGroup` instance; needs `Algebra/BigOperators/Finprod`); (b) Mathlib `FieldTheory/AbsoluteGaloisGroup.lean` (next to `absoluteGaloisGroup.map`); (c) a local-cft CANDIDATE, `LocalClassFieldTheory/TateDuality/AbsoluteGaloisGroupDuality.lean`, next to `cartierDualShaResIso` / `isIso_ihom_map_unitsRepResHom` (the same construction along a field extension instead of along `Aut(K̄/K) ≃ Gal(Kˢᵉᵖ/K)`) | nothing sorried; the ingredients of `def:pt-global-pairing` (`ContinuousCohomology.globalTatePairing`, still sorried — gcft-407 notes: archimedean local pairing, NSW (7.2.15) missing; the `A`-hypotheses added to its signature at the gcft-407 revision), with `ContinuousCohomology.localRestrictionCartierDualShaIso` / `localTatePairingFinitePlace`, `GlobalClassFieldTheory/PoitouTate/GlobalPairing.lean`; prospective: `def:pt-duality-map`, `thm:pt-global-pairing-perfect`, `thm:pt-gm-i2` (every use of local duality at a place) | proposed (filed by the gcft-407 worker, 2026-12-26, on `main` @ `3b95bc7` + gcft-407; axiom-clean `[propext, Classical.choice, Quot.sound]`, `#lint` 0 errors; see the S110 section) *(Renumbered S109 → **S110** at the gcft-407 worker's merge of `main` @ `7da3385` into the gcft-407 branch (revision session, 2026-12-26), as the reviewer addendum below prescribes: `main` had meanwhile taken S109 / M90 for gcft-404; the gcft-407 texts in `TechDebt.md` and the task `notes:` now say S110 / M91; the commit messages of `fe01c18`, `c0005b5`, `f93e9c8`, `59b9497`, `899d558` and the review discussion say "S109" / "M90" for this row.)*; **reviewer addendum (gcft-407 review, 2026-12-26, on the reviewed HEAD `f93e9c8` ⊇ `main` @ `3b95bc7`, no reviewer merge; verdict request_changes — on the pinned statement of `globalTatePairing`, NOT on these names)**: the 16 declarations re-verified by the reviewer — `#print axioms` ×16 `[propext, Classical.choice, Quot.sound]`, `#lint in` the module 0 errors in 18 declarations, the module re-compiled from source with the two anchored `sorry` notices only; (b) checked against Mathlib's source (`FieldTheory/AbsoluteGaloisGroup.lean` ll. 88–93: `absoluteGaloisGroup.map f` is `mapOfAlgebra` under `letI : Algebra K L := f.toAlgebra; letI g := IsAlgClosed.lift; letI := g.toAlgebra`, so `mapEmbedding f` IS the hidden `g`, which is why `mapEmbedding_map_apply` typechecks through `map_toFun_apply`); the kernel closure of the 16 names walked by the reviewer (`/tmp/rev407/closure.out`: 84 552 constants, axioms exactly the three): (a) and (b) are Mathlib-only, (c) reaches local-cft's `TateCohomology.resHomRepIso` (NOT CFT_clean's, as the S110 text said until the gcft-407 revision — it lives in `TateDuality/AbsoluteGaloisGroupDuality.lean` l. 281; correct at the cut) / `cartierDualSha` / `unitsRep` and CFT_clean's marker-free `homRep` / `discreteModelResMap` / `functor`; ALL of the inherited debt (51 strict CFT_clean sites, 25 `erw`, 5 of local-cft's 8 soft sites) enters through `localTatePairingFinitePlace` = local-cft's `localTatePairingSha` — the prescribed seam, not an S110 name; the not-in-dependency greps re-run at the pins (Mathlib `b87ed347`: no pairing / `finsum` under `Topology/Algebra/RestrictedProduct/`, `absoluteGaloisGroup.map` with only its `simps` lemmas; local-cft `d74da79f`: `cartierDualShaResIso` along `Aut(K̄/K) ≃ Gal(Kˢᵉᵖ/K)` only; CFT_clean `cf9c176e`: neither); (a)/(b) numbered **M91** in `TechDebt.md` Part IV (M90 at this review, renumbered at the merge noted above); **S/M-number collision**: the in-flight gcft-404 branch (`worktree_000004`, in revision) also files an "S109" (renumbered from S108 at its merge of `main` @ `3b95bc7`) and an "M90" — whichever merges SECOND renumbers to S110 / M91 (index row, section heading, task `notes:`, the ledger texts); cut-time notes: (b)'s existential twin on the gcft-404 branch (`Field.absoluteGaloisGroup.exists_ringHom_map_apply`) becomes a two-line corollary of (b) at whichever merge lands second; (c) is cut with S108; status unchanged (proposed; one consumer each); **reviewer addendum (gcft-407 SECOND review, 2026-12-26, on `f56c937` ⊇ `main` @ `7da3385`; verdict approve, task still `open`)**: the six Mathlib-shaped names and the local-cft candidate (c) unchanged and re-verified (`#print axioms` ×16 clean, `#lint in` 0 errors, from-source recompile clean); the S109 → S110 / M90 → M91 renumbering at the worker's merge audited; `globalTatePairing` now carries local-cft's `[Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A))` and consumes (c) through `localTatePairingFinitePlace` unchanged; still sorried pending the operator's two new nodes (see the S110 section); status unchanged; **reviewer addendum (gcft-407 THIRD review, 2026-12-26, on `7ea49da` ⊇ `main` @ `b5fab5d`; verdict approve, task still `open`)**: `globalTatePairing` now REALISED as `RestrictedProduct.sumPairing` ((a)) of the local pairings, the finite-place summand through (c) unchanged — the "Retires here" clause of S110 holds for (a) and (c) except that `sorryAx` still enters through S111(c)'s local hole; the six Mathlib-shaped names unchanged and axiom-clean by my per-name sweep; status unchanged |
| S111 | The global pairing's archimedean summand and its local hole (gcft-407, session 3): (a) a `TopRep` with the discrete topology is isomorphic to the discrete model of its underlying representation through the identity (`ContinuousCohomology.isoDiscreteModel`), and continuous inflation is natural in the coefficients (`ContinuousCohomology.continuousInf_naturality`: `continuousInf X n S ≫ map (.id G) f n = map (.id (G ⧸ S)) ((relInvariantsFunctor k S).map f) n ≫ continuousInf Y n S`); (b) the completion `K_w` at an infinite place: every real number is in the image of `extensionEmbedding w` (`NumberField.InfinitePlace.Completion.exists_extensionEmbedding_eq_ofReal`), `ℂ` through `extensionEmbedding` is finite over `K_w` and an algebraic closure of it (`algebraComplex`, `finiteDimensional_complex`, `isAlgClosure_complex`), whence `AlgebraicClosure K_w ≃+* ℂ` extending `extensionEmbedding` (`algebraicClosureRingEquivComplex`, `_algebraMap`), `FiniteDimensional K_w (AlgebraicClosure K_w)` and `DiscreteTopology (Field.absoluteGaloisGroup K_w)` (`finiteDimensional_algebraicClosure`, `discreteTopology_absoluteGaloisGroup`); (c) **sorried**: unramified classes annihilate each other under local Tate duality, `LocalField.localTatePairingSha_unramified_eq_zero` (NSW (7.2.15), annihilation half, every degree, no hypothesis on `A`) ((a), (b) proofs ready; (c) statement only) | (a) CFT_clean CANDIDATES: `ContCohomology/ContinuousInflation.lean` (next to `continuousInf`) and next to `discreteModel` (local-cft's `isoResDiscreteModel` is the same identity along a group isomorphism); (b) Mathlib `NumberTheory/NumberField/Completion/InfinitePlace.lean` (next to `extensionEmbedding` / `ringEquivRealOfIsReal`; the discreteness instance also needs `FieldTheory/KrullTopology` and `FieldTheory/AbsoluteGaloisGroup`); (c) a local-cft CANDIDATE, `TateDuality/AbsoluteGaloisGroupDuality.lean` next to `localTatePairingSha`, with S106's inertia subgroup | (a), (b): nothing sorried; the archimedean summand `ContinuousCohomology.localTatePairingInfinitePlace` (with the in-repo `ContinuousCohomology.tatePairingOfInv` and `NumberField.InfinitePlace.Completion.brauerInv`, which stay here: archimedean local theory is in-repo by operator decision) and the reduction `localTatePairingFinitePlace_eq_zero_of_mem_unramifiedSubgroup`, `GlobalClassFieldTheory/PoitouTate/GlobalPairing.lean`; (c) retires the last `sorryAx` of `ContinuousCohomology.globalTatePairing` (`def:pt-global-pairing`) | proposed (filed by the gcft-407 worker, session 3, 2026-12-26, on `main` @ `7da3385` + gcft-407; (a), (b) axiom-clean `[propext, Classical.choice, Quot.sound]`, `#lint` 0 errors in 38 declarations; (c) a `sorry`, anchored to `def:pt-global-pairing`; see the S111 section) **Reviewer addendum (gcft-407 THIRD review, 2026-12-26, on the reviewed HEAD `7ea49da` ⊇ `main` @ `b5fab5d`, no reviewer merge; verdict approve, task still `open`)**: (a), (b) re-verified — per-name axiom sweep `[propext, Classical.choice, Quot.sound]` ×10 (the two CFT_clean-shaped and the eight Mathlib-shaped names), `#lint in` the module 0 errors in 38 declarations, 0 own-module warnings inside the gate's `lake build`; (c) re-read against NSW (7.2.15) on the text: the annihilation half holds for every `i` and NSW's hypotheses (`A` unramified, f.g., `#tor(A)` prime to `p`) are used only for the orthogonal-complement half — the hypothesis-free statement is TRUE (the coefficient pairing `A'^I ⊗ A^I → (K̄ˣ)^I` lands in roots of unity; `H²(Ẑ, torsion) = 0`) and NEEDED for function fields with `p | #A`; the kernel closure of the 14 (a)/(b)/archimedean names walked (`/tmp/rev407c/closure_arch.out`: 77 858 constants, axioms exactly the three; CFT_clean 2784 constants in 77 modules — 24 strict + 14 `erw` + 115 soft reached through `cupHPairing` / `Complex.invReal`, the pairing's own stack —; local-cft 10 constants, 0 soft); the not-in-dependency greps re-run at the pins (Mathlib `b87ed347`: no `Algebra w.Completion ℂ`, nothing on `AlgebraicClosure w.Completion`, no `DiscreteTopology`/`Finite` for `Field.absoluteGaloisGroup` of a completion; CFT_clean `cf9c176`: `ContinuousInflation.lean` has subgroup-functoriality only; local-cft `d74da79`: `TateDuality/` mentions inertia only in `EulerPoincareWild`); **(b) numbered M92** (`TechDebt.md` Part IV); (a) and (c) stay dependency candidates without an M-number; cut-time notes in the S111 section; "Retires here": (c) is the LAST `sorryAx` of `globalTatePairing` — rule 8 applies the day it is proved: an `upstream/local-cft/` series carrying local-cft's own Part III entry + regenerated `dashboard/SUMMARY.md`, NOT a proof living in this repo's `LocalField` namespace; status unchanged (proposed) **Worker addendum (gcft-407 session 4, 2026-12-26, on `5fc5174` = `main` @ `b5fab5d` + the third review's ledger commit)**: (c) PROVED and FILED as `upstream/local-cft/0004-unramified-annihilation` (rule 8, the third review's ruling): NSW's proof of (7.2.15) on finite unramified layers of `Gal(Fˢᵉᵖ/F)` (the unramified classes come from a finite layer `U ⊇ I'_F`, shrunk to one with fixed field the unramified `F_m`; there CFT_clean's reflections give the pairing as `invLayer` of the finite-layer cup, which factors through the coefficient map into the layer units, Tate-trivial for `F_U / F` unramified, NSW (7.1.2)(i)) — 36 declarations (the theorem, 31 helpers, S106's three inertia names + `isClosed_inertiaSubgroup`, S109(c)'s `exists_layer_continuousInf_eq_of_discreteTopology`), all axiom-clean, `#lint` 0 errors, `LOCAL-CFT GATE PASS` in a scratch at `d74da79` and through `scripts/upstream_check.sh`; first built and gated in this repository (commit `967f28f`: `GLOBAL-CFT GATE PASS`, census 10 → 9, `globalTatePairing` axiom-clean), then moved to the proposal (next commit), the in-repo statement kept as the anchored `sorry` with a pointer (rule 8 (d)); S110(c) is not needed by the series and travels separately; the adoption diff (README): delete the in-repo copies of the theorem, of S106 and of S109(c); status: (c) filed **Reviewer addendum (gcft-407 FOURTH review, 2026-12-26, on the reviewed HEAD `562f895` ⊇ `main` @ `5fc5174`, no reviewer merge; verdict approve, task still `open` by rule 8 (d))**: (c) re-verified by me end to end — `bash scripts/upstream_check.sh local-cft upstream/local-cft/0004-unramified-annihilation` → `UPSTREAM CHECK … PASS` (`LOCAL-CFT GATE PASS`: build green 10927 jobs with the new module compiled, census 0 ≤ 0, dashboard fresh at 58 modules, `AXIOM SWEEP PASS — 2447 project decls scanned, 0 use sorryAx`, own-module notices 2 = the base's deprecations; `STATEMENT-HEADERS CHANGED: 37` = 36 `+` headers of the new declarations + 1 `+` docstring false positive, 0 `-` — additive, NOT auto-mergeable under the operator's zero policy, held for Edison); the series' theorem is THE in-repo statement at the kernel (`pp.all` types `cmp`-identical, 110 628 bytes); the validation commit `967f28f` rebuilt by me: all 32 module names and `globalTatePairing` / `globalTatePairing_apply` / `eventually_localTatePairingPlace_eq_zero` / `localTatePairingFinitePlace_eq_zero_of_mem_unramifiedSubgroup` `[propext, Classical.choice, Quot.sound]` by the per-name sweep; the series' module vs the validation module: the same 32 proofs + the verbatim S106 / S109(c) copies; NSW (7.2.14) / (7.2.15) / (7.1.2)(i) re-read on the text — the hypothesis-free annihilation half is what NSW's own proof gives; the module: 0 `erw` / `set_option` / `change` / `convert`, 3 terminal `simp`s, 0 lines > 100 chars, docstrings on all 36; the series' local-cft ledger entry is in §V.5 (the Poitou–Tate track log, justified in its *Placement* paragraph) + regenerated `SUMMARY.md`; (a), (b) unchanged (their names untouched by this session); the proof's kernel closure (prospective exposure at the bump): CFT_clean 5793 constants / 187 modules, 67 strict sites + 27 `erw` + 280 soft on reached declarations, local-cft 719 constants / 28 modules, 6 of its 8 soft sites — recorded in `TechDebt.md`; the six Mathlib-shaped helpers of the series are **S112 / M93**; "Retires here": satisfied at the pin bump (the README's five steps; `def:pt-global-pairing` then `\leanok`, census 10 → 9); status: (c) filed, pending the bump **Worker addendum (gcft-407 session 5, 2026-12-26, on `21f3693` = `main`)**: the series REVISED with the fourth review's cut-time cosmetics — `Rep` section `variable {k G : Type*}`, `Rep.tensor_nsmul_eq_zero_of_left` / `_of_right` over any commutative ring, the docstring line beginning with `class` re-worded ("the image of a finite-layer class"), the ledger entry updated; theorem, inertia subgroup and joint surjectivity byte-identical — and re-verified: `UPSTREAM CHECK … PASS` (`LOCAL-CFT GATE PASS`, 2447 decls / 0 `sorryAx`), `STATEMENT-HEADERS CHANGED: 36` = the number of new declarations, all `+`; the adoption DRY-RUN on a simulated bumped tree (the review's operator item) done: it found one step missing from the README's list, the `public import LocalClassFieldTheory.TateDuality.UnramifiedAnnihilation` in `PoitouTate/RestrictedProduct.lean` (without it: `Unknown constant Field.absoluteGaloisGroup.inertiaSubgroup`), and is now `adoption.diff` in the proposal directory (Lean + blueprint; the five names to three reused-upstream nodes in a last section of `chap:poitou-tate`), verified on the bumped scratch: `GLOBAL-CFT GATE PASS` (census 9 ≤ 9, `AXIOM SWEEP PASS — 4343 project decls scanned, 7 use sorryAx`), `blueprint_dag_check --lean` OK, `globalTatePairing` axiom-clean, PDF overfull multiset = `main`'s; re-run after the sync merge of `main` @ `306db63` (4345 / 7, PASS) and regenerated against it (`git apply --check` clean); status: (c) filed, pending the bump **Reviewer addendum (gcft-407 FIFTH review, 2026-12-26, on the reviewed HEAD `85775c6` ⊇ `main` @ `306db63`, no reviewer merge; verdict approve, task still `open` by rule 8 (d))**: the revision and the dry run re-verified by my own runs — the series' module extracted from both `series.patch` versions and `diff`ed: exactly the seven cosmetic lines, the theorem / inertia subgroup / joint surjectivity byte-identical (the fourth review's `pp.all` identity stands); `bash scripts/upstream_check.sh local-cft upstream/local-cft/0004-unramified-annihilation` → `UPSTREAM CHECK … PASS` (`LOCAL-CFT GATE PASS`: build green 10927 jobs, census 0 ≤ 0, dashboard fresh at 58 modules, `AXIOM SWEEP PASS — 2447 project decls scanned, 0 use sorryAx`, own-module notices 2 = the base's; `STATEMENT-HEADERS CHANGED: 36` = the 36 `+` headers of the new declarations, 0 `-`, the false positive gone — additive, still NOT auto-mergeable under the zero policy); `#lint in` the module 0 errors in 36; the ADOPTION DRY RUN re-done independently (scratch clone of HEAD, `localClassFieldTheory` → my patched scratch `1598933`, simulated pin, `adoption.diff` applied, proposal dir deleted, baseline 9): `lake build` green (6 `PoitouTate` modules + root rebuilt, 7 anchored notices, 0 other warnings), `GLOBAL-CFT GATE PASS` (census 9 ≤ 9, `AXIOM SWEEP PASS — 4345 / 7`), `blueprint_dag_check.py --lean` OK (255 nodes, 244 `\leanok`, 10 to-prove, 2431 names resolve), `#print axioms` clean for `globalTatePairing`, `globalTatePairing_apply`, `eventually_localTatePairingPlace_eq_zero`, `localTatePairingFinitePlace_eq_zero_of_mem_unramifiedSubgroup` and local-cft's theorem — the worker's figures reproduced exactly; the missing-import finding confirmed (the adoption is the FILE, not the list); status: (c) filed, pending the bump — the bump is now mechanical (`adoption.diff` + README steps 5–7; gate the REAL bumped tree) |
| S112 | The generic helpers of the unramified-annihilation proof (gcft-407, session 4; carried by the local-cft proposal `upstream/local-cft/0004-unramified-annihilation`): (a) Mathlib-shaped — the quotient of a profinite group by a closed normal subgroup is totally disconnected (`QuotientGroup.totallyDisconnectedSpace_of_isClosed`), the preimage of an open normal subgroup under a continuous homomorphism (`OpenNormalSubgroup.comap`, `OpenNormalSubgroup.mem_comap`), a morphism of representations with values in the image of an injective morphism factors through it (`Rep.exists_comp_eq_of_injective`), `n` kills `A ⊗ B` when it kills a factor (`Rep.tensor_nsmul_eq_zero_of_left` / `_of_right`); (b) CFT_clean-shaped — the invariants of a discrete module are discrete (`ContinuousCohomology.isDiscrete_toRep_relInvariants`), transitivity of inflation (`ContinuousCohomology.coeffInfInf`, `continuousInf_comp_continuousInf`), the cocone condition and the degree cast on `tateProfiniteι` (`tateProfiniteι_hom_eq_of_le`, `eqToHom_tateProfiniteι`); (c) on local-cft's transport — it carries inflation to inflation (`ContinuousCohomology.coeffInfTransport`, `continuousCohomologyTransportDiscreteModel_hom_eq_map`, `continuousInf_comp_continuousCohomologyTransportDiscreteModel_hom`) (proofs ready, in the series) | (a) Mathlib `Topology/Algebra/ClopenNhdofOne.lean` or `Topology/Algebra/Group/Quotient.lean` (the quotient), `Topology/Algebra/OpenSubgroup.lean` (next to `OpenSubgroup.comap`), `RepresentationTheory/Rep.lean` (the factorisation and the tensor lemmas); (b) CFT_clean `ContCohomology/ContinuousInflation.lean` (next to `continuousInf`) and `ContCohomology/Cup/Basic.lean` (next to `tateProfiniteι`; CFT_clean's `Cup/CompatDeltaFstLC.lean` has a PRIVATE morphism-level twin `inflationMap_comp_tateProfiniteι` — make it public and derive the elementwise form at the cut); (c) local-cft `TateDuality/ContCohomologyBridge.lean` (next to `continuousCohomologyTransportDiscreteModel`) | nothing sorried; the proof of S111(c) `LocalField.localTatePairingSha_unramified_eq_zero` in the series (in-repo nothing: the validation module was deleted at the move commit) | proposed (recorded by the reviewer at the gcft-407 FOURTH review, 2026-12-26, on `562f895` ⊇ `main` @ `5fc5174`; all axiom-clean by my per-name sweep at `967f28f` and by local-cft's gate sweep on the patched scratch; universe-monomorphic in the series (`Type`; `Type*` for the quotient lemma) — generalise at the cut; (a) numbered **M93** in `TechDebt.md` Part IV; (b), (c) dependency candidates without an M-number; they land in local-cft with proposal 0004 and are re-filed upstream from there — local-cft's §V.5 entry names them as its Mathlib asks / CFT_clean candidates, so the local-cft numbers are its reviewer's; whichever in-flight branch files an S112 second renumbers) **Worker addendum (gcft-407 session 5, 2026-12-26)**: (a)'s `Rep` lemmas generalised in the revised series — `variable {k G : Type*} [CommRing k] [Group G]` (it read `{k G : Type}`), `Rep.tensor_nsmul_eq_zero_of_left` / `_of_right` stated for `Rep k G` over any commutative ring (they read `Rep ℤ G`) — so all of (a) is now universe-polymorphic (`Type*`); (b), (c) keep CFT_clean's one-universe `Type u` convention; re-verified by `upstream_check.sh` (PASS) **Reviewer addendum (gcft-407 FIFTH review, 2026-12-26)**: (a)'s generalisation verified on the adopted tree — `Rep.tensor_nsmul_eq_zero_of_left.{u_1, u_2} : ∀ {k : Type u_1} {G : Type u_2} [CommRing k] [Group G] {A B : Rep.{u_1, u_1, u_2} k G} …` by `pp.universes`, axiom-clean ×3; legitimate because Mathlib's `Rep (k : Type u) (G : Type v)` at `b87ed347` has three universe parameters; M93 updated accordingly; my own `upstream_check.sh` run PASS, `STATEMENT-HEADERS CHANGED: 36` |
| S113 | Degree-`1` continuous cohomology by crossed homomorphisms, and the elementwise homology of complexes of topological modules (gcft-406, session 3): (a) Mathlib-shaped — `TopModuleCat.homologyπ_surjective`, `TopModuleCat.exists_toCycles_eq_of_homologyπ_eq_zero`, `TopModuleCat.iCycles_injective` (the homology of a complex in `TopModuleCat` is cycles modulo boundaries, elementwise, read off the explicit kernel/cokernel `isLimitKer`/`isColimitCoker`); (b) Mathlib-shaped — for Mathlib's homogeneous model `C(G, C(G, X))ᴳ`: the inhomogeneous cocycle `ContinuousCohomology.cocycleOneEval z : C(G, X)`, `g ↦ z(1)(g)`, a crossed homomorphism (`cocycleOneEval_mul`, `_one`, `_inv`) determining `z` (`cocycleOneEval_injective`, from `iCycles_one_apply_apply`: `z(x)(y) = f(y) - f(x)`), natural along `map φ f` (`cocycleOneEval_cocyclesMap`: `f ∘ z(1) ∘ φ`), principal iff the class vanishes (`exists_cocycleOneEval_eq_sub`), every class a cocycle class (`π_one_surjective`), conjugation (`cocycleOneEval_conj`), with the cochain formulas `homogeneousCochains_d_one_apply` / `_d_zero_apply` / `_one_apply_mul` / `_zero_apply_mul` and `oneCochainEval` — Mathlib's TODO "Give the usual description of cochains in terms of `n`-ary functions" in degree `1`; (c) a local-cft CANDIDATE — `Field.coe_absoluteGaloisGroupEquivGalSepGeneral_apply` (`(e ρ)(y) = ρ(y)` for local-cft's restriction isomorphism, `AlgEquiv.restrictNormal_commutes`) (proofs ready) | (a) `Mathlib/Algebra/Category/ModuleCat/Topology/Homology.lean`, after `isColimitCoker`; (b) `Mathlib/RepresentationTheory/Homological/ContCohomology/LowDegree.lean`, after `zeroIso` (with `Functoriality.lean` imported for `cocyclesMap`); (c) local-cft `LocalClassFieldTheory/TateDuality/GaloisGroupBridge.lean`, after `absoluteGaloisGroupEquivGalSepGeneral_apply` | nothing sorried; the degree-`1` case of `thm:pt-sha-finite`, `ContinuousCohomology.finite_tateShafarevich_one` (NSW (8.6.3), (8.6.4)), and with it its arithmetic helpers (`IsGlobalField.Place.exists_conj_map_apply_eq_restrictGal`, `IsGlobalField.Place.subsingleton_of_forall_restrictGal_eq_one`, `IsGlobalField.le_of_forall_conj_map_mem` — in-repo `IsGlobalField` vocabulary over `\leanok` nodes, no ask), in `GlobalClassFieldTheory/PoitouTate/ShaOneFinite.lean` | proposed (filed by the gcft-406 worker, session 3, 2026-12-26, on `main` @ `21f3693` + gcft-406; axiom-clean `[propext, Classical.choice, Quot.sound]`, `#lint in` the module 0 errors in 24 declarations; (a), (b) Mathlib-shaped — Part IV M-numbers for the reviewer to assign; (c) a dependency-change candidate, one consumer, nothing filed) **Reviewer addendum (gcft-406 THIRD review, 2026-12-26, on the reviewed HEAD `97822f6` ⊇ `main` @ `4761854`, no reviewer merge; verdict approve, task still `open`)**: the 24 declarations re-verified by me — `#print axioms` ×24 `[propext, Classical.choice, Quot.sound]`, `#lint in` the module 0 errors in 24 (+7 auto-generated), the module RE-COMPILED from source with NO output (0 warnings), 0 lines > 100 chars; the kernel closure of the 20 generic names (a)/(b)/(c) walked by me (`/tmp/rev406/closure_generic.out`: 32 039 constants, axioms exactly the three): **0 CFT_clean constants**, local-cft reached ONLY through (c) (19 marker-free constants of `TateDuality/GaloisGroupBridge` / `AbsoluteGaloisGroup`) — so (a)/(b) are Mathlib-only as claimed; the not-in-dependency greps re-run at the pins (Mathlib `b87ed347`: `ContCohomology/LowDegree.lean` ends at `zeroIso`, no `cocycles _ 1` lemma, no "crossed"; `ModuleCat/Topology/Homology.lean` has `kerι` / `isLimitKer` / `cokerπ` / `cokerπ_surjective` / `isColimitCoker` + the `CategoryWithHomology` instance only; CFT_clean `cf9c176e`: no `homologyπ_surjective` / `iCycles_injective` / `cocycleOneEval`, its `LowDegree.lean` = `π_zeroIso_hom` / `cocycles₀Iso_hom_kerι` / `zeroIso_naturality` / `zeroNatIso`; local-cft `d74da79`: only the `rfl` form `absoluteGaloisGroupEquivGalSepGeneral_apply`); (a)/(b) numbered **M94** in `TechDebt.md` Part IV (whose list ended at M93 on `main` @ `4761854`; no in-flight S114 / M94 known — whichever merges second renumbers as usual); (c) stays a local-cft candidate without an M-number; cut-time note added to M94: a `rfl` lemma `Field.absoluteGaloisGroup.mul_apply` beside Mathlib's `deriving Group` would retire the repo's one soft `change` in `IsGlobalField.Place.exists_conj_map_apply_eq_restrictGal` honestly; the arithmetic consumer `finite_tateShafarevich_one` and its three `IsGlobalField` helpers are in-repo vocabulary (their closure inherits the reciprocity stack through `IdeleClassGroup.normResidueMulEquiv` — recorded in `TechDebt.md` Part III); status unchanged (proposed; one consumer, nothing sorried on them) |

Round-2 review of `gcft-00-blueprint` (worker revision `51c83f1`, 2026-11-21): the revision adds two nodes
(`thm:ff-degree-surjective`, `thm:chevalley-intersection`) and four NEW names, all project-level (`IsGlobalField.*`,
leaning on Mathlib's cyclic Kummer theory and local-cft's `norm_units_surjective`), so **no new S-entry**; S1–S8 stand
unchanged, re-confirmed against the same pins. One shape note for S-entries to come: `IdeleGroup.absValue` now lands as
a `ContinuousMonoidHom` into `ℝ≥0ˣ`; if Mathlib's `NumberField.AdeleRing` norm grows a multiplicative/continuous form,
the NF half of `def:idele-norm` becomes reuse through `thm:nf-adele-ring-equiv` rather than a new definition.

Further Mathlib-shaped nodes nominated by the blueprint but **not yet probed beyond the name check** (add an
S-entry when a scaffold statement exists): non-cyclic Kummer theory (`Field.kummerExtension`, `kummerPairing_nondegenerate`,
`thm:kummer-correspondence`); `adicCompletion` algebra/`ValuativeExtension`/`FiniteDimensional` for `w ∣ v` and
`[L_w:K_v] = e f` (`def:local-extension`, `thm:local-degree`); decomposition group ≃ local Galois group
(`thm:decomposition-equiv-local-galois`); Galois action on `AdeleRing`/`IdeleClassGroup` (`def:idele-galois-action`);
ray class groups and moduli (`def:modulus`, `def:ray-class-group`); function-field places over `∞` and the adèle ring
over all places (`def:ff-infinite-places`, `def:ff-adele-ring`).

Review of `gcft-122-idele-norm` (`5b5140f`, 2026-11-22; `def:idele-norm` proved, 32 names): **no new S-entry.** Every
Mathlib input the proofs needed exists at `6c9a0a07` and is used as is (`adicCompletionIntegers.isUnit_iff_valued_eq_one`,
`Valued.locally_const`, `WithZero.log_mul`/`toAdd_unzero_eq_log`, `finprod_mul_distrib`,
`finprod_eq_prod_of_mulSupport_subset`, `continuous_finsetProd`, `Units.continuous_iff`, `Continuous.inv₀`,
`RestrictedProduct.continuous_eval`); the new lemmas are `IsGlobalField`-level (Mathlib has no `IsGlobalField.AdeleRing`).
One reuse note rather than an ask, re-probed by the reviewer: the local absolute value `IsGlobalField.FinitePlace.normalizedAbs x
= WithZeroMulInt.toNNReal (#κ(v) ≠ 0) (Valued.v x)` is Mathlib's own normalised norm on the adic completion —
`NumberField.FinitePlace.norm_def : ‖x‖ = toNNReal (absNorm_ne_zero v) (Valued.v x)` with the `NormedField` instance of
`Mathlib/NumberTheory/NumberField/Completion/FinitePlace.lean`, stated at the pin for ANY Dedekind `R` under
`[Ring.HasFiniteQuotients R]`, not only `𝓞 K` — and applies to `v.completion` (the completion of the DVR `v.val` at its
maximal ideal) as soon as `Ring.HasFiniteQuotients v.val` is available, which is gcft-115's sorried
`IsGlobalField.FinitePlace.instHasFiniteQuotients`. After gcft-115, `normalizedAbs x = ‖x‖₊` is a one-line lemma
(`Ideal.absNorm` of the maximal ideal of `v.val` is `Nat.card (IsLocalRing.ResidueField v.val)`) and retires
`normalizedAbs_mul`/`_one`/`_ne_zero`/`continuous_normalizedAbs_units` in favour of `nnnorm_mul`, `nnnorm_one`,
`nnnorm_ne_zero_iff`, `continuous_nnnorm` (`TechDebt.md` Part II, **An infinite product over the places is handled on
the open `S`-idèles …**, note (i)). The shape note above (a multiplicative/continuous form of Mathlib's
`NumberField.AdeleRing` norm would make the NF half of `def:idele-norm` reuse) stands; it is not needed now that the
uniform `IsGlobalField.IdeleGroup.absValue` is proved, and would only shorten gcft-123's NF product formula.
*Addendum at the second review of `gcft-122-idele-norm` (`6f9b152`, 2026-11-22; the merge-race re-review, no new S-entry):*
gcft-115 landed on `main` under this branch, so `IsGlobalField.FinitePlace.instHasFiniteQuotients` is now sorry-free and the
precondition of the reuse note above holds — `NumberField.FinitePlace.norm_def` applies to `v.completion` today, and the
identification `FinitePlace.normalizedAbs x = ‖x‖₊` (with the retirement of the four local lemmas it makes redundant) is
available to the next task touching `Foundations/IdeleNorm.lean` (gcft-123 first). Still not a Mathlib ask: the Mathlib side
exists at the pin.

## Suggestions

### S1 — `Ring.HasFiniteQuotients` for `𝔽_q[X]` and for `FunctionField.ringOfIntegers Fq K`
- **Target.** `Mathlib/RingTheory/Ideal/Quotient/HasFiniteQuotients/Basic.lean` (polynomial instance, next to the `ℤ`
  instance), `Mathlib/NumberTheory/FunctionField.lean` (ring of integers, via `Ring.HasFiniteQuotients.of_module_finite`).
- **Statement.** `instance [Field Fq] [Finite Fq] : Ring.HasFiniteQuotients (Polynomial Fq)`;
  `instance … [Algebra.IsSeparable (RatFunc Fq) K] : Ring.HasFiniteQuotients (FunctionField.ringOfIntegers Fq K)`.
- **Not already in Mathlib.** `#synth Ring.HasFiniteQuotients (Polynomial (ZMod 5))` fails; the only instances are
  `[Finite R]`, `ℤ`, `NumberField.RingOfIntegers.instHasFiniteQuotients` and `of_module_finite`.
- **Retires here.** `thm:polynomial-finite-quotients`, `thm:function-field-finite-quotients` (gateway to applying
  `FiniteAdeleRing`/local-cft to function fields).
- **Status.** proposed. *Progress (2026-11-21, review of `gcft-101-polynomial-finite-quotients`):* the polynomial half is
  sorry-free and axiom-clean in this repo — `Polynomial.instHasFiniteQuotients (Fq : Type*) [Field Fq] [Finite Fq] :
  Ring.HasFiniteQuotients Fq[X]`, proved exactly like the file's own `ℤ` instance (`Submodule.IsPrincipal.principal I`,
  `simpa` for `f ≠ 0`) with the quotient's finiteness from `(AdjoinRoot.powerBasis hf).finite` and
  `Module.finite_of_finite Fq (M := AdjoinRoot f)` (`Fq[X] ⧸ span {f}` *is* `AdjoinRoot f` by definition). Probe (worker,
  repeated by the reviewer): the identical proof elaborates, axiom-clean, in a scratch whose only import is
  `Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic` — no new import needed in the target file. Details in
  `TechDebt.md` Part IV **M2**; the `FunctionField.ringOfIntegers` half (`of_module_finite Fq[X] _`, task gcft-102) remains
  the open half, and S1 should ship as one PR once it lands.
  *Progress (2026-11-22, gcft-102):* the ring-of-integers half is sorry-free and axiom-clean in this repo, statement
  unchanged — `FunctionField.ringOfIntegers.instHasFiniteQuotients … [Algebra.IsSeparable (RatFunc Fq) K] :=
  .of_module_finite Fq[X] _`, verbatim the shape of `NumberField/Basic.lean`'s `instance : Ring.HasFiniteQuotients (𝓞 K) :=
  .of_module_finite ℤ _` (`Module.Finite Fq[X]` comes from Mathlib's `IsNoetherian Fq[X] (ringOfIntegers Fq K)` instance
  through `Module.IsNoetherian.finite`; `IsDomain` from the subalgebra). Probe (worker): a `module` scratch whose ONLY
  import is `public import Mathlib.NumberTheory.FunctionField` elaborates both instances (the polynomial one as it would
  sit in `HasFiniteQuotients/Basic.lean`, the ring-of-integers one as it would sit at the end of
  `namespace FunctionField.ringOfIntegers`), axiom-clean — `HasFiniteQuotients.Basic` is already in that file's PUBLIC
  import closure (via `RatFunc.Valuation → … → NumberField.Basic`), so S1 needs no new import in either target file and
  can now be drafted as one PR.
  *Review (2026-11-22, gcft-102):* probe repeated by the reviewer, same result (both instances `[propext, Classical.choice,
  Quot.sound]` under the single `public import Mathlib.NumberTheory.FunctionField`). One caveat for the PR drafter: the
  chain that supplies `Ring.HasFiniteQuotients` to `FunctionField.lean` starts at its `public import
  Mathlib.FieldTheory.RatFunc.Valuation`, which Mathlib annotates "import originally for deprecation, TODO: shake"; the
  file's private `import Mathlib.FieldTheory.RatFunc.Degree` reaches the same module but cannot carry a public statement
  (a `module` scratch with only a private import of `HasFiniteQuotients.Basic` fails on `Ring.HasFiniteQuotients` with
  "exists but is imported privately"). So the PR should add an explicit `public import
  Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic` to `NumberTheory/FunctionField.lean` (zero build cost; the
  module is already in its closure) rather than rely on the shakeable import. `TechDebt.md` Part IV **M2** now records
  both halves as PR-ready with this import note.

### S2 — finite residue field of `adicCompletionIntegers`
- **Target.** `Mathlib/RingTheory/DedekindDomain/AdicValuation/Completion.lean`.
- **Statement.** `IsLocalRing.ResidueField (v.adicCompletionIntegers K) ≃+* R ⧸ v.asIdeal` and
  `instance [Ring.HasFiniteQuotients R] : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K))`.
- **Not already in Mathlib.** `#synth Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K))` fails for a number
  field `K`; no `residueField` lemma in the completion files (grep).
- **Retires here.** `thm:adic-residue-finite`.
- **Status.** drafted — proved axiom-clean in-repo by gcft-111 (`GlobalClassFieldTheory/Foundations/LocalFieldAtPlace.lean`,
  namespace `IsDedekindDomain.HeightOneSpectrum`): `ker_residue_comp_algebraMap_adicCompletionIntegers` (`R → κ(𝒪_v)` has
  kernel `v.asIdeal`), `residue_comp_algebraMap_adicCompletionIntegers_surjective` (density of `K` in `K_v` + Mathlib's
  `exists_valuation_sub_lt_of_integer`), `residueFieldEquivAdicCompletion : R ⧸ v.asIdeal ≃+* IsLocalRing.ResidueField
  (v.adicCompletionIntegers K)` with the `rfl` simp lemma `residueFieldEquivAdicCompletion_mk`, and
  `finite_residueField_adicCompletionIntegers` (a theorem here; upstream it would be the instance above). Uses only
  Mathlib, so it moves verbatim.

### S3 — compact integers, locally compact completion
- **Target.** same file as S2.
- **Statement.** `instance [Ring.HasFiniteQuotients R] : CompactSpace (v.adicCompletionIntegers K)`,
  `instance [Ring.HasFiniteQuotients R] : LocallyCompactSpace (v.adicCompletion K)`, from
  `Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField` + S2.
- **Not already in Mathlib.** both `#synth`s fail for a number field.
- **Retires here.** `thm:adic-locally-compact`.
- **Status.** drafted — proved axiom-clean in-repo by gcft-112 (`GlobalClassFieldTheory/Foundations/LocalFieldAtPlace.lean`,
  namespace `IsDedekindDomain.HeightOneSpectrum`): `instCompactSpaceAdicCompletionIntegers` (Mathlib's criterion with
  `𝒪_v` closed in the complete `K_v`, the generic `Valuation.valuationSubring_isDiscreteValuationRing`, and S2) and
  `instLocallyCompactSpaceAdicCompletion` (`IsCompact.locallyCompactSpace_of_mem_nhds_of_addGroup`, `𝒪_v` open). The
  criterion needs `IsRankOneDiscrete (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)` and a `RankOne`
  normalisation: the first is restated proof-locally (three lines, as in S10) because Mathlib proves it in
  `NumberField/Completion/FinitePlace.lean`, the second is `Valuation.IsRankOneDiscrete.rankOne _ (e := 2)` (new import
  `Mathlib.RingTheory.Valuation.Discrete.RankOne`). For the PR, the S10 relocation of that instance to
  `AdicValuation/Completion.lean` removes the restatement; otherwise Mathlib-only, so it moves verbatim.
  *(gcft-145 revision, on the tree after the `local-cft/0001` adoption: both instances are now local-cft's
  (`LocalClassFieldTheory/Foundations/AdicCompletion.lean`), whose compactness proof keeps the proof-local `have`; this
  repository states the restated instance once, as the `Prop` instance `adicCompletion.instIsRankOneDiscrete` of
  `Foundations/LocalFieldAtPlace.lean`, beside `instIsDiscreteValuationRingAdicCompletionIntegers` — S10.)*

### S4 — `IsNonarchimedeanLocalField (v.adicCompletion K)`
- **Target.** same file, or wherever `IsNonarchimedeanLocalField` instances live; local-cft wants it next to
  `LocalField.isNonarchimedeanLocalField_of_finite` (dependency-change candidate, see the blueprint's
  `thm:adic-is-local-field`).
- **Statement.** `instance [Ring.HasFiniteQuotients R] : IsNonarchimedeanLocalField (v.adicCompletion K)` using the
  existing `adicCompletion.instValuativeRel` and `adicCompletion.instIsValuativeTopology`.
- **Not already in Mathlib.** `#synth IsNonarchimedeanLocalField (v.adicCompletion K)` fails; the two valuative
  instances do synthesise.
- **Retires here.** `thm:adic-is-local-field` — the single gateway between local-cft and every completion of a global
  field.
- **Status.** proposed. *Progress (2026-11-22, gcft-113):* proved axiom-clean in the local-cft dependency change
  `upstream/local-cft/0001-adic-completion-local-field` — a new `LocalClassFieldTheory/Foundations/AdicCompletion.lean`
  with Mathlib-only imports that carries the whole chain under this repo's names and statements: S2's four
  declarations and the helper `residueFieldEquivAdicCompletion_mk`, S3's two instances, and the gateway, proved by
  `toIsNontrivial` from a uniformiser (`valuation_exists_uniformizer`, `valuedAdicCompletion_eq_valuation'`,
  `ValuativeRel.isNontrivial_iff_isNontrivial`) on top of Mathlib's `IsValuativeTopology` and S3's local compactness.
  The in-repo declaration stays sorried until the pin bump, whose adoption deletes the eight declarations here. The
  local-cft file is itself the Mathlib PR of S2–S4 (M1) cut verbatim, minus the proof-local `IsRankOneDiscrete`
  restatement once S10 relocates that instance; whichever of the two lands first retires the other. *Reviewer
  re-verification (gcft-113 review, 2026-11-22):* `scripts/upstream_check.sh local-cft …` re-run — local-cft gate PASS
  (963 decls, 0 `sorryAx`), `STATEMENT-HEADERS CHANGED: 8` = 8 `+` / 0 `-`; the eight upstream types `pp.all`-identical to
  the in-repo copies and `[propext, Classical.choice, Quot.sound]`; the README's adoption diff applies and compiles against
  the patched build, the un-adopted file clashes on exactly the eight names (the bump lands with the adoption). After the
  bump the Mathlib PR of S2–S4 is cut from local-cft's `Foundations/AdicCompletion.lean` (its M29) — `TechDebt.md` M1.

### S5 — local compactness of the (finite) adèle ring
- **Target.** `Mathlib/RingTheory/DedekindDomain/FiniteAdeleRing.lean`, `Mathlib/NumberTheory/NumberField/AdeleRing.lean`.
- **Statement.** `instance : LocallyCompactSpace (FiniteAdeleRing R K)` (from `RestrictedProduct.locallyCompactSpace_of_addGroup`
  + S3) and `instance : LocallyCompactSpace (NumberField.AdeleRing (𝓞 K) K)`.
- **Not already in Mathlib.** both `#synth`s fail; `RestrictedProduct.locallyCompactSpace_of_addGroup` exists with exactly
  the hypotheses S3 supplies.
- **Retires here.** `thm:finite-adele-locally-compact`.
- **Status.** proposed. *Progress (2026-11-22, gcft-118):* the all-places form
  `IsGlobalField.AdeleRing.instLocallyCompactSpace` (`thm:finite-adele-locally-compact`, `\leanok`) is proved axiom-clean
  in `Foundations/AdeleRing.lean` from `RestrictedProduct.locallyCompactSpace_of_addGroup`, S3 at the finite places
  (named explicitly: `LocallyCompactSpace` is also a parent of `IsNonarchimedeanLocalField`, whose in-repo instance is
  S4's still-sorried gateway) and Mathlib's `InfinitePlace.Completion.locallyCompactSpace`. The two Mathlib forms are
  proof-ready on top of S3 (worker probe in a `lake env lean` scratch, both `[propext, Classical.choice, Quot.sound]`):
  for `FiniteAdeleRing R K` every `𝒪_v` is compact, so Mathlib's
  `instance [∀ i, CompactSpace (B i)] : LocallyCompactSpace (Πʳ i, [R i, B i])` applies through `inferInstanceAs`, once
  `Fact (∀ v, IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)))` is in scope — Mathlib has it only as a
  `haveI` inside `FiniteAdeleRing.lean`, which is why `#synth` fails even with S3; the PR makes it an instance or repeats
  the `haveI` — and `NumberField.AdeleRing (𝓞 K) K = InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K` is then a product of
  locally compact spaces (`NumberField.InfiniteAdeleRing.locallyCompactSpace`). *Reviewer (gcft-118 review, 2026-11-22):*
  both probe statements re-run (`/tmp/gcft118-scratch/S5probe.lean`, `[propext, Classical.choice, Quot.sound]` on top of the
  in-repo S3 copies) and both `#synth`s re-confirmed to fail at the pin; the entry graduates to `TechDebt.md` Part IV **M31**
  (exact statements and target lines there; numbered M28 at the review, M30 since the gcft-118 worker's merge with
  `main` @ `908975e`, where gcft-224 and gcft-282 had meanwhile taken M28 and M29, and **M31** since the second review's
  merge with `main` @ `52d07e1`, 2026-11-22, where gcft-123 had meanwhile taken M30), with M1 (S2–S4) as its prerequisite
  PR.

### S6 — `K` discrete and cocompact in `𝔸_K`
- **Target.** `Mathlib/NumberTheory/NumberField/AdeleRing.lean` (the two theorems); (a)–(b) below in
  `Mathlib/RingTheory/DedekindDomain/FiniteAdeleRing.lean` (with the local density lemma next to
  `HeightOneSpectrum.exists_valuation_sub_lt_of_integer` in `…/AdicValuation/Completion.lean`, and the compactness after
  S3); (c) in `Mathlib/NumberTheory/NumberField/InfiniteAdeleRing.lean`, after `denseRange_algebraMap`; (d) in
  `Mathlib/Analysis/Normed/Field/WithAbs.lean`, after `AbsoluteValue.Completion.norm_coe`.
- **Statement.** `DiscreteTopology (NumberField.AdeleRing.principalSubgroup (𝓞 K) K)` and
  `CompactSpace (NumberField.AdeleRing (𝓞 K) K ⧸ NumberField.AdeleRing.principalSubgroup (𝓞 K) K)`, from (verbatim from
  `GlobalClassFieldTheory/Foundations/StrongApproximation.lean`, `R` Dedekind with fraction field `K`):
  ```lean
  -- (a) strong approximation: `𝔸_K^f = K + ∏_v 𝒪_v`
  theorem IsDedekindDomain.FiniteAdeleRing.exists_forall_sub_mem_adicCompletionIntegers
      (a : FiniteAdeleRing R K) : ∃ x : K, ∀ v : HeightOneSpectrum R,
        a v - algebraMap K (v.adicCompletion K) x ∈ v.adicCompletionIntegers K
  -- on the way: `R` is dense in `𝒪_v`, and a common denominator
  theorem IsDedekindDomain.HeightOneSpectrum.exists_valued_sub_algebraMap_lt (v : HeightOneSpectrum R)
      {z y : v.adicCompletion K} (hz : Valued.v z ≤ 1) (hy0 : y ≠ 0) (hy : Valued.v y ≤ 1) :
      ∃ r : R, Valued.v (z - algebraMap R (v.adicCompletion K) r) < Valued.v y
  theorem IsDedekindDomain.FiniteAdeleRing.exists_nonZeroDivisor_mul_mem (a : FiniteAdeleRing R K) :
      ∃ d ∈ R⁰, ∀ v, a v * algebraMap R (v.adicCompletion K) d ∈ v.adicCompletionIntegers K
  -- (b) the integral finite adèles are compact
  theorem IsDedekindDomain.FiniteAdeleRing.isCompact_setOf_forall_mem_adicCompletionIntegers
      [Ring.HasFiniteQuotients R] :
      IsCompact {a : FiniteAdeleRing R K | ∀ v, a v ∈ v.adicCompletionIntegers K}
  -- (c) `𝓞 K` is cocompact in `K_∞`, and `𝔸_K = K + C` for a compact `C`
  theorem NumberField.InfiniteAdeleRing.exists_isCompact_forall_exists_sub_mem :
      ∃ C : Set (InfiniteAdeleRing K), IsCompact C ∧ ∀ z : InfiniteAdeleRing K, ∃ r : 𝓞 K,
        z - algebraMap K (InfiniteAdeleRing K) (algebraMap (𝓞 K) K r) ∈ C
  theorem NumberField.AdeleRing.exists_isCompact_forall_exists_sub_mem :
      ∃ C : Set (AdeleRing (𝓞 K) K), IsCompact C ∧
        ∀ a : AdeleRing (𝓞 K) K, ∃ x : K, a - algebraMap K (AdeleRing (𝓞 K) K) x ∈ C
  -- (d)
  theorem AbsoluteValue.Completion.norm_algebraMap {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
      (x : F) : ‖algebraMap F v.Completion x‖ = v x
  ```
  The quotient compactness is `QuotientAddGroup.mk '' C = univ`; the discreteness takes `U = {(z, b) : ‖z_w‖ < 1 ∀ w,
  b ∈ ∏_v 𝒪_v}`, an element of `K ∩ U` being an algebraic integer of norm `< 1` (`InfinitePlace.one_le_of_lt_one`).
- **Not already in Mathlib.** At `6c9a0a07`: the `CompactSpace` `#synth` fails; `principalSubgroup` exists as an
  `AddSubgroup` with no topological lemma; `RingTheory/DedekindDomain/FiniteAdeleRing.lean` has the ring, the algebra and
  the units but no approximation statement (grep `approx`, `dense`, `sub_mem`), and only the local denominator
  `adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers` and the density of `R` in `R_v`
  (`exists_valuation_sub_lt_of_integer`) exist; `InfiniteAdeleRing.lean` stops at `denseRange_algebraMap` and the norm.
- **Retires here.** Nothing sorried any more: `thm:adele-discrete-cocompact`
  (`IsGlobalField.AdeleRing.discreteTopology_principalSubgroup`, `IsGlobalField.AdeleRing.compactSpace_quotient`, in the
  all-places form, proved at gcft-120 in `Foundations/AdeleRing.lean`, axiom-clean, through
  `NumberField.AdeleRing.isGlobalFieldRingEquiv` and, for function fields,
  `FunctionField.exists_isCompact_forall_exists_sub_mem` along `FunctionField.adeleRingEquiv`, which also uses the
  finiteness of the genus and of the constants of S39 (d)); through it the compactness of `C_K^0`
  (`thm:idele-class-one-compact`).
- **Status.** proposed (proofs ready; all 11 `\lean{}` names of `thm:adele-discrete-cocompact` `[propext,
  Classical.choice, Quot.sound]`, gateway-free). The two Mathlib-form theorems are two-line consequences of (a)–(c)
  (the gcft-120 notes); (a)–(b) need no global field at all. Ships after S3 (the compactness of `𝒪_v`). → `TechDebt.md`
  Part IV **M36** (gcft-120 review, 2026-11-22: the not-in-Mathlib claims above re-run at `6c9a0a07` by the reviewer — confirmed;
  the eight statements re-`#check`ed and `#print axioms`-clean; one polish item for the PR: `StrongApproximation.lean`'s
  `public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem` is not load-bearing and goes).
- **The idèle corollaries** *(added by the gcft-121 worker, 2026-11-22; `thm:idele-topology`, second half)*. `Kˣ` is a
  discrete closed subgroup of `J_K` and `C_K` is Hausdorff, with the Hausdorff adèle ring on the way. Target: the three
  statements in `Mathlib/NumberTheory/NumberField/AdeleRing.lean` after the two theorems above (that file then needs
  `Mathlib/Topology/Algebra/Group/Units`, for `IsTopologicalGroup` on units); the `T2Space` instances next to the
  topologies, in `RingTheory/DedekindDomain/FiniteAdeleRing.lean`, `NumberTheory/NumberField/InfiniteAdeleRing.lean`
  and `NumberTheory/NumberField/AdeleRing.lean`. Mathlib form (`R = 𝓞 K`):
  ```lean
  instance : T2Space (FiniteAdeleRing R K)       -- restricted product of the Hausdorff `adicCompletion`s
  instance : T2Space (InfiniteAdeleRing K)
  instance : T2Space (NumberField.AdeleRing (𝓞 K) K)
  theorem NumberField.IdeleGroup.discreteTopology_principalSubgroup :
      DiscreteTopology (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)
  theorem NumberField.IdeleGroup.isClosed_principalSubgroup :
      IsClosed (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K : Set (NumberField.IdeleGroup (𝓞 K) K))
  instance : T2Space (NumberField.IdeleClassGroup (𝓞 K) K)
  ```
  Proved here in the all-places form (`IsGlobalField.AdeleRing.instT2Space`, via the per-place
  `IsGlobalField.Place.instT2SpaceCompletion`; `IsGlobalField.IdeleGroup.discreteTopology_principalSubgroup`,
  `IsGlobalField.IdeleGroup.isClosed_principalSubgroup`, `IsGlobalField.IdeleClassGroup.instT2Space`, in
  `Foundations/AdeleRing.lean`), each in a few lines that transfer verbatim: `Units.val` is a continuous injection
  `J_K → 𝔸_K` carrying `Kˣ` into the discrete `K` (`DiscreteTopology.of_continuous_injective`); a discrete subgroup
  of the Hausdorff topological group `𝔸_Kˣ` (`Units.instT2Space`) is closed (`Subgroup.isClosed_of_discreteTopology`);
  then `QuotientGroup.instT3Space`. The local compactness of `J_K` and `C_K` is then automatic (Mathlib's
  `LocallyCompactSpace αˣ` for `T1Space α`, and `QuotientGroup.instLocallyCompactSpace`) once S5's
  `LocallyCompactSpace` of the adèles is in. **Not already in Mathlib** (worker probe under `import Mathlib` at
  `6c9a0a07`): `#synth` fails for `T2Space` of `FiniteAdeleRing (𝓞 K) K`, `InfiniteAdeleRing K`,
  `AdeleRing (𝓞 K) K` (also via `inferInstanceAs` on the underlying product), `IdeleGroup (𝓞 K) K` and
  `IdeleClassGroup (𝓞 K) K`, and for `DiscreteTopology (IdeleGroup.principalSubgroup (𝓞 K) K)`; `principalSubgroup`
  occurs in Mathlib only in its two definitions and the definitions of `IdeleClassGroup` and its embeddings. **Status.**
  proofs ready (the four names `[propext, Classical.choice, Quot.sound]`, gateway-free: at a finite place the instance
  `HeightOneSpectrum.adicCompletion.instIsValuativeTopology` is named, not synthesised); ships with the two adèle
  theorems above.

### S7 — no infinite places in positive characteristic
- **Target.** `Mathlib/NumberTheory/NumberField/InfinitePlace/Basic.lean`.
- **Statement.** `instance [CharP K p] [Fact p.Prime] : IsEmpty (NumberField.InfinitePlace K)` (a ring hom `K →+* ℂ`
  forces characteristic `0`).
- **Not already in Mathlib.** `#synth IsEmpty (NumberField.InfinitePlace F)` fails for `[CharP F 5]`.
- **Retires here.** `thm:infinite-place-global` (`S_∞ = ∅` for function fields, needed by every `S ⊇ S_∞` hypothesis).
- **Proved (gcft-107, sorry-free and axiom-clean).** `NumberField.InfinitePlace.isEmpty_of_charP` in
  `GlobalClassFieldTheory/Foundations/Place.lean`: `obtain ⟨φ, -⟩ := w.prop` gives `φ : K →+* ℂ`, `φ.charZero` gives
  `CharZero K`, and `CharP.eq K ‹CharP K p› (.ofCharZero K)` forces `p = 0`. The proof elaborates, axiom-clean, in a
  scratch whose only import is the target file (`import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic`). The
  `instance` form (same binders) is also accepted at Lean v4.36.0, and `inferInstance` finds it for
  `[CharP F 5] [Fact (Nat.Prime 5)]`: instance search assigns `p` from the `CharP` subgoal. So the PR can choose
  between the two forms. Here it stays the blueprint-pinned theorem.
- **Status.** proposed (PR-ready: one declaration, 0 sorries, no new import). Re-verified at the gcft-107 review: the
  import-minimal scratch and the `instance`-form scratch both reproduce (`[propext, Classical.choice, Quot.sound]`;
  `inferInstance` closes the `[CharP F 5] [Fact (Nat.Prime 5)]` goal); `TechDebt.md` Part IV M3 now records PR-ready.

### S8 — the `S`-unit theorem
- **Target.** Mathlib's `SInteger.lean` states it as a TODO; natural home next to `NumberField.Units.rank` (a new
  `NumberTheory/NumberField/Units/SUnits.lean`, which needs `DirichletTheorem` and `ClassNumber`). The Dedekind lemma
  below belongs in `RingTheory/DedekindDomain/SInteger.lean` itself (it imports both `ClassGroup/Basic` and
  `AdicValuation/Valuation`), or next to `Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime` in `RingTheory/ClassGroup/Basic`
  once that file sees `HeightOneSpectrum`.
- **Statement.** for a number field and a finite `S : Set (HeightOneSpectrum (𝓞 K))`: `Module.Finite ℤ (Additive (S.unit K))`
  and `Module.finrank ℤ (Additive (S.unit K) ⧸ torsion) = NumberField.Units.rank K + #S`. The number-field proof
  (gcft-131) needs one Dedekind-domain lemma:
  ```lean
  -- a height-one prime is the radical of a principal ideal when the class group is finite
  theorem IsDedekindDomain.HeightOneSpectrum.exists_ne_zero_forall_mem_iff_eq {R : Type*}
      [CommRing R] [IsDedekindDomain R] [Finite (ClassGroup R)] (𝔭 : HeightOneSpectrum R) :
      ∃ a : R, a ≠ 0 ∧ ∀ 𝔮 : HeightOneSpectrum R, a ∈ 𝔮.asIdeal ↔ 𝔮 = 𝔭
  ```
  (a generator of `𝔭 ^ Nat.card (ClassGroup R)`, principal by `pow_card_eq_one'` and `ClassGroup.mk0_eq_one_iff`).
  In-repo the theorem is stated for the intrinsic places of `IsGlobalField` (`NumberField.rank_sUnits`:
  `Group.FG (IsGlobalField.sUnits K S) ∧ Module.finrank ℤ (Additive (IsGlobalField.sUnits K S)) = S.card - 1` for
  `infinitePlaces K ⊆ S`); a Mathlib PR restates it on `Set.unit` along `NumberField.finitePlaceEquiv` (S23), with
  `#S_∞ = r₁ + r₂` absorbed into `NumberField.Units.rank K + #S`.
- **Not already in Mathlib.** `Set.unit`, `Set.unitEquivUnitsInteger` exist (checked); no rank statement (grep for
  `unit.*rank` in `SInteger`/`Units` finds only the Dirichlet rank of `(𝓞 K)ˣ`); `SInteger.lean` lines 37–38 keep "TODO:
  proof that `S`-units is the kernel of a map to a product" and "TODO: finite generation of `S`-units and Dirichlet's
  `S`-unit theorem" (re-checked at `6c9a0a07` by the gcft-131 worker, 2026-11-22). For the Dedekind lemma: no
  `Nat.card (ClassGroup _)` / `pow_card` statement about ideals in `RingTheory/ClassGroup`, `RingTheory/DedekindDomain`,
  `NumberTheory/NumberField`, `NumberTheory/ClassNumber`; the nearest are the coprime-power lemmas
  `Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime` / `FractionalIdeal.isPrincipal.of_isPrincipal_pow_of_coprime`.
- **Retires here.** `thm:s-unit-theorem` (hard node 3's arithmetic input via `thm:s-units-log-lattice`) — proved, so
  nothing sorried remains; upstream the PR would retire the in-repo `NumberField.rank_sUnits` route in favour of
  Mathlib's `Set.unit` statement.
- **Status.** proposed. The function-field half, `FunctionField.rank_sUnits` for the intrinsic places of `IsGlobalField`,
  proved at gcft-130 — its Mathlib-shaped ingredients are S39; the number-field half `NumberField.rank_sUnits`, the
  Dedekind lemma above and the `IsGlobalField` assembly (`IsGlobalField.sUnits_fg`, `IsGlobalField.rank_sUnits`) proved at
  gcft-131 (2026-11-22), axiom-clean. The number-field proof: valuations at the finite places of `S` map `K_Sˣ` to
  `ℤ^{S_f}` with kernel `(𝓞 K)ˣ` (Dirichlet: `NumberField.Units.finrank_eq`) and image of full rank (the generators of
  `𝔭_v ^ h`, `v ∈ S_f`); rank–nullity over `ℤ`. The function-field lemma
  `IsGlobalField.exists_valuationOfNeZero_of_forall_ne_mem` (gcft-130) inlines the same class-group step and could call
  the Dedekind lemma (left untouched here: the task protocol keeps edits local to the task's declarations).
  *gcft-131 review (2026-11-22):* graduated to `TechDebt.md` Part IV **M32** (M31 on the branch; renumbered at the reviewer's second merge with `main` @
  `d9cae2e`, where gcft-118's second review had taken M31) — the Dedekind lemma in `SInteger.lean`'s own
  hypothesis `[Fact (IsMulTorsion (ClassGroup R))]` (reviewer-probed: compiles under `import
  Mathlib.RingTheory.DedekindDomain.SInteger` alone, axiom-clean, 0 warnings, `isOfFinOrder_iff_pow_eq_one` in place of
  `pow_card_eq_one'`), where it also shortens Mathlib's own `exists_mul_algebraMap_eq_algebraMap` (`SInteger.lean:132–165`
  at `6c9a0a07` inlines exactly this step); the number-field theorem on `Set.unit` along `finitePlaceEquiv` (S23).
- **The log-lattice form** *(gcft-207 worker, 2026-11-23)*. `IsGlobalField.isZLattice_sUnitsLogLattice`
  (`thm:s-units-log-lattice`, sorry-free since gcft-207, axiom-clean): for a finite nonempty set `T ⊇ S_∞` of places,
  the log embedding `x ↦ (log |x|_w)_{w ∈ T}` (`IsGlobalField.sUnitsLogEmbedding`) has kernel the elements of finite
  order on `K_Tˣ` and maps `K_Tˣ` onto a discrete subgroup of `ℝ^T` whose real span is the trace-zero hyperplane — the
  `S`-unit analogue of Mathlib's `NumberField.Units.unitLattice` and its `IsZLattice` instance, with the finiteness
  lemma `IsGlobalField.finite_setOf_mem_sUnits_norm_sUnitsLogEmbedding_le` in the role of
  `unitLattice_inter_ball_finite`. The in-repo proof is adèlic and uniform in the global field (a `T`-unit with bounded
  log embedding lies in a compact box of adèles, which meets the discrete `K` in a finite set: S6 and the inputs of
  `thm:idele-class-one-compact`; the rank from this entry's theorem); a Mathlib PR on `Set.unit` would rather extend
  `unitLattice_inter_ball_finite` by the valuations at the primes of `S`. Not in Mathlib: `logEmbedding` /
  `unitLattice` occur only in `NumberTheory/NumberField/Units/{DirichletTheorem,Regulator}.lean` and
  `CanonicalEmbedding/{NormLeOne,FundamentalCone}.lean`, all for `(𝓞 K)ˣ`; `SInteger.lean` has no lattice statement
  (grep at `6c9a0a07`, gcft-207 worker).

Entries S9–S14 were added 2026-11-21 by the scaffold (`gcft-01-scaffold`), from the Mathlib-shaped nodes the
gcft-00 review nominated "when a scaffold statement exists"; each **Statement** names the scaffold declaration that
now carries it (sorried, blueprint-anchored), and each **Not already in Mathlib** was re-probed by grep against the
pinned Mathlib `6c9a0a07`.

### S9 — non-cyclic Kummer theory
- **Target.** `Mathlib/FieldTheory/KummerExtension.lean` (or a sibling `KummerTheory.lean`).
- **Statement.** scaffold `GlobalClassFieldTheory/SecondInequality/KummerTheory.lean`: `Field.kummerExtension K Ω Δ n`
  (the subfield generated by the `α` with `αⁿ ∈ Δ`), `Field.kummerPairing : Gal(K(Δ^{1/n})/K) →* (Δ →* rootsOfUnity n K)`
  pinned by `Field.kummerPairing_spec`, `Field.kummerPairing_nondegenerate`, `Field.kummerGalEquiv`
  (`≃* Hom(Δ/Kˣⁿ, μ_n)`), `Field.finrank_kummerExtension` (`= [Δ : Kˣⁿ]`), `Field.exists_kummerExtension_eq`.
  Landed sorry-free at gcft-221: the explicit `Field.kummerPairing` and its character API,
  `Field.kummerRootOfUnity` (`σ(α)/α ∈ μ_n(K)` for `αⁿ ∈ Kˣ`, through `rootsOfUnityEquivOfPrimitiveRoots`
  like Mathlib's cyclic `AdjoinRootXPowSubCEquivToRootsOfUnity`), `Field.algebraMap_kummerRootOfUnity`,
  `Field.kummerRootOfUnity_mul_left`/`_mul_right`, `Field.apply_div_self_pow_eq_one` and
  `Field.apply_div_self_eq_of_pow_eq` (the names and shapes of M10 PR 2 below),
  `Field.mem_kummerExtension_of_pow_eq`, and the defining property
  `Field.kummerPairing_spec_of_forall_exists_pow_eq` (every element of `Δ` has an `n`-th root in `Ω`).
  The scaffold's `Field.kummerPairing_spec` omitted the blueprint's `[IsSepClosed Ω]` and was false as
  stated (counterexample in `tasks/gcft-221-kummer-pairing.yaml`); corrected at the gcft-221 revision, the
  Mathlib statement must carry it.
  Landed sorry-free at gcft-222 (`thm:kummer-galois-abelian`): `Field.isGalois_kummerExtension` (finite Galois:
  the splitting field of `∏ (Xⁿ - r)`, `r` over representatives of `Δ / (Δ ∩ Kˣⁿ)`, generated by roots of the
  separable `Xⁿ - a`), `Field.isAbelianGalois_kummerExtension` (abelian of exponent dividing `n`) and
  `Field.kummerExtension_algHom_ext` (algebra maps out of `K(Δ^{1/n})` are determined by their values on the
  `n`-th roots of the elements of `Δ`). The Galois half uses neither `[HasEnoughRootsOfUnity K n]` nor
  `Kˣⁿ ≤ Δ` (the pinned binder is `_hΔ`); a Mathlib PR should drop both from that statement.
  Landed sorry-free at gcft-223 (`thm:kummer-correspondence` (b)–(c)): `Field.kummerPairing_nondegenerate` (left
  kernel trivial: an automorphism pairing trivially with `Δ` fixes the generators, `Field.kummerPairing_spec` +
  `Field.kummerExtension_algHom_ext`; right kernel `Kˣⁿ`: an `n`-th root of `a` fixed by `Gal(K(Δ^{1/n})/K)` lies in
  `K`, `IsGalois.mem_range_algebraMap_iff_fixed`). It does not use `Kˣⁿ ≤ Δ` either (`hΔ` is only passed on to
  `Field.isGalois_kummerExtension`, which ignores it), and the finiteness of `Δ/Kˣⁿ` only serves to make
  `K(Δ^{1/n})/K` finite Galois; a Mathlib PR should drop `Kˣⁿ ≤ Δ` from that statement too.
  Landed sorry-free at gcft-224 (`thm:kummer-correspondence` (d)): `Field.kummerGalEquiv` (explicit data, the
  `QuotientGroup.lift` of the pairing, bijective by counting), its value lemma `Field.kummerGalEquiv_apply_mk`
  (`σ ↦ (a Kˣⁿ ↦ ⟨σ, a⟩)`, `rfl`), `Field.range_powMonoidHom_subgroupOf_le_ker_kummerPairing` (`Kˣⁿ` lies in the right
  kernel, so the pairing descends to `Δ / Kˣⁿ`) and `Field.finrank_kummerExtension` (`[K(Δ^{1/n}) : K] = [Δ : Kˣⁿ]`, via
  `IsGalois.card_aut_eq_finrank`). The counting is three general group-theory lemmas, filed separately as **S40** (S33 until the reviewer's merge with `main` @ `9e1c1d8`, where gcft-333 had taken S33; S34 until the worker's merge with `main` @ `6d6d9f0`, where gcft-126, gcft-115, gcft-117, gcft-196 and gcft-132 had taken S34–S38; S39 until the second review's merge with `main` @ `7d997b2`, where gcft-130 had taken S39)
  (`CommGroup.card_monoidHom_rootsOfUnity_of_exponent_dvd`, `MonoidHom.bijective_of_injective_of_injective_flip`,
  `QuotientGroup.exponent_dvd_of_forall_pow_mem`). These do not use `Kˣⁿ ≤ Δ` either (`hΔ` is only passed on to
  `Field.kummerPairing_nondegenerate` and `Field.isGalois_kummerExtension`; the quotient is `Δ / (Δ ∩ Kˣⁿ)` in any
  case), so a Mathlib PR should drop it from them too.
  Landed sorry-free at gcft-225 (`thm:kummer-correspondence`, the converse; with it the pre-split node is `\leanok`
  and hard node 4 is closed): `Field.exists_kummerExtension_eq` (a finite abelian `L ⊆ Ω` of exponent dividing `n`
  is `K(Δ^{1/n})` for `Δ = Lˣⁿ ∩ Kˣ`) and `Field.exists_apply_eq_algebraMap_mul` (Hilbert 90 for a character: for
  any finite `L / K`, every `χ : Gal(L/K) →* Kˣ` is `σ ↦ σ(β)/β` for some `β ∈ Lˣ`, from Mathlib's
  `groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`). The converse goes by the Galois
  correspondence, not by counting: an automorphism of `L` fixing `K(Δ^{1/n}) ≤ L` is killed by every character into
  `μ_n` (`CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity` + Hilbert 90), so no finiteness of `Δ / Kˣⁿ` is
  needed. It uses neither `[IsSepClosed Ω]` nor more of `hn` than `n ≠ 0`; a Mathlib PR should state it for any `Ω`
  with `[NeZero n]` (that form compiles with the same proof, checked in a scratch). `Field.exists_apply_eq_algebraMap_mul`
  is, statement for statement, M10 PR 3's `exists_apply_eq_algebraMap_mul` (root namespace there); here it costs the
  non-public import `Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90` of `KummerTheory.lean` (M10
  measured 524 more modules in the closure of `KummerExtension.lean`), so the Mathlib PR should prove it as M10 PR 3
  does, by Dedekind independence (`linearIndependent_monoidHom`), and keep the target import-light.
- **Not already in Mathlib.** `KummerExtension.lean` treats one generator (`isCyclic_tfae`, `autEquivRootsOfUnity`,
  `autEquivZmod`); no pairing, no multi-generator classification (grep `kummerPairing`, `KummerExtension` beyond the
  `K[n√a]` notation: none).
- **Retires here.** `def:kummer-pairing`, `thm:kummer-galois-abelian`, `thm:kummer-correspondence` (hard node 4).
- **Coordinate with.** local-class-field-theory's Part IV **M10** (*multi-generator Kummer theory*, proposed at lcft-95;
  `.lake/packages/localClassFieldTheory/TechDebt.md`): it proposes, for the same Mathlib file, `kummerHom : (Kˣ ∩ Lˣⁿ) →*
  (Gal(L/K) →* μₙ)` with `ker_kummerHom`, `kummerHom_surjective`, `kummerEquiv` for an arbitrary finite Galois `L/K`, i.e.
  the pairing indexed by the field; the scaffold's `Field.kummerPairing` is indexed by `Δ` (the field is `K(Δ^{1/n})`).
  One Mathlib PR should carry both shapes (the `Δ`-indexed statements follow from the field-indexed ones with
  `Δ = Kˣ ∩ Lˣⁿ`, `L = K(Δ^{1/n})`); do not file two. (Added at the gcft-01 review, 2026-11-21.)
- **Status.** proposed. *gcft-221 review (2026-11-22):* the character half (`kummerRootOfUnity`,
  `apply_div_self_pow_eq_one`, `apply_div_self_eq_of_pow_eq`, `algebraMap_kummerRootOfUnity`,
  `kummerRootOfUnity_mul_left`/`_mul_right`) is proved in its final Mathlib shape and graduated to `TechDebt.md` Part IV
  **M14** (numbered M6 at that review; renumbered M8 at the second gcft-221 review, 2026-11-22, because `main` had
  meanwhile taken M6 and M7 for gcft-143 and gcft-119; M13 since the gcft-221 worker's merge with `main` @ `b5ee9b7`,
  2026-11-22, `main` having meanwhile taken M8–M12 for gcft-106, gcft-141, gcft-332, gcft-331 + gcft-332 and gcft-192;
  **M14** since the third gcft-221 review, 2026-11-22, synced with `main` @ `46fd418`, which had meanwhile taken M13 for
  gcft-110 / S23); the pairing + correspondence half stays here until tasks 222–225 fix its shape. The `[IsSepClosed Ω]` correction of `Field.kummerPairing_spec` noted above was authorised at that review and
  landed in the task's revision (`2ee036a`): `Field.kummerPairing_spec` is proved axiom-clean under `[IsSepClosed Ω]`,
  `def:kummer-pairing` is `\leanok`, and the general form `Field.kummerPairing_spec_of_forall_exists_pow_eq` is the one
  a Mathlib PR should state (approved at the second review). *gcft-222 review (2026-11-22):*
  `thm:kummer-galois-abelian` proved (the three declarations named in **Statement** above, axiom-clean, `\leanok`); M14 in
  `TechDebt.md` Part IV records the PR shape (drop `_hΔ` and `[HasEnoughRootsOfUnity K n]` from `isGalois_kummerExtension`).
  Hard node 4 is now (a) closed, (b)–(d) open (tasks 223–225); the PR still waits for them.
  *gcft-223 review (2026-11-22):* `Field.kummerPairing_nondegenerate` proved (axiom-clean, signature byte-identical to the
  scaffold; the paragraph above is accurate); M14 records the PR shape (drop `Kˣⁿ ≤ Δ` from it as well). Hard node 4 is
  now (a)–(c) closed, (d) and the converse open (tasks 224–225); the PR still waits for them, and the pre-split node keeps
  its `\leanok` until the last of them.
  *gcft-224 review (2026-11-22):* `Field.kummerGalEquiv` (explicit data, bijective by counting), `Field.kummerGalEquiv_apply_mk`,
  `Field.range_powMonoidHom_subgroupOf_le_ker_kummerPairing` and `Field.finrank_kummerExtension` proved (axiom-clean, both
  pinned signatures byte-identical to the scaffold; the gcft-224 paragraph above is accurate); the counting lemmas are
  **S40** (S33 before the merge with `main` @ `9e1c1d8`, S34 before the merge with `main` @ `6d6d9f0`, S39 before the second review's merge with `main` @ `7d997b2`, where gcft-130 had taken S39 and M27) → `TechDebt.md` M28 (M22 before the `6d6d9f0` merge, M27 before the `7d997b2` merge); M14 records the PR shape (drop `Kˣⁿ ≤ Δ` from these too; state the node with `[NeZero n]`).
  Hard node 4 is now (a)–(d) closed, the converse (`exists_kummerExtension_eq`, Hilbert 90) open in gcft-225, which also
  owns the pre-split node's `\leanok`; the PR still waits for it.
  *gcft-225 review (2026-11-22):* `Field.exists_kummerExtension_eq` and `Field.exists_apply_eq_algebraMap_mul` proved
  (axiom-clean by the reviewer's own `#print axioms`; the pinned signature byte-identical to the scaffold; the gcft-225
  paragraph above is accurate — its "any `Ω` with `[NeZero n]`" PR-shape claim was reproduced by the reviewer in a scratch:
  same proof, axiom-clean, 0 warnings). `thm:kummer-correspondence` is `\leanok` and **hard node 4 is closed**; `TechDebt.md`
  **M14** records the final PR shape (drop `[IsSepClosed Ω]` and state `[NeZero n]` for the converse; the character form of
  Hilbert 90 from Mathlib's cocycle form or by Dedekind independence, as the import closure of `KummerExtension.lean`
  decides; one PR with local-cft's M10). Nothing in this repo blocks the PR any longer — an operator/Track-D item.

### S10 — extensions of adic completions
- **Target.** `Mathlib/RingTheory/DedekindDomain/AdicValuation/Ramification.lean`.
- **Statement.** scaffold `GlobalClassFieldTheory/Galois/PlacesOver.lean`:
  `IsDedekindDomain.HeightOneSpectrum.adicCompletion.algebraOfLiesOver K L v w` (the completion of `K → L`),
  `adicCompletion.finiteDimensional_of_liesOver`, `adicCompletion.valuativeExtension_of_liesOver`,
  `finrank_adicCompletion_eq_ramificationIdx_mul_inertiaDeg` (`[L_w : K_v] = e(w|v) f(w|v)`).
- **Not already in Mathlib.** `uniformContinuous_algebraMap_liesOver` exists (same file) but no algebra between the
  completions; the analogue exists only for infinite places (`AbsoluteValue.Completion.algebraOfLiesOver`,
  `NumberField/Completion/LiesOverInstances.lean`). *(gcft-143 correction.)* `NumberField/Completion/FinitePlace.lean`
  does have `instance : Module.Finite Kv Lw` for number fields only (`v : HeightOneSpectrum (𝓞 K)`,
  `w : HeightOneSpectrum (𝓞 L)`), over an *assumed* `[Algebra Kv Lw] [ContinuousSMul Kv Lw] [IsScalarTower K Kv Lw]`
  with `Kv` normed through `instRankOneAdicCompletion` (which needs `Ring.HasFiniteQuotients`); the general Dedekind
  statement, the algebra itself and `ValuativeExtension` are absent.
- **Drafted (gcft-143, sorry-free and axiom-clean).** For general Dedekind `A ⊆ B`, `w ∣ v`, no finiteness of residue
  fields: `adicCompletion.algebraMap_coe_of_liesOver` (`K_v → L_w` extends `K → L`),
  `adicCompletion.continuous_algebraMap_of_liesOver`, `adicCompletion.isScalarTower_of_liesOver`,
  `adicCompletion.continuousSMul_of_liesOver`, `adicCompletion.finiteDimensional_of_liesOver` (the `K_v`-span of a
  `K`-basis of `L` is closed and dense; `K_v` normed by `2 ^ (-v(x))` inside the proof),
  `adicCompletion.valued_liesOver` (`Valued.v x ^ e(w|v) = Valued.v (algebraMap K_v L_w x)`, the completed
  `valuation_liesOver`), `adicCompletion.valuativeExtension_of_liesOver`. For the PR, move the instance
  `IsRankOneDiscrete (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)` (and with it `IsDiscreteValuationRing
  (v.adicCompletionIntegers K)`) from `NumberField/Completion/FinitePlace.lean` to `AdicValuation/Completion.lean`,
  and state the FinitePlace NF instance as a corollary. (Until then this repository states the two as `Prop`
  instances of `Foundations/LocalFieldAtPlace.lean`, which does not import the number-field file — see the
  gcft-145 bullet below; the proof-local re-derivation of gcft-143 is gone.)
- **Reviewer verification (gcft-143 review).** `#print axioms` on all eight Dedekind-form declarations:
  `[propext, Classical.choice, Quot.sound]`; greps at `6c9a0a07` confirm no `Algebra (v.adicCompletion K)
  (w.adicCompletion L)` is *defined* in Mathlib (only assumed, `FinitePlace.lean:431`) and the only `ValuativeExtension`
  instance is `K → Completion K` (`Topology/Algebra/ValuativeRel/Completion.lean:475`); `#synth IsRankOneDiscrete
  (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)` fails in a file importing only `PlacesOver` (the number-field module
  is not in its import closure), so the proof-local restatement is justified. The proved part is now Part IV **M6** of
  `TechDebt.md` (exact statements, target file, the instance relocation as a prerequisite of the same PR; numbered M4
  at the gcft-143 review, renumbered M6 at the merge with `main`, where gcft-108 had taken M4 and gcft-226 M5).
- **Specialised to places of fields (gcft-144, sorry-free and axiom-clean).** For finite places `w ∣ v` (discrete
  valuation subrings, `FinitePlace.LiesOver w v`: `w ∩ K = v`) the Dedekind form applies with `A = v`, `B = w`:
  `IsGlobalField.FinitePlace.algebraOfLiesOver` (the restriction `v → w` of `K → L`, a non-instance `def` like Mathlib's
  `Localization.AtPrime.algebraOfLiesOver`) with its companion instances stated under `letI` (scalar tower `v ⊆ w ⊆ L`,
  torsion-freeness, the maximal ideal of `w` over that of `v`), `FinitePlace.uniformContinuous_algebraMap_liesOver`,
  and the completion instances `FinitePlace.instAlgebraCompletion` (literally `adicCompletion.algebraOfLiesOver` for
  `A = v`, `B = w`), `instIsScalarTowerCompletion`, `instContinuousSMulCompletion`,
  `instFiniteDimensionalCompletion`, `instValuativeExtensionCompletion`. For all places (`Place.algebraOfLiesOver`, a
  transport along `w|_K = v`, Mathlib's `AbsoluteValue.Completion.algebraOfLiesOver` at infinite places):
  `Place.finiteDimensional_completion`, `Place.continuousSMul_completion`,
  `Place.algebraMap_completion_algebraMap` (`K_v → L_w` extends `K → L`) and `Place.isScalarTower_completion` (the
  completions of a tower of fields form a scalar tower: uniqueness of continuous extensions, `K` dense in `K_u`). For
  Mathlib these ride with the intrinsic finite places (S14 / `TechDebt.md` M16, which restates them on
  `{A : ValuationSubring K // IsDiscreteValuationRing A}`); Mathlib's own vocabulary (`HeightOneSpectrum`) needs only
  the Dedekind form above.
- **Local degrees (gcft-145, sorry-free and axiom-clean).** Dedekind form, for any Dedekind `A ⊆ B`, `w ∣ v`, `L / K`
  finite (no finiteness of residue fields, no separability):
  `finrank_adicCompletion_eq_ramificationIdx_mul_inertiaDeg` (`[L_w : K_v] = e(w|v) f(w|v)`), via
  `adicCompletionIntegers.algebraOfLiesOver` (the local map `𝒪_v → 𝒪_w`, a non-instance `def`),
  `adicCompletionIntegers.moduleFinite_of_liesOver` (`𝒪_w` is a finite `𝒪_v`-module: the coordinates in a
  `K_v`-basis of `L_w` are continuous, so they map `c 𝒪_w` into `𝒪_vⁿ`) and Mathlib's
  `Ideal.sum_ramification_inertia_eq_finrank` for `𝒪_v → 𝒪_w`, whose only prime over `𝔪_v` is `𝔪_w`;
  `adicCompletion.finrank_le_of_liesOver` (`[L_w : K_v] ≤ [L : K]`), which shares with
  `finiteDimensional_of_liesOver` the span lemma `adicCompletion.span_range_algebraMap_eq_top` (`L_w = K_v · L`: a
  `K`-basis of `L` spans `L_w` over `K_v`); `adicCompletionIntegers.coe_algebraMap_of_liesOver` (the local map is the
  restriction of `K_v → L_w`, `rfl`) and `adicCompletionIntegers.exists_uniformizer`. The discreteness of the
  valuation of `K_v` and the discrete valuation ring `𝒪_v` that these proofs use are Mathlib's instances of
  `NumberField/Completion/FinitePlace.lean` (proved there for every Dedekind `R`); since the gcft-145 revision this
  repository states them ONCE, as the `Prop` instances `adicCompletion.instIsRankOneDiscrete` and
  `instIsDiscreteValuationRingAdicCompletionIntegers` of `Foundations/LocalFieldAtPlace.lean` (node
  `def:finite-place-intrinsic`), for the files that do not import that number-field file (`LocalFieldAtPlace.lean`,
  `WeakApproximation.lean`, `DecompositionGroup.lean`); they replace the proof-local copies in
  `finiteDimensional_of_liesOver` and `continuous_linearMap_of_finiteDimensional` and gcft-145's first-round
  restatements, and retire with the relocation above (local-cft's `instCompactSpaceAdicCompletionIntegers`, in-repo
  until the `local-cft/0001` adoption, keeps its own proof-local copy — S3). `PlacesOver.lean` also sees Mathlib's
  two instances in its proofs, through its non-public import of `Foundations/SUnits` (which reaches the number-field
  adèles), and instance search there finds Mathlib's; `Prop` instances, so no diamond.
  The sum formula `IsGlobalField.Place.sum_localDegree_eq`
  (`∑_{w∣v} [L_w : K_v] = [L : K]` for global fields, every finite `L / K`) is stated on the intrinsic places, so for
  Mathlib it rides with S14 (`TechDebt.md` M16); its separable finite-place case is the Dedekind-form statement plus
  Mathlib's sum formula for the integral closure, the inseparable case uses `[L : Lᵖ] = p` for global fields (S39).
- **Retires here.** `def:local-extension` (sorry-free and axiom-clean since gcft-144), `thm:local-degree`
  (sorry-free and axiom-clean since gcft-145).
- **Status.** proposed (the Dedekind-form `FiniteDimensional` / `ValuativeExtension` part drafted and reviewer-verified,
  see `TechDebt.md` M6; the place-level specialisation sorry-free, gcft-144; `[L_w:K_v] = e f` and the sum formula
  sorry-free, gcft-145)

### S11 — decomposition groups are local Galois groups
- **Target.** `Mathlib/NumberTheory/RamificationInertia/HilbertTheory.lean` (with S10).
- **Statement.** scaffold `GlobalClassFieldTheory/Galois/DecompositionGroup.lean`:
  `IsGlobalField.FinitePlace.decompositionGroupMulEquivGal : G_w ≃* Gal(L_w/K_v)` with `_apply` (in Mathlib form: for
  Dedekind `A ⊆ B`, `L/K` Galois, `w ∣ v`, `stabilizer Gal(L/K) w ≃* Gal(L_w/K_v)` by continuous extension).
- **Not already in Mathlib.** `IsDecompositionField` (HilbertTheory) is purely algebraic; no completion appears (grep
  `adicCompletion` in `RamificationInertia/`: none). The infinite-place analogue is also absent.
- **Infinite-place half (proved at gcft-152, `GlobalClassFieldTheory/Galois/DecompositionGroup.lean`).**
  `NumberField.InfinitePlace.decompositionGroupMulEquivGal : stabilizer Gal(L/K) w ≃* Gal(w.Completion/v.Completion)`
  (`v = w.comap (algebraMap K L)`, the algebra `AbsoluteValue.Completion.algebraOfLiesOver`) as the explicit continuous
  extension `σ ↦ σ̂` (`extendDecompositionGroup`), with `_apply` (`σ̂(x) = σ(x)` on `L`), `isGalois_completion`,
  `card_stabilizer_eq_finrank` (`#G_w = [L_w : K_v]`, from Mathlib's `card_stabilizer` and
  `IsUnramified.finrank_eq_one`/`IsRamified.finrank_eq_two`) and `finiteDimensional_completion` (no Galois hypothesis,
  from `mult_mul_finrank`); target `NumberTheory/NumberField/Completion/Ramification.lean`. Its generic ingredient,
  for `Analysis/Normed/Field/WithAbs.lean` next to `AbsoluteValue.Completion.map`: `WithAbs.isometry_congr` and
  `AbsoluteValue.Completion.congr (f : K ≃+* L) (hf : ∀ x, w (f x) = v x) : v.Completion ≃+* w.Completion` with
  `coe_congr`, `congr_coe`, `isometry_congr`, `continuous_congr`, `congr_refl`, `congr_trans` (also what the
  archimedean components of the Galois action on adèles, S12, need: `σ : L_{σ⁻¹w} ≃+* L_w`). Searched: no
  `Completion` map from a ring *isomorphism* of absolute-value fields in Mathlib `6c9a0a07` (only `Completion.map`
  for `LiesOver`, `UniformSpace.Completion.mapRingEquiv` for uniform isomorphisms); PR = verbatim move, no new import
  (import-minimal probes by the gcft-152 worker: the generic block compiles over `Mathlib.Analysis.Normed.Field.WithAbs`
  alone, the infinite-place block (with the one-line instance `InfinitePlace.liesOver_comap`) over
  `Mathlib.NumberTheory.NumberField.Completion.Ramification` alone).
- **Finite-place count (proved at gcft-147, `GlobalClassFieldTheory/Galois/DecompositionGroup.lean`, axiom-clean,
  0 warnings).** `IsGlobalField.FinitePlace.card_decompositionGroup : Nat.card (Place.decompositionGroup K (Sum.inl w)) =
  Module.finrank (w.comap K).completion w.completion` by orbit–stabiliser (Mathlib's
  `MulAction.orbitProdStabilizerEquivGroup`, `IsGalois.card_aut_eq_finrank`) and the sum formula
  `Place.sum_localDegree_eq` (S10), with the helper `IsGlobalField.FinitePlace.finrank_completion_eq_of_isGalois` (for
  `L / K` Galois all finite places `w ∣ v` have the same `[L_w : K_v]`: `e(Q) f(Q)` of conjugate primes `Q` of the
  integral closure of `v`, by S10's `finrank_adicCompletion_eq_ramificationIdx_mul_inertiaDeg` and Mathlib's
  `Ideal.ramificationIdx_eq_of_isGaloisGroup`, `Ideal.inertiaDeg_eq_of_isGaloisGroup`). Both are stated on the
  intrinsic places, so they ride with S14. Mathlib form (S10's Dedekind setting `A ⊆ B`, `K ⊆ L`, `G` a Galois group
  of `B / A` (`IsGaloisGroup G A B`), height-one primes `w, w' ∣ v`; compiled by the gcft-147 worker as a plain probe
  over `GlobalClassFieldTheory.Galois.PlacesOver` + `Mathlib.NumberTheory.RamificationInertia.Galois`, both
  axiom-clean, `/tmp/gcft147/MathlibForm.lean`): `[L_w : K_v] = [L_{w'} : K_v]` is a four-step `rw` (S10's
  `finrank_adicCompletion_eq_ramificationIdx_mul_inertiaDeg` twice, Mathlib's `Ideal.ramificationIdx_eq_of_isGaloisGroup`,
  `Ideal.inertiaDeg_eq_of_isGaloisGroup`), and with `[Module.Finite A B] [Module.Flat A B]
  [Algebra.HasSeparableResidueFieldsAt A B v.asIdeal]` (automatic for finite residue fields)
  `Nat.card (MulAction.stabilizer G w.asIdeal) = [L_w : K_v]` is S10's formula + Mathlib's `Ideal.card_stabilizer_eq`,
  `Ideal.ramificationIdxIn_eq_ramificationIdx`, `Ideal.inertiaDegIn_eq_inertiaDeg` — the natural Mathlib statements;
  the two lemmas here are their analogues on the intrinsic places `IsGlobalField.Place`. (Reviewer, gcft-147 review,
  2026-11-23: the probe re-run, both axiom-clean; the Dedekind-form pair is recorded as the "conjugate primes" postscript of
  `TechDebt.md` **M6** (S10's entry, whose `finrank_adicCompletion_eq_ramificationIdx_mul_inertiaDeg` it is a corollary of) —
  S11 keeps the combined decomposition-group ask, M15 its infinite-place half.)
- **Finite-place isomorphism (proved at gcft-148, `GlobalClassFieldTheory/Galois/DecompositionGroup.lean`,
  axiom-clean, 0 warnings).** `IsGlobalField.FinitePlace.isGalois_completion : IsGalois (w.comap K).completion
  w.completion`, and `decompositionGroupMulEquivGal` (the inverse of the injective restriction
  `restrictDecompositionGroup`, bijective because `#Gal(L_w/K_v) = [L_w : K_v] = #G_w` by the gcft-147 count) with
  `_apply` (`σ̂(x) = σ(x)` on `L`, which is `restrictDecompositionGroup_commutes`); at all places
  `IsGlobalField.Place.isGalois_completion` and the restriction `Place.restrictGal` with `restrictGal_comap` (the
  `rfl` unfolding of its `LiesOver` transport), `restrictGal_injective` and `range_restrictGal` (image `G_w`). The
  Galois step is Mathlib-shaped in two layers, and is NOT the continuous-extension argument of the infinite-place half:
  (a) generic, for `Mathlib/FieldTheory/Galois/Basic.lean` next to `IsGalois.sup_right` (which is the special case of
  two intermediate fields of one extension):
  `theorem IsGalois.of_adjoin_range_eq_top {F E K M : Type*} [Field F] [Field E] [Field K] [Field M] [Algebra F E]
  [Algebra F K] [Algebra F M] [Algebra E M] [Algebra K M] [IsScalarTower F E M] [IsScalarTower F K M]
  [FiniteDimensional F E] [IsGalois F E] (h : Algebra.adjoin K (Set.range (algebraMap E M)) = ⊤) : IsGalois K M`
  (the base change of a finite Galois extension is Galois: `M` is the splitting field over `K` of the image of a
  separable `T` with splitting field `E` over `F`); searched: `grep -rn "of_adjoin_range\|adjoin_range_eq_top"
  Mathlib/` (nothing relevant), `exact?` on the statement under `import Mathlib` fails; the worker's import-minimal
  probe compiles it verbatim over `Mathlib.FieldTheory.Galois.Basic` alone (PR = verbatim move, no new import);
  (b) Dedekind form, with S10 (`RingTheory/DedekindDomain/AdicValuation/Ramification`):
  `HeightOneSpectrum.adicCompletion.isGalois_of_liesOver` (Dedekind `A ⊆ B`, fraction fields `K ⊆ L`, `L / K` finite
  Galois, `w ∣ v`: `letI := adicCompletion.algebraOfLiesOver K L v w; IsGalois (v.adicCompletion K)
  (w.adicCompletion L)`), three lines from (a) and S10's `adicCompletion.span_range_algebraMap_eq_top`. The
  intrinsic-place lemma is its specialisation to the discrete valuation rings `A = v`, `B = w`. Not drafted: the
  Dedekind form of the restriction `Gal(L_w/K_v) → stabilizer` (`thm:decomposition-restrict` is stated here on the
  intrinsic places), which the Mathlib-form isomorphism `stabilizer G w.asIdeal ≃* Gal(L_w/K_v)` would also need.
- **Frobenius (proved at gcft-150, `GlobalClassFieldTheory/Galois/DecompositionGroup.lean`, axiom-clean, 0 warnings).**
  `IsGlobalField.FinitePlace.frobenius` (the preimage of local-cft's `LocalField.frobenius K_v L_w`, i.e. Mathlib's
  `arithFrobAt 𝒪[K_v] Gal(L_w/K_v) 𝓂[L_w]`, under `decompositionGroupMulEquivGal`) is an arithmetic Frobenius at EVERY finite
  place (`isArithFrobAt_frobenius`: `w.val.valuation (Frob_w x - x ^ #κ(w|_K)) < 1` for `x ∈ w`, the local congruence
  restricted to `L` through `decompositionGroupMulEquivGal_apply` and S48's `residueFieldEquivIntegerAdicCompletion`), and for
  number fields at a prime `𝔓` of `𝓞 L` unramified over `𝓞 K` it is Mathlib's `arithFrobAt (𝓞 K) Gal(L/K) 𝔓`
  (`NumberField.arithFrobAt_eq_frobenius`, by Mathlib's `AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt` and the faithful action
  `IsGaloisGroup.faithful`), with the helper `NumberField.isUnramifiedIn_comap_toFinitePlace` (`𝔓` unramified over `𝓞 K` ⇒
  the place under `𝔓` is unramified in `L`: the primes over `𝔓 ∩ 𝓞 K` are conjugate, Mathlib's
  `Ideal.ramificationIdx_eq_of_isGaloisGroup`). All three are stated on the intrinsic places and ride with S14. PR-time
  adjustment: drop the unused explicit binder `(_h : (w.comap K).IsUnramifiedIn L)` of `isArithFrobAt_frobenius` (kept here,
  `_`-prefixed, because the blueprint pins it; `NumberField.arithFrobAt_eq_frobenius` supplies it through the helper — after
  the drop it no longer needs the helper, which stays as the bridge `Algebra.IsUnramifiedAt` ⇒ `IsUnramifiedIn`). *Reviewer, gcft-150
  review (2026-11-23): `#print axioms` on the four names re-run (`/tmp/gcft150-review/Axioms.lean`, 4/4 clean); the header diff of the
  module against `main` is exactly the 9 instance-binder drops + the `_h` rename + the helper; the `_h` is unused for the reason the
  bullet gives — `IsArithFrobAt.arithFrobAt` (Mathlib `RingTheory/Frobenius.lean` l. 268) holds at every prime with finite residue
  field — so the PR-time drop is a strengthening, not a repair; the pinned shape is kept in-repo (`TechDebt.md` Part II, the `_h`
  rule, third instance). `thm:frobenius-compare` is the first node whose kernel closure reaches local-cft's `Unramified/Basic.lean`
  (18 constants around `LocalField.frobenius`; marker-free at the reached constants).*
- **Retires here.** `thm:decomposition-restrict`, `thm:decomposition-card` (retired at gcft-147),
  `thm:decomposition-equiv-local-galois` (retired at gcft-148), `thm:frobenius-compare` (retired at gcft-150);
  `thm:arch-galois` (retired at gcft-152).
- **Status.** proposed (infinite-place half proved, PR-ready → `TechDebt.md` **M15**, numbered at the gcft-152 review,
  2026-11-22, where both import-minimal probes were re-run by the reviewer and the PR-time adjustments are listed: drop
  the unused `[FiniteDimensional K L]` of `isGalois_completion`/`decompositionGroupMulEquivGal` (a `#lint
  unusedArguments` finding; the proofs use `[IsGalois K L]` only) and rename `bijective_extendDecompositionGroup` →
  `extendDecompositionGroup_bijective`; finite half: restriction proved at gcft-146, count at gcft-147, the
  isomorphism at gcft-148 — the generic base-change lemma (a) PR-ready → `TechDebt.md` **M46** (numbered at the gcft-148 review,
  2026-11-23, where the import-minimal probe, the `exact?` probe and the not-in-Mathlib grep were re-run by the reviewer), the Dedekind
  form (b) ships with S10; PR-time
  adjustments for the intrinsic-place layer (`#lint unusedArguments` findings, worker's `#lint in
  GlobalClassFieldTheory.Galois.DecompositionGroup`, 2026-11-23; the signatures are blueprint-pinned here): drop the
  unused `[IsGlobalField K]` of `FinitePlace.isGalois_completion` and of the scaffold's `Place.restrictGalComap` (and
  then of `Place.restrictGal` and its lemmas, which only pass it on) — routed to gcft-150-frobenius-compare, the module's last
  open task, at the gcft-148 review (`TechDebt.md`, Part III) — DONE at gcft-150: the binder is dropped from
  `FinitePlace.isGalois_completion`, `Place.isGalois_completion`, `Place.restrictGalComap`, `Place.restrictGal`,
  `restrictGal_comap`, `restrictGalComap_injective` and `restrictGal_injective`, and KEPT, because used, on
  `range_restrictGalComap` / `range_restrictGal`, whose image `G_w` comes from `FinitePlace.decompositionGroupMulEquivGal`,
  i.e. from the count `#G_w = [L_w : K_v]`; the blueprint node says so; left for the PR: M15's two
  `[FiniteDimensional K L]` and its rename, and the `_h` of the Frobenius bullet above))

### S12 — the Galois action on adèles and idèle classes
- **Target.** `Mathlib/NumberTheory/NumberField/AdeleRing.lean` (the action); the generic ingredients below next to
  their Mathlib neighbours.
- **Statement.** scaffold `GlobalClassFieldTheory/IdeleCohomology/GaloisAction.lean`:
  `MulSemiringAction Gal(L/K) (AdeleRing L)` (pinned componentwise by `AdeleRing.galAction_apply`), the induced
  `MulDistribMulAction` on `IdeleClassGroup L`, continuity (`AdeleRing.continuous_galAction`,
  `IdeleGroup.continuous_galAction`), stability of `Lˣ` (`IdeleGroup.galAction_principalSubgroup`), `J_L^G = J_K`,
  `C_L^G = C_K`.
- **Adèle half (proved at gcft-162, axiom-clean).** `IsGlobalField.AdeleRing.galAction` is explicit, for ANY field
  extension `L / K` (no finiteness, no global hypothesis): `σ` acts by Mathlib's `RestrictedProduct.mapAlongRingHom`
  along `w ↦ σ⁻¹ w` with factor maps `IsGlobalField.Place.completionEquivOfSMulEq σ (h : σ • v = w) : L_v ≃+* L_w`
  (continuous, extends `σ`, maps `𝒪_v` into `𝒪_w`, functorial in `σ` by density of `L`); `AdeleRing.smul_apply` is
  `rfl`. For Mathlib's `NumberField.AdeleRing (𝓞 L) L = FiniteAdeleRing × InfiniteAdeleRing` the same construction
  works factorwise (`FiniteAdeleRing` is a restricted product over `HeightOneSpectrum (𝓞 L)`, whose primes `Gal(L/K)`
  permutes by `𝔓 ↦ σ(𝔓)`; the infinite factor is a product over `InfinitePlace L`). Its generic ingredients, each
  stated in the namespace Mathlib would use and compiled by the gcft-162 worker over the minimal import shown
  (2026-11-22):
  * `WithVal.uniformContinuous_congr (f : R ≃+* S) (hf : ∀ x, w (f x) = v x) : UniformContinuous (WithVal.congr v w f)`
    for `v : Valuation R Γ₀`, `w : Valuation S Γ₀` — over `Mathlib.Topology.Algebra.Valued.WithVal` alone; target
    `Topology/Algebra/Valued/WithVal.lean`, next to `Valuation.IsEquiv.uniformContinuous_congr` (the case `f = refl`
    for *equivalent* valuations; the two are independent: this one allows any ring isomorphism but needs equal
    values).
  * `IsDedekindDomain.HeightOneSpectrum.adicCompletion.congr (f : K ≃+* L)
    (hf : ∀ x, w.valuation L (f x) = v.valuation K x) : v.adicCompletion K ≃+* w.adicCompletion L` (for
    `v : HeightOneSpectrum R`, `w : HeightOneSpectrum S`, `K`, `L` their fraction fields) with `toCompletion_congr`
    (`rfl`), `continuous_congr`, `congr_algebraMap` (extends `f`), `valued_congr` (preserves `Valued.v`) — over
    `Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion` alone (with the previous item); target that file,
    next to `adicCompletion.equiv`; the adic analogue of S11's `AbsoluteValue.Completion.congr`.
  * `AbsoluteValue.Completion.congr_algebraMap` (`congr f hf` extends `f` on `K → K_v`) — ships with S11's
    `AbsoluteValue.Completion.congr` (`TechDebt.md` M15) and S34's `AbsoluteValue.Completion.algebraMap_ofAbs`.
  * `ValuationSubring.comap_eq_of_smul_eq (h : g • A = B) : B.comap (MulSemiringAction.toRingHom G L g) = A` — over
    `Mathlib.RingTheory.Valuation.ValuationSubring` alone; target its pointwise-action section (next to
    `mem_pointwise_smul_iff_inv_smul_mem`).
  * `NumberField.InfinitePlace.apply_eq_of_smul_eq (h : σ • v = w) (x : L) : w (σ x) = v x` — over
    `Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification` alone; target that file, next to `smul_apply`.
  * In-repo vocabulary only (not for Mathlib as such): `IsGlobalField.FinitePlace.valuation_apply_of_comap_eq` (a
    ring isomorphism carrying one finite place to another carries the normalised adic valuations, by
    `Valuation.IsEquiv.eq_of_surjective`, S19); the Hausdorff completions used for the density arguments are
    gcft-121's `IsGlobalField.Place.instT2SpaceCompletion` (S6).
- **Idèle-class half (proved at gcft-163, axiom-clean).** On `J_L = 𝔸_Lˣ` the action is Mathlib's
  `Units.mulDistribMulActionRight`; `IsGlobalField.AdeleRing.smul_algebraMap` (`σ • algebraMap L 𝔸_L a =
  algebraMap L 𝔸_L (σ a)`, componentwise `Place.completionEquivOfSMulEq_algebraMap`) and
  `IsGlobalField.IdeleGroup.smul_unitEmbedding` (`σ • unitEmbedding L x = unitEmbedding L (σ • x)`, `Units.ext`)
  show that it maps the principal idèles into themselves, so `IsGlobalField.IdeleClassGroup.instMulDistribMulAction`
  is `QuotientGroup.map` of `MulDistribMulAction.toMonoidHom (IdeleGroup L) σ`, with the action axioms checked on
  representatives (`QuotientGroup.induction_on`) and `map_mul`/`map_one`; `IdeleClassGroup.smul_mk`
  (`σ • ↑x = ↑(σ • x)`) is `rfl`. The Mathlib form is the same construction for `NumberField.IdeleClassGroup`, once
  `NumberField.AdeleRing (𝓞 L) L` carries the action (the adèle half above); `smul_algebraMap` is then the
  statement that `algebraMap L (AdeleRing (𝓞 L) L)` is `Gal(L/K)`-equivariant (not Mathlib's root
  `smul_algebraMap`, which says that an action fixes the image of the base ring).
- **Continuity and principal idèles (proved at gcft-164, axiom-clean).** `IsGlobalField.AdeleRing.continuous_galAction`
  is Mathlib's `RestrictedProduct.mapAlong_continuous` (the action is by construction `mapAlong` along the injection
  `w ↦ σ⁻¹ w`, `Function.Injective.tendsto_cofinite`, of the continuous `Place.completionEquivOfSMulEq σ _`, which map
  `𝒪` into `𝒪`), exactly as `AdeleRing.continuous_map`; `IsGlobalField.IdeleGroup.continuous_galAction` follows by
  `Units.continuous_iff` (the unit `σ • x` has underlying adèle `σ • ↑x` and inverse `σ • ↑x⁻¹`). Both are packaged as
  `ContinuousConstSMul Gal(L/K) _` instances (`AdeleRing.instContinuousConstSMul`, `IdeleGroup.instContinuousConstSMul`),
  the Mathlib form of "acts by homeomorphisms": `Homeomorph.smul σ` is the homeomorphism.
  `IsGlobalField.IdeleGroup.galAction_principalSubgroup` (`σ(Lˣ) = Lˣ` as `Subgroup.map`) is `le_antisymm` of
  `IdeleGroup.smul_unitEmbedding` and `smul_inv_smul`. For `NumberField.AdeleRing (𝓞 L) L` the proofs would be the
  same factorwise (`mapAlong_continuous` on `FiniteAdeleRing`, `continuous_pi` on the product `InfiniteAdeleRing`).
- **Idèle class sequence (proved at gcft-166, axiom-clean).** `IsGlobalField.IdeleClassGroup.shortComplex :
  ShortComplex (Rep ℤ Gal(L/K))`, `Rep.ofAlgebraAutOnUnits K L → IdeleGroup.galRep K L → IdeleClassGroup.galRep K L`
  (the diagonal embedding and the quotient map, equivariant by `IdeleGroup.smul_unitEmbedding` and
  `IdeleClassGroup.smul_mk`), and `shortComplex_shortExact` (exact in the middle and on the right by the definition of
  `C_L` as a quotient, through `forget₂ _ (ModuleCat ℤ)` and `ShortComplex.moduleCat_exact_iff`). Injectivity on the
  left, `IsGlobalField.IdeleGroup.unitEmbedding_injective`, needs `𝔸_K ≠ 0`
  (`IsGlobalField.AdeleRing.instNontrivial`), i.e. a place (`IsGlobalField.Place.instNonempty`: an infinite place of a
  number field; for a function field a place over a finite place of `𝔽_p(t)`, by `FinitePlace.exists_comap_eq` of
  `thm:place-action-transitive`). The Mathlib form for `NumberField.IdeleClassGroup` is the same construction once the
  action exists; there `NumberField.AdeleRing (𝓞 K) K` is nontrivial through its infinite factor (`InfinitePlace K` is
  nonempty).
- **Not already in Mathlib.** `NumberField.IdeleClassGroup` is a bare quotient; no action on `AdeleRing`/`IdeleGroup`
  (grep `MulSemiringAction`, `MulAction` in `AdeleRing.lean`: none); Mathlib has only
  `MulAction Gal(K/k) (InfinitePlace K)` (`InfinitePlace/Ramification.lean`). For the ingredients (grep at
  `6c9a0a07`, 2026-11-22): `WithVal.congr` occurs outside `WithVal.lean` only with `.refl` (in
  `Analysis/AbsoluteValue/Equivalence.lean`, for `WithAbs`); `UniformSpace.Completion.mapRingEquiv` is applied to
  `WithVal` only in `NumberTheory/Padics/HeightOneSpectrum.lean` (for `withValEquiv`); no `adicCompletion` map along a
  ring isomorphism; no lemma relating `g • A` and `A.comap` beyond the membership lemmas; no `apply` lemma for
  `σ • v = w` at infinite places beyond `smul_apply`.
- **Functoriality in the field (gcft-161, sorry-free and axiom-clean).** For `L / K` finite,
  `IsGlobalField.AdeleRing.map : AdeleRing K →+* AdeleRing L`, `(x_v)_v ↦ (x_{w|_K})_w` along the embeddings
  `K_v → L_w` of `def:local-extension` (S10), with `AdeleRing.map_apply` (`rfl`), `AdeleRing.map_algebraMap`
  (it extends `K → L`), `AdeleRing.continuous_map` (as a function the map is Mathlib's `RestrictedProduct.mapAlong`
  along `w ↦ w|_K`, so `RestrictedProduct.mapAlong_continuous` applies) and `AdeleRing.map_injective`; on units
  `IdeleGroup.map` with `map_injective`, `continuous_map`, `map_unitEmbedding` (principal idèles go to principal
  idèles), and on idèle classes `IdeleClassGroup.map`. Ingredients: `FinitePlace.algebraMap_mem_integers_of_liesOver`,
  `Place.algebraMap_mem_integers_of_liesOver` (`K_v → L_w` maps `𝒪_v` into `𝒪_w`, from S10's
  `HeightOneSpectrum.adicCompletion.valued_liesOver`) and `Place.tendsto_comap_cofinite` (`w ↦ w|_K` has finite
  fibres, from S29's `Place.finite_comap_eq`). Not in Mathlib: no map between the adèle rings (finite or full) of a
  finite extension (grep `FiniteAdeleRing B L`, `AdeleRing (𝓞 L) L` at `6c9a0a07`: none). The Mathlib form is a
  `RestrictedProduct.mapAlongRingHom` `FiniteAdeleRing A K → FiniteAdeleRing B L` along the restriction of height-one
  primes, with S10's Dedekind-form `valued_liesOver` for the integrality, plus the infinite part along
  `InfinitePlace.comap`.
- **Local factors (gcft-168, sorry-free and axiom-clean).** For `L / K` finite and a place `v` of `K`, the subgroups
  `IsGlobalField.IdeleGroup.localFactor K L v` (`J_L(v) = ∏_{w ∣ v} L_wˣ`: `x_w = 1` for `w ∤ v`) and
  `IsGlobalField.IdeleGroup.localUnits K L v` (`U_L(v) = ∏_{w ∣ v} 𝒪_wˣ`) of `J_L` are `Gal(L/K)`-stable
  (`smul_mem_localFactor`, `smul_mem_localUnits`), with the restricted actions as global instances
  `localFactor.instMulDistribMulAction`/`localUnits.instMulDistribMulAction` pinned by `rfl` `val_smul` lemmas.
  Ingredients: `IdeleGroup.component_smul` (`(σx)_w = σ_{σ⁻¹w}(x_{σ⁻¹w})`, `rfl` from `AdeleRing.smul_apply`) and
  `IdeleGroup.component_smul_mem_units` (`σ_{σ⁻¹w}` carries `𝒪_{σ⁻¹w}ˣ` to `𝒪_wˣ`), plus `Place.comap_smul`
  (`def:place-action`, in-repo vocabulary).
  The Mathlib form is the same pair of subgroups of `NumberField.IdeleGroup (𝓞 L) L` once the adèle half above is
  there (no further generic ingredient is needed); they are the factors of the `S`-idèles (`def:s-idele-rep`) and the
  coinduced modules of `thm:local-factor-induced`.
- **`S`-idèles of an extension (gcft-172, sorry-free and axiom-clean).** For `L / K` finite and a finite set `S` of
  places of `K`, the subgroup `IsGlobalField.IdeleGroup.sIdelesOver K L S` of `J_L`
  (`J_{L,S} = ∏_{v ∈ S} J_L(v) × ∏_{v ∉ S} U_L(v)`: `x_w ∈ 𝒪_wˣ` for every `w` with `w|_K ∉ S`,
  `mem_sIdelesOver_iff`) is `Gal(L/K)`-stable (`smul_mem_sIdelesOver`, from `IdeleGroup.component_smul_mem_units` and
  `Place.comap_smul`), with the restricted action as the global instance `sIdelesOver.instMulDistribMulAction`
  pinned by the `rfl` lemma `sIdelesOver.val_smul`; `IdeleGroup.sIdelesRep` is its `Rep.ofMulDistribMulAction`. The
  Mathlib form is the same subgroup of `NumberField.IdeleGroup (𝓞 L) L` once the adèle half above is there (no
  further generic ingredient is needed).
- **Equivariance of the normalised absolute values (gcft-206, sorry-free and axiom-clean).** `|σ x|_{σ v} = |x|_v`
  for `σ ∈ Gal(L/K)`, `x ∈ L` and every place `v` of a global field `L`
  (`IsGlobalField.Place.normalizedAbs_algebraMap_of_smul_eq`, in `FirstInequality/SUnitsHerbrand.lean`; it gives the
  equivariance `IsGlobalField.sUnitsLogEmbedding_smul` of the `S`-unit log embedding, `thm:s-units-log-lattice`),
  by cases from two Mathlib-shaped infinite-place lemmas and in-repo finite-place vocabulary:
  * `NumberField.InfinitePlace.mult_smul (σ : Gal(L/K)) (w : InfinitePlace L) : (σ • w).mult = w.mult` — over
    `Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification` alone (compiled by the gcft-206 worker,
    `[propext, Classical.choice, Quot.sound]`); target that file, next to `isReal_smul_iff`.
  * `NumberField.InfinitePlace.nnNorm_algebraMap_completion_of_smul_eq (h : σ • v = w) (x : L) :
    ‖algebraMap L w.Completion (σ x)‖₊ = ‖algebraMap L v.Completion x‖₊` — from `apply_eq_of_smul_eq` (above) and
    S6's `AbsoluteValue.Completion.norm_algebraMap` (`‖x‖ = v x` in `v.Completion`); ships with them.
  * In-repo vocabulary only: `IsGlobalField.FinitePlace.natCard_residueField_of_smul_eq` (finite places exchanged by
    `σ` have residue fields of the same cardinality; the ring isomorphism `v ≃+* σ v` of the valuation rings is
    built inline — Mathlib's `Algebra/Ring/Subring/Pointwise.lean` carries the TODO "add `equivSMul` like we have
    for subgroup", whose `ValuationSubring` form would replace it) and
    `IsGlobalField.FinitePlace.normalizedAbs_algebraMap_of_smul_eq` (from it and
    `FinitePlace.valuation_apply_of_smul_eq`).
  * Not already in Mathlib: `exact?` under `import Mathlib` (pinned `6c9a0a07`, gcft-206 worker, 2026-11-23) closes
    neither infinite-place statement; grep `mult_smul`, `(σ • w).mult` in `Mathlib/`: none.
  * Reviewer (gcft-206 review, 2026-11-23): the universe-polymorphic `mult_smul` (`{K L : Type*}`) re-compiled over
    `Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification` alone (`/tmp/rev84/M45probe.lean`, 0 warnings, axiom-clean;
    `exact?` in that environment returns only the lemma itself); greps re-run, none. Both lemmas + the `equivSMul` TODO →
    `TechDebt.md` **M45** (numbered on the merged tree = the reviewed HEAD `0ca519a` + the reviewer's merge of `main` @ `aee7c6e`,
    whose latest is gcft-180's M44).
- **Invariant idèles (gcft-165, sorry-free and axiom-clean).** For every finite Galois extension of fields `L / K`
  (no global-field hypothesis), `IsGlobalField.IdeleGroup.galRepInvariantsEquiv :
  classInv (IdeleGroup.galRep K L) ≃+ Additive (IdeleGroup K)` (`J_L^G = J_K`), whose inverse is `J_K → J_L`
  (`IdeleGroup.galRepInvariantsEquiv_symm_apply`, `rfl`): the image of `𝔸_K` (of `J_K`) is invariant
  (`AdeleRing.smul_map`, `IdeleGroup.smul_map`), and every invariant adèle (idèle) of `L` comes from `𝔸_K` (`J_K`)
  (`AdeleRing.exists_map_eq_of_forall_smul_eq`, `IdeleGroup.exists_map_eq_of_forall_smul_eq`; the idèle case from the
  adèle case for `y` and `y⁻¹`, by `AdeleRing.map_injective`). Ingredients, all in-repo place vocabulary (no generic
  Mathlib lemma was needed):
  * `IsGlobalField.Place.completionEquivOfSMulEq_algebraMap_of_liesOver` — for places `u`, `w = σ u` over `v`,
    `σ_u : L_u → L_w` is the identity on `K_v` (continuous, and the identity on the dense subfield `K`);
  * `IsGlobalField.Place.exists_completionEquivOfSMulEq_eq` — every `τ ∈ Gal(L_w/K_v)` is `σ_w` for some `σ ∈ G_w`
    (S11's `FinitePlace.restrictDecompositionGroup` and density of `L` at finite places; S11's
    `NumberField.InfinitePlace.decompositionGroupMulEquivGal`, `σ_w` by construction, at infinite places);
  * `IsGlobalField.Place.mem_range_algebraMap_of_forall_completionEquivOfSMulEq` — `L_w^{G_w} = K_v`, from the
    Galois-ness of `L_w / K_v` (S11's `Place.isGalois_completion`, an instance for any finite Galois `L / K` since
    gcft-150 dropped its unused `[IsGlobalField K]`) and Mathlib's `IsGalois.mem_range_algebraMap_iff_fixed`;
  * `IsGlobalField.FinitePlace.algebraMap_mem_integers_iff_of_liesOver`,
    `IsGlobalField.Place.algebraMap_mem_integers_iff_of_liesOver` — `𝒪_w ∩ K_v = 𝒪_v` (S10's `valued_liesOver`,
    `|x|_w = |x|_v ^ e(w|v)` with `e(w|v) > 0`, and Mathlib's `pow_le_one_iff`), the converse of gcft-161's
    `algebraMap_mem_integers_of_liesOver`;
  * `IsGlobalField.AdeleRing.exists_algebraMap_eq_of_forall_smul_eq` (the components of an invariant adèle at the
    places over `v` are one element of `K_v`) and the `rfl` transports along equations of places
    `IsGlobalField.Place.completionEquivOfSMulEq_apply_congr`, `IsGlobalField.Place.algebraMap_completion_apply_congr`.
  The Mathlib form is the same argument for `NumberField.AdeleRing (𝓞 L) L` once the adèle half above is there; its
  one Dedekind-level input, `𝒪_w ∩ K_v = 𝒪_v` for `w ∣ v` (`HeightOneSpectrum.adicCompletion.valued_liesOver` plus
  `Ideal.ramificationIdx_pos_of_isDedekindDomain'`), would ship with S10.
- **Local factors are coinduced (gcft-169, sorry-free and axiom-clean).** For `L / K` finite Galois, a place `v` of
  `K` and `w ∣ v`, `IsGlobalField.IdeleGroup.localFactorRepIsoCoind : localFactorRep K L v ≅ Rep.coind (Place.restrictGal
  v w) (Rep.ofAlgebraAutOnUnits K_v L_w)` (`w = Place.over L v`) and, at a finite `w`, `localUnitsRepIsoCoind` with
  local-cft's `LocalField.integerUnitsRep K_v L_w`, both the explicit `x ↦ (g ↦ (g • x)_w)` (`localFactorToCoind`,
  `localUnitsToCoind`, `LinearEquiv.ofBijective`; pins `localFactorRepIsoCoind_hom_apply`,
  `localUnitsRepIsoCoind_hom_apply`, `rfl`). Ingredients:
  * `IsDedekindDomain.HeightOneSpectrum.mem_integer_adicCompletion_iff : x ∈ 𝒪[v.adicCompletion K] ↔ x ∈
    v.adicCompletionIntegers K` (the integers of Mathlib's valuative relation `ValuativeRel.ofValuation (valuation K
    v)` on `K_v` are `𝒪_v`) — Mathlib-shaped; the gcft-169 worker compiled the Mathlib-only proof (`rw
    [Valuation.mem_integer_iff, ← (ValuativeRel.valuation _).vle_one_iff, Valued.v.vle_one_iff,
    mem_adicCompletionIntegers]`, axiom-clean) over `Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion` +
    `Mathlib.Topology.Algebra.Valued.ValuativeRel` (the `𝒪[·]` notation) alone; target `AdicValuation/Completion.lean`,
    next to its `instance : ValuativeRel (v.adicCompletion K)`. Not in Mathlib: grep `𝒪[`, `ValuativeRel.valuation`,
    `integer (valuation` in `RingTheory/DedekindDomain/AdicValuation/` at `6c9a0a07` (2026-11-23): only a docstring of
    `Valuation.lean`; no lemma relates `adicCompletionIntegers` to `Valuation.integer`. (In the repo it is proved from
    the in-repo `ValuativeRel.mem_integer_iff_le_one`, S48.) Reviewer (gcft-169 review, 2026-11-23): the Mathlib-only probe
    re-run over the two imports alone (`/tmp/gcft169-scratch/ProbeS12.lean`): compiles, `#print axioms` = `[propext,
    Classical.choice, Quot.sound]`, `exact?` on the statement returns only the lemma itself; the grep re-run at `6c9a0a07`, same
    result → `TechDebt.md` **M47** (numbered on the merged tree with `main` @ `5141359`, whose Part IV ends at M46).
  * In-repo vocabulary (with S11): `Place.continuous_algEquiv_completion` (every `τ ∈ Gal(L_w/K_v)` is continuous, at
    all places), `Place.restrictGal_commutes` (`τ|_L (x) = τ(x)`: the pin of `Place.restrictGal`, the all-places form of
    `FinitePlace.restrictDecompositionGroup_commutes`), `Place.restrictGal_smul`, `Place.exists_restrictGal_eq` (image
    `G_w`); `Place.completionEquivOfSMulEq_apply_eq_of_continuous` (a continuous `L_u → L_w` extending `σ` is `σ_u`:
    uniqueness of continuous extensions, `DenseRange.equalizer`), `Place.completionEquivOfSMulEq_restrictGal_apply`
    (`(τ|_L)_w = τ`), `Place.completionEquivOfSMulEq_apply_of_eq` (transport along `u = u'`); and at the idèle level
    `IdeleGroup.component_restrictGal_smul` (`(τ|_L • x)_w = τ(x_w)`), `exists_mem_localFactor_forall_component_eq` (an
    idèle with prescribed components at the finitely many places over `v`, Mathlib's `RestrictedProduct.mkUnit`), the
    bijection lemmas `eq_one_of_forall_component_smul_eq_one`, `exists_mem_localFactor_forall_component_smul_eq`,
    `exists_mem_localUnits_forall_component_smul_eq` (orbit–stabiliser), and `FinitePlace.integerUnitOfMemUnits`
    (`𝒪_wˣ → 𝒪[L_w]ˣ`).
  * The Mathlib form is the same isomorphism for the local factors of `NumberField.IdeleGroup (𝓞 L) L` once the adèle
    half above is there, coinducing along S11's injective restriction `Gal(L_w/K_v) → Gal(L/K)` (image `G_w`).
  * PR-time adjustment: the pinned statement of `localUnitsRepIsoCoind` carries an `[IsGlobalField L]` that the
    construction does not use (`#lint unusedArguments`, its only finding in the module; the helpers
    `localUnitsToCoind`, `localUnitsToCoind_apply`, `localUnitsToCoind_bijective` are stated without it); the
    signature is blueprint-pinned, so the binder stays until the PR drops it.
- **`S`-unit sequence (gcft-204, sorry-free and axiom-clean).** For `L / K` finite and a finite set `S` of places
  of `K`, `IsGlobalField.IdeleClassGroup.sUnitsShortComplex K L S : ShortComplex (Rep ℤ Gal(L/K))`,
  `sUnitsRep K L S → IdeleGroup.sIdelesRep K L S → IdeleClassGroup.galRep K L` (the diagonal embedding
  `L_Sˣ → J_{L,S}`, equivariant by `coe_toMul_sUnitsRep_ρ_apply` and `IdeleGroup.smul_unitEmbedding`, and the
  restriction of the quotient map `J_L → C_L`), short exact when `J_L = Lˣ J_{L,S}`
  (`sUnitsShortComplex_shortExact`, the `exact` field in the shape of the idèle class sequence above), which holds for
  every `S` containing a finite `S₀` (`IdeleGroup.exists_finset_mul_sIdelesOver_eq_top`, from
  `IdeleGroup.exists_finset_mul_sIdeles_eq_top` for `L`, `thm:idele-class-finite-index-S`, whose Dedekind half is
  S38). On the way `IdeleGroup.unitEmbedding_mem_sIdelesOver_iff` (`L_Sˣ = Lˣ ∩ J_{L,S}`, the analogue for the places
  over `S` of `IdeleGroup.unitEmbedding_mem_sIdeles_iff`, `def:s-units`, whose Mathlib-shaped step is S32). The
  Mathlib form is the same construction for `NumberField.IdeleClassGroup` once the action is there, with Mathlib's
  `Set.unit` for the `S`-units; no further generic ingredient is needed.
- **Invariant idèle classes (gcft-167, sorry-free and axiom-clean).** For every finite Galois extension `L / K` of
  global fields, `IsGlobalField.IdeleClassGroup.galRepInvariantsEquiv : classInv (IdeleClassGroup.galRep K L) ≃+
  Additive (IdeleClassGroup K)` (`C_L^G = C_K`), whose inverse is the transition map `C_K → C_L`
  (`IdeleClassGroup.galRepInvariantsEquiv_symm_apply`, `rfl`). It is the two ends `0 → Kˣ → J_K → C_L^G → H¹(G, Lˣ) =
  0` of the long exact sequence of the idèle class sequence, checked on representatives with the connecting map made
  explicit:
  * `IsGlobalField.IdeleClassGroup.smul_map` — the image of `C_K` is invariant (`IdeleGroup.smul_map` on
    representatives);
  * `IsGlobalField.IdeleGroup.map_mem_principalSubgroup_iff` — `J_K ∩ Lˣ = Kˣ` in `J_L`: if an idèle of `K` becomes
    the principal idèle of `a ∈ Lˣ`, then `a` is invariant (`IdeleGroup.smul_unitEmbedding`,
    `IdeleGroup.unitEmbedding_injective`), so `a ∈ Kˣ` (Mathlib's `IsGalois.mem_range_algebraMap_iff_fixed`), and the
    idèle is principal (`IdeleGroup.map_injective`); whence `IsGlobalField.IdeleClassGroup.map_injective_of_isGalois`
    (`C_K → C_L` is injective; the Galois case of `def:idele-class-transition`'s `IdeleClassGroup.map_injective`,
    whose general case was planned through a Galois closure and is proved at gcft-291 at one place instead, see the
    transition-maps bullet below);
  * `IsGlobalField.IdeleClassGroup.exists_map_eq_of_forall_smul_eq` — every invariant class comes from `C_K`: for a
    representative `y`, `σ ↦ σ y / y` is a 1-cocycle with values in `Lˣ`, a coboundary `σ ↦ σ β / β` by Mathlib's
    Hilbert 90 (`groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`), and `y / β` is an invariant
    idèle, which comes from `J_K` (`IdeleGroup.exists_map_eq_of_forall_smul_eq`).
  No generic Mathlib ingredient was needed (in-repo vocabulary only). The Mathlib form is the same argument for
  `NumberField.IdeleClassGroup` once the action (the adèle and `C_L` halves above) and `J_L^G = J_K` are there.
- **Base change (gcft-240, sorry-free and axiom-clean).** For `K ⊆ K' ⊆ L` the Galois action does not depend on the
  base: `IsGlobalField.Place.completionEquivOfSMulEq_restrictScalars` (the extension `σ_v : L_v → L_{σ v}` built from
  `σ ∈ Gal(L/K')` and from its image `AlgEquiv.restrictScalars K σ ∈ Gal(L/K)` is the same map — the same ring
  automorphism of `L`, the same action on the places; per case `rfl`), whence the `@[simp]` lemmas
  `IsGlobalField.AdeleRing.restrictScalars_smul`, `IdeleGroup.restrictScalars_smul`, `IdeleClassGroup.restrictScalars_smul`
  and `IsGlobalField.IdeleClassGroup.galRepResIso : Rep.res (AlgEquiv.restrictScalarsHom K) (IdeleClassGroup.galRep K L) ≅
  IdeleClassGroup.galRep K' L`, the identity of `C_L` (any tower; no Galois hypothesis). The corestriction in degree `0`,
  `IsGlobalField.IdeleGroup.norm_map_eq_prod_smul` (`J_{K'} → J_K → J_L` is `α ↦ ∏_{σ ∈ T} σ α` for `L / K` finite Galois
  and `T` a left transversal of `Gal(L/K')` in `Gal(L/K)`) and its idèle-class form
  `IdeleClassGroup.norm_map_eq_prod_smul`, is proved place by place by density, not by decomposing the local norms into
  conjugates: at `w ∣ v` both `w`-components are continuous functions of the components at the places `u ∣ v` of `K'`
  (`IsGlobalField.Place.continuous_algebraNorm`: S58's `Algebra.continuous_norm_of_finiteDimensional` with the
  proof-local normed structure of `Place.isClosed_of_finiteDimensional`), they agree on the image of `K'` (S53's
  `Place.algebraMap_norm_eq_finprod` and S58's `Algebra.algebraMap_norm_eq_prod_of_isComplement`), and that image is
  dense (`Place.denseRange_algebraMap_pi_comap_eq`). The Mathlib form is the same argument for
  `NumberField.IdeleClassGroup` once the action is there; the two generic lemmas are S58. The node lives in
  `IdeleCohomology/BaseChange.lean` since gcft-210 (moved, statements and proofs verbatim, from
  `SecondInequality/Basic.lean`, so that the first inequality, upstream of the second, can use the corestriction
  formula).
- **The norm on `C_L` and `Ĥ⁰(G, C_L)` (gcft-210, sorry-free and axiom-clean).** For `L / K` finite Galois,
  `IsGlobalField.IdeleClassGroup.map_norm_eq_prod_automorphisms : IdeleClassGroup.map K L (IdeleClassGroup.norm K L x)
  = ∏ σ : Gal(L/K), σ • x` (the idèle-class analogue of Mathlib's `Algebra.norm_eq_prod_automorphisms`: the case
  `K' = L` of `IdeleClassGroup.norm_map_eq_prod_smul`, with `Subgroup.isComplement_univ_left` for the trivial
  `Gal(L/L)` and gcft-296's argument for `map L L = id`), and
  `IsGlobalField.IdeleClassGroup.natCard_tateCohomology_zero : Nat.card (tateCohomology (IdeleClassGroup.galRep K L) 0)
  = (IdeleClassGroup.norm K L).range.index` (CFT_clean's `TateCohomology.tateCohomologyIsoNormQuotient` and
  `cokernelTateToNorm0`, then `IdeleClassGroup.galRepInvariantsEquiv` carries `N_G C_L` onto `N_{L/K} C_L`;
  Mathlib's `AddSubgroup.index_map_equiv`, `Subgroup.index_toAddSubgroup`). In-repo vocabulary only; with the action
  upstream the same two statements would hold for `NumberField.IdeleClassGroup`. They serve `thm:first-inequality`
  (`IdeleClassGroup.finrank_le_index_norm`, `[C_K : N_{L/K} C_L] ≥ [L : K]` for cyclic `L / K`).
- **Invariants under a normal subgroup (gcft-251, sorry-free and axiom-clean).** The transition maps are equivariant
  along compatible automorphisms: for `F → L`, `σ ∈ Gal(L/K)` and `τ ∈ Gal(F/E)` with `σ ∘ (F → L) = (F → L) ∘ τ`,
  `IsGlobalField.AdeleRing.smul_map_eq_map_smul` (`σ (map a) = map (τ a)` on `𝔸_F → 𝔸_L`), with
  `IdeleGroup.smul_map_eq_map_smul` (`Units.ext`) and `IdeleClassGroup.smul_map_eq_map_smul` (on representatives).
  Componentwise from `IsGlobalField.Place.comap_smul_eq_smul_comap` (`(σ w)|_F = τ (w|_F)`: at finite places both are
  `{x ∈ F : σ⁻¹ x ∈ w}` by Mathlib's `ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem`, at infinite places both
  are `w ∘ σ⁻¹ ∘ (F → L)` by Mathlib's `NumberField.InfinitePlace.comap_smul`/`comap_comp`) and
  `IsGlobalField.Place.completionEquivOfSMulEq_algebraMap_comap` (`σ_w ∘ (F_{w|_F} → L_w) = (F_{(σ w)|_F} → L_{σ w}) ∘
  τ_{w|_F}`: continuous, equal on the dense subfield `F`), with gcft-165's transport lemma
  `Place.completionEquivOfSMulEq_apply_congr`. This is the general (compatible-automorphism) form of
  `def:idele-class-transition`'s `IdeleClassGroup.map_smul` (the case `τ = σ|_F`, gcft-291), proved without it; the
  Mathlib home of both is next to the transition map, i.e. `IdeleCohomology/GaloisAction.lean` here (where the five
  lemmas moved, statements verbatim, at gcft-291's merge with `main` @ `41f72bb`; `map_smul` and `galoisMap` use them). Then the bridge
  of `rem:lean-conventions` D: `IsGlobalField.IdeleClassGroup.fixedFieldToInvariants` (the transition map
  `C_{L^N} → C_L` into the `N`-invariants of `C_L|_H`, a `LinearMap.codRestrict`, pinned by
  `fixedFieldToInvariants_apply`, `rfl`), bijective by `IdeleClassGroup.fixedFieldToInvariants_bijective`
  (`thm:idele-class-invariants` for `L / L^N`, with base change `IdeleClassGroup.restrictScalars_smul` and Mathlib's
  Galois correspondence `IntermediateField.fixingSubgroup_fixedField`), and
  `IsGlobalField.IdeleClassGroup.quotientToInvariantsIso` = `Iso.symm (Rep.mkIso (.mk (LinearEquiv.ofBijective _ _)
  _))`, pinned by `quotientToInvariantsIso_inv_hom_apply` (`rfl`) and `map_quotientToInvariantsIso_hom_apply`. No
  generic Mathlib ingredient was needed (in-repo vocabulary only). The Mathlib form is the same argument for
  `NumberField.IdeleClassGroup` once the action is there.
- **Transition maps (gcft-291, sorry-free and axiom-clean).** For `L / K` finite, `IsGlobalField.IdeleClassGroup.map :
  C_K → C_L` (gcft-161) is functorial in towers `K ⊆ L ⊆ M` (`IdeleClassGroup.map_comp`, from
  `IsGlobalField.AdeleRing.map_map` / `IdeleGroup.map_map`: componentwise `Place.comap_comap` (`def:place-action`) and
  the scalar tower of completions `Place.isScalarTower_completion` (`def:local-extension`, with S10)),
  Galois-equivariant (`IdeleClassGroup.map_smul`: `σ (map x) = map (σ|_L x)` for `L / K` normal, `σ ∈ Gal(M/K)`) and
  injective for EVERY finite `L / K`, separable or not (`IdeleClassGroup.map_injective`); and the change-of-layer map
  `IdeleClassGroup.galoisMap : Hⁿ(Gal(M/K), C_M) ⟶ Hⁿ(Gal(N/L), C_N)` (local-cft's `galoisRestrictHom` and
  `C_M → C_N`, the analogue of local-cft's `galoisUnitsMap`) is well defined. Ingredients, in-repo vocabulary except
  the last generic lemma:
  * equivariance for a compatible pair `σ ∈ Gal(L/K)`, `τ ∈ Gal(F/E)` (`σ ∘ ι = ι ∘ τ` on `F`, ARBITRARY bases `K`,
    `E`): the five lemmas of the gcft-251 bullet above (`IsGlobalField.Place.comap_smul_eq_smul_comap`,
    `Place.completionEquivOfSMulEq_algebraMap_comap`, `AdeleRing.smul_map_eq_map_smul`,
    `IdeleGroup.smul_map_eq_map_smul`, `IdeleClassGroup.smul_map_eq_map_smul`), proved in parallel by both tasks
    (gcft-291's copies were `*_of_commutes`) and deduplicated at gcft-291's merge with `main` @ `41f72bb`: the gcft-251
    statements, verbatim, now live in `IdeleCohomology/GaloisAction.lean` under `def:idele-class-transition`, and
    `Cohomology/H1Trivial.lean` uses them from there. One statement serves `map_smul` (`τ = σ|_F`, Mathlib's
    `AlgEquiv.restrictNormal_commutes`) and `galoisMap` (`σ ∈ Gal(N/L)`, `τ = σ|_M ∈ Gal(M/K)`), so the base-change
    lemmas above (`restrictScalars_smul`) are not needed for it;
  * injectivity at one place `v`: `IsGlobalField.Place.mem_range_algebraMap_of_forall_algebraMap_eq` (`K_v` and `L` are
    linearly disjoint over `K`: an `a ∈ L` whose images in the `L_w`, `w ∣ v`, come from one `x ∈ K_v` lies in `K`),
    from S53's span and dimension count for `∏_{w ∣ v} L_w` (as in `Place.algebraMap_norm_eq_finprod`) and the generic
    S59 `Algebra.mem_range_algebraMap_of_span_eq_top`. For `L / K` Galois this is gcft-167's
    `map_injective_of_isGalois`; the planned route through a Galois closure is not used, as inseparable extensions
    have none.
  The Mathlib form is the same set of statements for `NumberField.IdeleClassGroup` once the action is there, with the
  restriction of places along `InfinitePlace.comap` and `Ideal.comap`.
- **The idèle class module of `Kˢᵉᵖ` (gcft-292, sorry-free and axiom-clean).** `SeparableClosure.ideleClassRep K :
  Rep ℤ G_K` is the directed colimit (Mathlib's `Module.DirectLimit` over `(OpenNormalSubgroup G_K)ᵒᵈ`) of the
  `C_{F_U}` along the transition maps of the bullet above, `σ` acting on the `U`-layer by `σ|_{F_U}`
  (`SeparableClosure.ideleClassLayerAction`). The layer actions commute with the transition maps
  (`ideleClassLayerAction_comp_ideleClassTransition`: `σ|_{F_V}` and `σ|_{F_U}` are a compatible pair, so
  `IdeleClassGroup.smul_map_eq_map_smul` applies), and `1` and products act as they should on every layer
  (`ideleClassLayerAction_one`, `ideleClassLayerAction_mul`, from Mathlib's `AlgEquiv.restrictNormalHom`), so
  `Module.DirectLimit.map_id` and `Module.DirectLimit.map_comp` give the action axioms; the action on a layer is pinned
  by `ideleClassRep_ρ_apply_of`. No generic Mathlib ingredient was needed (in-repo vocabulary only). The Mathlib form is
  the same colimit of `NumberField.IdeleClassGroup` once the action is there. Lean note for the users of `C`: `Rep.of`
  gives the carrier the `ℤ`-module structure `AddCommGroup.toIntModule`, while `Module.DirectLimit.of` / `map` use
  `Module.DirectLimit.module`; the two agree by unfolding but not reducibly, so a `Module.DirectLimit` lemma does not
  `rw` on a goal about `(ideleClassRep K).ρ σ` — use `ideleClassRep_ρ_apply_of`, or state the step in the
  `Module.DirectLimit` instances and close the goal with `exact`.
- **Discreteness of `C` (gcft-293, sorry-free and axiom-clean).** `SeparableClosure.isDiscrete_ideleClassRep`: every
  element of `C` is `of U x` for some open normal `U` (`Module.DirectLimit.exists_of`), `σ ∈ U` acts trivially on the
  `U`-layer (`SeparableClosure.ideleClassLayerAction_eq_id_of_mem`: `σ` fixes `F_U` pointwise, so `σ|_{F_U} = 1`), so
  the stabiliser — Mathlib's `Representation.stabilizer`, a subgroup — contains the open `U` and is open
  (`Subgroup.isOpen_mono`). No generic Mathlib ingredient was needed (in-repo vocabulary only); the action on `of U x`
  is rewritten only with the pin `ideleClassRep_ρ_apply_of`, as the Lean note above prescribes.
- **Invariants of `C` (gcft-294, sorry-free and axiom-clean).** `SeparableClosure.ideleClassRepInvariantsEquiv :
  C^{G_K} ≃+ C_K` and `ideleClassRepInvariantsEquivFixedField U : C^U ≃+ C_{F_U}` are the inverses of the transition
  maps into the layer of `G_K`, resp. of the open normal core of `U`. The layers embed in `C`: the transition maps are
  injective and form a directed system (`SeparableClosure.ideleClassTransition_injective`,
  `ideleClassTransition_ideleClassTransition`, `directedSystem_ideleClassTransition`, over the fixed-field tower
  lemmas `isScalarTower_fixedField`, `isScalarTower_fixedField_fixedField`, `finiteDimensional_fixedField_of_le` and
  the `IsDirectedOrder` instance `isDirectedOrder_openNormalSubgroup`), so the generic `Module.DirectLimit.of_injective`
  (S63) applies. An invariant element comes from a layer `V`, is fixed there by the restrictions of `G_K` (resp. `U`),
  and comes from `C_K` (resp. `C_{F_U}`) by Galois descent for `F_V / K` (resp. along `F_U ⊆ F_V`:
  `IsGlobalField.IdeleClassGroup.exists_map_eq_of_forall_smul_eq_of_isScalarTower`, from `thm:idele-class-invariants`
  and the base change `IdeleClassGroup.restrictScalars_smul`; the lift of `τ ∈ Gal(F_V/K)` to `G_K` by Mathlib's
  `AlgEquiv.restrictNormalHom_surjective`, the lift of one fixing `F_U` lying in `U` by
  `InfiniteGalois.fixingSubgroup_fixedField`). Apart from S63, in-repo vocabulary only; the three fixed-field tower
  lemmas are field-generic `SeparableClosure` layer facts (no `IsGlobalField`), dependency-change candidates for
  local-cft's `Foundations/Layers.lean` next to `fixedFieldAlgebra` rather than Mathlib ones.
- **The transition map along the identity (gcft-296, sorry-free and axiom-clean).**
  `IsGlobalField.IdeleClassGroup.map_self_apply : IdeleClassGroup.map F F x = x` (for `Algebra.id`): idempotent by
  `IdeleClassGroup.map_comp` for `F ⊆ F ⊆ F`, injective by `IdeleClassGroup.map_injective`. In-repo vocabulary only;
  the companion of `map_comp` in the transition-maps bullet above, with the same Mathlib form. It serves the layer
  bridge's compatibility with restriction (`thm:layer-coeff-iso-inf-res`); the bridge lemmas themselves
  (`SeparableClosure.layerCohH2IdeleClassIso_inf` / `_res` and their squares) are class-formation material over
  CFT_clean's layer stack, not a Mathlib ask.
- **Retires here.** `def:idele-galois-action` (the adèle half retired at gcft-162, the `C_L` half at gcft-163),
  `thm:idele-galois-action-continuous` (retired at gcft-164),
  `thm:idele-invariants` (sorry-free and `\leanok` since gcft-165), `thm:idele-class-invariants` (sorry-free and
  `\leanok` since gcft-167); `def:adele-map`
  (sorry-free since gcft-161); `def:idele-class-ses` (sorry-free since gcft-166);
  `def:local-factor-rep` (sorry-free and `\leanok` since gcft-168); `def:s-idele-rep` (sorry-free and `\leanok` since
  gcft-172); the equivariance half of `thm:s-units-log-lattice` (`sUnitsLogEmbedding_smul`, sorry-free since
  gcft-206; the two infinite-place helpers would move to Mathlib); `thm:local-factor-induced` (sorry-free and
  `\leanok` since gcft-169); `thm:idele-class-S-ses` (sorry-free and `\leanok` since gcft-204);
  `thm:idele-class-base-change` (sorry-free and `\leanok` since gcft-240);
  `thm:idele-class-quotient-invariants` (sorry-free and `\leanok` since gcft-251); `def:idele-class-transition`
  (sorry-free and `\leanok` since gcft-291); `def:idele-class-rep` (the idèle class module of `Kˢᵉᵖ`, sorry-free and
  `\leanok` since gcft-292); `thm:idele-class-rep-discrete` (`C` is discrete, sorry-free and `\leanok` since
  gcft-293); `thm:idele-class-rep-invariants` (`C^U = C_{F_U}`, sorry-free and `\leanok` since gcft-294).
- **Status.** proposed (functoriality half proved at gcft-161 (`def:adele-map`); adèle half of the action proved at
  gcft-162; the generic ingredients PR-ready → `TechDebt.md` **M40** (numbered M38 at the gcft-162 review, 2026-11-23;
  M39 since the gcft-162 worker's merge with `main` @ `01db45a`, where gcft-149 had taken M38; **M40** since the second
  gcft-162 review's merge with `main` @ `e5f6962`, where gcft-124 had taken M39 for S49), import-minimal probes
  run by the worker and re-run by the reviewer (`WithVal.uniformContinuous_congr` over
  `Mathlib.Topology.Algebra.Valued.WithVal`; `adicCompletion.congr` + its four lemmas over
  `Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion`, needing only a `noncomputable`; the two translate lemmas
  over their files; all `[propext, Classical.choice, Quot.sound]`); the `C_L` half proved at gcft-163 (axiom-clean;
  `def:idele-galois-action` is `\leanok`); continuity and stability of `Lˣ` proved at gcft-164 (axiom-clean;
  `thm:idele-galois-action-continuous` is `\leanok`); the idèle class sequence proved at gcft-166 (axiom-clean;
  `def:idele-class-ses` is `\leanok`); the invariants `J_L^G = J_K` proved at gcft-165 (axiom-clean;
  `thm:idele-invariants` is `\leanok`); the local factors coinduced at gcft-169 (axiom-clean;
  `thm:local-factor-induced` is `\leanok`); the `S`-unit sequence proved at gcft-204 (axiom-clean;
  `thm:idele-class-S-ses` is `\leanok`); the invariants `C_L^G = C_K` proved at gcft-167 (axiom-clean;
  `thm:idele-class-invariants` is `\leanok`); base change and the corestriction in degree `0` proved at gcft-240
  (axiom-clean; `thm:idele-class-base-change` is `\leanok`; its two generic lemmas are S58); the invariants under a
  normal subgroup and the equivariance of the transition maps along compatible automorphisms proved at gcft-251
  (axiom-clean, in-repo vocabulary only; `thm:idele-class-quotient-invariants` is `\leanok`); the transition maps
  proved at gcft-291 (axiom-clean; `def:idele-class-transition` is `\leanok`; its generic lemma is S59); the idèle
  class module of `Kˢᵉᵖ` proved at gcft-292 (axiom-clean, in-repo vocabulary only; `def:idele-class-rep` is `\leanok`);
  its discreteness proved at gcft-293 (axiom-clean, in-repo vocabulary only; `thm:idele-class-rep-discrete` is
  `\leanok`); its invariants proved at gcft-294 (axiom-clean; `thm:idele-class-rep-invariants` is `\leanok`; its
  generic lemma is S63))

### S13 — moduli and ray class groups
- **Target.** a new `Mathlib/NumberTheory/NumberField/RayClassGroup.lean` (next to `ClassNumber.lean`).
- **Statement.** `GlobalClassFieldTheory/IdealTheoretic/Modulus.lean`: `NumberField.Modulus K` (nonzero
  `𝔪_f : Ideal (𝓞 K)` and a finite set of real places; needs only `[Field K]`), `Modulus.idealsCoprime`
  (`I^𝔪`, as `{I : (FractionalIdeal (𝓞 K)⁰ K)ˣ | ∀ v, v.asIdeal ∣ 𝔪_f → FractionalIdeal.count K v I = 0}`),
  `Modulus.raySubgroup` (`K_{𝔪,1} ≤ Kˣ`: `a = b / c`, `(c) + 𝔪_f = ⊤`, `b − c ∈ 𝔪_f`, `0 < σ_v a` at `v ∈ 𝔪_∞`),
  `Modulus.mem_idealsCoprime`, `Modulus.mem_raySubgroup`, `Modulus.map_raySubgroup_le_idealsCoprime` (`P_{𝔪,1} ≤ I^𝔪`),
  `NumberField.RayClassGroup 𝔪 := I^𝔪 / P_{𝔪,1}` with its `CommGroup` instance — all **sorry-free and axiom-clean since
  gcft-331 (2026-11-21)**, so this part is PR-shaped as it stands. *(gcft-332, 2026-11-22.)* The rest of the file is now
  sorry-free and axiom-clean too: `Modulus.mem_idealsCoprime_iff_isCoprime` (an integral ideal lies in `I^𝔪` iff it is
  prime to `𝔪_f`), the class map `RayClassGroup.mk : I^𝔪 →* Cl_𝔪` with `mk_surjective`, `mk_eq_mk_iff` (same class iff
  the ideals differ by `(a)`, `a ∈ K_{𝔪,1}`) and `mk_eq_one_iff`, `RayClassGroup.toClassGroup : Cl_𝔪 →* Cl(𝓞 K)` with
  `toClassGroup_mk`, `RayClassGroup.toClassGroup_surjective` (from Mathlib's `ClassGroup.exists_mk0_eq_and_isCoprime`) and
  `RayClassGroup.finite` (the kernel injects into `𝓞 K ⧸ 𝔪_f × ({real places} → Prop)`; it uses
  `IsDedekindDomain.exists_div_eq_of_count_nonneg`, see S17). Only Mathlib imports; for the PR the general Dedekind
  lemmas of S17 go to `Factorization.lean` first.
- **Not already in Mathlib.** grep `RayClassGroup`, `rayClass`, `Modulus` in `NumberTheory/`: none (only `ClassGroup`);
  re-checked at `6c9a0a07` (gcft-331 review).
- **Retires here.** `def:modulus`, `def:ray-class-group` (now proved here — would become a `\leanok` reuse), `thm:ray-class-group-finite`.
- **Status.** proposed (definitions proved at gcft-331; finiteness and surjectivity onto the class group proved at
  gcft-332 — the whole file is sorry-free and PR-shaped; `TechDebt.md` **M11** since the gcft-332 review, sequenced after
  M10 = S17)

### S14 — places at infinity of a function field
- **Target.** `Mathlib/NumberTheory/FunctionField.lean`.
- **Statement.** scaffold `GlobalClassFieldTheory/Foundations/Place.lean`: `FunctionField.ringOfIntegersAtInfinity Fq K`
  (the integral closure of the valuation ring of `RatFunc.inftyValuation`), its `IsDedekindDomain`/`IsFractionRing`
  instances, `FunctionField.InfinitePlace Fq K`, and `FunctionField.finitePlaceEquiv` (all places = the height-one
  primes of `ringOfIntegers Fq K` ⊕ the places over `∞`).
- **Not already in Mathlib.** `RatFunc.inftyValuation` (`FieldTheory/RatFunc/Valuation.lean`) and the Ostrowski
  classification (`NumberTheory/RatFunc/Ostrowski.lean`) exist; nothing for finite extensions of `𝔽_q(t)` at `∞`
  (grep `ringOfIntegersAtInfinity`, `inftyValuation` in `FunctionField.lean`: none).
- **Retires here.** `def:ff-infinite-places`, `thm:ff-places-partition`.
- **Status.** proposed. *Progress (2026-11-21, review of `gcft-108-ff-infinite-places`):* the definition half is now
  sorry-free and axiom-clean in this repo — `ringOfIntegersAtInfinity`, `instIsDedekindDomain :=
  integralClosure.isDedekindDomain (inftyValuation Fq).valuationSubring (RatFunc Fq) K`, `instIsFractionRing :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc Fq) K`, `InfinitePlace` — four declarations in exactly
  the pattern of Mathlib's `FunctionField.ringOfIntegers` (same file, same three instances over `F[X]`), with every
  fact about `𝒪_∞` itself instance-found at `6c9a0a07`. Graduated to `TechDebt.md` Part IV **M4** (target, statement,
  probe evidence there); `thm:ff-places-partition` (`FunctionField.finitePlaceEquiv`, still sorried, task gcft-109)
  remains the open half of this entry. *Progress (2026-11-22, task `gcft-109-ff-places-partition`):* the partition half
  is sorry-free and axiom-clean: `FunctionField.finitePlaceEquiv` (`Equiv.ofBijective` of `toFinitePlace` on both
  summands, with `finitePlaceEquiv_inl`/`_inr`) and five lemmas — `algebraMap_ringOfIntegers_mem_of_X_mem` (a valuation
  subring containing `t` contains `ringOfIntegers Fq K`), `comap_eq_valuationSubring_inftyValuation` (one not
  containing `t` restricts to `𝒪_∞` on `𝔽_q(t)`), `algebraMap_ringOfIntegersAtInfinity_mem_of_X_notMem`,
  `algebraMap_X_mem_toFinitePlace`, `algebraMap_X_notMem_toFinitePlace`. Mathlib supplies every valuation-theoretic
  input: `FiniteField`'s `Valuation.IsTrivialOn` instance (`FieldTheory/Finite/Valuation`),
  `Polynomial.valuation_le_one_of_valuation_X_le_one`, the infinite half of Ostrowski
  (`RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X`, `NumberTheory/RatFunc/Ostrowski`) and
  `ValuationSubring.eq_of_le_of_ne_top`; the Dedekind-domain step is S19's converse lemma. For a Mathlib PR the
  equivalence would be restated with `{A : ValuationSubring K // IsDiscreteValuationRing A}` in place of this repo's
  `IsGlobalField.FinitePlace K` (definitionally the same type) and `valuationSubringAtPrime` in place of `toFinitePlace`.
  *Reviewer (gcft-109 review, 2026-11-22):* graduated to `TechDebt.md` Part IV **M16** (numbered M14 at that review; M16
  since the gcft-109 worker's merge with `main` @ `fad94cd`, which had meanwhile taken M14 and M15 for gcft-221 and
  gcft-152; M13 is gcft-110's; target `NumberTheory/FunctionField.lean` after M4; the eight statements written out in
  Mathlib vocabulary there, with the import list and the `[Finite F]` necessity argument); the two general lemmas it
  needs (`ValuationSubring.mem_of_isIntegral`, `exists_valuationSubringAtPrime_eq`) are M8 part (c). Kernel closure of
  all twelve gcft-109 names re-walked at review: Mathlib-only (0 `CFT.*`, 0 `LocalClassFieldTheory.*`).
  *Reviewer (gcft-109 second review, 2026-11-22; verdict approve):* M16 confirmed; on the merged tree `thm:ff-places-partition`
  is `\leanok` with its eight names, `Foundations/Place.lean` is sorry-free, and the Dedekind input is one declaration
  (S23 / M13 (a)) plus `mem_of_isIntegral` (S19 / M8 (c₁)); the revision round added the projection lemma
  `HeightOneSpectrum.coe_toFinitePlace` (`rfl`, `def:finite-place-intrinsic`), a project wrapper's lemma that stays here.


### S15 — `K⟮α⟯ = ⊥ ↔ a ∈ Kˣⁿ` for `αⁿ = a` (triviality half of the Kummer criterion)
- **Target.** `Mathlib/FieldTheory/KummerExtension.lean` (next to `…_of_root_adjoin_eq_top`); secondary glue
  `v.valuationSubring.unitGroup = (Units.map v.integer.subtype).range` in `Mathlib/RingTheory/Valuation/ValuationSubring.lean`.
- **Statement.** `IntermediateField.adjoin_simple_eq_bot_iff_mem_range_powMonoidHom {K L : Type*} [Field K] [Field L]
  [Algebra K L] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] {a : Kˣ} {α : L} (ha : α ^ n = algebraMap K L a) :
  K⟮α⟯ = ⊥ ↔ a ∈ (powMonoidHom n : Kˣ →* Kˣ).range` — proved, axiom-clean, in the local-cft proposal
  `upstream/local-cft/0002-kummer-unramified-criterion/` (`LocalClassFieldTheory/Unramified/Kummer.lean`); the glue
  `Valuation.valuationSubring_unitGroup_eq_range` is proved in that proposal's adoption diff.
- **Not already in Mathlib.** `6c9a0a07`: no `adjoin`/`⊥`/`powMonoidHom` statement about `K⟮α⟯` in `KummerExtension.lean`
  (only `adjoin_root_eq_top_of_isSplittingField`, `exists_root_adjoin_eq_top_of_isCyclic`, the `…_of_root_adjoin_eq_top`
  family); no `unitGroup`↔`integerˣ` equality in `RingTheory/Valuation/` (only `unitGroupMulEquiv`, `mem_unitGroup_iff`).
- **Retires here.** `LocalField.finrank_kummer_eq_one_iff` (`thm:kummer-unramified-criterion`, proved from it at the
  pin bump) and the adoption helper `Valuation.valuationSubring_unitGroup_eq_range`; graduated to `TechDebt.md` Part IV
  **M5** (target, statement, probe evidence there). Index row: deferred at filing (kept out of the S14 row's
  neighbourhood so the merge with `main`'s gcft-108 edit of that row stayed clean); added at the next sync of this file,
  the gcft-191 second review (2026-11-22).
- **Status.** proposed (2026-11-21, review of `gcft-226-kummer-unramified-criterion-upstream`)

### S16 — `Gal(ℂ/ℝ)` is generated by `conjAe` and has order two *(filed at the gcft-191 review, 2026-11-21; numbered S15 there, renumbered S16 at the merge with `main`, where gcft-226 had taken S15)*
- **Target.** `Mathlib/LinearAlgebra/Complex/Module.lean`, directly after `Complex.real_algHom_eq_id_or_conj` (the
  only input), namespace `Complex`. The file already imports everything needed except possibly
  `Mathlib.GroupTheory.OrderOfElement`/`Mathlib.GroupTheory.SpecificGroups.Cyclic` for `Nat.card_zpowers` and
  `orderOf_eq_prime` (check the import closure at PR time; the lemmas could otherwise sit in
  `Mathlib/Analysis/Complex/Basic.lean` next to `Complex.algEquivReal`-style results).
- **Statement.** Verbatim from `GlobalClassFieldTheory/Archimedean/Basic.lean` (both proved, axiom-clean, 0 warnings):
  `theorem mem_zpowers_conjAe (σ : ℂ ≃ₐ[ℝ] ℂ) : σ ∈ Subgroup.zpowers conjAe` and
  `theorem natCard_algEquivReal : Nat.card (ℂ ≃ₐ[ℝ] ℂ) = 2`. By-products a PR should add in the same file:
  `instance : IsGalois ℝ ℂ := IsGalois.of_card_aut_eq_finrank ℝ ℂ (by rw [natCard_algEquivReal, finrank_real_complex])`
  (`#synth IsGalois ℝ ℂ` fails at `6c9a0a07`) and `instance : IsCyclic (ℂ ≃ₐ[ℝ] ℂ) := ⟨⟨conjAe, mem_zpowers_conjAe⟩⟩`
  — both checked in a `lake env lean` scratch against this repository's module at the review.
- **Not already in Mathlib.** grep `zpowers conjAe`, `card (ℂ ≃ₐ[ℝ] ℂ)`, `card Gal(ℂ/ℝ)`, `IsGalois ℝ ℂ` over
  `Mathlib/` at `6c9a0a07`: none; `real_algHom_eq_id_or_conj` is stated for `ℂ →ₐ[ℝ] ℂ` only, and
  `IsGalois.card_aut_eq_finrank` is unusable without the (missing) `IsGalois ℝ ℂ` instance.
- **Retires here.** `def:arch-units-rep`'s declarations become a `\leanok` reuse (delete the local copies at the
  Mathlib bump that contains them; the three `thm:arch-tate-cohomology` proofs of `gcft-192` are unaffected).
- **Update (gcft-192 worker, 2026-11-22).** `gcft-192` added three more declarations of the same shape to
  `def:arch-units-rep` (proved, axiom-clean, 0 warnings), which the PR should move with the two above:
  `theorem algEquivReal_eq_one_or_conjAe (σ : ℂ ≃ₐ[ℝ] ℂ) : σ = 1 ∨ σ = conjAe` (the `ℂ ≃ₐ[ℝ] ℂ` form of
  `real_algHom_eq_id_or_conj`), `theorem conjAe_ne_one : (conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1`, and the `IsCyclic` by-product
  above as `instance isCyclic_algEquivReal : IsCyclic (ℂ ≃ₐ[ℝ] ℂ)`. grep `conjAe_ne_one`, `eq_one_or_conjAe`,
  `IsCyclic (ℂ` over `Mathlib/` at `6c9a0a07`: none. `IsGalois ℝ ℂ` is still not needed here and not added.
- **Status.** proposed (proofs complete in this repository; a PR is a verbatim move plus the `IsGalois` by-product)

### S17 — `FractionalIdeal.count` of a principal fractional ideal
- **Target.** `Mathlib/RingTheory/DedekindDomain/Factorization.lean`, `namespace FractionalIdeal`, next to `count_coeIdeal`
  (same `variable (K) (v : HeightOneSpectrum R)` block, `[IsDedekindDomain R] [IsFractionRing R K]`).
- **Statement.**
  ```lean
  theorem count_spanSingleton {x : R} (hx : x ≠ 0) :
      count K v (spanSingleton R⁰ (algebraMap R K x)) =
        ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x})).factors : ℤ)
  theorem count_spanSingleton_eq_zero_of_notMem {x : R} (hx : x ∉ v.asIdeal) :
      count K v (spanSingleton R⁰ (algebraMap R K x)) = 0
  ```
  (the first by `coeIdeal_span_singleton` + `count_coeIdeal`; the second from it by
  `Associates.count_ne_zero_iff_dvd` + `Ideal.span_singleton_le_iff_mem`, exactly the inline `key` of
  `Modulus.map_raySubgroup_le_idealsCoprime`.)
- **Not already in Mathlib.** `grep -rn "count.*spanSingleton\|spanSingleton.*count" Mathlib/` at `6c9a0a07`: nothing; the
  `count_*` API of `Factorization.lean` stops at `count_coeIdeal`/`count_coeIdeal_nonneg`/`count_mono` (gcft-331 review).
- **Retires here.** The 15-line inline `key`/`hne` block of `Modulus.map_raySubgroup_le_idealsCoprime`; the same fact is
  needed again in gcft-332 (`RayClassGroup.toClassGroup_surjective`: every class contains an ideal prime to `𝔪_f`) and in
  `thm:idele-class-ray-class` (the valuation of `(a)` at `𝔭 ∣ 𝔪_f` against `U_v^{(n_v)}`).
- **Drafted (gcft-332, sorry-free and axiom-clean, `GlobalClassFieldTheory/IdealTheoretic/Modulus.lean`).** In the
  general `[IsDedekindDomain R] [IsFractionRing R K]` setting of `Factorization.lean`:
  ```lean
  theorem FractionalIdeal.count_coeIdeal_eq_zero_iff {J : Ideal R} (hJ : J ≠ 0) :
      count K v (J : FractionalIdeal R⁰ K) = 0 ↔ ¬v.asIdeal ∣ J
  theorem FractionalIdeal.count_spanSingleton_algebraMap_eq_zero_iff {x : R} (hx : x ≠ 0) :
      count K v (spanSingleton R⁰ (algebraMap R K x)) = 0 ↔ x ∉ v.asIdeal
  theorem FractionalIdeal.count_spanSingleton_algebraMap_eq_zero_of_notMem {x : R} (hx : x ∉ v.asIdeal) :
      count K v (spanSingleton R⁰ (algebraMap R K x)) = 0
  ```
  (the Associates formula `count_spanSingleton` proposed above was not needed: `count_coeIdeal_eq_zero_iff` and the iff
  cover every use), and two companions for the same file, also needed by gcft-332:
  ```lean
  theorem IsDedekindDomain.isCoprime_iff_forall_not_dvd {I J : Ideal R} (hI : I ≠ ⊥) :
      IsCoprime J I ↔ ∀ v : HeightOneSpectrum R, v.asIdeal ∣ I → ¬v.asIdeal ∣ J
  theorem IsDedekindDomain.exists_div_eq_of_count_nonneg {I : Ideal R} (hI : I ≠ ⊥) {x : K}
      (hx : ∀ v : HeightOneSpectrum R, v.asIdeal ∣ I → 0 ≤ count K v (spanSingleton R⁰ x)) :
      ∃ y c : R, c ≠ 0 ∧ c - 1 ∈ I ∧ algebraMap R K y / algebraMap R K c = x
  ```
  (clearing denominators prime to `I`: the CRT witness the gcft-331 review asked to be stated, also wanted by
  `thm:idele-class-ray-class`). The inline `key` block of `Modulus.map_raySubgroup_le_idealsCoprime` is retired (it
  now calls `count_spanSingleton_algebraMap_eq_zero_of_notMem`). Not in Mathlib: `grep -rn` of all five names at
  `6c9a0a07` finds nothing; `ClassGroup.exists_mk0_eq_and_isCoprime` (same file) is the closest relative.
- **Status.** proposed (drafted at gcft-332; `TechDebt.md` **M10** since the gcft-332 review — PR-ready, the first of the
  two ray-class PRs). *Numbering:* S15 at the gcft-331 review (ledger commit `a43cced`); S16 at the gcft-331 worker's
  merge with `main`, which had meanwhile taken S15 (gcft-226, the Kummer triviality criterion above); **S17** since the
  reviewer's sync at the gcft-331 second review (2026-11-22), `main` having meanwhile taken S16 (gcft-191, `Gal(ℂ/ℝ)`
  above). The section moved from after S13 to the end of the file. The gcft-331 Part II notes and Part III entries of
  `TechDebt.md`, kept verbatim, still say S15 / S16.

### S18 — units of a restricted product: `RestrictedProduct.unitsEquiv` is a homeomorphism *(filed by the gcft-119 worker, 2026-11-22)*
- **Target.** `Mathlib/Topology/Algebra/RestrictedProduct/TopologicalSpace.lean`, a new section after `section cofinite`
  (it needs the topology of that file and the algebraic `RestrictedProduct.unitsEquiv` of
  `Mathlib/Topology/Algebra/RestrictedProduct/Units.lean`, which imports only `Basic.lean`; so either one of the two
  files imports the other, or a new file imports both). Namespace `RestrictedProduct`.
- **Statement.** Verbatim from `GlobalClassFieldTheory/Foundations/AdeleRing.lean` (both proved, axiom-clean, 0 warnings;
  there declared as `_root_.RestrictedProduct.*` directly above their user):
  ```lean
  theorem continuous_unitsEquiv {ι : Type*} {R : ι → Type*} [∀ i, Monoid (R i)] [∀ i, TopologicalSpace (R i)]
      {S : ι → Type*} [∀ i, SetLike (S i) (R i)] [∀ i, SubmonoidClass (S i) (R i)] {B : ∀ i, S i}
      (hB : ∀ i, IsOpen (B i : Set (R i))) :
      Continuous (RestrictedProduct.unitsEquiv R (B := B) (𝓕 := Filter.cofinite))
  theorem continuous_unitsEquiv_symm {…} {𝓕 : Filter ι} :   -- same variables, no openness, any filter
      Continuous (RestrictedProduct.unitsEquiv R (B := B) (𝓕 := 𝓕)).symm
  ```
  The forward proof is local: near a unit `u`, the units `w` with `w i, w⁻¹ i ∈ B i` on the cofinite set where
  `u i ∈ (B i)ˣ` form an open set (`isOpen_forall_imp_mem`), on which `unitsEquiv` factors through
  `inclusion` from the `𝓟 T`-restricted product (`continuous_rng_of_principal`). The inverse is `Units.continuous_iff`
  plus `mapAlong_continuous` for `Units.val` and `u ↦ ↑u⁻¹`. A PR should also add the bundled
  `Πʳ i, [R i, B i]ˣ ≃ₜ* Πʳ i, [(R i)ˣ, (Submonoid.ofClass (B i)).units]` under `[Fact (∀ i, IsOpen (B i : Set (R i)))]`
  (the instance form Mathlib's `isTopologicalGroup` already uses). That is exactly the shape of
  `IsGlobalField.IdeleGroup.homeomorphRestrictedProduct` here.
- **Not already in Mathlib.** At `6c9a0a07`, grep `unitsEquiv` / `Units` over `Mathlib/Topology/Algebra/RestrictedProduct/`
  finds only the algebraic `≃*` in `Units.lean`. `RestrictedProduct` appears outside that directory only in
  `RingTheory/DedekindDomain/FiniteAdeleRing.lean` (algebraic: `unitsEquiv_finite_valued_eq_one`). No `≃ₜ*` has a
  restricted product on either side (grep `≃ₜ\*.*Πʳ`, `Πʳ.*≃ₜ\*`: none).
- **Retires here.** `IsGlobalField.IdeleGroup.homeomorphRestrictedProduct` (`thm:idele-topology` half (a)) becomes a
  one-line specialisation of the bundled Mathlib equivalence, and the two local lemmas are deleted at the Mathlib bump
  that contains them. In Mathlib itself the lemmas apply at once to `FiniteAdeleRing R K` (a `RestrictedProduct` over
  `HeightOneSpectrum R` with respect to the open `adicCompletionIntegers`): they identify the finite idèles
  `(FiniteAdeleRing R K)ˣ` with the restricted product of the `K_vˣ` with respect to the `𝒪_vˣ`, as topological groups.
- **Status.** proposed (proofs complete in this repository; a PR is a verbatim move plus the bundled equivalence).
  Graduated to `TechDebt.md` **M7** at the gcft-119 review (2026-11-22; reviewer re-ran the probe at `6c9a0a07`: nothing
  topological about `unitsEquiv` in Mathlib, no `≃ₜ*` with a `Πʳ` side anywhere — S18 stands).

### S19 — equivalent normalised valuations are equal; the completion at `v` is the completion at `R_v`
*(Filed as S15 on the gcft-106 branch on 2026-11-21; renumbered S16 at the task's second review on 2026-11-22 because
`main` had meanwhile taken S15 for gcft-226's `K⟮α⟯ = ⊥ ↔ a ∈ Kˣⁿ` entry. The gcft-106 task file's `notes:` still say
"S15"; they mean this entry.)*
- **Target.** `Mathlib/RingTheory/Valuation/Discrete/Basic.lean` (next to `IsRankOneDiscrete.of_isEquiv`) for the
  valuation lemma; `Mathlib/RingTheory/Valuation/Discrete/IsDiscreteValuationRing.lean` /
  `Mathlib/RingTheory/DedekindDomain/AdicValuation/Completion.lean` for the comparison.
- **Statement.** `theorem Valuation.IsEquiv.eq_of_surjective {F : Type*} [Field F] {v w : Valuation F ℤᵐ⁰}
  (h : v.IsEquiv w) (hv : Function.Surjective v) (hw : Function.Surjective w) : v = w`; and, for `v` a height-one
  prime of a Dedekind domain `R` with fraction field `K` and `A := v.valuationSubringAtPrime K` (a DVR):
  `(IsDiscreteValuationRing.maximalIdeal A).valuation K = v.valuation K`, plus the continuous `K`-algebra isomorphism
  `v.adicCompletion K ≃A[K] (IsDiscreteValuationRing.maximalIdeal A).adicCompletion K` (completion of the identity of
  `K` along `Valuation.IsEquiv.uniformEquiv`), unique, valuation-preserving, carrying integers onto integers.
- **Not already in Mathlib.** `#check Valuation.IsEquiv.eq_of_surjective` fails against `import Mathlib` at `6c9a0a07`;
  Mathlib has only `IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv` (equivalence, not equality),
  `Valuation.IsEquiv.uniformEquiv` (on `WithVal`) and `Valuation.IsEquiv.valuedCompletion_le_one_iff`; no
  `adicCompletion` comparison along localisation (grep `adicCompletion` in `Valuation/Discrete/`: none).
- **Retires here.** Proved in `GlobalClassFieldTheory/Foundations/Place.lean` (task `gcft-106`):
  `Valuation.IsEquiv.eq_of_surjective`, `HeightOneSpectrum.valuation_toHeightOneSpectrum_toFinitePlace`,
  `HeightOneSpectrum.adicCompletionRingEquiv` and its pins (`eq_adicCompletionRingEquiv`,
  `valued_adicCompletionRingEquiv_apply`, `adicCompletionRingEquiv_mem_integers_iff`, …) — node
  `thm:height-one-to-finite-place`. Upstreamed, the general lemma and the comparison would move to Mathlib and the
  `toFinitePlace`-indexed declarations here would become thin wrappers.
- **Status.** proposed. *Review of `gcft-106-height-one-to-finite-place` (2026-11-21):* the probe above re-run by the
  reviewer at `6c9a0a07` (no `IsEquiv → =` lemma for `ℤᵐ⁰`-valued valuations — Mathlib has `IsEquiv.orderMonoidIso₀`
  between value groups and nothing about the automorphism of `ℤᵐ⁰` being trivial; no `adicCompletion` under
  `Valuation/Discrete/`); all nine declarations axiom-clean. Graduated to `TechDebt.md` Part IV **M6** (written as
  M5 at that review, renumbered with this entry) with the comparison restated in Mathlib vocabulary
  (`IsDiscreteValuationRing.maximalIdeal (v.valuationSubringAtPrime K)`, which is what
  `(toFinitePlace K v).toHeightOneSpectrum` is definitionally). *Second review (2026-11-22, merge commit `f840104`):*
  statement unchanged; all nine declarations re-checked axiom-clean on the merged tree.
  *Numbering:* S15 at the first gcft-106 review (2026-11-21); S16 at its second review (2026-11-22, `main` having taken
  S15 for gcft-226); **S19** since the gcft-106 worker's second merge with `main` (2026-11-22, `main` @ `27c1400`), which
  had meanwhile taken S16 (gcft-191, `Gal(ℂ/ℝ)`), S17 (gcft-331, `FractionalIdeal.count`) and S18 (gcft-119, units of a
  restricted product), all above. The section is otherwise byte-identical to the branch's (`e4466cf`). Its Part IV
  entry is likewise **M8** (`main`'s M6 and M7 are gcft-143's and gcft-119's). The gcft-106 task file's `notes:` and
  its Part II notes and Part III entries in `TechDebt.md`, kept verbatim, still say S15/S16 and M5/M6; they mean S19
  and M8.
  *Converse (2026-11-22, task `gcft-109-ff-places-partition`):* two Mathlib-shaped lemmas joined the node, sorry-free
  and axiom-clean. (i) `theorem ValuationSubring.mem_of_isIntegral {F S : Type*} [Field F] [CommRing S] [Algebra S F]
  (A : ValuationSubring F) (hS : ∀ s : S, algebraMap S F s ∈ A) {x : F} (hx : IsIntegral S x) : x ∈ A` — target
  `Mathlib/RingTheory/Valuation/LocalSubring.lean`, next to the `IsIntegrallyClosed V` instance it uses. (ii) `theorem
  IsDedekindDomain.HeightOneSpectrum.exists_valuationSubringAtPrime_eq {A : ValuationSubring K} (hA : A ≠ ⊤)
  (hR : ∀ r : R, algebraMap R K r ∈ A) : ∃ v : HeightOneSpectrum R, v.valuationSubringAtPrime K = A` — target
  `Mathlib/RingTheory/DedekindDomain/AdicValuation/Valuation.lean`, next to `valuationSubringAtPrime_eq_valuationSubring`
  (proof: `𝔪_A ∩ R` is a nonzero prime, `R_v ≤ A`, then `ValuationSubring.eq_of_le_of_ne_top`). Probe: `#check` of
  both names fails against `import Mathlib` at `6c9a0a07`; the closest Mathlib results are
  `Valuation.Integers.mem_of_integral` (integrality over the valuation's own integers only) and
  `LocalSubring.mem_of_isMax_of_isIntegral` (integrality over the maximal local subring itself). The repo-side wrappers
  `HeightOneSpectrum.exists_toFinitePlace_eq` and `HeightOneSpectrum.algebraMap_mem_toFinitePlace` would stay here.
  *Reviewer (gcft-109 review, 2026-11-22):* recorded as `TechDebt.md` M8 **part (c)** with the proofs' shape; the probe was
  re-run (`grep -rn mem_of_isIntegral Mathlib/` → only `LocalSubring.mem_of_isMax_of_isIntegral`; no `exists_valuationSubringAtPrime*`).
  *Reviewer (gcft-109 second review, 2026-11-22) — reconciled with S23:* lemma (ii) here and S23's Dedekind lemma are the
  same declaration, written independently by gcft-109 and gcft-110; after the gcft-109 worker's merge of `main` @ `fad94cd`
  exactly one `IsDedekindDomain.HeightOneSpectrum.exists_valuationSubringAtPrime_eq` exists (implicit `K`, gcft-109's proof,
  anchored to and listed by `thm:height-one-to-finite-place` only). **S23 / `TechDebt.md` M13 (a) is its canonical entry;**
  this converse paragraph keeps lemma (i) `ValuationSubring.mem_of_isIntegral` (`TechDebt.md` M8 (c₁)) and points to S23 for
  (ii). The `thm:height-one-to-finite-place` node this entry tracks now also lists `algebraMap_mem_toFinitePlace` and
  `exists_toFinitePlace_eq` (project wrappers, stay here). PR order: S23 (a) and S19 (i) → S14 definition half (M4) → S14
  partition half (M16).

Entry S20 was added 2026-11-21 by `gcft-141-place-action` (as S15; renumbered S16 at its first merge with `main`, where
gcft-226 had taken S15, and S20 at its second, where gcft-191, gcft-331, gcft-119 and gcft-106 had taken S16–S19),
which built (sorry-free) the Mathlib-shaped lemmas it needed under `ValuationSubring`;
probed by name against the pinned Mathlib `6c9a0a07` + CFT_clean + local-cft in a `lake env lean` scratch (none
exists).

### S20 — restriction and Galois translates of discrete valuation subrings
- **Target.** `Mathlib/RingTheory/Valuation/Discrete/IsDiscreteValuationRing.lean` (next to
  `ValuationSubring.isRankOneDiscrete_valuation`) for the first three; the `PointwiseActions` section of
  `Mathlib/RingTheory/Valuation/ValuationSubring.lean` (plus the former file) for the last two.
- **Statement.** `GlobalClassFieldTheory/Galois/PlacesOver.lean`, all proved (no sorry), for fields `K`, `L`:
  `ValuationSubring.ne_top_of_isDiscreteValuationRing (A : ValuationSubring L) [IsDiscreteValuationRing A] : A ≠ ⊤`;
  `ValuationSubring.isDiscreteValuationRing_comap (A : ValuationSubring L) [IsDiscreteValuationRing A] {f : K →+* L}
  (hf : A.comap f ≠ ⊤) : IsDiscreteValuationRing (A.comap f)` (the value group of `A.valuation.comap f` is a subgroup
  of the cyclic value group of `A`, nontrivial by `hf`; then `Valuation.valuationSubring_isDiscreteValuationRing`);
  `ValuationSubring.comap_algebraMap_ne_top [Algebra K L] [Algebra.IsAlgebraic K L] {A : ValuationSubring L}
  (hA : A ≠ ⊤) : A.comap (algebraMap K L) ≠ ⊤` (via `Subalgebra.inv_mem_of_algebraic`);
  `ValuationSubring.pointwise_smul_eq_comap (g : G) (A : ValuationSubring L) :
  g • A = A.comap (MulSemiringAction.toRingHom G L g⁻¹)` (the analogue of `Ideal.pointwise_smul_eq_comap`);
  `ValuationSubring.isDiscreteValuationRing_pointwise_smul (g : G) (A : ValuationSubring L)
  [IsDiscreteValuationRing A] : IsDiscreteValuationRing (g • A : ValuationSubring L)`.
- **Not already in Mathlib.** Mathlib has `Valuation.valuationSubring_isDiscreteValuationRing` (cyclic nontrivial
  value group ⇒ DVR), `ValuationSubring.isRankOneDiscrete_valuation` (DVR ⇒ rank-one discrete), `ValuationSubring.comap`
  and `ValuationSubring.pointwiseMulAction`, but nothing relating `IsDiscreteValuationRing` to `comap` or to the
  pointwise action (grep: the only `IsDiscreteValuationRing` results under `RingTheory/Valuation/` are the two named
  above and `IsDiscreteValuationRing.equivValuationSubring`). *Reviewer correction (gcft-141 review):* Mathlib DOES have
  a transfer of `IsDiscreteValuationRing` along a ring isomorphism — `RingEquivClass.isDiscreteValuationRing` in
  `Mathlib/RingTheory/DiscreteValuationRing/Basic.lean` — but no ring equivalence `A ≃+* g • A` for subrings to feed it
  (`Mathlib/Algebra/Ring/Subring/Pointwise.lean:133`: "TODO: add `equivSMul` like we have for subgroup"), so the
  `comap` route of `isDiscreteValuationRing_pointwise_smul` is the short one; the five names themselves exist nowhere
  (re-grepped against Mathlib `6c9a0a07`, CFT_clean and local-cft at review).
- **Retires here.** nothing open: these lemmas discharge the DVR proof obligations of `IsGlobalField.FinitePlace.comap`
  and `IsGlobalField.Place.instMulAction` (`def:place-action`); upstreaming them would only move them.
- **Status.** proposed — graduated to `TechDebt.md` Part IV **M9** at the gcft-141 review (statements proved, target
  files fixed; numbered S15 / M4 at that review, renumbered S16 / M7 at the merge with `main`, where gcft-226 had
  taken S15, and gcft-108, gcft-226, gcft-143 had taken M4, M5, M6).
  *Numbering:* **S20 / M9** since the gcft-141 worker's second merge with `main` (2026-11-22, `main` @ `7e450d0`),
  which had meanwhile taken S16 (gcft-191, `Gal(ℂ/ℝ)`), S17 (gcft-331, `FractionalIdeal.count`), S18 (gcft-119,
  units of a restricted product) and S19 (gcft-106, equivalent normalised valuations), all above, and M7 (gcft-119)
  and M8 (gcft-106) in Part IV. The section is otherwise byte-identical to the branch's (`bce315c`). The gcft-141
  task file's `notes:` and its Part II notes and Part III entries in `TechDebt.md`, kept verbatim, still say
  S15/S16 and M4/M7; they mean S20 and M9.

### S21 — a separating transcendental in transcendence degree one over a perfect field *(filed at the gcft-104 review, 2026-11-22; numbered S17 at the ledger commit `7041571`, renumbered S18 at the reviewer's merge with `main` @ `e1955d5`, where gcft-331 had meanwhile taken S17, S20 at the gcft-104 worker's merge with `main` @ `7e450d0`, where gcft-119 and gcft-106 had meanwhile taken S18 and S19, and S21 at the gcft-104 second review's merge with `main` @ `1affa23`, where gcft-141 had meanwhile taken S20)*
- **Target.** `Mathlib/FieldTheory/SeparablyGenerated.lean`, directly after
  `exists_isTranscendenceBasis_and_isSeparable_of_perfectField` (the file's main result and this corollary's only
  non-trivial input). The other inputs are already in that file's import closure at `6c9a0a07` (checked by a scratch whose
  only import is the target: `Algebra.trdeg`, `IsTranscendenceBasis.lift_cardinalMk_eq`,
  `IsTranscendenceBasis.isAlgebraic_field`, `Algebra.finite_of_essFiniteType_of_isAlgebraic`, `Algebra.IsSeparable.isAlgebraic`
  all resolve; `RatFunc.algEquivOfTranscendental` does NOT, which is why the Mathlib shape is the `∃ x` form below and
  not the `RatFunc k ≃ₐ[k] …` form this repository needs).
- **Statement.** In the target's own `variable {k K : Type*} [Field k] [Field K] [Algebra k K]` setting:
  ```lean
  /-- A finitely generated extension of transcendence degree one of a perfect field has a *separating
  transcendental*: an `x` with `K / k(x)` finite separable. -/
  theorem exists_transcendental_and_isSeparable_adjoin_simple_of_perfectField [PerfectField k]
      [Algebra.EssFiniteType k K] (h : Algebra.trdeg k K = 1) :
      ∃ x : K, Transcendental k x ∧ Module.Finite k⟮x⟯ K ∧ Algebra.IsSeparable k⟮x⟯ K
  ```
  Proof: `exists_isTranscendenceBasis_and_isSeparable_of_perfectField` gives `s : Finset K`; `trdeg = 1` (or any
  transcendence basis indexed by `Unit`, via `lift_cardinalMk_eq`) gives `s.card = 1`, so `s = {x}`; `x` is transcendental
  as a member of a transcendence basis; `K / k⟮x⟯` is separable hence algebraic, and essentially of finite type
  (`EssFiniteType.of_comp`), hence finite. (Stichtenoth, *Algebraic Function Fields and Codes*, Prop. 3.10.2; the
  classical "separating element" of a function field.)
- **Not already in Mathlib.** `grep -n "separating\|trdeg\|Transcendental k" Mathlib/FieldTheory/SeparablyGenerated.lean`
  at `6c9a0a07`: the file ends with the general `Finset`-valued statement and has no singleton / `trdeg = 1` corollary;
  `Mathlib/FieldTheory/FinTrdeg.lean` has `exists_finset_isTranscendenceBasis` only; no `separating` lemma anywhere under
  `Mathlib/FieldTheory` or `Mathlib/RingTheory`.
- **Retires here.** Nothing sorried. `IsGlobalField.exists_isSeparable_functionField`
  (`GlobalClassFieldTheory/Foundations/GlobalField.lean`, proved and axiom-clean at gcft-104) would shrink from a 45-line
  proof to the `𝔽_p(t) ≃ 𝔽_p(x)` transport: its lines 128–153 are this corollary specialised to `k = 𝔽_p`, with
  `trdeg = 1` pinned by exhibiting the second basis `{t}` (`IsTranscendenceBasis.polynomial Unit`).
- **Status.** proposed (low priority — a convenience corollary of ~20 lines over existing API; the in-repo proof is a
  working draft of it). *Numbering:* S17 at the gcft-104 review (ledger commit `7041571`); S18 at the reviewer's
  merge with `main` @ `e1955d5` (gcft-331 had taken S17); S20 at the gcft-104 worker's merge with `main` @
  `7e450d0` (2026-11-22), which had meanwhile taken S18 (gcft-119, units of a restricted product) and S19 (gcft-106,
  equivalent normalised valuations), both above. The section is otherwise byte-identical to the branch's (`6fefbde`).
  The gcft-104 Part II note and Part III entries of `TechDebt.md`, kept verbatim, say S18 (and S17) or S20; they mean **S21** — renumbered once more at the gcft-104 second review's merge with `main` @ `1affa23` (2026-11-22), where gcft-141 had taken S20 (restriction and Galois translates of discrete valuation subrings, above).

### S22 — `IsGalois ℝ ℂ`, and the invariant units of a Galois extension *(filed at the gcft-192 review, 2026-11-22)*
- **Target.** (a) `Mathlib/RingTheory/Complex.lean`, next to `Algebra.norm_complex_apply` (add the import
  `Mathlib/FieldTheory/Galois/Basic` for `IsGalois.of_card_aut_eq_finrank`); (b)
  `Mathlib/RepresentationTheory/Homological/GroupCohomology/Hilbert90.lean`, next to `groupCohomology.norm_ofAlgebraAutOnUnits_eq`.
- **Statement.** (a) `instance : IsGalois ℝ ℂ := IsGalois.of_card_aut_eq_finrank (by rw [Complex.natCard_algEquivReal,
  Complex.finrank_real_complex])` (with S16's `natCard_algEquivReal`; or directly from `Complex.real_algHom_eq_id_or_conj`).
  (b) In the file's `variable {K L : Type*} [Field K] [Field L] [Algebra K L]` setting (no finiteness, no `IsGalois` needed):
  ```lean
  theorem mem_invariants_ofAlgebraAutOnUnits_iff (H : Subgroup (L ≃ₐ[K] L)) (x : Additive Lˣ) :
      x ∈ ((Rep.ofAlgebraAutOnUnits K L).ρ.comp H.subtype).invariants ↔
        ((Additive.toMul x : Lˣ) : L) ∈ IntermediateField.fixedField H
  ```
  — verbatim local-cft's `IsGalois.mem_unitsInvariants_iff` (`LocalClassFieldTheory/GroupCohomology/Galois.lean`, proved,
  listed in local-cft's `UPSTREAM.md`); the `H = ⊤` form plus `IsGalois.fixedField_top` is `(Lˣ)^{Gal(L/K)} = Kˣ`.
- **Not already in Mathlib.** `#synth IsGalois ℝ ℂ` fails at `6c9a0a07` (reviewer probe, scratch importing
  `GlobalClassFieldTheory.Archimedean.Basic`); `grep -rn "IsGalois ℝ ℂ" Mathlib/`: none (S16 recorded the same gap);
  `grep -n invariants Mathlib/RepresentationTheory/Homological/GroupCohomology/Hilbert90.lean`: none — the file has the
  norm identity `norm_ofAlgebraAutOnUnits_eq` (under `[IsGalois K L]`) but nothing on the invariants; local-cft's lemma is
  the only formal source.
- **Retires here.** Nothing sorried. `Complex.mem_invariants_ofAlgebraAutOnUnits_iff` (`(ℂˣ)^G = ℝˣ`, stated as `im = 0`)
  becomes (b) at `H = ⊤` + `fixedField_top` + `Complex.conj_eq_iff_im`; `Complex.coe_toMul_norm_ofAlgebraAutOnUnits`
  (`N_G z = normSq z`, currently through `Representation.norm_ofMulDistribMulAction_eq` and the two-element product because
  `IsGalois ℝ ℂ` is unavailable) becomes `norm_ofAlgebraAutOnUnits_eq` + `Algebra.norm_complex_apply`. The same two facts
  are the opening moves of `thm:arch-herbrand` (`gcft-195`) and `thm:arch-norm-index` (`gcft-196`), and (a) also unlocks
  `IsGalois.card_aut_eq_finrank` and `Algebra.norm_eq_prod_automorphisms` for `ℂ/ℝ` there.
- **Status.** proposed (both halves have proofs: (a) one line over S16, (b) local-cft's; one PR with S16 is natural).

### S23 — valuation subrings containing a Dedekind domain are localisations at height-one primes *(filed by the gcft-110 worker, 2026-11-22; numbered S20 on the branch, renumbered S23 at the worker's merge with `main` @ `95aa623`, where gcft-141, gcft-104 and gcft-192 had meanwhile taken S20–S22)*
- **Target.** `Mathlib/RingTheory/DedekindDomain/AdicValuation/Valuation.lean`, next to
  `valuationSubringAtPrime_eq_valuationSubring`, for the Dedekind lemma; `Mathlib/NumberTheory/NumberField/Basic.lean`
  (or `Mathlib/RingTheory/Valuation/LocalSubring.lean`, which provides the `IsIntegrallyClosed A` instance it uses) for
  the ring-of-integers lemma.
- **Statement.** `theorem IsDedekindDomain.HeightOneSpectrum.exists_valuationSubringAtPrime_eq {R : Type*} [CommRing R]
  [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] {A : ValuationSubring K} (hA : A ≠ ⊤)
  (hR : ∀ r : R, algebraMap R K r ∈ A) : ∃ v : HeightOneSpectrum R, valuationSubringAtPrime K v = A` (the prime is
  `v = 𝔪_A ∩ R`), and `theorem NumberField.RingOfIntegers.algebraMap_mem_valuationSubring {K : Type*} [Field K]
  (A : ValuationSubring K) (x : 𝓞 K) : algebraMap (𝓞 K) K x ∈ A`. With Mathlib's
  `valuationSubring_valuation_injective` they classify the valuation subrings `≠ K` of a number field:
  `HeightOneSpectrum (𝓞 K) ≃ {A : ValuationSubring K // A ≠ ⊤}` (non-archimedean Ostrowski in valuation-subring form).
- **Not already in Mathlib.** grep at `6c9a0a07`: `valuationSubringAtPrime` occurs only in
  `DedekindDomain/AdicValuation/Valuation.lean` (definition, `_toSubring`, `_le_valuation`, `_eq_valuationSubring`,
  instances); no statement concludes `∃ v : HeightOneSpectrum R, …` about a valuation subring (the only `∃ v :
  HeightOneSpectrum` hits are the definition of `NumberField.FinitePlace`, which is the image *by definition*); no
  `ValuationSubring K` occurs under `NumberTheory/`. The nearest results go the other way or are ingredients:
  `ValuationSubring.primeSpectrumEquiv` (the overrings of a valuation ring are its localisations),
  `ValuationSubring.eq_of_le_of_ne_top` (used here), `LocalSubring.mem_of_isMax_of_isIntegral` (behind the
  `IsIntegrallyClosed A` instance used here).
- **Retires here.** Proved in `GlobalClassFieldTheory/Foundations/Place.lean` (task gcft-110), node `thm:nf-places`:
  `HeightOneSpectrum.exists_valuationSubringAtPrime_eq`, its `FinitePlace` form `HeightOneSpectrum.exists_toFinitePlace_eq`
  (a project wrapper, stays here), `RingOfIntegers.algebraMap_mem_valuationSubring`, and through them
  `NumberField.finitePlaceEquiv` (sorry-free since gcft-110). Both `HeightOneSpectrum` lemmas are stated for any
  Dedekind `R`, so that `thm:ff-places-partition` (gcft-109: a place containing `ringOfIntegers` resp.
  `ringOfIntegersAtInfinity`, via `exists_toFinitePlace_eq`) and `thm:global-valuation-subring-dvr` (gcft-114: a
  valuation subring `≠ K` of a number field is some `(𝓞 K)_v`, hence a DVR, via `exists_valuationSubringAtPrime_eq`)
  can reuse them. The inline "a DVR valuation subring is not `K`" step of `exists_toFinitePlace_eq` is S20's
  `ValuationSubring.ne_top_of_isDiscreteValuationRing` (gcft-141, proved in `Galois/PlacesOver.lean`, which is
  downstream of `Place.lean`, so it cannot be called there); shipped together upstream, the wrapper would call it.
- **Status.** proposed (→ `TechDebt.md` **M13**, gcft-110 review, 2026-11-22; the reviewer reproduced both probes below and checked that `exact?` cannot close either statement in a Mathlib-only closure importing `NumberField/Completion/FinitePlace` + `Valuation/LocalSubring`; one correction: `ValuationSubring` does occur once under `Mathlib/NumberTheory/`, the unrelated `PadicComplexInt` in `Padics/Complex.lean`). Import-minimal probes (worker, 2026-11-22): the Dedekind lemma elaborates verbatim, axiom-clean,
  in a scratch whose only import is `Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation` (no new import in the
  target file); the ring-of-integers lemma in a scratch importing `Mathlib.RingTheory.Valuation.LocalSubring` and
  `Mathlib.NumberTheory.NumberField.Basic`.
  *Reviewer (gcft-109 second review, 2026-11-22) — merged state.* gcft-109 had written the Dedekind lemma independently
  (S19 (ii)); the merge kept **one** declaration, now with `K` implicit (`variable {K} in` — Mathlib's rule for a binder
  inferable from `A : ValuationSubring K`; the statement above should read `{K : Type*}` accordingly, otherwise unchanged)
  and gcft-109's proof (`r ∉ 𝔪_A ∩ R ⇒ (algebraMap R K r)⁻¹ ∈ A` via `A.valuation_eq_one_iff` + `mem_of_valuation_le_one`;
  `v ≠ ⊥` else `IsFractionRing.div_surjective` gives `A = ⊤`; `R_v ≤ A`; `ValuationSubring.eq_of_le_of_ne_top`), axiom-clean.
  It is anchored to and listed by **`thm:height-one-to-finite-place`** (the Dedekind-generic node that `thm:nf-places`,
  `thm:ff-places-partition` and gcft-114's node all `\uses`), no longer by `thm:nf-places` (which keeps `\leanok` on
  `NumberField.finitePlaceEquiv`, `_apply` and `RingOfIntegers.algebraMap_mem_valuationSubring`); *Retires here* above
  applies with that node for the Dedekind lemma. `thm:ff-places-partition` consumes it through `exists_toFinitePlace_eq`
  exactly as anticipated (sorry-free since gcft-109). **This entry (with `TechDebt.md` M13 (a)) is the canonical one for
  the Dedekind lemma**; S19 keeps `ValuationSubring.mem_of_isIntegral` (M8 (c₁)).

### S24 — integral representations conjugate over `ℝ` admit an integral intertwiner of nonzero determinant
- **Target.** `Mathlib/RepresentationTheory/Intertwining.lean` (or `Mathlib/LinearAlgebra/Matrix/` next to
  `Matrix.exists_mulVec_eq_zero_iff`); field-free apart from `ℝ`, which can be any infinite field of characteristic 0
  (any field in which `#G ≠ 0` and over which `ℤ` is infinite — the proof only needs `(#G : R) ≠ 0` and
  `MvPolynomial.funext` over `ℤ`).
- **Statement.** the private helper of the CFT_clean proposal `upstream/cft/0004-herbrand-lattice`
  (`CFT/RepresentationTheory/Homological/GroupCohomology/FiniteCyclic/HerbrandLattice.lean`), made public and generalised:
  ```lean
  theorem exists_int_intertwiner {G : Type*} [Group G] [Finite G] {n : Type*} [Fintype n] [DecidableEq n]
      (RA RB : G →* Matrix n n ℤ) (P : Matrix n n ℝ) (hP : P.det ≠ 0)
      (hPR : ∀ g, P * (RA g).map (Int.castRingHom ℝ) = (RB g).map (Int.castRingHom ℝ) * P) :
      ∃ Y : Matrix n n ℤ, Y.det ≠ 0 ∧ ∀ g, Y * RA g = RB g * Y
  ```
  with the companion `exists_basis_of_isZLattice` (a `ℤ`-basis of a full lattice indexed by `Fin (finrank ℝ V)` whose
  image is an `ℝ`-basis with the same coordinates — `Basis.ofZLatticeBasis` repackaged) and the lattice corollary "two
  `G`-stable full `ℤ`-lattices in a finite-dimensional real representation of a finite group are isogenous: an injective
  `G`-map `A → B` with `m • B ⊆ f(A)` for some `m ≠ 0`" (`exists_intertwiningMap_of_isZLattice` there). The proof is the
  averaging trick: `det (∑_g R_B(g) X R_A(g⁻¹))` is an integral polynomial in the entries of `X` with value
  `#G ^ card n * det P ≠ 0` at `X = P`, hence nonzero at an integral point.
- **Not already in Mathlib.** `Mathlib/RepresentationTheory/Intertwining.lean` has the structure `IntertwiningMap` and
  no existence theorem; `Mathlib/Algebra/Module/ZLattice/*` has `ZLattice.rank`, `Basis.ofZLatticeBasis`, covolume, no
  group action (grep `intertwin.*det`, `isogen` outside elliptic curves / root systems: none, Mathlib `6c9a0a07`).
- **Retires here.** Nothing in this repository directly (the statement lives upstream by design); it would reduce the
  CFT_clean module to its cohomological half (`herbrandG_eq_of_injective` + the public theorem) and give
  `thm:s-units-log-lattice`/`thm:herbrand-s-units` (gcft-206–208) a Mathlib name for the lattice comparison.
  (Added at the gcft-205 review, 2026-11-21, as S15; renumbered S18 at the merge with `main`, where the gcft-226,
  gcft-191 and gcft-331 reviews had taken S15, S16 and S17; renumbered S23 at the gcft-205 worker's merge with `main`
  @ `746a042` (revision after the second review, 2026-11-22), where gcft-119, gcft-106, gcft-141, gcft-104 and gcft-192
  had meanwhile taken S18–S22; renumbered S24 at the gcft-205 worker's merge with `main` @ `46fd418`, where gcft-110
  had meanwhile taken S23. The gcft-205 notes and `TechDebt.md` entries, kept verbatim, still say S15 / S18 / S23.)
- **Status.** proposed

### S25 — homology preserves exact limits; functors preserving limits are closed under limits
*(added 2026-11-21 at the review of `gcft-173-tate-cohomology-pi-upstream`; the Lean lives in the CFT_clean proposal
`upstream/cft/0001-tate-cohomology-pi/series.patch`, file `CFT/Algebra/Homology/HomologyFunctorLimits.lean`, whose
header names these targets and says "delete this file when the bump containing the PR lands". Recorded here so the
Mathlib ask is not lost between the two repositories; the M-entry proper belongs in CFT_clean's `TechDebt.md` Part IV
once the proposal merges there. Numbered S15 on the gcft-173 branch, and cited as "S15" in that review's
`TechDebt.md` Part III entry; renumbered S16 when `main` was merged into that branch, because the gcft-226 review
had already taken S15 on `main`; renumbered **S20** (section placed after `main`'s S16–S19) at the second merge
of `main` into that branch (2026-11-22), `main` having meanwhile taken S16 (gcft-191, `Gal(ℂ/ℝ)`), S17 (gcft-331,
`FractionalIdeal.count`), S18 (gcft-119, units of a restricted product) and S19 (gcft-106, equivalent normalised
valuations); renumbered **S25** (section placed after `main`'s S20–S24) at the third merge of `main` into that
branch (2026-11-22), `main` having meanwhile taken S20 (gcft-141, discrete valuation subrings), S21 (gcft-104 review,
separating transcendental), S22 (gcft-192 review, `IsGalois ℝ ℂ`), S23 (gcft-110, valuation subrings over a
Dedekind domain) and S24 (gcft-205, integral intertwiners of lattices). The text is otherwise unchanged; the
gcft-173 notes and entries of `TechDebt.md`, kept verbatim, still say S15 / S16 / S20.)*
- **Target.** `Mathlib/CategoryTheory/ObjectProperty/FunctorCategory/PreservesLimits.lean` (the closure instance, next to
  its dual in `…/ExactColimits.lean`: `preservesColimitsOfShape K` closed under colimits) and the dual half of
  `Mathlib/CategoryTheory/Abelian/GrothendieckCategory/HomologyFunctorAccessible.lean` (whose first section proves the
  colimit statements for `cyclesFunctor`/`opcyclesFunctor`/`homologyFunctor` under `HasExactColimitsOfShape J C`) — or a
  new `Mathlib/Algebra/Homology/ShortComplex/PreservesLimits.lean` if the maintainers prefer homology files.
- **Statement.** (verbatim from the staged file)
  ```lean
  instance ObjectProperty.isClosedUnderLimitsOfShape_preservesLimitsOfShape [HasLimitsOfShape K' C] :
      IsClosedUnderLimitsOfShape (preservesLimitsOfShape K : ObjectProperty (J ⥤ C)) K'
  -- [Abelian C] [HasLimitsOfShape J C] [HasExactLimitsOfShape J C]
  instance ShortComplex.preservesLimitsOfShape_opcyclesFunctor : PreservesLimitsOfShape J (opcyclesFunctor C)
  instance ShortComplex.preservesLimitsOfShape_homologyFunctor : PreservesLimitsOfShape J (homologyFunctor C)
  instance HomologicalComplex.preservesLimitsOfShape_homologyFunctor (i : ι) :
      PreservesLimitsOfShape J (homologyFunctor C c i)
  ```
  (the `cyclesFunctor` case is also true and should be added for symmetry: it is a kernel, hence closed under all
  limits, like `homologyFunctor`).
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rn "PreservesLimitsOfShape.*homologyFunctor\|HasExactLimitsOfShape"
  Mathlib/Algebra/Homology/ Mathlib/CategoryTheory/Abelian/GrothendieckCategory/` → nothing; the only
  `IsClosedUnderLimitsOfShape` instance in `ObjectProperty/FunctorCategory/` is for `preservesColimitsOfShape K'`
  (`ExactColimits.lean:44`); `AB4Star (ModuleCat R)` (`Algebra/Category/ModuleCat/AB.lean:37`) exists and is the consumer's
  input. Proof: line-by-line dual of the Mathlib originals (verified by the reviewer against the two Mathlib files).
- **Retires here.** Nothing in this repository directly; in CFT_clean the staged file (118 lines) and, through it, the
  AB4* step of `TateCohomology.tateCohomologyPiIso` — the input of `thm:tate-cohomology-pi`, hence of
  `thm:s-idele-cohomology` and the whole `Ĥ^q(G, J_L) = ⊕_v Ĥ^q(G_w, L_wˣ)` computation.
- **Status.** proposed (staged in `upstream/cft/0001-tate-cohomology-pi`; not opened against Mathlib)

### S26 — automorphism groups and Galois cohomology of units along compatible ring isomorphisms
*(added 2026-11-22 by the gcft-193 worker, on the tree merged with `main` @ `f628403`, where S25 was the last entry.)*
- **Target.** `Mathlib/Algebra/Algebra/Equiv.lean`, next to `AlgEquiv.autCongr` (the conjugation), and
  `Mathlib/RepresentationTheory/Homological/GroupCohomology/Functoriality.lean`, next to `groupCohomology.mapIso`
  (the cohomology transport; `Rep.ofAlgebraAutOnUnits` lives in `RepresentationTheory/Rep/Basic.lean`, which that file
  already imports).
- **Statement.** (verbatim from `GlobalClassFieldTheory/Archimedean/InvariantMap.lean`)
  ```lean
  def AlgEquiv.autCongrOfRingEquiv {R S R' S' : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
      [CommSemiring R'] [Semiring S'] [Algebra R' S'] (e : R ≃+* R') (f : S ≃+* S')
      (hf : ∀ r, f (algebraMap R S r) = algebraMap R' S' (e r)) : (S ≃ₐ[R] S) ≃* (S' ≃ₐ[R'] S')
  -- `σ ↦ f ∘ σ ∘ f⁻¹`; `@[simp]` lemmas `autCongrOfRingEquiv_apply`, `autCongrOfRingEquiv_symm_apply` (both `rfl`)
  def groupCohomology.galoisUnitsIso {R S R' S' : Type} [CommRing R] [CommRing S] [Algebra R S]
      [CommRing R'] [CommRing S'] [Algebra R' S'] (e : R ≃+* R') (f : S ≃+* S')
      (hf : ∀ r, f (algebraMap R S r) = algebraMap R' S' (e r)) (n : ℕ) :
      groupCohomology (Rep.ofAlgebraAutOnUnits R S) n ≅ groupCohomology (Rep.ofAlgebraAutOnUnits R' S') n
  -- `mapIso (autCongrOfRingEquiv e f hf) (Units.mapEquiv f.toMulEquiv).toAdditive.toIntLinearEquiv _ n`
  ```
  `AlgEquiv.autCongr` is the case `R = R'`, `e = RingEquiv.refl R` (up to `AlgEquiv.toRingEquiv`). The universe of
  `galoisUnitsIso` is `Type` only because `groupCohomology` needs `k = ℤ` and the group in one universe; a Mathlib version
  would state it for `S S' : Type u` with `k := ℤ` lifted, or leave it at `Type` as Mathlib's `Hilbert90.lean` does.
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rn "def autCongr"` finds only `AlgEquiv.autCongr` (same base ring,
  `ϕ : A₁ ≃ₐ[R] A₂`), so a change of base ring `R ≃+* R'` is not covered; `Rep.ofAlgebraAutOnUnits` occurs only in
  `Rep/Basic.lean` and `GroupCohomology/Hilbert90.lean`, with no transport lemma; `groupCohomology.mapIso` is the general
  tool and needs the two inputs supplied here.
- **Retires here.** Nothing sorried: the archimedean invariant map `NumberField.InfinitePlace.inv` (`def:arch-inv`,
  proved at gcft-193) transports `Complex.invReal` along `K_v ≅ ℝ`, `L_w ≅ ℂ` with them, and
  `NumberField.InfinitePlace.coe_inv_eq_invReal` is stated through `galoisUnitsIso`; any later comparison of Galois
  cohomology of units across isomorphic field extensions (e.g. a completion identified with a concrete model) needs the
  same two declarations.
- **Status.** proposed (import-minimal probes by the gcft-193 worker, 2026-11-22: `autCongrOfRingEquiv` elaborates
  verbatim, axiom-clean, in a `module` scratch whose only import is `Mathlib.Algebra.Algebra.Equiv`; both declarations
  in one whose only import is `Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality`.)
  *gcft-193 review (2026-11-22):* both import-minimal probes re-run by the reviewer on the pinned build
  (`/tmp/gcft193-review/ProbeS26a.lean`, `ProbeS26b.lean`: no output / `#print axioms` clean; `galoisUnitsIso` needs
  `noncomputable` outside the repo's section), the two `grep`s of **Not already in Mathlib** reproduced; recorded as
  **M17** in `TechDebt.md` Part IV (PR = verbatim move of the four declarations; `autCongr` is the `R = R'` case).

### S27 — the automorphism `t ↦ t⁻¹` of `F(t)`; residue fields and almost-everywhere integrality at `R_v` *(filed by the gcft-114 worker, 2026-11-22; numbered S26 on the branch, renumbered S27 at the worker's merge with `main` @ `91319f0`, where gcft-193 had meanwhile taken S26)*
- **Target.** `Mathlib/FieldTheory/RatFunc/AsPolynomial.lean` (after `transcendental_X`, in its `Algebra` section) for
  the `RatFunc` part — the rational-function analogue of `LaurentPolynomial.invert` (`Algebra/Polynomial/Laurent.lean`);
  `Mathlib/RingTheory/DedekindDomain/FiniteAdeleRing.lean` (next to `HeightOneSpectrum.Support.finite`) for the
  support lemma, and `Mathlib/RingTheory/DedekindDomain/AdicValuation/Valuation.lean` (next to
  `valuationSubringAtPrime_eq_valuationSubring`; it then needs `Ideal/Quotient/HasFiniteQuotients/Basic`) or the
  `FiniteAdeleRing` file for the residue-field lemma.
- **Statement.**
  ```lean
  theorem RatFunc.transcendental_inv_X (F : Type*) [Field F] : Transcendental F (X⁻¹ : RatFunc F)
  def RatFunc.invert {F : Type*} [Field F] : RatFunc F ≃ₐ[F] RatFunc F
    -- the lift to the fraction field of `p ↦ p(X⁻¹)`, an involution (`AlgEquiv.ofAlgHom f f`)
  theorem RatFunc.invert_algebraMap (p : F[X]) : invert (algebraMap F[X] (RatFunc F) p) = aeval X⁻¹ p
  @[simp] theorem RatFunc.invert_X : invert (X : RatFunc F) = X⁻¹
  @[simp] theorem RatFunc.invert_symm : (invert (F := F)).symm = invert   -- rfl
  theorem IsDedekindDomain.HeightOneSpectrum.finite_residueField_valuationSubringAtPrime
      [Ring.HasFiniteQuotients R] (v : HeightOneSpectrum R) :
      Finite (IsLocalRing.ResidueField (v.valuationSubringAtPrime K))
  theorem IsDedekindDomain.HeightOneSpectrum.finite_setOf_notMem_valuationSubringAtPrime (R) (x : K) :
      {v : HeightOneSpectrum R | x ∉ v.valuationSubringAtPrime K}.Finite
  ```
  A Mathlib version of the residue-field lemma would rather state the equivalence
  `IsLocalRing.ResidueField (v.valuationSubringAtPrime K) ≃+* R ⧸ v.asIdeal` (it is
  `(IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal _).symm`, `v` being maximal) and derive finiteness.
- **Not already in Mathlib.** grep at `6c9a0a07`: no `X⁻¹` anywhere under `FieldTheory/RatFunc/`, and no `≃ₐ` there
  except `algEquivOfTranscendental` (onto `K⟮f⟯`, an intermediate field, not an automorphism), Lüroth's
  `algEquiv` and the `FractionRing` comparison; `LaurentPolynomial.invert` is the only `invert` automorphism (Laurent
  polynomials, not `RatFunc`); `Transcendental` of an inverse is only reachable through `IsAlgebraic.inv_iff`. For the
  Dedekind lemmas: `valuationSubringAtPrime` occurs only in `DedekindDomain/AdicValuation/Valuation.lean`, with no
  residue-field statement; `HeightOneSpectrum.Support.finite` is stated for the adic valuation, not for the
  localisation. All seven names were checked absent (`#check` → unknown constant) against the pinned build.
- **Retires here.** Proved in `GlobalClassFieldTheory/Foundations/LocalFieldAtPlace.lean` (task gcft-114), node
  `thm:global-valuation-subring-dvr`. `RatFunc.invert` makes `IsGlobalField.exists_isSeparable_functionField_mem` a
  three-line twist (a separable presentation with `t` in a given valuation subring: `t ∉ A ⇒ t⁻¹ ∈ A`), so the
  finite places over `∞` of a function field get finite residue fields from `FunctionField.ringOfIntegers`'s finite
  quotients (S1) without any finite-quotient statement for `ringOfIntegersAtInfinity`; the two Dedekind lemmas give
  `IsGlobalField.FinitePlace.finite_residueField` and `IsGlobalField.FinitePlace.finite_setOf_notMem` (hence
  `Place.eventually_algebraMap_mem_integers`, the diagonal embedding `K → 𝔸_K`) from S23's
  `exists_valuationSubringAtPrime_eq` and the two place classifications. The `IsGlobalField.*` statements of the node
  stay project-level (Mathlib has no `IsGlobalField`).
- **Status.** proposed; recorded as **M18** in `TechDebt.md` Part IV at the gcft-114 review (2026-11-22), where the reviewer
  re-ran both probes (`/tmp/gcft114-review/ProbeS27a.lean`, `ProbeS27b.lean`: no output / `#print axioms` clean) and the
  not-in-Mathlib greps. Import-minimal probes (worker, 2026-11-22): the `RatFunc` block elaborates verbatim, axiom-clean,
  in a scratch whose only import is `Mathlib.FieldTheory.RatFunc.AsPolynomial` (no new import in the target file); the
  two Dedekind lemmas in a scratch importing `Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing` and
  `Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic` (the latter is new for `FiniteAdeleRing.lean`, needed
  only by the residue-field lemma's `Ring.HasFiniteQuotients` hypothesis; the equivalence form above needs neither).

### S28 — Tate cohomology of a finite group preserves filtered colimits
*(added 2026-11-21 at the review of `gcft-175` as S15; renumbered S16 at the gcft-175 worker's first merge with `main`,
whose S15 — gcft-226 — landed first; renumbered S20 at its second merge with `main` (2026-11-22), which had
meanwhile taken S16 (gcft-191), S17 (gcft-331), S18 (gcft-119) and S19 (gcft-106); renumbered S25 at its third
merge with `main` (`2c9ce6d`, 2026-11-22), which had meanwhile taken S20 (gcft-141), S21 (gcft-104), S22 (gcft-192),
S23 (gcft-110) and S24 (gcft-205); renumbered S26 at its merge with `main` @ `f628403` (2026-11-22), whose S25
(gcft-173) had landed first; renumbered **S28** at its merge with `main` @ `e95bb0f` (2026-11-22), which had
meanwhile taken S26 (gcft-193) and S27 (gcft-114). The gcft-175 entries of `TechDebt.md` and the gcft-175 task
notes, kept verbatim, still say S15 / S16 / S20 / S25 / S26. The immediate route is the CFT_clean dependency-change proposal
`upstream/cft/0002-tate-cohomology-colimit/`, whose final home is Mathlib)*
- **Target.** `Mathlib/RepresentationTheory/Homological/TateCohomology/Basic.lean` (or a new `…/TateCohomology/Colimits.lean`),
  after the two inputs it needs: `groupCohomology.cochainsFunctor k G` preserves filtered colimits for finite `G`
  (`GroupCohomology/Basic.lean`) and `HomologicalComplex.homologyFunctor (ModuleCat k) c n` preserves filtered colimits
  (AB5; `Algebra/Homology/…` next to `ModuleCat/AB`). CFT_clean has both
  (`ContinuousCohomology.preservesColimitsOfShape_cochainsFunctor`, `CofilteredSystem.preservesColimitsOfShape_homologyFunctor`).
- **Statement.** CFT_clean proposal `0002`, module `CFT/RepresentationTheory/Homological/TateCohomology/FilteredColimit.lean`:
  `groupHomology.chainsEvalIsoCochainsEval [Finite G] (n : ℕ) : chainsFunctor k G ⋙ eval n ≅ cochainsFunctor k G ⋙ eval n`,
  `groupHomology.preservesColimitsOfShape_chainsFunctor`, `TateCohomology.preservesColimitsOfShape_tateComplexFunctor`,
  `TateCohomology.preservesColimitsOfShape_tateCohomologyFunctor (n : ℤ) : PreservesColimitsOfShape J (tateCohomologyFunctor n)`
  (`[Fintype G] [SmallCategory J] [IsFiltered J]`) and the cocone form `TateCohomology.isColimitTateCohomologyOfIsFiltered`;
  in Mathlib the `PreservesColimitsOfShape` facts would be instances.
- **Not already in Mathlib.** `6c9a0a07`: grep `PreservesColimitsOfShape`/`preservesColimit` in
  `RepresentationTheory/Homological/TateCohomology/`, `GroupCohomology/Basic.lean`, `GroupHomology/Basic.lean`: none;
  `tateComplex.evalNonneg`/`evalNeg` (`.refl _`) and `HomologicalComplex.preservesColimitsOfShape_of_eval` exist and are
  what the proof uses. A Mathlib-side `rfl` API lemma `TateCohomology.functor_map`/`tateCohomologyFunctor_eq` would also
  remove the upstream-only term seam at `unfold tateCohomologyFunctor` (CFT_clean Part IV already asks for it).
- **Retires here.** `thm:tate-cohomology-colimit` (`TateCohomology.isColimitTateCohomologyOfIsFiltered`: local sorry until
  the `0002` pin bump; a Mathlib landing would then retire the CFT_clean module instead).
- **Status.** proposed (CFT_clean proposal `0002` filed and reviewer-verified 2026-11-21, re-verified at the second
  review 2026-11-22 after the merge with `main` — CFT_clean gate PASS, 5 `+` / 0 `-` header lines; Mathlib PR not opened).
  Third review 2026-11-22 (after the branch's second merge with `main`): CFT_clean gate PASS again (run 2098909, same
  5 `+` / 0 `-`), Lean and statement unchanged; returned for the series' missing CFT_clean bookkeeping (§G-entry +
  regenerated dashboard — `TechDebt.md` Part II, *A dependency-change series carries the dependency's own bookkeeping …*).
  The Mathlib ask itself is unaffected. Fourth review 2026-11-22 (after the worker's session-4 revision and its fourth to
  ninth merges with `main`): the three-commit series (Lean + CFT_clean §G45 + regenerated dashboard) re-verified by the
  reviewer — CFT_clean gate PASS (run 4036126, 5 `+` / 0 `-`, strict 792 → 792, banned 0 of 153 added `*.lean` lines,
  dashboard regenerated by the patch), all five declarations axiom-clean, statement `rfl`-identical to the local anchored
  declaration; **approved**, held for the operator/Edison as a human-reviewed PR (5 additions, 0 existing headers); the §G
  number is renumbered at the cut (CFT_clean `main` `d2537cc5` already has two `### G45.`). Mathlib PR not opened.

### S29 — places over a place: integral closures of valuation subrings, purely inseparable restriction, infinite places *(filed by the gcft-142 worker, 2026-11-22; numbered S24 on the branch, S25 from the worker's merge with `main` @ `2c9ce6d`, where gcft-205 had taken S24, renumbered S28 at the worker's merge with `main` @ `e95bb0f`, where gcft-173, gcft-193 and gcft-114 had meanwhile taken S25–S27, and renumbered **S29** at the reviewer's merge with `main` @ `a8005ae` at the gcft-142 approval review (2026-11-22), where gcft-175 had meanwhile taken S28; the gcft-142 task notes, the gcft-142 `TechDebt.md` entries (M19 included) and the *Implementation notes* of the module docstring of `GlobalClassFieldTheory/Galois/PlacesOver.lean`, kept verbatim, still say S25 / S28 and mean this entry — the docstring token is a one-word follow-up for the next task that touches the module)*
- **Target.** `Mathlib/RingTheory/DedekindDomain/AdicValuation/Valuation.lean`, next to
  `valuationSubringAtPrime_eq_valuationSubring` (and S23's `exists_valuationSubringAtPrime_eq`), for the four
  `HeightOneSpectrum` lemmas and the two integral-closure lemmas; `Mathlib/RingTheory/Valuation/ValuationSubring.lean`
  for `mem_nonunits_comap` and `pow_mem_iff`; `Mathlib/FieldTheory/PurelyInseparable/Exponent.lean` (after
  `iterateFrobenius`) for the Frobenius lemmas; `Mathlib/NumberTheory/NumberField/InfinitePlace/Ramification.lean`
  (next to `comap_surjective`) for the infinite-place finiteness.
- **Statement.** `GlobalClassFieldTheory/Galois/PlacesOver.lean`, all proved (no sorry), axiom-clean:
  `IsDedekindDomain.HeightOneSpectrum.algebraMap_mem_valuationSubringAtPrime (v) (r : R) :
  algebraMap R K r ∈ v.valuationSubringAtPrime K`, `inv_algebraMap_mem_valuationSubringAtPrime (v) {s} (hs : s ∉ v.asIdeal) :
  (algebraMap R K s)⁻¹ ∈ v.valuationSubringAtPrime K`, `valuationSubringAtPrime_le {A : ValuationSubring K} (v)
  (hR : ∀ r, algebraMap R K r ∈ A) (hv : ∀ s ∉ v.asIdeal, (algebraMap R K s)⁻¹ ∈ A) : v.valuationSubringAtPrime K ≤ A`,
  `algebraMap_mem_nonunits_valuationSubringAtPrime_iff (v) (r) : algebraMap R K r ∈ (v.valuationSubringAtPrime K).nonunits
  ↔ r ∈ v.asIdeal`; `ValuationSubring.mem_nonunits_comap : x ∈ (A.comap f).nonunits ↔ f x ∈ A.nonunits`,
  `ValuationSubring.pow_mem_iff (A) (hn : n ≠ 0) : x ^ n ∈ A ↔ x ∈ A`; for `[IsPurelyInseparable.HasExponent K L]
  [ExpChar K p]` and `hn : exponent K L ≤ n`: `ValuationSubring.comap_comap_iterateFrobenius (A : ValuationSubring L) hn :
  (A.comap (algebraMap K L)).comap (iterateFrobenius K L p hn) = A`, `ValuationSubring.comap_iterateFrobenius_comap
  (A : ValuationSubring K) hn : (A.comap (iterateFrobenius K L p hn)).comap (algebraMap K L) = A`, hence
  `ValuationSubring.comap_algebraMap_injective_of_isPurelyInseparable K L : Function.Injective fun A : ValuationSubring L ↦
  A.comap (algebraMap K L)`; for a valuation subring `A` of `K` and `B` with `[IsIntegralClosure B A L]`:
  `ValuationSubring.algebraMap_mem_of_comap_eq (hW : W.comap (algebraMap K L) = A) (b : B) : algebraMap B L b ∈ W`
  (valuation subrings are integrally closed) and, `B` Dedekind with fraction field `L`,
  `ValuationSubring.exists_heightOneSpectrum_of_comap_eq (hA : A ≠ ⊤) (hW) : ∃ Q : HeightOneSpectrum B,
  Q.asIdeal.LiesOver (maximalIdeal A) ∧ Q.valuationSubringAtPrime L = W`; and
  `NumberField.InfinitePlace.finite_setOf_comap_eq [FiniteDimensional K L] (v : InfinitePlace K) :
  {w : InfinitePlace L | w.comap (algebraMap K L) = v}.Finite` for arbitrary fields (embeddings extending a given one
  are `K`-algebra maps, finitely many by `minpoly.AlgHom.fintype`). Together they give, for `L / K` finite, the
  classical facts on extensions of a discrete valuation: finitely many, conjugate under `Gal(L/K)` when Galois, and
  existing (the project-level wrappers `IsGlobalField.FinitePlace.exists_smul_eq_of_comap_eq`, `finite_comap_eq`,
  `exists_comap_eq` stay here).
- **Not already in Mathlib.** grep at `6c9a0a07` (and CFT_clean, local-cft) for every name above: no hit. Nearest:
  `Ideal.IsPrime.pow_mem_iff_mem` (ideals, not valuation subrings); `ValuationSubring.mem_nonunits_iff_or` (used);
  `IsPurelyInseparable.iterateFrobenius` (used; nothing relates it to valuation subrings); `Valuation.Integers.integralClosure`
  and the `IsIntegrallyClosed` instance of `Valuation/LocalSubring.lean` (used); `Algebra.IsInvariant.exists_smul_of_under_eq`
  (used: transitivity on primes over a prime); `NumberField.InfinitePlace.comap_surjective` (existence over a place) and
  `NumberField.InfinitePlace.fintype` (finiteness of all places, number fields only) — no finiteness of the fibre of
  `comap` for general fields.
- **Retires here.** nothing open: they discharged `thm:place-action-transitive`'s `IsGlobalField.Place.exists_smul_eq_of_comap_eq`
  and `IsGlobalField.Place.finite_comap_eq` (sorry-free since gcft-142) and, through `FinitePlace.exists_comap_eq`,
  `IsGlobalField.Place.exists_comap_eq` (sorry-free since the gcft-142 revision, which restated it for finite `L / K` as
  the review authorised; the node is `\leanok`); upstreaming would only move them. The Dedekind half
  (`exists_heightOneSpectrum_of_comap_eq`) calls S23's `exists_valuationSubringAtPrime_eq`, so it ships after S23.
- **Status.** proposed (proved at gcft-142). *Reviewer (2026-11-22, gcft-142 review):* → `TechDebt.md` **M19** (numbered
  M15 at that review; M17 since the gcft-142 worker's merge with `main` @ `bbbf90d`, 2026-11-22, `main` having meanwhile
  taken M15 and M16 for gcft-152 and gcft-109; **M19** since its merge with `main` @ `e95bb0f`, where gcft-193 and gcft-114 had taken M17 and M18); the 12 Mathlib-namespace names re-probed by grep at `6c9a0a07` (absent) and `pow_mem_iff`, `mem_nonunits_comap`,
  `finite_setOf_comap_eq` by `exact?` in a Mathlib-only scratch (`/tmp/review142/probe.lean`: not closable) — genuine gaps;
  `#print axioms` of all 19 statements `[propext, Classical.choice, Quot.sound]`. Ships as two PRs: (b)+(c)+(d) of M19
  independent; (a) after S23 / M13.
  *Reviewer (2026-11-22, second gcft-142 review, approve):* the authorised revision re-verified — `Place.exists_comap_eq`,
  `over`, `liesOver_over` under `[FiniteDimensional K L]`, all 22 names of `thm:place-action-transitive` `#print axioms` =
  `[propext, Classical.choice, Quot.sound]` on the merged tree (`main` @ `2c79736`), kernel closure 0 `CFT.*` / 0
  `LocalClassFieldTheory.*`; renumbered **S29** at this review's merge (gcft-175 took S28 on `main`); the module docstring
  of `Galois/PlacesOver.lean` still says S28 and means this entry (one-word follow-up for the next task on the module).

### S30 — reindexing a restricted product along an equivalence of index types; splitting over `ι ⊕ κ` *(filed by the reviewer at the gcft-116 review, 2026-11-22)*
- **Target.** `Mathlib/Topology/Algebra/RestrictedProduct/Basic.lean` (algebra: next to `mapAlongRingHom`, which is the
  building block) and `Mathlib/Topology/Algebra/RestrictedProduct/TopologicalSpace.lean` (continuity, next to
  `mapAlong_continuous`). Namespace `RestrictedProduct`.
- **Statement.** Two pieces, in Mathlib's own variables (`R : ι → Type*`, `B : ∀ i, S i`, filters `𝓕`):
  ```lean
  /-- Reindex a restricted product along an equivalence of index types, with compatible isomorphisms of the factors
  carrying `B₁ i` onto `B₂ (e i)`. -/
  def congr {ι ι' : Type*} (e : ι ≃ ι') {R₁ : ι → Type*} {R₂ : ι' → Type*} [∀ i, Ring (R₁ i)] [∀ j, Ring (R₂ j)]
      [∀ i, TopologicalSpace (R₁ i)] [∀ j, TopologicalSpace (R₂ j)] {B₁ : ∀ i, Subring (R₁ i)} {B₂ : ∀ j, Subring (R₂ j)}
      {𝓕 : Filter ι} (φ : ∀ i, R₁ i ≃ₜ+* R₂ (e i)) (hφ : ∀ᶠ i in 𝓕, ∀ x, φ i x ∈ B₂ (e i) ↔ x ∈ B₁ i) :
      Πʳ i, [R₁ i, B₁ i]_[𝓕] ≃ₜ+* Πʳ j, [R₂ j, B₂ j]_[𝓕.map e]
  /-- A restricted product over a sum of index types is the product of the restricted products (cofinite filter:
  for `κ` finite the second factor is the full product `∀ k, R (.inr k)`). -/
  def sumEquiv {ι κ : Type*} (R : ι ⊕ κ → Type*) … :
      Πʳ i, [R i, B i] ≃ₜ+* (Πʳ i, [R (.inl i), B (.inl i)]) × (Πʳ k, [R (.inr k), B (.inr k)])
  ```
  (the `SetLike`/`SubringClass` generality of the file and the `Monoid`/`Submonoid` variants by `to_additive` as in the
  rest of the file). Both directions of `congr` are `mapAlongRingHom` along `e.symm` / `e` with `φ`/`φ⁻¹` as factor maps
  (one direction needs the transport `R₂ (e (e.symm j)) = R₂ j`, exactly `Equiv.piCongrLeft`'s cast), so continuity is
  `mapAlong_continuous` twice — no local argument. The proof shape is the one gcft-116 wrote by hand for the special case
  `NumberField.AdeleRing (𝓞 K) K ≃A[K] IsGlobalField.AdeleRing K` (`GlobalClassFieldTheory/Foundations/AdeleRing.lean`:
  `toIsGlobalFieldAdeleRing` via `Equiv.piCongrLeft` + `continuous_toIsGlobalFieldAdeleRing` by continuity at `0`
  through `isEmbedding_structureMap`; `ofIsGlobalFieldAdeleRing` via `mapAlongRingHom`).
- **Not already in Mathlib.** At `6c9a0a07`, grep `congrLeft|reindex|piCongrLeft|sumArrow|prodEquiv|sumEquiv|def congr`
  over `Mathlib/Topology/Algebra/RestrictedProduct/`: no hit. `mapAlong`/`mapAlongRingHom`/`mapAlong_continuous` exist
  (a map *along* `f : ι₂ → ι₁` with factor maps and a `Tendsto` hypothesis) and are the ingredients; nothing packages the
  equivalence or the `Sum` splitting. The only reindexing in the library is `Equiv.piCongrLeft` for plain `Pi` types.
- **Retires here.** With `congr`, `NumberField.AdeleRing.toIsGlobalFieldAdeleRing`, `toIsGlobalFieldAdeleRing_apply_inl`,
  `continuous_toIsGlobalFieldAdeleRing` and the two inverse laws collapse into one application composed with Mathlib's
  `(∏ w, w.Completion) × 𝔸ᶠ ≃ Πʳ (HeightOneSpectrum ⊕ InfinitePlace)` splitting (`sumEquiv`), i.e. ~60 of the 317 lines
  gcft-116 added; the FF comparison `FunctionField.adeleRingEquiv` (`def:ff-adele-ring`, gcft-117, still sorried) is
  the same construction over `HeightOneSpectrum (ringOfIntegers) ⊕ HeightOneSpectrum (ringOfIntegersAtInfinity)` and would
  become a two-liner. Not a debt site: no marker, no sorry of this node is affected — a simplification and a Mathlib gap.
- **Status.** proposed (not drafted: the in-repo proof is the special case, not the generic statement; an M-entry is
  due when someone states the generic form in Lean — gcft-117's worker is the natural author, since it needs both
  pieces).

### S31 — the trivial open normal subgroup of a discrete group; `ℂ` is an algebraic closure of `ℝ`
*(added 2026-11-22 by the gcft-194 worker; numbered S27 on the branch, renumbered S30 at the worker's merge with `main` @ `a8f934f`, where gcft-114, gcft-175 and gcft-142 had meanwhile taken S27–S29, and S31 at the reviewer's merge with `main` @ `5557f05`, where gcft-116 had meanwhile taken S30 — the gcft-194 task notes, kept verbatim, say S30 and mean this entry.)*
- **Target.** `Mathlib/Topology/Algebra/OpenSubgroup.lean`, in the `OpenNormalSubgroup` section after the
  `Lattice` instance (which already has `⊓`/`⊔` but no `⊥`); `Mathlib/Analysis/Complex/Polynomial/Basic.lean`,
  next to `Complex.isAlgClosed` (with `Mathlib.FieldTheory.IsAlgClosed.Basic` for `IsAlgClosure`).
- **Statement.** (verbatim from `GlobalClassFieldTheory/Archimedean/InvariantMap.lean`)
  ```lean
  variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  @[to_additive] instance OpenNormalSubgroup.instBot : Bot (OpenNormalSubgroup G) where
    bot := { toSubgroup := ⊥, isOpen' := isOpen_discrete _ }
  @[to_additive (attr := simp)] theorem OpenNormalSubgroup.coe_bot :
      ((⊥ : OpenNormalSubgroup G) : Subgroup G) = ⊥ := rfl
  @[to_additive] instance OpenNormalSubgroup.instOrderBot : OrderBot (OpenNormalSubgroup G) where
    bot_le U _ hx := (Subgroup.mem_bot.1 hx) ▸ U.one_mem
  instance Complex.isAlgClosure : IsAlgClosure ℝ ℂ := ⟨Complex.isAlgClosed, inferInstance⟩
  instance Real.finiteDimensional_separableClosure : FiniteDimensional ℝ (SeparableClosure ℝ) :=
    (IsAlgClosure.equiv ℝ (SeparableClosure ℝ) ℂ).toLinearEquiv.symm.finiteDimensional
  ```
  With the `OrderBot`, `(CategoryTheory.Limits.isInitialBot (α := OpenNormalSubgroup G)).op` is the terminal index of
  any diagram over `(OpenNormalSubgroup G)ᵒᵖ` (e.g. CFT_clean's `ContinuousCohomology.finiteLayerSystem`), so for a
  finite Galois group the profinite cohomology is the cohomology of the bottom layer (`isIso_ι_of_isTerminal`). The
  third instance is the `Real` case of "a separable closure of a field with finite algebraic closure is finite"; a
  Mathlib version might rather state `IsAlgClosure ℝ ℂ` only and leave the finiteness to `IsAlgClosure.equiv`.
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rn "Bot (OpenNormalSubgroup\|OrderBot (OpenNormalSubgroup\|OrderBot
  (OpenSubgroup\|Bot (OpenSubgroup"` finds nothing (`OpenSubgroup` has `⊤`/`OrderTop`, `OpenNormalSubgroup` `⊓`/`⊔`
  only); `grep -rn "IsAlgClosure ℝ ℂ"` and `grep -rn "SeparableClosure ℝ"` find nothing, and `inferInstance` fails on
  `IsAlgClosure ℝ ℂ` in a scratch importing all of the repository's dependencies.
- **Retires here.** Nothing sorried: `Real.brauerAddEquiv` (`thm:arch-brauer`, proved at gcft-194) computes
  `Br(ℝ) = colim_U H²(G_ℝ/U, ((ℝˢᵉᵖ)ˣ)^U)` on the terminal layer `U = ⊥` (open since `Gal(ℝˢᵉᵖ/ℝ)` is discrete), and
  `Complex.isZero_tateProfinite_unitsRep_two` (`Br(ℂ) = 0`) likewise; the layer of `⊥` is identified with `H²(Gal(ℂ/ℝ), ℂˣ)`
  along `IsAlgClosure.equiv ℝ (SeparableClosure ℝ) ℂ`. The companion `groupCohomology.galoisUnitsMap_eq_galoisUnitsIso_hom`
  (local-cft's change-of-layer map along bijective field maps is S26's `galoisUnitsIso`) belongs with S26 / local-cft's
  `Foundations/GaloisUnitsMap.lean` once `galoisUnitsIso` is upstream; no dependency change is needed now (nothing is
  copied or redefined).
- **Status.** proposed (import-minimal `module` probes by the gcft-194 worker, 2026-11-22, all axiom-clean: the three
  `OpenNormalSubgroup` declarations with their additive twins elaborate verbatim with `Mathlib.Topology.Algebra.OpenSubgroup`
  as the only import; `Complex.isAlgClosure` with `Mathlib.Analysis.Complex.Polynomial.Basic` +
  `Mathlib.FieldTheory.IsAlgClosed.Basic`; `Real.finiteDimensional_separableClosure` with those two +
  `Mathlib.FieldTheory.IsSepClosed`.)
  Reviewer (gcft-194 review, 2026-11-22): both probes re-run (`/tmp/gcft194-review/ProbeS30{a,b}.lean`, `#print axioms` =
  `[propext, Classical.choice, Quot.sound]`), the greps re-run at `6c9a0a07` (nothing), and `#synth IsAlgClosure ℝ ℂ` fails
  under `import Mathlib` — genuine gaps; graduated to `TechDebt.md` **M20** (Part IV), highest entry M19 on `main` @
  `a8f934f` at review time.

### S32 — membership in the unit group of a valuation subring *(filed by the gcft-129 worker, 2026-11-22; numbered S28 on the branch, renumbered S31 at the worker's merge with `main` @ `5557f05`, where gcft-175, gcft-142 and gcft-116 had meanwhile taken S28–S30, and **S32** at the reviewer's merge with `main` @ `d21ac13` at the gcft-129 approval review, where gcft-194 had meanwhile taken S31; the gcft-129 task notes and the two `S31` tokens in the docstrings of `Foundations/SIdeles.lean`, kept verbatim, mean this entry)*
- **Target.** `Mathlib/RingTheory/Valuation/ValuationSubring.lean`, section `UnitGroup`, directly after
  `ValuationSubring.mem_unitGroup_iff`.
- **Statement.**
  ```lean
  theorem ValuationSubring.mem_unitGroup_iff_mem_and_inv_mem {K : Type*} [Field K]
      (A : ValuationSubring K) (x : Kˣ) :
      x ∈ A.unitGroup ↔ (x : K) ∈ A ∧ ((x⁻¹ : Kˣ) : K) ∈ A
  ```
  i.e. `A.unitGroup` is the group of units of `A` viewed as a submonoid of `K`, in the form of
  `Submonoid.mem_units_iff` (equivalently `A.unitGroup = A.toSubring.toSubmonoid.units`, by `Subgroup.ext` of the
  statement; that form needs `Mathlib.Algebra.Group.Submonoid.Units`, not imported by the target file). Proof: one `rw`
  chain through `mem_unitGroup_iff`, `le_antisymm_iff`, `Units.val_inv_eq_inv_val`, `valuation_le_one_iff` and
  `Valuation.one_le_val_iff`. Not a `simp` lemma (its left side is that of the `simp` lemma `mem_unitGroup_iff`).
- **Not already in Mathlib.** grep at `6c9a0a07`: `unitGroup` occurs only in `RingTheory/Valuation/ValuationSubring.lean`
  (`mem_unitGroup_iff`, the valuation form `A.valuation x = 1`; `unitGroupMulEquiv : A.unitGroup ≃* Aˣ`; the order
  embedding; principal units) and in `RingTheory/DedekindDomain/SInteger.lean` (`Set.unit`, again in valuation form);
  nothing is stated in terms of `x ∈ A ∧ x⁻¹ ∈ A`. `exact?` in a scratch with `import Mathlib` fails on both the `↑x⁻¹`
  and the `(↑x)⁻¹` form of the statement.
- **Retires here.** Nothing sorried. It is the one Mathlib-shaped step of `IsGlobalField.mem_sUnits` (`def:s-units`,
  proved in `GlobalClassFieldTheory/Foundations/SIdeles.lean`, task gcft-129), which puts `K_Sˣ` in the same
  unit-of-a-submonoid form as `J_{K,S}` (`IsGlobalField.IdeleGroup.mem_sIdeles`, via `Submonoid.mem_units_iff`), so that
  `IsGlobalField.IdeleGroup.unitEmbedding_mem_sIdeles_iff` is a place-by-place comparison. The `IsGlobalField.*`
  statements stay project-level (Mathlib has no `IsGlobalField`).
- **Status.** proposed (→ `TechDebt.md` M21, numbered at the gcft-129 review on the merged tree). Import-minimal probe (worker, 2026-11-22): the statement and proof above elaborate verbatim,
  axiom-clean (`propext`, `Classical.choice`, `Quot.sound`), in a scratch whose only import is
  `Mathlib.RingTheory.Valuation.ValuationSubring` (no new import in the target file).

### S33 — higher unit groups `U^{(γ)}` of a valued field as subgroups of `Kˣ`, generalising `principalUnitGroup` *(filed by the reviewer at the gcft-333 review, 2026-11-22, on the merged tree `main` @ `b04818c` + gcft-333, where gcft-129 had taken S32)*
- **Target.** `Mathlib/RingTheory/Valuation/ValuationSubring.lean`, section `PrincipalUnitGroup` (next to
  `ValuationSubring.principalUnitGroup`, whose carrier is `{x | A.valuation (x - 1) < 1}` — the case `γ = v(π)` of a
  discrete valuation, i.e. `U^{(1)}`), stated for a `Valuation K Γ₀` rather than a `ValuationSubring` so that
  `Valued.v` of a completion applies directly; openness in `Mathlib/Topology/Algebra/Valued/ValuationTopology.lean`, next
  to `Valued.isOpen_closedBall`.
- **Statement.** (in the file's own variables `{K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]`)
  ```lean
  /-- The higher unit group `U^{(γ)} = {u ∈ Kˣ : v u = 1 ∧ v (u - 1) ≤ γ}` of a valuation; for `γ ≥ 1` it is the
  unit group `𝒪ˣ`, for `γ < 1` the units `≡ 1 mod {x : v x ≤ γ}`. -/
  def Valuation.higherUnitGroup (v : Valuation K Γ₀) (γ : Γ₀) : Subgroup Kˣ where
    carrier := {u | v u = 1 ∧ v ((u : K) - 1) ≤ γ}
    one_mem' := by simp
    mul_mem' := …  -- `xy - 1 = x (y - 1) + (x - 1)`, `v x = 1`
    inv_mem' := …  -- `x⁻¹ - 1 = -(x⁻¹ (x - 1))`, `v x⁻¹ = 1`
  theorem Valuation.mem_higherUnitGroup_iff (v : Valuation K Γ₀) (γ : Γ₀) (u : Kˣ) :
      u ∈ v.higherUnitGroup γ ↔ v u = 1 ∧ v ((u : K) - 1) ≤ γ := Iff.rfl
  theorem Valuation.higherUnitGroup_antitone (v : Valuation K Γ₀) : Antitone v.higherUnitGroup
  theorem Valuation.higherUnitGroup_eq_unitGroup (v : Valuation K Γ₀) {γ : Γ₀} (hγ : 1 ≤ γ) :
      v.higherUnitGroup γ = v.valuationSubring.unitGroup   -- `v(u - 1) ≤ max (v u) 1 = 1 ≤ γ`
  theorem ValuationSubring.principalUnitGroup_eq_higherUnitGroup_of_isDiscrete … -- `U^{(1)}` for a discrete valuation
  theorem Valued.isOpen_higherUnitGroup [Valued K Γ₀] {γ : Γ₀} (hγ : γ ≠ 0) :
      IsOpen ((Valued.v.higherUnitGroup γ : Subgroup Kˣ) : Set Kˣ)   -- `Units.continuous_val` + `isOpen_closedBall`
  ```
  The `v u = 1` conjunct is what makes `U^{(γ)} ≤ 𝒪ˣ` for every `γ` (including `γ ≥ 1`, where the second conjunct is
  vacuous); with the `ℤᵐ⁰` value group and `γ = ofAdd (−n)` this is `U^{(n)} = 1 + 𝔪ⁿ` for `n ≥ 1` and `𝒪ˣ` for `n = 0`.
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rn "higherUnit\|oneUnits\|principalUnit" Mathlib/RingTheory/Valuation
  Mathlib/Topology/Algebra/Valued Mathlib/NumberTheory/LocalField` finds only `ValuationSubring.principalUnitGroup`
  (`ValuationSubring.lean:629`, the `< 1` case, as a subgroup of `Kˣ` with `mem_principalUnitGroup_iff`,
  `principal_units_le_units`, `principalUnitGroup_le_principalUnitGroup`, `principalUnitGroup_injective`) and no `γ`-indexed
  version, no openness lemma for it; `Valued.isOpen_closedBall` (`ValuationTopology.lean:253`) is the additive ingredient.
  local-cft has `LocalField.higherUnitGroup K n : Subgroup Kˣ` (`Existence/ArtinSchreierCounting.lean:122`, carrier
  `{x | valuation K x = 1 ∧ valuation K (x - 1) ≤ valuation K ϖ ^ n}`) for `[IsNonarchimedeanLocalField K]` with its
  `uniformizerUnit`, listed in its `UPSTREAM.md` for a new `NumberTheory/LocalField/HigherUnitGroup`; the generic
  `Valuation`-level form above is the Mathlib-idiomatic one and would make local-cft's the instance `γ = v(ϖ)ⁿ`.
- **Retires here.** Nothing sorried. With it, the three obligations `one_mem'`/`mul_mem'`/`inv_mem'` of
  `NumberField.Modulus.congruenceSubgroup` (`GlobalClassFieldTheory/IdealTheoretic/CongruenceSubgroup.lean`, ~60 of the
  lines gcft-333 added — the carrier would be a `Subgroup.comap (IdeleGroup.component K (Sum.inl w))` of
  `Valued.v.higherUnitGroup (ofAdd (−n_P))` intersected over `P`, so the subgroup structure is free) and the closed-ball
  step of `isOpen_congruenceSubgroup` collapse; the successors `thm:idele-class-ray-class` (gcft-335), `def:conductor`
  (gcft-336) and `thm:conductor-ramified` (gcft-337), which quantify over `U_v^{(n)}` and need `U_v^{(n)} ⊆ N L_wˣ` by
  name, get the object instead of restating it. A carrier change of `congruenceSubgroup` is a blueprint change
  (`def:congruence-subgroup` is `\leanok`), so this is a follow-up for the operator, not a worker edit; the comparison
  with local-cft's `higherUnitGroup` at `w.completion` waits for the gateway instance (`local-cft/0001`, pin bump).
- **Status.** proposed (not drafted: the in-repo proofs are the special case inside the carrier, not the generic
  statement; an M-entry is due when someone states the `Valuation`-level form in Lean — gcft-336's worker is the natural
  author, since `def:conductor` is the first node that needs `U_v^{(n)}` as a named object).
### S34 — weak approximation for finite and infinite places: the adic absolute value and the completion at an absolute value *(filed by the gcft-126 worker, 2026-11-22; numbered S28 on the branch, renumbered S31 at the worker's merge with `main` @ `5557f05`, where gcft-175, gcft-142 and gcft-116 had meanwhile taken S28–S30, S32 at its merge with `main` @ `d21ac13`, where gcft-194 had meanwhile taken S31, and S33 at the reviewer's first merge with `main` @ `b04818c` at the gcft-126 approval review, where gcft-129 had meanwhile taken S32, and **S34** at the reviewer's second merge there, with `main` @ `9e1c1d8`, where gcft-333 had meanwhile taken S33 — the gcft-126 task notes, kept verbatim, say S32 and mean this entry)*
- **Target.** `Mathlib/RingTheory/DedekindDomain/AdicValuation/Valuation.lean`, after `adicAbv_coe_eq_one_iff` (its
  `AbsoluteValue` section), for `adicAbv_apply`, `adicAbv_le_one_iff`, `isNontrivial_adicAbv` (no new import); the
  continuity lemma needs `adicCompletion` and the `WithAbs` normed field, so it goes to
  `Mathlib/NumberTheory/NumberField/Completion/FinitePlace.lean` (which imports both) or to a new
  `RingTheory/DedekindDomain/AdicValuation/WithAbs.lean`; `AbsoluteValue.Completion.{algebraMap_ofAbs,
  denseRange_algebraMap}` in `Mathlib/Analysis/Normed/Field/WithAbs.lean`, next to `algebraMap_def` and
  `denseRange_coe`; `NumberField.InfinitePlace.not_isEquiv_of_isNonarchimedean` in
  `Mathlib/NumberTheory/NumberField/InfinitePlace/Basic.lean`, next to `eq_iff_isEquiv` (new import
  `Mathlib.Algebra.Order.Ring.IsNonarchimedean`, for `IsNonarchimedean.apply_natCast_le_one`).
- **Statement.** (verbatim from `GlobalClassFieldTheory/Foundations/WeakApproximation.lean`)
  ```lean
  -- variables: [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) {b : ℝ≥0} (hb : 1 < b)
  theorem IsDedekindDomain.HeightOneSpectrum.adicAbv_apply (x : K) :
      v.adicAbv hb x = WithZeroMulInt.toNNReal (ne_zero_of_lt hb) (v.valuation K x)   -- rfl
  theorem IsDedekindDomain.HeightOneSpectrum.adicAbv_le_one_iff (x : K) :
      v.adicAbv hb x ≤ 1 ↔ v.valuation K x ≤ 1
  theorem IsDedekindDomain.HeightOneSpectrum.isNontrivial_adicAbv : (v.adicAbv (K := K) hb).IsNontrivial
  theorem IsDedekindDomain.HeightOneSpectrum.continuous_algebraMap_comp_ofAbs :
      Continuous fun x : WithAbs (v.adicAbv (K := K) hb) ↦ algebraMap K (v.adicCompletion K) x.ofAbs
  theorem AbsoluteValue.Completion.algebraMap_ofAbs (v : AbsoluteValue K ℝ) (x : WithAbs v) :
      algebraMap K v.Completion x.ofAbs = x
  theorem AbsoluteValue.Completion.denseRange_algebraMap (v : AbsoluteValue K ℝ) :
      DenseRange (algebraMap K v.Completion)
  theorem NumberField.InfinitePlace.not_isEquiv_of_isNonarchimedean (w : InfinitePlace K)
      {a : AbsoluteValue K ℝ} (ha : IsNonarchimedean a) : ¬a.IsEquiv w.val
  ```
  With these, the weak approximation theorem for finitely many places of a number field, finite and infinite
  (`HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K`, or Mathlib's `NumberField.FinitePlace`s), is the same ten-line proof as
  `IsGlobalField.denseRange_algebraMap_pi_completion` here (Mathlib's `AbsoluteValue.denseRange_algebraMap_pi` +
  `DenseRange.piMap`); Mathlib has only the infinite-place case `NumberField.InfinitePlace.denseRange_algebraMap_pi`.
  A Mathlib version of the continuity lemma might rather state that the identity `WithAbs (v.adicAbv hb) →
  WithVal (v.valuation K)` is a uniform equivalence (both directions are the same `toNNReal`-monotonicity argument).
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rn "adicAbv"` finds only `Valuation.lean` (the definition,
  `isNonarchimedean_adicAbv`, `adicAbv_of_mk'`, `adicAbv_of_algebraMap`, `adicAbv_coe_le_one`, `adicAbv_coe_lt_one_iff`,
  `adicAbv_coe_eq_one_iff`) and `NumberField/Completion/FinitePlace.lean` (`NumberField.adicAbv` with base `absNorm v`,
  its `adicAbv_def` and the norm of `FinitePlace.embedding`): no unfolding lemma for a general base, no `IsNontrivial`,
  no `≤ 1` criterion on `K`, and no topological statement relating `WithAbs (adicAbv)` to `adicCompletion`;
  `grep -rn "denseRange" Analysis/Normed/Field/WithAbs.lean` → `denseRange_coe` only (on `WithAbs v`, not on `K`);
  `grep -rn "IsNonarchimedean" NumberTheory/NumberField/InfinitePlace/` → nothing. All seven names `#check` as unknown
  constants against the pinned build.
- **Retires here.** Nothing sorried beyond the node: proved in `GlobalClassFieldTheory/Foundations/WeakApproximation.lean`
  (task gcft-126), node `thm:weak-approximation`, whose `IsGlobalField.*` statements stay project-level (Mathlib has
  no intrinsic `FinitePlace`).
- **Status.** proposed (→ `TechDebt.md` **M22**, numbered at the gcft-126 review on the merged tree, where `main` @
  `b04818c`'s highest entry is M21). Import-minimal `module` probes (worker, 2026-11-22; `lake env lean`, each file `module` +
  `@[expose] public section`, `#print axioms` → `[propext, Classical.choice, Quot.sound]`): the three `adicAbv` lemmas
  verbatim with the only import `Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation`; the continuity lemma (with
  `adicAbv_apply`) with the imports `Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion` +
  `Mathlib.Analysis.Normed.Field.WithAbs`; the two `AbsoluteValue.Completion` lemmas with the only import
  `Mathlib.Analysis.Normed.Field.WithAbs`; `not_isEquiv_of_isNonarchimedean` with
  `Mathlib.NumberTheory.NumberField.InfinitePlace.Basic` + `Mathlib.Algebra.Order.Ring.IsNonarchimedean` (it fails
  without the latter: `IsNonarchimedean.apply_natCast_le_one` is not imported by `InfinitePlace/Basic.lean`). In a
  `module`, `AbsoluteValue.Completion.algebraMap_def` must be used as a rewrite: `AbsoluteValue.Completion.coe` and
  `equivAux` are not exposed, so `algebraMap K v.Completion = (↑) ∘ WithAbs.toAbs v` is not a `rfl` outside
  `WithAbs.lean`.
  Re-run by the reviewer at the gcft-126 approval review (2026-11-22, `/tmp/gcft126-review/ProbeS32{a,b,c,d}.lean`, plain
  `import` scratches under `lake env lean`): all four probes elaborate the seven statements verbatim with exactly the
  import lists above, `#print axioms` = `[propext, Classical.choice, Quot.sound]` each; the greps re-run at `6c9a0a07`
  (`adicAbv` in two files only, `denseRange_coe` only in `WithAbs.lean`, no `IsNonarchimedean` under
  `NumberTheory/NumberField/InfinitePlace/`) — genuine gaps; the seven names are absent from both dependencies.

### S35 — a discrete valuation ring with finite residue field has finite quotients
*(filed by the gcft-115 worker, 2026-11-22; numbered S32 on the branch, S34 at the worker's merge with `main` @ `9e1c1d8`, where gcft-129 and gcft-333 had meanwhile taken S32 and S33, and **S35** since the reviewer's merge with `main` @ `b5cda3d` at the gcft-115 approval review, where gcft-126 had meanwhile taken S34; the first gcft-115 commit message says S32, the gcft-115 task notes and the one `S34` token in the module docstring of `Foundations/LocalFieldAtPlace.lean` (*Implementation notes*, next to the lemma name) say S34 — all kept verbatim, all meaning this entry; the docstring token is the one-word follow-up for the next task that touches the module, the gcft-129 rule)*
- **Target.** `Mathlib/RingTheory/Ideal/Quotient/HasFiniteQuotients/Basic.lean`, after `of_module_finite` (it then
  needs `Mathlib.RingTheory.DiscreteValuationRing.Basic` and `Mathlib.RingTheory.LocalRing.Quotient`), or a new
  `Mathlib/RingTheory/Ideal/Quotient/HasFiniteQuotients/DiscreteValuationRing.lean` importing the three files.
- **Statement.** (verbatim from `GlobalClassFieldTheory/Foundations/LocalFieldAtPlace.lean`)
  ```lean
  theorem Ring.HasFiniteQuotients.of_isDiscreteValuationRing (A : Type*) [CommRing A]
      [IsDomain A] [IsDiscreteValuationRing A] [Finite (IsLocalRing.ResidueField A)] :
      Ring.HasFiniteQuotients A where
    finiteQuotient {I} hI := by
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
      obtain ⟨n, rfl⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
      exact IsLocalRing.finite_quotient_iff.mpr
        ⟨n, by rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]⟩
  ```
  A nonzero ideal of a discrete valuation ring is `𝔪ⁿ`, and `A ⧸ 𝔪ⁿ` is finite for a noetherian local ring with finite
  residue field (`IsLocalRing.finite_quotient_iff`). Mathlib might prefer it as a low-priority instance, or the
  generalisation to noetherian local domains of dimension `≤ 1` (every nonzero ideal is `𝔪`-primary, so `A ⧸ I` is
  artinian and `exists_maximalIdeal_pow_le_of_isArtinianRing_quotient` applies).
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rn "HasFiniteQuotients" Mathlib` finds only the class, the
  `Finite R` and `ℤ` instances, `of_module_finite` and the consequences (`DimensionLEOne`, `IsNoetherianRing`, norms);
  `grep -rn "of_isDiscreteValuationRing"` finds only `ValuationRing.of_isDiscreteValuationRing`; under `import Mathlib`,
  `first | infer_instance | exact?` fails on `Ring.HasFiniteQuotients A` for a discrete valuation ring `A` with
  `[Finite (IsLocalRing.ResidueField A)]` (`/tmp/scratch115/probe/ExactQ.lean`).
- **Retires here.** Nothing sorried: it is the content of `IsGlobalField.FinitePlace.instHasFiniteQuotients`
  (`thm:finite-place-local-field`, proved at gcft-115), the hypothesis under which the gateway
  `IsDedekindDomain.HeightOneSpectrum.instIsNonarchimedeanLocalFieldAdicCompletion` (S4) applies at a finite place of a
  global field with `R = v`; the instance itself is a two-line application next to `FinitePlace.finite_residueField`
  (S27) and stays project-level (Mathlib has no `IsGlobalField`).
- **Status.** proposed (import-minimal `module` probe by the gcft-115 worker, 2026-11-22: the statement and proof above
  elaborate verbatim, `#print axioms` = `[propext, Classical.choice, Quot.sound]`, in a scratch whose only imports are
  `Mathlib.RingTheory.DiscreteValuationRing.Basic`, `Mathlib.RingTheory.LocalRing.Quotient` and
  `Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic` — each of the three is needed:
  `/tmp/scratch115/probe/ProbeS32{,b,c}.lean`.)

### S36 — maps into a restricted product through a principal factor; finitely many places over `∞` *(filed by the gcft-117 worker, 2026-11-22; numbered S29 on the branch, renumbered S30 at the worker's merge with `main` @ `a8f934f`, where gcft-142 had meanwhile taken S29, S34 at the worker's second merge with `main` @ `9e1c1d8`, where gcft-116, gcft-194, gcft-129 and gcft-333 had meanwhile taken S30–S33, S35 at the reviewer's merge with `main` @ `b5cda3d` at the gcft-117 second review, where gcft-126 had meanwhile taken S34 and M22, and **S36** at the reviewer's second merge at that review, with `main` @ `4c9ca72`, where gcft-115 had meanwhile taken S35 and M23; the gcft-117 task notes and `TechDebt.md` entries, kept verbatim, say S30 / M20, S34 / M22 or S35 / M23 and mean this entry and M24)*
- **Target.** (a) `Mathlib/Topology/Algebra/RestrictedProduct/TopologicalSpace.lean`, section `general` (after
  `isEmbedding_inclusion_principal`): the converse direction of the universal property for maps *into* a restricted
  product. (b) `Mathlib/NumberTheory/FunctionField.lean`, with the places at infinity of S14 (the integral closure
  `ringOfIntegersAtInfinity Fq K` of `𝒪_∞ = (RatFunc.inftyValuation Fq).valuationSubring`).
- **Statement.**
  ```lean
  theorem RestrictedProduct.continuous_rng_of_le_principal {ι : Type*} {R : ι → Type*}
      {A : (i : ι) → Set (R i)} [∀ i, TopologicalSpace (R i)] {𝓕 : Filter ι} {T : Set ι}
      (hT : 𝓕 ≤ Filter.principal T) {X : Type*} [TopologicalSpace X]
      {f : X → Πʳ i, [R i, A i]_[𝓕]} (hf : ∀ x, ∀ i ∈ T, f x i ∈ A i)
      (hc : ∀ i, Continuous fun x => f x i) : Continuous f
  instance FunctionField.InfinitePlace.instFinite (Fq K : Type*) [Field Fq] [DecidableEq (RatFunc Fq)]
      [Field K] [Algebra (RatFunc Fq) K] [FunctionField Fq K] [Algebra.IsSeparable (RatFunc Fq) K] :
      Finite (FunctionField.InfinitePlace Fq K)  -- `HeightOneSpectrum (ringOfIntegersAtInfinity Fq K)`
  ```
  (a) is three lines: `f` factors through `Πʳ i, [R i, A i]_[𝓟 T]` (`continuous_rng_of_principal_iff_forall`), then
  `continuous_inclusion hT`. (b): every height-one prime of the integral closure lies over the maximal ideal of the
  discrete valuation ring `𝒪_∞` (`HeightOneSpectrum.under`, `IsLocalRing.eq_maximalIdeal`), so it divides the nonzero
  ideal `(t⁻¹)`, and `Ideal.finite_factors`.
- **Not already in Mathlib.** grep at `6c9a0a07`: `RestrictedProduct/TopologicalSpace.lean` has
  `continuous_rng_of_principal` / `_of_top` / `_of_bot` / `_of_principal_iff_forall` (maps into a restricted product
  along a *principal* filter) and `continuous_dom*` (maps *out of* one), but nothing for maps into the cofinite product
  through a principal factor; `exact?` cannot close (a) in a scratch importing only
  `Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace`. For (b): Mathlib has no `ringOfIntegersAtInfinity`
  (S14), and no finiteness statement for `HeightOneSpectrum` of a semilocal Dedekind domain (grep `Finite
  (HeightOneSpectrum`, `HeightOneSpectrum.*Finite`: only `Ideal.finite_factors` and the norm-bounded finiteness of
  `Ideal/Norm/AbsNorm.lean`).
- **Retires here.** Proved in `GlobalClassFieldTheory/Foundations/AdeleRing.lean` (task gcft-117), node
  `def:ff-adele-ring`: (a) is the continuity of the inverse of `FunctionField.adeleRingEquiv` (with
  `continuous_dom_prod_right` for the source); (b) makes the places over `∞` a finite index set, so that the adèles
  over all places split as `FiniteAdeleRing (ringOfIntegers Fq K) K × ∏_{w ∣ ∞} K_w` with the product topology. The
  construction itself stays project-level (Mathlib has no `IsGlobalField.AdeleRing`); a Mathlib function-field adèle
  ring would be the restricted product over S14's places, and then the same proof applies verbatim.
  S30 (`RestrictedProduct.congr` + `sumEquiv`, filed at the gcft-116 review) is the Mathlib-level generalisation
  of this construction: with S30 and (b), `FunctionField.adeleRingEquiv` is `sumEquiv` after `congr` along
  `FunctionField.placeEquiv`.
- **Status.** proposed. Import-minimal probes (worker, 2026-11-22): (a) elaborates verbatim, axiom-clean, in a scratch
  whose only import is `Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace` (no new import in the target
  file); (b), stated for `HeightOneSpectrum (integralClosure (RatFunc.inftyValuation Fq).valuationSubring K)`, in a
  scratch importing `Mathlib.FieldTheory.RatFunc.Valuation`, `Mathlib.NumberTheory.FunctionField`,
  `Mathlib.RingTheory.DedekindDomain.Factorization` and `Mathlib.RingTheory.DedekindDomain.IntegralClosure`.
  *Reviewer (gcft-117 review, 2026-11-22):* both probes re-run — (a) reproduced verbatim (`/tmp/rev117/probeA.lean`,
  `[propext, Classical.choice, Quot.sound]`) and `exact?` fails on it with only that import (`probeA2.lean`): a genuine
  gap; (b) reproduced (`probeB.lean`) with `integralClosure.isDedekindDomain _ (RatFunc Fq) K` supplied as an instance
  (`#synth` finds `IsDiscreteValuationRing`/`IsDedekindDomain` for `𝒪_∞` and `Algebra.IsIntegral` for the closure, not
  the closure's Dedekind instance — M4/S14's definition half, so (b) ships with S14). Nearest Mathlib facts for (b), at
  `6c9a0a07`: `IsDedekindDomain.HeightOneSpectrum.equivPrimesOver` and `IsDedekindDomain.primesOver_finite`
  (`RingTheory/DedekindDomain/Ideal/Lemmas.lean`) give the finiteness of the height-one primes over ONE prime `p`; the new
  content is the semilocal step (every height-one prime of the integral closure of a DVR lies over its maximal ideal),
  so the PR should state `Finite (HeightOneSpectrum B)` for `B` Dedekind and integral over a DVR, next to
  `IsLocalRing.primesOverFinset_eq`, and derive the function-field instance. → `TechDebt.md` M24 (M20 at the gcft-117
  review; M22 after the worker's merge with `main` @ `9e1c1d8`, where gcft-194 and gcft-129 had meanwhile taken M20
  and M21; M23 after the reviewer's merge with `main` @ `b5cda3d` at the second review, where gcft-126 had taken M22;
  M24 since the reviewer's second merge at that review, with `main` @ `4c9ca72`, where gcft-115 had taken M23).

### S37 — groups of order at most two; the abelianization of an `IsMulCommutative` group; norms from `ℂ`; completions at infinite places are finite Galois
*(added 2026-11-22 by the gcft-196 worker, on `main` @ `2c79736`, where S28 was the last entry; numbered S29 on the branch, renumbered S30 at the worker's merge with `main` @ `a8f934f`, where gcft-142 had meanwhile taken S29, renumbered S31 at the reviewer's merge with `main` @ `5557f05`, where gcft-116 had meanwhile taken S30, renumbered S32 at the gcft-196 review's verdict, `main` having moved to `d21ac13` where gcft-194 took S31, renumbered S35 at the worker's merge with `main` @ `b5cda3d`, where gcft-129, gcft-333 and gcft-126 had meanwhile taken S32 (with M21), S33 and S34 (with M22), and renumbered **S37** at its merge with `main` @ `c08e4ff`, where gcft-115 and gcft-117 had meanwhile taken S35 (with M23) and S36 (with M24) — the gcft-196 task notes and the entries written before say S30/S31/S32/S35 and mean this entry.)*
- **Target.** (a) `Mathlib/GroupTheory/SpecificGroups/Cyclic/Subgroup.lean`, next to
  `Subgroup.eq_bot_or_eq_top_of_prime_card`; (b) `Mathlib/GroupTheory/Abelianization/Defs.lean`, next to
  `Group.Abelianization.equivOfComm`; (c) a file with both `Algebra.norm_complex_apply` (`RingTheory/Complex.lean`) and
  `Real.sqrt` (`Analysis/Real/Sqrt.lean`), e.g. a new `Analysis/Complex/Norm…` or `RingTheory/Complex.lean` with the
  `sqrt` import; the index form needs `Algebra/Order/Ring/Units.lean`'s `Units.index_posSubgroup`; (d)
  `Mathlib/NumberTheory/NumberField/Completion/Ramification.lean`, next to `IsRamified.finrank_eq_two` /
  `IsUnramified.finrank_eq_one`.
- **Statement.** (verbatim from `GlobalClassFieldTheory/Archimedean/InvariantMap.lean`)
  ```lean
  theorem eq_of_ne_one_of_natCard_le_two {G : Type*} [Group G] [Finite G] (hG : Nat.card G ≤ 2)
      {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) : x = y
  theorem isMulCommutative_of_natCard_le_two {G : Type*} [Group G] [Finite G]
      (hG : Nat.card G ≤ 2) : IsMulCommutative G
  theorem Subgroup.eq_bot_or_eq_top_of_natCard_le_two {G : Type*} [Group G] [Finite G]
      (hG : Nat.card G ≤ 2) (H : Subgroup G) : H = ⊥ ∨ H = ⊤
  def Group.Abelianization.equivOfIsMulCommutative {H : Type*} [Group H] [IsMulCommutative H] :
      H ≃* Abelianization H        -- `of`, with inverse `lift (MonoidHom.id H)`
  theorem Real.range_norm_complex :
      (Units.map (Algebra.norm ℝ : ℂ →* ℝ)).range = Units.posSubgroup ℝ
  theorem Real.index_range_norm_complex : (Units.map (Algebra.norm ℝ : ℂ →* ℝ)).range.index = 2
  -- (d), for infinite places `w ∣ v` of an arbitrary `L / K` (`[w.LiesOver v]`), with the algebra
  -- `letI := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val`:
  theorem NumberField.InfinitePlace.finiteDimensional_completion_of_liesOver … :
      FiniteDimensional v.Completion w.Completion
  theorem NumberField.InfinitePlace.isGalois_completion_of_liesOver … : IsGalois v.Completion w.Completion
  theorem NumberField.InfinitePlace.natCard_algEquiv_completion_le_two … :
      Nat.card Gal(w.Completion/v.Completion) ≤ 2
  ```
  In Mathlib the three group lemmas would carry `@[to_additive]`, as `Subgroup.eq_bot_or_eq_top_of_prime_card` does, and
  `equivOfIsMulCommutative` `@[to_additive (attr := simps)]` like `equivOfComm` (whose bundled-`CommGroup` form it
  generalises). (d) uses S16's `Complex.natCard_algEquivReal`, S26's `AlgEquiv.autCongrOfRingEquiv` and two gcft-193
  helpers of this file (`IsUnramified.subsingleton_algEquiv`, `IsRamified.ringEquivComplexOfIsComplex_algebraMap`), so
  it moves after S16 and S26.
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rn "theorem eq_bot_or_eq_top_of" Mathlib/` finds only
  `Subgroup.eq_bot_or_eq_top_of_prime_card` (prime cardinality, so not the trivial group); `card_le_two` group lemmas
  exist only for permutation groups (`Equiv.Perm.isMulCommutative_iff_card_le_two`, `Equiv.Perm.isCyclic_of_card_le_two`);
  `Abelianization/Defs.lean` has `equivOfComm` (bundled `CommGroup`) and `lift` for `[IsMulCommutative A]` but no
  isomorphism for the mixin; `posSubgroup` occurs nowhere under `RingTheory/` or `Analysis/Complex/`; `grep -rn IsGalois`
  in `NumberTheory/NumberField/Completion/` and `FiniteDimensional\|Module.Finite` in `Completion/Ramification.lean`,
  `Completion/InfinitePlace.lean`: none.
- **Retires here.** Nothing sorried: they are the group-theoretic and archimedean inputs of `thm:arch-norm-index`
  (`NumberField.InfinitePlace.normResidueMulEquiv`, its pins, `Real.index_range_norm_complex`; gcft-196). (d) also gives
  the `Galois` and `FiniteDimensional` halves of gcft-152's `NumberField.InfinitePlace.isGalois_completion` /
  `finiteDimensional_completion` without the hypothesis `IsGalois K L`.
- **Status.** proposed → `TechDebt.md` **M25** (numbered M21 at the gcft-196 review, 2026-11-22, after `main` @ `d21ac13`'s M20, gcft-194's; renumbered M23 at the worker's merge with `main` @ `b5cda3d`, where gcft-129 and gcft-126 had meanwhile taken M21 and M22, and M25 at its merge with `main` @ `c08e4ff`, where gcft-115 and gcft-117 had taken M23 and M24; the three probes below re-run by the reviewer in
  `/tmp/rev196/S30{a,b,c}.lean`, no output, and the not-in-Mathlib greps repeated; re-run once more at the second gcft-196 review on the
  merged tree `3879aea`, `/tmp/rev196b/S37{a,b,c}.out`, all three empty). Import-minimal probes by the gcft-196 worker, 2026-11-22, in `module` scratches with the
  standard linter set: (a) elaborates verbatim with the only import `Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup`,
  (b) with `Mathlib.GroupTheory.Abelianization.Defs`, (c) with `Mathlib.RingTheory.Complex`,
  `Mathlib.Algebra.Order.Ring.Units` and `Mathlib.Analysis.Real.Sqrt`; no output, axiom-clean). The other generic
  declarations of `thm:arch-norm-index` are dependency-shaped, not Mathlib-shaped: the field-generic
  `ClassFieldTheory.unitsNormResidueMulEquiv` / `hOneQModZIsoHom_unitsNormResidueMulEquiv_mk` belong in local-cft's
  `Reciprocity.lean` (its `LocalField.normResidueMulEquiv K L` is, by `rfl`, `unitsNormResidueMulEquiv K L
  (isClassModule_units K L) (fundamentalClass K L) (isFundamentalClass_fundamentalClass K L)` — checked in a `module`
  scratch), and `TateCohomology.isClassModule_of_forall_eq_bot_or_eq_top`, `ClassFieldTheory.isFundamentalClass_symm_cyclicGen`
  in CFT_clean's `Nakayama/ClassModule.lean`; no dependency change is needed (nothing copied or redefined), so no
  `upstream/` proposal was filed — candidates for the next local-cft / CFT_clean bundles.

### S38 — the order of a principal fractional ideal; a finite class group dies away from finitely many primes *(filed by the gcft-132 worker, 2026-11-22; numbered S33 on the branch, renumbered S37 at the worker's merge with `main` @ `061bbb7`, where gcft-333, gcft-126, gcft-115 and gcft-117 had meanwhile taken S33–S36, and **S38** at the reviewer's merge with `main` @ `5a5fbf8` at the gcft-132 approval review, where gcft-196 had meanwhile taken S37 — the gcft-132 task notes and the three `S37` docstring tokens of `Foundations/SIdeles.lean`, kept verbatim, mean this entry; → `TechDebt.md` M26)*
- **Target.** `Mathlib/RingTheory/DedekindDomain/Factorization.lean`: the first lemma in `namespace FractionalIdeal`,
  next to `count_coeIdeal` (same `variable (K) (v : HeightOneSpectrum R)` block); the second after
  `ClassGroup.exists_mk0_eq_and_isCoprime` (same file, which already imports `Mathlib.RingTheory.ClassGroup.Basic`).
  `Factorization.lean` does not import `Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation` (nor conversely: in
  the pinned Mathlib `count` and `HeightOneSpectrum.valuation` never meet in one file), so the PR adds that import
  (no cycle: `FractionalIdeal.count` is an unknown constant in a scratch importing `AdicValuation/Valuation.lean`
  alone, so that file does not import `Factorization.lean`, even transitively); the alternative is a new file
  `RingTheory/DedekindDomain/AdicValuation/Count.lean` importing both.
- **Statement.**
  ```lean
  theorem FractionalIdeal.count_spanSingleton_eq_neg_log_valuation (x : K) :
      count K v (spanSingleton R⁰ x) = -WithZero.log (v.valuation K x)
  theorem ClassGroup.exists_finite_forall_exists_valuation_eq [Finite (ClassGroup R)] :
      ∃ P : Set (HeightOneSpectrum R), P.Finite ∧ ∀ f : HeightOneSpectrum R → ℤ,
        (∀ᶠ v in Filter.cofinite, f v = 0) →
          ∃ a : K, a ≠ 0 ∧ ∀ v ∉ P, v.valuation K a = WithZero.exp (-f v)
  ```
  The first has no side condition (both sides vanish at `x = 0`, `WithZero.log 0 = 0`); proof: `x = r / s`,
  `(x) = (s)⁻¹ (r)`, then `count_well_defined` against `valuation_of_algebraMap` + `intValuation_if_neg` (8 lines). The
  second says that the ring of `P`-integers has trivial class group for `P` large ("`Cl_S` is finite"): representatives
  `I_c` of the finitely many classes (`ClassGroup.induction`), `P` the union of their supports (`finite_factors`), and
  for `f` the fractional ideal `J = ∏ᶠ v ^ f v` (`count_finprod`) times `I_c⁻¹`, `c` the class of `J`, is principal
  (`ClassGroup.mk_eq_one_iff`) (30 lines).
- **Not already in Mathlib.** grep at `6c9a0a07`: `Factorization.lean` never mentions `valuation` (its `count_*` API
  stops at `count_coeIdeal`, `count_coeIdeal_nonneg`, `count_mono`), and `AdicValuation/Valuation.lean` never mentions
  `FractionalIdeal`; S17's proposed `count_spanSingleton` is the `Associates` formula for `x ∈ R`, not the valuation.
  `exact?` under `import Mathlib` fails on the statement above and on its `x ≠ 0 → v.valuation K x = exp (-count …)` form.
  Nothing states that a finite class group becomes trivial after removing finitely many primes: the `ClassGroup` API
  (`exists_mk0_eq_and_isCoprime`, `mk0_surjective`, `induction`, `card_classGroup_eq_one_iff`) has no such lemma, and
  `SInteger.lean` uses the class group only to show that `S.integer K` is a localisation of `R`
  (`isLocalizationSInteger`, under `IsMulTorsion (ClassGroup R)`), never that its class group vanishes.
- **Retires here.** Nothing sorried. The Dedekind-domain half of `IsGlobalField.IdeleGroup.exists_finset_mul_sIdeles_eq_top`
  (through `IsGlobalField.IdeleGroup.exists_finset_mul_sIdeles_eq_top_of_finite_classGroup`; `thm:idele-class-finite-index-S`,
  proved at gcft-132 in `GlobalClassFieldTheory/Foundations/SIdeles.lean`; PR = move). Also the natural input of
  `thm:s-unit-theorem` (the valuation map `K_Sˣ → ℤ^{S ∖ S_∞}` has image of finite index) and of
  `thm:idele-class-ray-class` (orders of `(a)` at the primes dividing `𝔪_f`). The `IsGlobalField.*` statements stay
  project-level (Mathlib has no `IsGlobalField`).
- **Status.** proposed. Import-minimal probe (worker, 2026-11-22): both statements and proofs above (verbatim from
  `SIdeles.lean`, there with the fraction field named `F`) elaborate axiom-clean (`propext`, `Classical.choice`,
  `Quot.sound`) and warning-free under `weak.linter.mathlibStandardSet` in a scratch whose only imports are
  `Mathlib.RingTheory.DedekindDomain.Factorization` and `Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation`.
  Re-run by the reviewer at the gcft-132 review (2026-11-22, `/tmp/gcft132-scratch/S37.lean`, the two lemmas verbatim with
  only those two imports, `-Dweak.linter.mathlibStandardSet=true`): no output, `#print axioms` = `[propext, Classical.choice,
  Quot.sound]` for both; the not-in-Mathlib greps repeated at `6c9a0a07` (`Factorization.lean` has 0 occurrences of
  `valuation`, `AdicValuation/Valuation.lean` 0 of `FractionalIdeal`, no Mathlib file mentions both `FractionalIdeal.count`
  and `HeightOneSpectrum.valuation`/`intValuation`; the only `Finite`/`Fintype (ClassGroup R)` consumers are
  `card_classGroup_eq_one_iff`, the two coprime-order lemmas of `ClassGroup/Basic.lean`, the finiteness instances and
  `SInteger.lean`'s torsion use) — genuine gaps. → `TechDebt.md` M26.

### S39 — separating transcendentals and the finiteness inputs of the function-field `S`-unit theorem *(filed by the gcft-130 worker, 2026-11-22; numbered S37 on the branch, S38 after the worker's merge with `main` @ `5a5fbf8`, where gcft-196 had taken S37, and **S39** after its merge with `main` @ `6d6d9f0`, where gcft-132 had taken S38)*
- **Target.** (a) `Mathlib/FieldTheory/PurelyInseparable/PerfectClosure.lean`, next to
  `IntermediateField.adjoin_eq_adjoin_pow_expChar_of_isSeparable'` (whose converse it is, for `S = E` and `E / F`
  finite), and beside it (b); (c) `Mathlib/FieldTheory/RatFunc/Valuation.lean`, after `inftyValuation.polynomial`;
  (d) `Mathlib/NumberTheory/FunctionField.lean` together with the places at infinity of S14 (it needs
  `ringOfIntegersAtInfinity`); (e) the `S`-unit theorem itself is S8.
- **Statement.**
  ```lean
  -- (a) a finite extension `K / F` with `K = F(Kᵖ)` is separable
  theorem Algebra.IsSeparable.of_adjoin_range_frobenius_eq_top {F K : Type*} [Field F] [Field K]
      [Algebra F K] [FiniteDimensional F K] (p : ℕ) [ExpChar K p]
      (h : IntermediateField.adjoin F (Set.range (frobenius K p)) = ⊤) : Algebra.IsSeparable F K
  -- (b) `[K : Kᵖ] ≤ p` propagates: `K = Kᵖ(t)` gives `K = Kᵖ(g)` for every `g ∉ Kᵖ`
  theorem Subfield.closure_insert_range_frobenius_eq_top_of_notMem {K : Type*} [Field K] (p : ℕ)
      [Fact p.Prime] [CharP K p] {t g : K}
      (ht : Subfield.closure (insert t (Set.range (frobenius K p))) = ⊤)
      (hg : g ∉ Set.range (frobenius K p)) :
      Subfield.closure (insert g (Set.range (frobenius K p))) = ⊤
  -- (c) `f = P + A / tᶜ + Q` with `deg A < c` and `tᶜ Q ∈ 𝒪_∞`
  theorem RatFunc.exists_mem_degreeLT_X_pow_mul_sub_mem_valuationSubring (F : Type*) [Field F]
      [DecidableEq (RatFunc F)] (f : RatFunc F) (c : ℕ) :
      ∃ P A : F[X], A ∈ degreeLT F c ∧ RatFunc.X ^ c * (f - algebraMap F[X] (RatFunc F) P -
        algebraMap F[X] (RatFunc F) A / RatFunc.X ^ c) ∈ (RatFunc.inftyValuation F).valuationSubring
  -- (d) for `FunctionField Fq K` with `Fq` finite (and `K / 𝔽_q(t)` separable for the first and third):
  --     the constants are finitely many, the genus is finite, `K = Kᵖ(t)`, a function with one pole
  theorem FunctionField.finite_setOf_forall_mem :
      {x : K | ∀ v : IsGlobalField.FinitePlace K, x ∈ v.val}.Finite
  theorem FunctionField.finite_quotient_ringOfIntegers_sup_ringOfIntegersAtInfinity
      [DecidableEq (RatFunc Fq)] : Finite (K ⧸ ((ringOfIntegers Fq K).toSubring.toAddSubgroup ⊔
        (ringOfIntegersAtInfinity Fq K).toSubring.toAddSubgroup))
  theorem FunctionField.closure_insert_range_frobenius_eq_top (p : ℕ) [Fact p.Prime] [CharP Fq p]
      [CharP K p] : Subfield.closure
        (insert (algebraMap (RatFunc Fq) K RatFunc.X) (Set.range (frobenius K p))) = ⊤
  theorem FunctionField.exists_notMem_forall_ne_mem :
      ∃ (v₀ : IsGlobalField.FinitePlace K) (g : K), g ∉ v₀.val ∧ ∀ w, w ≠ v₀ → g ∈ w.val
  ```
  and, from (a)–(b) and (d), the separating-transcendental criterion "`g ∈ K` transcendental and not a `p`-th power ⇒
  `K / 𝔽_p(g)` finite separable" (here `IsGlobalField.finiteDimensional_adjoin_of_transcendental`,
  `IsGlobalField.isSeparable_adjoin_of_transcendental`, stated for `[IsGlobalField K] [Algebra (ZMod p) K]`; a
  Mathlib form would take a finitely generated `K / k` of transcendence degree one over a perfect `k`, cf. S21). In a
  Mathlib PR the place-theoretic statements of (d) are restated on `{A : ValuationSubring K // IsDiscreteValuationRing
  A}` (as S14's partition half, `TechDebt.md` M16) or on the height-one primes of the two rings of integers.
- **Not already in Mathlib.** grep at `6c9a0a07`: the separable direction only — `adjoin_eq_adjoin_pow_expChar_of_isSeparable(')`,
  `Field.span_map_pow_expChar_pow_eq_top_of_isSeparable`, `LinearIndependent.map_pow_expChar_pow_of_isSeparable`; the
  converse is absent (`SeparablyGenerated.lean` records a related "TODO: show that this is an if and only if");
  nothing on `[K : Kᵖ]`, on the genus or the constants of a function field (no `genus` in `NumberTheory`, `FieldTheory`,
  `RingTheory`), and `RatFunc/Valuation.lean` has only `inftyValuation.polynomial`/`.X`/`.C`. The `S`-unit theorem is
  the TODO of `RingTheory/DedekindDomain/SInteger.lean` (S8).
- **Retires here.** Nothing sorried (`thm:ff-units`, `FunctionField.rank_sUnits`, proved axiom-clean at gcft-130 in
  `GlobalClassFieldTheory/Foundations/SUnits.lean`, together with these helpers). Upstream they would make the
  function-field half of S8 a short assembly.
- **Status.** proposed. The proof of (a) is the Frobenius-orbit argument: for `L` the separable closure, `K = L(K^{p^m})`
  for all `m`, and `K^{p^e} ⊆ L` at the exponent `e` of `K / L`; (b) compares `[K : Kᵖ] ≤ p` with the degree `pⁿ`, `n ≥ 1`,
  of the purely inseparable minimal polynomial of `g`; (c) is two Euclidean divisions; the genus bound uses a basis of
  `K / 𝔽_q(t)` in `R` and `exists_integral_multiples` over `𝒪_∞`; the single-pole function comes from the pigeonhole
  principle in `K / (R + R_∞)` applied to the powers of a generator of a place of the semilocal principal ideal domain
  `R_∞` (finitely many places over `∞`: S36).
  *Reviewer (gcft-130 review, 2026-11-22):* all 18 `\lean{}` names of `thm:ff-units` `[propext, Classical.choice,
  Quot.sound]`; the not-in-Mathlib claims re-checked at `6c9a0a07` — `PerfectClosure.lean` has only the separable direction,
  `SeparablyGenerated.lean` line 285 keeps the converse as "TODO: show that this is an if and only if", `RatFunc/Valuation.lean`
  stops at `inftyValuation.X_inv`, no `genus` under `NumberTheory`/`FieldTheory`/`RingTheory`, `SInteger.lean` still lists
  the `S`-unit theorem as a TODO. → `TechDebt.md` M27.
  *gcft-120 (2026-11-22):* (c) and the first two statements of (d) moved verbatim (same names, statements, proofs,
  anchors) from `Foundations/SUnits.lean` to the new upstream module `Foundations/FunctionFieldGenus.lean`, which
  `Foundations/AdeleRing.lean` imports: the finiteness of the constants gives the discreteness of a function field in
  its adèles and the finiteness of the genus their cocompactness (S6).

### S40 — characters into `μ_n`: counting them, and nondegenerate pairings into `μ_n` are perfect *(filed by the gcft-224 worker, 2026-11-22; numbered S29 on the branch, S32 at the worker's merge with `main` @ `d21ac13`, where gcft-142, gcft-116 and gcft-194 had meanwhile taken S29–S31, S33 at its merge with `main` @ `b04818c`, where gcft-129 had taken S32, S34 at the reviewer's merge with `main` @ `9e1c1d8` at the gcft-224 approval review, where gcft-333 had meanwhile taken S33, and **S40** since the worker's merge with `main` @ `6d6d9f0` after that approval, where gcft-126, gcft-115, gcft-117, gcft-196 and gcft-132 had meanwhile taken S34–S38 — the gcft-224 task notes and `TechDebt.md` entries, kept verbatim, say S33 or S34 (and M22) and mean this section (and M28); **S40** / **M28** since the second gcft-224 review's merge with `main` @ `7d997b2` (2026-11-22), where gcft-130 had meanwhile taken S39 and M27)*
- **Target.** `Mathlib/GroupTheory/FiniteAbelian/Duality.lean` (after `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`)
  for the two duality lemmas; `Mathlib/GroupTheory/Exponent.lean` (next to `Group.exponent_quotient_dvd`) for the
  exponent lemma.
- **Statement.** Verbatim from `GlobalClassFieldTheory/SecondInequality/KummerTheory.lean` (all three proved,
  axiom-clean, 0 warnings):
  ```lean
  theorem CommGroup.card_monoidHom_rootsOfUnity_of_exponent_dvd (G M : Type*) [CommGroup G]
      [Finite G] [CommMonoid M] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity M n]
      (hG : Monoid.exponent G ∣ n) :
      Nat.card (G →* rootsOfUnity n M) = Nat.card G
  theorem MonoidHom.bijective_of_injective_of_injective_flip {A B M : Type*} [Group A]
      [CommGroup B] [Finite B] [CommMonoid M] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity M n]
      (hB : Monoid.exponent B ∣ n) (Φ : A →* B →* rootsOfUnity n M) (h₁ : Function.Injective Φ)
      (h₂ : Function.Injective Φ.flip) :
      Function.Bijective Φ
  theorem QuotientGroup.exponent_dvd_of_forall_pow_mem {G : Type*} [Group G]
      (N : Subgroup G) [N.Normal] {n : ℕ} (h : ∀ g : G, g ^ n ∈ N) :
      Monoid.exponent (G ⧸ N) ∣ n
  ```
  The second is the group analogue of `LinearMap.flip_injective_iff₁`: `Φ` embeds `A` into `Hom(B, μ_n)`, of order `#B`,
  so `A` is finite abelian of exponent dividing `n` and `#Hom(A, μ_n) = #A`; `Φ.flip` embeds `B` into `Hom(A, μ_n)`, so
  `#A ≤ #B ≤ #A`. No hypothesis on `A` beyond `Group` is needed. A Mathlib version of the first would rather state the
  equivalence `(G →* rootsOfUnity n M) ≃* (G →* Mˣ)` for `Monoid.exponent G ∣ n` (post-composition with
  `(rootsOfUnity n M).subtype`, inverse `MonoidHom.codRestrict`; the `Finite (G →* Mˣ)` instance in
  `RingTheory/RootsOfUnity/EnoughRootsOfUnity.lean` runs this argument for `n = Monoid.exponent G`) and derive the count.
- **Not already in Mathlib.** grep at `6c9a0a07`: `Nat.card (… →* …)` occurs only in
  `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity` (characters into `Mˣ`, not into `μ_n(M)`) and, for a cyclic source,
  `IsCyclic.monoidHom_equiv_self` / `IsCyclic.monoidHom_mulEquiv_rootsOfUnity`; the perfect-pairing API is linear
  (`LinearMap.IsPerfPair`, `LinearMap.flip_injective_iff₁`/`₂` for finite-dimensional vector spaces), with no group or
  `μ_n` analogue (grep `injective_flip`, `bijective_of_injective_of`: none in `GroupTheory/`); for the exponent of a
  quotient there is only `Group.exponent_quotient_dvd` (`exponent (G ⧸ H) ∣ exponent G`). The three names are absent from
  the pinned build (`blueprint_dag_check.py --lean`: no NEW name exists upstream).
- **Retires here.** Nothing sorried: they are the counting step of `Field.kummerGalEquiv` and
  `Field.finrank_kummerExtension` (`thm:kummer-correspondence` (d), proved at gcft-224), and with them the Kummer half of
  S9 needs no further group-theoretic preliminaries.
- **Status.** proposed. Import-minimal probes (worker, 2026-11-22; `/tmp/scratch224/ProbeS29a.lean`, `ProbeS29b.lean`):
  the two duality lemmas elaborate verbatim, axiom-clean, in a scratch whose only import is
  `Mathlib.GroupTheory.FiniteAbelian.Duality`, the exponent lemma in one whose only import is `Mathlib.GroupTheory.Exponent`
  (no new import in either target file). *gcft-224 review (2026-11-22):* graduated to `TechDebt.md` Part IV **M28**
  (numbered M22 on the reviewed tree, which already contained `main` @ `b04818c`, M21 being gcft-129's; M28 since the
  worker's merge with `main` @ `6d6d9f0` after the approval, where gcft-126, gcft-115, gcft-117, gcft-196 and
  gcft-132 had meanwhile taken M22–M26). Both probes reproduced by the
  reviewer (`/tmp/review-224/ProbeS33a.lean`, `ProbeS33b.lean`, run with the lakefile's `-DmaxSynthPendingDepth=3`, which
  is also Mathlib's own setting): all three `[propext, Classical.choice, Quot.sound]`; the three-name grep at `6c9a0a07`
  re-run, empty; `#lint only unusedArguments docBlame simpNF explicitVarsOfIff unusedHavesSuffices` clean on all three.
  M28 records the preferred PR shape of the first lemma (the equivalence `(G →* μ_n(M)) ≃* (G →* Mˣ)` under
  `exponent G ∣ n`, the count as a corollary); the PR is independent of S9/M14 and can go first.

### S41 — principal units of `ℤ_[p]`, the index of `1 + p^r ℤ_p`, and `Φ_{p^r}` irreducible over `ℚ_[p]`
*(filed by the gcft-282 worker, 2026-11-22, on the merged tree `main` @ `6af1996` + gcft-282, where gcft-224 had taken
S40)*
- **Target.** `Mathlib/NumberTheory/Padics/RingHoms.lean` (next to `PadicInt.toZModPow`, `ker_toZModPow`) or a new
  `Mathlib/NumberTheory/Padics/PrincipalUnits.lean` for the `ℤ_[p]` lemmas; `Mathlib/NumberTheory/Padics/PadicIntegers.lean`
  (next to `PadicInt.mkUnits`, `unitCoeff`) for `Padic.exists_eq_zpow_mul_units`;
  `Mathlib/RingTheory/Polynomial/Cyclotomic/Eisenstein.lean` (after `cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt`,
  which would then need the `ℤ_[p]` imports — or a new `Mathlib/NumberTheory/Padics/Cyclotomic.lean`) for the
  irreducibility; `Mathlib/Data/Nat/Choose/Dvd.lean` (next to `Nat.Prime.dvd_choose_self`) for the binomial expansion.
- **Statement.** (verbatim from `GlobalClassFieldTheory/InvariantMap/CyclotomicNormGroup.lean`; all axiom-clean)
  ```lean
  theorem Nat.Prime.one_add_mul_pow_eq {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (c y : R) :
      (1 + c * y) ^ p = 1 + p * c * y + c ^ p * y ^ p +
        p * ∑ j ∈ Finset.Ico 2 p, ((p.choose j / p : ℕ) : R) * c ^ j * y ^ j
  -- `variable {p : ℕ} [hp : Fact p.Prime]`
  theorem PadicInt.exists_one_add_pow_mul_pow_eq {k : ℕ} (hk : 1 ≤ k) (hpk : 2 ≤ (p - 1) * k) (s : ℤ_[p]) :
      ∃ y : ℤ_[p], (1 + (p : ℤ_[p]) ^ k * y) ^ p = 1 + (p : ℤ_[p]) ^ (k + 1) * s
  theorem PadicInt.exists_pow_pred_eq (s : ℤ_[p]) : ∃ y : ℤ_[p], y ^ (p - 1) = 1 + (p : ℤ_[p]) * s
  theorem PadicInt.exists_pow_totient_eq (hp2 : p ≠ 2) (n : ℕ) (s : ℤ_[p]) :
      ∃ y : ℤ_[p], y ^ ((p - 1) * p ^ n) = 1 + (p : ℤ_[p]) ^ (n + 1) * s
  theorem PadicInt.exists_pow_two_pow_eq (n : ℕ) (s : ℤ_[2]) :
      ∃ y : ℤ_[2], y ^ 2 ^ (n + 1) = 1 + 2 ^ (n + 3) * s
  theorem PadicInt.units_map_toZModPow_surjective (r : ℕ) :
      Function.Surjective (Units.map (toZModPow r : ℤ_[p] →+* ZMod (p ^ r)).toMonoidHom)
  theorem PadicInt.card_quotient_ker_units_map_toZModPow (r : ℕ) :
      Nat.card (ℤ_[p]ˣ ⧸ (Units.map (toZModPow r : ℤ_[p] →+* ZMod (p ^ r)).toMonoidHom).ker) =
        (p ^ r).totient
  theorem PadicInt.toZModPow_eq_one_iff_norm (r : ℕ) (x : ℤ_[p]) :
      toZModPow r x = 1 ↔ ‖(x : ℚ_[p]) - 1‖ ≤ ‖(p : ℚ_[p]) ^ r‖
  theorem Padic.exists_eq_zpow_mul_units (x : ℚ_[p]ˣ) :
      ∃ (k : ℤ) (u : ℤ_[p]ˣ), (x : ℚ_[p]) = (p : ℚ_[p]) ^ k * (u : ℤ_[p])
  theorem Padic.irreducible_cyclotomic_prime_pow (r : ℕ) : Irreducible (cyclotomic (p ^ r) ℚ_[p])
  ```
  (plus the small companions `PadicInt.toZModPow_eq_one_iff`, `PadicInt.exists_isUnit_five_pow_two_pow`,
  `PadicInt.exists_sub_eq_two_mul_of_isUnit`). `exists_one_add_pow_mul_pow_eq` solves the fixed-point equation
  `y = s - p h(y)` with local-cft's `IsAdicComplete.exists_eq_add_mul_eval` (in local-cft's `UPSTREAM.md` route); in Mathlib
  it would rather go through `hensels_lemma` applied to `((1 + p^k Y)^p - u) / p^{k+1}`, or the fixed-point lemma would move
  first. A Mathlib version would naturally package the first five as `(1 + p^k ℤ_p)^p = 1 + p^{k+1} ℤ_p`
  (`k ≥ 1`, resp. `k ≥ 2` for `p = 2`) and `ℤ_pˣ ≃* μ_{p-1} × (1 + pℤ_p)` statements.
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rln cyclotomic Mathlib/NumberTheory/Padics/` is empty and
  `grep -rn "Irreducible (cyclotomic"` finds only `cyclotomic.irreducible` (over `ℤ`), `cyclotomic.irreducible_rat` and the
  prime-power descent lemmas of `Cyclotomic/Expand.lean`; `toZModPow` occurs with no units statement (`grep toZModPow |
  grep -i "unit\|surj"` empty); `Mathlib/NumberTheory/Padics/` has no principal-unit or `p`-th-root lemma (`grep
  "principalUnit\|one_add_pow"` empty; `hensels_lemma` needs `‖F(a)‖ < ‖F'(a)‖²`, which fails for `X^p - u` at the sharp
  level). The declaration names are absent from the pinned build (`blueprint_dag_check.py --lean`: no NEW name exists
  upstream).
- **Retires here.** Nothing sorried: the `ℚ_[p]` half of `thm:cyclotomic-norm-group` (proved at gcft-282). The norm-group
  theorem itself, `IsCyclotomicExtension.Padic.mem_range_norm_iff` (`N(ℚ_p(ζ_{p^r})ˣ) = ⟨p⟩ × (1 + p^r ℤ_p)`), uses
  local-cft's `LocalField.normResidueMulEquiv`, so its home is local-cft (next to the local reciprocity deliverables)
  until local class field theory reaches Mathlib; nothing here waits on it, so no dependency proposal is filed.
  `IsPrimitiveRoot.norm_two_add_pow_eq` (`N_{K(ζ_{2^{n+2}})/K}(2 + i) = 5^{2^n}`) and
  `IsGlobalField.FinitePlace.exists_padic_ringEquiv` are project-level and stay here.
- **Status.** proposed (→ `TechDebt.md` **M29**, numbered at the gcft-282 review on the reviewed tree, which already contained
  `main` @ `6af1996`, where M28 = gcft-224; the three probes below re-run by the reviewer, 2026-11-22, copied to `/tmp/rev282/`:
  clean, `[propext, Classical.choice, Quot.sound]`; the not-in-Mathlib greps reproduced at `6c9a0a07`). Import-minimal `module`
  probes (gcft-282 worker, 2026-11-22, `/tmp/gcft282_scratch/probe/`, run
  with the lakefile's `-DmaxSynthPendingDepth=3`, all `[propext, Classical.choice, Quot.sound]`): `ProbeA.lean`
  (`Nat.Prime.one_add_mul_pow_eq`; imports `Mathlib.Data.Nat.Choose.Dvd`, `Mathlib.Data.Nat.Choose.Sum`,
  `Mathlib.Algebra.BigOperators.Intervals`, `Mathlib.Tactic.Ring`), `ProbeB.lean` (`Padic.irreducible_cyclotomic_prime_pow`;
  imports `Mathlib.NumberTheory.Padics.RingHoms`, `Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral`,
  `Mathlib.RingTheory.Polynomial.GaussLemma`, `Mathlib.FieldTheory.IntermediateField.Adjoin.Basic`,
  `Mathlib.RingTheory.Polynomial.Cyclotomic.Eval`), `ProbeC.lean` (`PadicInt.exists_pow_pred_eq`, the units index, the
  `toZModPow` lemmas, `Padic.exists_eq_zpow_mul_units`, the two `ℤ_[2]` lemmas; imports
  `Mathlib.NumberTheory.Padics.RingHoms`, `Mathlib.RingTheory.Henselian`, `Mathlib.FieldTheory.Finite.Basic`).

### S42 — the norm form of the product formula over Dedekind domains, and the product formula for `𝔽_q(t)` *(filed by the gcft-123 worker, 2026-11-22, on the merged tree `main` @ `6af1996` + gcft-123, where gcft-224 had taken S40; numbered S41 on the branch, **S42** since the reviewer's merge with `main` @ `908975e` at the gcft-123 review, where gcft-282 had meanwhile taken S41; → `TechDebt.md` M30)*
- **Target.** (a) `Mathlib/RingTheory/Ideal/Norm/RelNorm.lean`, section `absNorm`: the separable generalisation of
  `Ideal.absNorm_relNorm`. (b)–(c) `Mathlib/NumberTheory/NumberField/ProductFormula.lean` (or a new
  `RingTheory/DedekindDomain/ProductFormula.lean`), generalising `NumberField.FinitePlace.prod_eq_inv_abs_norm_int`
  from `𝓞 K` to any Dedekind domain with finite quotients, stated with `WithZeroMulInt.toNNReal (absNorm_ne_zero v)`
  (equivalently `HeightOneSpectrum.adicAbv`). (d) `Mathlib/FieldTheory/RatFunc/Valuation.lean`, after
  `inftyValuation.polynomial` (with S39 (c)). (e) `Mathlib/RingTheory/AdjoinRoot.lean` or `Polynomial/Quotient`.
  (f) `Mathlib/Algebra/BigOperators/Finprod.lean`, next to `finprod_mem_union`.
- **Statement.** (verbatim from `GlobalClassFieldTheory/Foundations/IdeleNorm.lean`, abbreviated binders)
  ```lean
  -- (a) `S / R` finite, Dedekind, `L / K` separable fraction fields, `R`, `S` infinite
  theorem Ideal.absNorm_relNorm_of_isSeparable (K L : Type*) [...] [Algebra.IsSeparable K L]
      (I : Ideal S) : absNorm (relNorm R I) = absNorm I
  -- (b) `R` Dedekind with finite quotients, fraction field `K`
  theorem IsDedekindDomain.HeightOneSpectrum.finprod_toNNReal_valuation_algebraMap_eq_inv_absNorm
      {x : R} (hx : x ≠ 0) : ∏ᶠ v : HeightOneSpectrum R, WithZeroMulInt.toNNReal
        (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation K (algebraMap R K x)) =
        (Ideal.absNorm (Ideal.span {x}) : ℝ≥0)⁻¹
  -- (c) with `hasFiniteMulSupport_toNNReal_valuation`, `finprod_toNNReal_valuation_mul`
  theorem IsDedekindDomain.HeightOneSpectrum.finprod_toNNReal_valuation_eq_finprod_norm
      {x : L} (hx : x ≠ 0) : ∏ᶠ w : HeightOneSpectrum S, WithZeroMulInt.toNNReal
        (NumberField.HeightOneSpectrum.absNorm_ne_zero w) (w.valuation L x) =
        ∏ᶠ v : HeightOneSpectrum R, WithZeroMulInt.toNNReal
          (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation K (Algebra.norm K x))
  -- (d) `𝔽_q(t)` at `∞`
  theorem RatFunc.inftyValuation_surjective : Function.Surjective (inftyValuation Fq)
  theorem RatFunc.exists_inftyValuation_sub_C_lt_one {g : RatFunc Fq}
      (hg : inftyValuation Fq g ≤ 1) : ∃ c : Fq, inftyValuation Fq (g - C c) < 1
  theorem RatFunc.natCard_residueField_valuationSubring_inftyValuation [Finite Fq] :
      Nat.card (IsLocalRing.ResidueField (inftyValuation Fq).valuationSubring) = Nat.card Fq
  theorem RatFunc.valuation_maximalIdeal_valuationSubring_inftyValuation :
      (IsDiscreteValuationRing.maximalIdeal (inftyValuation Fq).valuationSubring).valuation
        (RatFunc Fq) = inftyValuation Fq
  instance RatFunc.instHasFiniteQuotientsValuationSubringInftyValuation [Finite Fq] :
      Ring.HasFiniteQuotients (inftyValuation Fq).valuationSubring
  theorem RatFunc.finprod_mul_finprod_toNNReal_valuation_eq_one [Finite Fq] {x : RatFunc Fq}
      (hx : x ≠ 0) : (∏ᶠ v : HeightOneSpectrum Fq[X], ...) *
        ∏ᶠ w : HeightOneSpectrum (inftyValuation Fq).valuationSubring, ... = 1
  -- (e)
  theorem Polynomial.absNorm_span_singleton (Fq : Type*) [Field Fq] [Finite Fq] {f : Fq[X]}
      (hf : f ≠ 0) : Ideal.absNorm (Ideal.span {f}) = Nat.card Fq ^ f.natDegree
  -- (f)
  theorem finprod_sum_type {α β M : Type*} [CommMonoid M] {f : α ⊕ β → M}
      (hf : f.HasFiniteMulSupport) : ∏ᶠ i, f i = (∏ᶠ a, f (Sum.inl a)) * ∏ᶠ b, f (Sum.inr b)
  ```
  (a) is Mathlib's proof of the `ℤ`-free case with `Ideal.relNorm_eq_pow_of_isMaximal` + `Ideal.absNorm_pow_inertiaDeg`
  in place of the prime-number bookkeeping (the separability transported from `L / K` to the fraction rings as in
  `Different.lean`); (b) is `prod_eq_inv_abs_norm_int`'s proof verbatim (it never used `𝓞 K`); (c) is (a) + (b) +
  `relNorm_singleton` + `algebraMap_intNorm`, then `x = a / b`. A Mathlib function-field product formula would combine (c)
  for `𝔽_q[t] ⊆ 𝒪_K` and `𝒪_∞ ⊆ 𝒪_{K,∞}` (S14) with (d).
- **Not already in Mathlib.** At `6c9a0a07`: `Ideal.absNorm_relNorm` sits in the section `[Module.Free ℤ R]
  [Module.Free ℤ S] [Module.Finite ℤ S]` of `RelNorm.lean`; `prod_eq_inv_abs_norm_int`, `prod_eq_inv_abs_norm` and
  `prod_abs_eq_one` are stated for number fields only, and the only extension-compatibility result,
  `equivHeightOneSpectrum_symm_apply_algebraMap`, is for elements of the base field (`e f` powers, no norm);
  `RatFunc/Valuation.lean` stops at `inftyValuation.X_inv` (no surjectivity, no residue field); `Finprod.lean` has no
  sum-type lemma (only `Fintype.prod_sum_type`). Under `import Mathlib`, `exact?` fails on (d)'s surjectivity and residue
  field statements, on (e) and on (f) (`/tmp/gcft123/probe.lean`).
- **Retires here.** Nothing sorried any more: it is the content of `thm:product-formula`
  (`IsGlobalField.IdeleGroup.absValue_unitEmbedding`, proved at gcft-123 in `Foundations/IdeleNorm.lean`, axiom-clean);
  the instances on `FunctionField.ringOfIntegersAtInfinity` proved there (`IsIntegralClosure`, `Module.Finite` over
  `𝒪_∞`, `Ring.HasFiniteQuotients`) ship with S14.
- **Status.** proposed (proofs ready; all 24 `\lean{}` names of `thm:product-formula` `[propext, Classical.choice,
  Quot.sound]` in a `lake env lean` scratch on the gcft-123 tree).

### S43 — valuations of fractional ideals of a Dedekind domain, and the fractional ideal of a finite idèle
*(filed by the gcft-335 worker, 2026-11-22; numbered S36 on the branch, S41 at the worker's merge with `main` @
`6af1996`, where gcft-117, gcft-196, gcft-132, gcft-130 and gcft-224 had meanwhile taken S36–S40, S42 at its merge with
`main` @ `908975e`, where gcft-282 had meanwhile taken S41, **S43** since its merge with `main` @ `52d07e1`, where
gcft-123 had meanwhile taken S42 — the branch commit messages say S36, S41 or S42 and mean this entry. The valuation
of a principal fractional ideal, which the branch had proved as `FractionalIdeal.count_spanSingleton_eq_neg_log_valuation`
with an `x ≠ 0` hypothesis, is S38's lemma of the same name (gcft-132, without the hypothesis); the merged tree uses
S38's and this entry does not repeat it.)*
- **Target.** `eq_of_count_eq`: `Mathlib/RingTheory/DedekindDomain/Factorization.lean`, next to
  `finprod_heightOneSpectrum_factorization'`. `mem_iff_forall_intValuation_le` needs both `Factorization.lean`
  (`Ideal.iInf_maxPowDividing_eq`) and `AdicValuation/Valuation.lean` (`intValuation_le_pow_iff_mem`), which do not
  import each other: it goes into `Factorization.lean` once S38's PR adds the import of `AdicValuation/Valuation.lean`
  there (or into S38's alternative new file `AdicValuation/Count.lean`). The idèle map:
  `Mathlib/RingTheory/DedekindDomain/FiniteAdeleRing.lean`, as
  `FiniteAdeleRing.toFractionalIdeal : (FiniteAdeleRing R K)ˣ →* (FractionalIdeal R⁰ K)ˣ`.
- **Statement.** (verbatim from `GlobalClassFieldTheory/IdealTheoretic/CongruenceSubgroup.lean`)
  ```lean
  theorem FractionalIdeal.eq_of_count_eq {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0)
      (h : ∀ v : HeightOneSpectrum R, count K v I = count K v J) : I = J
  theorem IsDedekindDomain.mem_iff_forall_intValuation_le {I : Ideal R} (hI : I ≠ ⊥) (z : R) :
      z ∈ I ↔ ∀ v : HeightOneSpectrum R, v.intValuation z ≤
        WithZero.exp (-((Associates.mk v.asIdeal).count (Associates.mk I).factors : ℤ))
  ```
  (`finprod_heightOneSpectrum_factorization'`; `Ideal.iInf_maxPowDividing_eq` + `intValuation_le_pow_iff_mem`, three
  lines each), in the `[IsDedekindDomain R] [IsFractionRing R K]` setting of `Factorization.lean`. The idèle map is
  stated here on this repository's `IsGlobalField.IdeleGroup K` for a number field
  (`IsGlobalField.IdeleGroup.toFractionalIdeal`, with `ordAt`, `count_toFractionalIdeal`,
  `toFractionalIdeal_unitEmbedding`: `a ↦ (a)`, and `toFractionalIdeal_eq_one_iff`: kernel the idèles that are units at
  every finite place); in Mathlib it would live on the finite idèles `(FiniteAdeleRing R K)ˣ` of any Dedekind domain,
  defined by the same `finprod` (`count_finprod`) and characterised by `count v (toFractionalIdeal x) = -log v(x_v)`.
- **Not already in Mathlib.** At `6c9a0a07`: no `count`-extensionality lemma for fractional ideals (only
  `Associates.eq_of_eq_counts`, for `Associates`); `intValuation_le_pow_iff_mem` has no `∀ v` / ideal-membership consumer
  (`grep -rn "intValuation_le_pow_iff_mem"`: its own file only); nothing maps (finite) idèles to fractional ideals. Under
  `import Mathlib`, `exact?` fails on both statements (`/tmp/scratch335/probe.lean`).
- **Retires here.** Nothing sorried: the Dedekind arithmetic and the idèle map behind
  `NumberField.Modulus.quotientCongruenceSubgroupEquivRayClassGroup` (`thm:idele-class-ray-class`, proved at gcft-335);
  `thm:artin-reciprocity-ideals` and `def:ray-class-character` will want `toFractionalIdeal` again.
- **Status.** proposed (import-minimal `module` probe by the gcft-335 worker, 2026-11-22: both lemmas and their proofs
  elaborate verbatim, `#print axioms` = `[propext, Classical.choice, Quot.sound]`, in a scratch whose only imports are
  `Mathlib.RingTheory.DedekindDomain.Factorization` and `Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation`:
  `/tmp/scratch335/probe/ProbeS36.lean`; graduated to `TechDebt.md` **M33** at the gcft-335 review, 2026-11-22 — the probe re-run by the
  reviewer in a fresh scratch (`/tmp/review335/probe/S43.lean`: both lemmas axiom-clean, 0 warnings) and the three
  not-in-Mathlib greps re-run at `6c9a0a07` (genuine gaps: `intValuation_le_pow_iff_mem` has no consumer outside its own file,
  no `count`-extensionality lemma for `FractionalIdeal`, no idèle → fractional-ideal map).)

### S44 — split continuous surjections of commutative topological groups; continuity of `RestrictedProduct.mulSingle`; `ℝ ⊆ K_v` at an infinite place *(filed by the gcft-125 worker, 2026-11-22, on `main` @ `ebd4ea2` + gcft-125, as S43; **S44** since the reviewer's merge with `main` @ `9c8d125` at the gcft-125 review, where gcft-335 had meanwhile taken S43 and M33 — the gcft-125 task notes ("S43") mean this section; → `TechDebt.md` M34)*
- **Target.** (a) `Mathlib/Topology/Algebra/ContinuousMonoidHom.lean` (after `ContinuousMulEquiv.trans`) or a new
  `Mathlib/Topology/Algebra/Group/Splitting.lean`: the multiplicative, `@[to_additive]` counterpart of
  `ContinuousLinearEquiv.equivOfRightInverse` (`Topology/Algebra/Module/Equiv/Basic.lean`). (b)
  `Mathlib/Topology/Algebra/RestrictedProduct/TopologicalSpace.lean`, next to `continuous_inclusion` and
  `continuous_rng_of_principal_iff_forall`, `@[to_additive]` (`continuous_single`). (c)
  `Mathlib/NumberTheory/NumberField/Completion/InfinitePlace.lean`, after `isometryEquivRealOfIsReal`.
- **Statement.** (verbatim from `GlobalClassFieldTheory/Foundations/IdeleNorm.lean`, abbreviated binders)
  ```lean
  -- (a)
  def ContinuousMulEquiv.kerProdOfRightInverse {G H : Type*} [CommGroup G] [TopologicalSpace G]
      [IsTopologicalGroup G] [Group H] [TopologicalSpace H] (f : G →ₜ* H) (s : H →ₜ* G)
      (hs : Function.RightInverse s f) (N : Subgroup G) (hN : ∀ x, x ∈ N ↔ f x = 1) :
      G ≃ₜ* N × H                                    -- x ↦ (x s(f x)⁻¹, f x)
  theorem ContinuousMulEquiv.coe_fst_kerProdOfRightInverse (x : G) :
      ((kerProdOfRightInverse f s hs N hN x).1 : G) = x * (s (f x))⁻¹
  theorem ContinuousMulEquiv.snd_kerProdOfRightInverse (x : G) :
      (kerProdOfRightInverse f s hs N hN x).2 = f x
  theorem ContinuousMulEquiv.kerProdOfRightInverse_symm_apply (p : N × H) :
      (kerProdOfRightInverse f s hs N hN).symm p = p.1 * s p.2
  theorem ContinuousMulEquiv.kerProdOfRightInverse_apply_coe (x : N) :
      kerProdOfRightInverse f s hs N hN x = (x, 1)
  -- (b)
  theorem RestrictedProduct.continuous_mulSingle {ι : Type*} {R S : ι → Type*}
      [∀ i, SetLike (S i) (R i)] {A : ∀ i, S i} [∀ i, One (R i)] [∀ i, OneMemClass (S i) (R i)]
      [∀ i, TopologicalSpace (R i)] [DecidableEq ι] (i : ι) :
      Continuous (RestrictedProduct.mulSingle A i)
  -- (c) `K` any field, `v : InfinitePlace K`
  def NumberField.InfinitePlace.Completion.ofReal : ℝ →+* v.Completion
  theorem NumberField.InfinitePlace.Completion.norm_ofReal (x : ℝ) : ‖ofReal v x‖ = ‖x‖
  theorem NumberField.InfinitePlace.Completion.isometry_ofReal : Isometry (ofReal v)
  ```
  (a) takes the kernel as a subgroup `N` with `x ∈ N ↔ f x = 1`, so that it applies to any subgroup *equal* to the
  kernel without a transport (here `C_K^0`, defined as an image of the kernel on `J_K`); at the pin there is no
  `ContinuousMulEquiv.prodCongr` or continuous `MulEquiv.subgroupCongr` to transport `G ≃ₜ* f.ker × H` along
  `N = f.ker`. A Mathlib version would state the `f.ker` form (with these two transports, or keep this one beside it).
  (b) is the factorisation through the restricted product along `𝓟 {i}ᶜ` (product topology) and
  `continuous_inclusion`. (c) is the inverse of `ringEquivRealOfIsReal` at a real place and `ℝ ⊆ ℂ ≅ v.Completion`
  (`ringEquivComplexOfIsComplex`) at a complex place, a `dite` on `v.IsReal` (independent of the choice of complex
  embedding, conjugation fixing `ℝ`); the isometry comes from `isometry_extensionEmbeddingOfIsReal` /
  `isometry_extensionEmbedding`. A Mathlib version could instead equip `v.Completion` with `NormedAlgebra ℝ`.
- **Not already in Mathlib.** At `6c9a0a07`: `ContinuousLinearEquiv.equivOfRightInverse` is for topological modules
  only; `Topology/Algebra/ContinuousMonoidHom.lean` has `refl`/`symm`/`trans`, `ContinuousMonoidHom.prod`/`coprod`, but no
  splitting, `prodCongr` or `subgroupCongr`; `RestrictedProduct/Basic.lean` has the algebra of `mulSingle`
  (`mulSingle_one`, `mulSingle_mul`, `coe_mulSingle_apply`, …) and `RestrictedProduct/TopologicalSpace.lean` no
  continuity statement for it; `Completion/InfinitePlace.lean` gives `ringEquivRealOfIsReal`,
  `ringEquivComplexOfIsComplex` and the isometries `isometryEquiv…`, but no map from `ℝ`, and `Algebra ℝ v.Completion`
  is not an instance (`#synth` fails under `import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace`).
  Under `import Mathlib`, `exact?` fails on (a) (both the `≃ₜ*` statement `G ≃ₜ* (f : G →* H).ker × H` and the bare
  `G ≃* f.ker × H`), on (b), and on `ℝ →+* v.Completion` (c) (worker probe, not committed).
- **Retires here.** Nothing sorried any more: the general inputs of `thm:idele-class-one-split`
  (`IsGlobalField.IdeleClassGroup.absValueOneProdEquiv` and its pin, `IsGlobalField.IdeleClassGroup.absValueSection`,
  proved at gcft-125 in `Foundations/IdeleNorm.lean`, axiom-clean); (b) also gives the continuity of
  `IsGlobalField.IdeleGroup.ofCompletion` and `IsGlobalField.IdeleClassGroup.ofCompletion` for every later node.
- **Status.** proposed (proofs ready; all 22 `\lean{}` names of `thm:idele-class-one-split`
  `[propext, Classical.choice, Quot.sound]` by `#print axioms` in a `lake env lean` scratch on the gcft-125 tree) *Reviewer (gcft-125 review, 2026-11-22):* → `TechDebt.md` **M34**; the 24 `#print axioms` (the 22 names + the two
  `def:idele-norm` projections) re-run by the reviewer, all `[propext, Classical.choice, Quot.sound]`; the three not-in-Mathlib
  claims re-grepped at `6c9a0a07` (`equivOfRightInverse` only in `Topology/Algebra/Module/{Equiv/Basic,Complement}.lean`; no
  `mulSingle` continuity in `RestrictedProduct/TopologicalSpace.lean`; no `ofReal`/`Algebra ℝ` in `Completion/InfinitePlace.lean`).
  Polish for the PR: `absValueOneProdEquiv_apply`'s `by exact ⟨fun α ↦ …⟩` is the warning-free term `⟨fun _ ↦ …, fun _ ↦ …⟩`.

### S45 — the index of the `n`-th powers in a finitely generated abelian group; `n`-th roots of units of a valuation subring *(filed by the gcft-230 worker, 2026-11-22, on `main` @ `2bef5b2` + gcft-230; numbered S43 on the branch (commit `0f66c87`), S44 since the worker's merge with `main` @ `9c8d125`, where gcft-335 had meanwhile taken S43, **S45** since the reviewer's merge with `main` @ `20f1729` at the gcft-230 review (2026-11-22), where gcft-125 had meanwhile taken S44 — the branch commit messages ("S43"), the gcft-230 task notes ("S44") and the four "upstream suggestion S44" tokens formerly in the docstrings of `GlobalClassFieldTheory/SecondInequality/Chevalley.lean` (module docstring *Implementation notes*, `AddSubgroup.index_range_nsmul_eq_pow_finrank_mul_card_ker`, `Subgroup.index_range_powMonoidHom_eq_pow_finrank_mul_card_ker`, `ValuationSubring.pow_mem_unitGroup_iff`) all mean this entry; the tokens were the gcft-230 review's one-word follow-up and were retargeted by the gcft-232 worker (2026-11-23) to "upstream suggestion in `dashboard/upstream-suggestions.md`", by lemma name, per the `TechDebt.md` Part II rule — done)*
- **Target.** (a) `Mathlib/GroupTheory/IndexNSmul.lean`, after `AddSubgroup.index_range_nsmul` (the free case), with
  the new imports `Mathlib.GroupTheory.FiniteAbelian.Basic` (`Module.finite_of_fg_torsion`) and
  `Mathlib.LinearAlgebra.Dimension.Torsion.Basic` (`finrank_quotient_eq_of_le_torsion`) — or a new file
  `GroupTheory/FiniteAbelian/IndexNSmul.lean` importing both, if the import cost of `IndexNSmul.lean` should stay low.
  (b) `Mathlib/RingTheory/Valuation/ValuationSubring.lean`, next to `ValuationSubring.mem_unitGroup_iff` (no new import).
- **Statement.** Verbatim from `GlobalClassFieldTheory/SecondInequality/Chevalley.lean` (all three proved, axiom-clean,
  0 warnings):
  ```lean
  -- (a) the general index formula, and its multiplicative form
  theorem AddSubgroup.index_range_nsmul_eq_pow_finrank_mul_card_ker {M : Type*}
      [AddCommGroup M] [Module.Finite ℤ M] (n : ℕ) :
      (nsmulAddMonoidHom (α := M) n).range.index =
        n ^ Module.finrank ℤ M * Nat.card (nsmulAddMonoidHom (α := M) n).ker
  theorem Subgroup.index_range_powMonoidHom_eq_pow_finrank_mul_card_ker {G : Type*}
      [CommGroup G] [Group.FG G] (n : ℕ) :
      (powMonoidHom n : G →* G).range.index =
        n ^ Module.finrank ℤ (Additive G) * Nat.card (powMonoidHom n : G →* G).ker
  -- (b)
  theorem ValuationSubring.pow_mem_unitGroup_iff {F : Type*} [Field F]
      (A : ValuationSubring F) {x : Fˣ} {n : ℕ} (hn : n ≠ 0) :
      x ^ n ∈ A.unitGroup ↔ x ∈ A.unitGroup
  ```
  (a) holds for every `n`, `n = 0` included (both sides are `#M`, which is `0` when `rank M ≠ 0`). The proof for `n ≠ 0`
  splits off the torsion submodule `T` (finite): `[M : nM + T] = [M/T : n(M/T)] = n ^ rank M` by the free case, and
  `[nM + T : nM] = [T : T ∩ nM] = [T : nT] = #T[n] = #M[n]`. The multiplicative form is the additive one on
  `Additive G`; it is a separate statement, not an `@[to_additive]` pair, because `to_additive` cannot translate the
  rank `Module.finrank ℤ (Additive G)` into `Module.finrank ℤ M`. (b) is `pow_eq_one_iff_of_nonneg` in the value
  group.
- **Not already in Mathlib.** At `6c9a0a07`: `GroupTheory/IndexNSmul.lean` has only the free case
  `AddSubgroup.index_range_nsmul` (and `relIndex_map_nsmul`); grep `index_range_pow`, `pow_mem_unitGroup`: none;
  under `import Mathlib`, `exact?` fails on all three statements (`/tmp/gcft230/Probe.lean`). The three names are absent
  from the pinned build (`blueprint_dag_check.py --lean`: no NEW name exists upstream).
- **Retires here.** Nothing sorried: they are the group-theoretic and valuation-theoretic steps of
  `IsGlobalField.index_range_powMonoidHom_sUnits` (`[K_Sˣ : K_Sˣⁿ] = n ^ #S` for `μ_n ⊆ K`) and
  `IsGlobalField.pow_mem_sUnits_iff` (`K_Sˣ ∩ Kˣⁿ = K_Sˣⁿ`), hence of `IsGlobalField.finrank_chevalleyField`
  (`def:second-inequality-setup`, proved at gcft-230). The two `S`-unit statements belong with the `S`-unit theorem
  (S8) once that is in Mathlib.
- **Status.** proposed. Import-minimal probes (worker, 2026-11-22): (a) elaborates verbatim, axiom-clean, in a scratch
  whose only imports are `Mathlib.GroupTheory.IndexNSmul`, `Mathlib.GroupTheory.FiniteAbelian.Basic` and
  `Mathlib.LinearAlgebra.Dimension.Torsion.Basic` (`/tmp/gcft230/ProbeS43a.lean`), (b) in one whose only import is
  `Mathlib.RingTheory.Valuation.ValuationSubring` (`/tmp/gcft230/ProbeS43b.lean`), both run with the lakefile's
  `-DmaxSynthPendingDepth=3`: `[propext, Classical.choice, Quot.sound]`. *Reviewer (gcft-230 review, 2026-11-22): → `TechDebt.md` **M35**; both probes
  re-run verbatim by the reviewer (`/tmp/review230/probe/S44a.lean`, `S44b.lean`; the (a) body diffed against the repo's —
  identical): all three `[propext, Classical.choice, Quot.sound]`, no output; the not-in-Mathlib greps re-run at `6c9a0a07`
  (`IndexNSmul.lean`: only the free `index_range_nsmul` and `relIndex_map_nsmul`; no `index_range_pow*`, no `pow_mem_unitGroup*`)
  — genuine gaps. The repo's `#print axioms` of all eight `\lean{}` names of `def:second-inequality-setup` agree.*

### S46 — homeomorphic ring isomorphisms of valued fields preserve the valuation rings; continuity of linear maps over `K_v` *(filed by the gcft-146 worker, 2026-11-22, on `main` @ `ae57920` + gcft-146)*
- **Target.** (a) `Mathlib/Topology/Algebra/Valued/WithZeroMulInt.lean`, next to `Valued.tendsto_zero_pow_of_v_lt_one`
  (no new import; the file's `-- TODO: use ValuativeRel` applies to both). (b)
  `Mathlib/RingTheory/DedekindDomain/AdicValuation/Completion.lean` — together with S10's relocation of the instance
  `IsRankOneDiscrete (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)` from `NumberTheory/NumberField/Completion/FinitePlace.lean`
  (which would shorten the proof below by its first four lines), plus the imports `Topology.Algebra.Module.FiniteDimension`
  and `Topology.Algebra.Valued.NormedValued` (or in a small new file importing both, if that import cost is unwanted there).
- **Statement.** Verbatim from `GlobalClassFieldTheory/Galois/DecompositionGroup.lean` (all five proved, axiom-clean,
  0 warnings):
  ```lean
  -- (a), with `{R S Γ₀ Γ₀' : Type*} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₀']`
  theorem Valued.v_lt_one_of_tendsto_zero_pow [Ring R] [Valued R Γ₀] {x : R}
      (h : Tendsto (fun n : ℕ ↦ x ^ n) atTop (𝓝 0)) : v x < 1
  theorem Valued.v_map_lt_one_of_continuous [Ring R] [Ring S] [Valued R Γ₀] [Valued S Γ₀']
      [MulArchimedean Γ₀] {f : R →+* S} (hf : Continuous f) {x : R} (hx : v x < 1) : v (f x) < 1
  theorem Valued.v_map_le_one_of_continuous_symm [Field R] [Field S] [Valued R Γ₀] [Valued S Γ₀']
      [MulArchimedean Γ₀'] (e : R ≃+* S) (he : Continuous e.symm) {x : R} (hx : v x ≤ 1) : v (e x) ≤ 1
  theorem Valued.v_map_le_one_iff_of_continuous [Field R] [Field S] [Valued R Γ₀] [Valued S Γ₀']
      [MulArchimedean Γ₀] [MulArchimedean Γ₀'] (e : R ≃+* S) (he : Continuous e)
      (he' : Continuous e.symm) {x : R} : v (e x) ≤ 1 ↔ v x ≤ 1
  -- (b), for a Dedekind domain `R` with fraction field `K` and `v : HeightOneSpectrum R`
  theorem IsDedekindDomain.HeightOneSpectrum.adicCompletion.continuous_linearMap_of_finiteDimensional
      {E F : Type*} [AddCommGroup E] [Module (v.adicCompletion K) E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] [ContinuousSMul (v.adicCompletion K) E] [T2Space E]
      [FiniteDimensional (v.adicCompletion K) E] [AddCommGroup F] [Module (v.adicCompletion K) F]
      [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul (v.adicCompletion K) F]
      (f : E →ₗ[v.adicCompletion K] F) : Continuous f
  ```
  (a): the ball `{v < 1}` is a neighbourhood of `0` (`Valued.mem_nhds_zero`, `Valuation.restrict_lt_one_iff`), so
  `x ^ n → 0` forces `v x < 1`; a continuous ring map preserves `x ^ n → 0`; for a homeomorphic ring isomorphism,
  `v (e x) > 1` gives `v (e x)⁻¹ < 1`, hence `v x⁻¹ < 1` along `e.symm`. (b): `K_v` normed by `‖x‖ = 2 ^ (-v(x))`
  (`Valued.toNontriviallyNormedField` for the rank-one structure `IsRankOneDiscrete.rankOne (e := 2)`) is a complete
  nontrivially normed field whose topology is the valued one, so `LinearMap.continuous_of_finiteDimensional` applies.
- **Not already in Mathlib.** At `6c9a0a07`: grep `tendsto_zero_pow`, `v_lt_one_of`, `lt_one_of_tendsto`: only the
  forward `Valued.tendsto_zero_pow_of_v_lt_one` (and its `exp (-1)` variant) in `WithZeroMulInt.lean`; no statement that
  continuous maps or homeomorphic ring isomorphisms of valued rings preserve `{v < 1}` / `{v ≤ 1}`; no normed or
  `NontriviallyNormedField` structure on `adicCompletion K v` outside the number-field file (which needs
  `Ring.HasFiniteQuotients` for its `NormedField` instance). Under `import Mathlib` (lakefile's `-DmaxSynthPendingDepth=3`),
  `exact?` fails on the converse lemma, on the `≤ 1 ↔ ≤ 1` statement and on (b) (`/tmp/scratch146/probe/S46c.lean`).
- **Retires here.** Nothing sorried: the topological steps of `thm:decomposition-restrict` (proved at gcft-146):
  `IsGlobalField.FinitePlace.continuous_algEquiv_completion` (every `τ ∈ Gal(L_w/K_v)` is continuous, by (b)) and
  `IsGlobalField.FinitePlace.algEquiv_mem_integers_iff` (`τ` preserves `𝒪_w`, by (a)), hence that restriction
  `τ ↦ τ|_L` lands in `G_w` (`restrictNormal_mem_decompositionGroup`) and is injective (density of `L` in `L_w`). The
  `IsGlobalField.FinitePlace.*` specialisations belong with S10 / M6 and the decomposition-group comparison
  (`thm:decomposition-equiv-local-galois`, "decomposition group ≃ local Galois group" in the nominated list above).
- **Status.** proposed → `TechDebt.md` **M37** (numbered at the gcft-146 review, 2026-11-23, after `main` @ `32d7e3a`'s M36).
  Import-minimal `module` probes (worker, 2026-11-22, `-DmaxSynthPendingDepth=3`): (a) elaborates
  verbatim with the single import `Mathlib.Topology.Algebra.Valued.WithZeroMulInt` (`/tmp/scratch146/probe/S46a.lean`),
  (b) with the imports `Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion`,
  `Mathlib.Topology.Algebra.Module.FiniteDimension`, `Mathlib.Topology.Algebra.Valued.NormedValued` and
  `Mathlib.RingTheory.Valuation.Discrete.RankOne` (`/tmp/scratch146/probe/S46b.lean`); `#print axioms`:
  `[propext, Classical.choice, Quot.sound]`.
  *Reviewer (gcft-146 review, 2026-11-23): the `exact?` probe (`S46c.lean`) re-run verbatim under `import Mathlib` at
  `6c9a0a07` — fails on all three statements; the (a) probe re-run (`/tmp/gcft146-review/S46a.lean`) — elaborates, axiom-clean;
  `grep tendsto_zero_pow` in `Mathlib/Topology/Algebra/Valued/` finds only the forward lemma and its `exp (-1)` variant; Mathlib's
  `IsRankOneDiscrete` instance for `adicCompletion` confirmed unavailable at this file's imports (`#synth` fails,
  `/tmp/gcft146-review/probe_inst.lean`) — the proof-local three-liner, now at three sites, is an import-graph artifact that S10's
  relocation retires (TechDebt.md, the gcft-146 Part III entry, item (f)).*

### S47 — three generic lemmas behind `[Kˣ : Kˣⁿ] = n · #μ_n(K) · q^{v_K(n)}` *(recorded at the gcft-227 review, 2026-11-21; numbered S15 there, renumbered S20 at the merge with `main`, where S15–S19 had been taken, S25 at the next, where S20–S24 had been taken, S26 at the merge with `main` @ `f628403`, where S25 had been taken, S27 at the merge with `main` @ `91319f0`, where S26 had been taken, S39 at the merge with `main` @ `6d6d9f0`, where S27–S38 had been taken, S46 at the merge with `main` @ `892e280`, where S39–S45 had been taken, and S47 at the merge with `main` @ `5eec133`, where S46 had been taken)*
- **Target.** Three files, one lemma each: `Mathlib/GroupTheory/Index.lean` (next to `Subgroup.index_range`, which is the
  finite-kernel special case), `Mathlib/RingTheory/DiscreteValuationRing/Basic.lean` (or beside `cardQuot_pow_of_prime` in
  `RingTheory/Ideal/Norm/AbsNorm.lean`), and the polynomial/binomial API (`Mathlib/Algebra/Polynomial/…`, near
  `add_pow`).
- **Statement.** As in `upstream/local-cft/0003-local-pow-index/series.patch` (`LocalClassFieldTheory/Existence/Kummer.lean`):
  `Subgroup.index_range_eq_relIndex_map_mul_relIndex_ker (f : G →* G) (H : Subgroup G) [H.Normal] [H.FiniteIndex]
  (hH : H.map f ≤ H) : f.range.index = (H.map f).relIndex H * H.relIndex f.ker` (the invariance of the Herbrand
  quotient `[G : f(G)] / #ker f` under finite-index subgroups); `IsDiscreteValuationRing.natCard_quotient_span_singleton
  (hx : x ≠ 0) : Nat.card (R ⧸ Ideal.span {x}) = Nat.card (IsLocalRing.ResidueField R) ^ (addVal R x).toNat`;
  `one_add_mul_pow_succ (n : ℕ) (c y : R) : (1 + c * y) ^ (n + 1) = 1 + ((n + 1 : ℕ) : R) * c * y + c ^ 2 * (X ^ 2 *
  ∑ i ∈ range n, C (((n + 1).choose (i + 2) : R) * c ^ i) * X ^ i).eval y` (explicit remainder, any exponent).
- **Not already in Mathlib.** Probed at the gcft-227 review against Mathlib `6c9a0a07`: `Subgroup.index_range` needs
  `[f.ker.FiniteIndex]` and gives `f.range.index = Nat.card f.ker` only; `GroupTheory/Index.lean` has `index_map`,
  `index_map_of_injective`, `relIndex_map_map` but no finite-index-subgroup invariance; `cardQuot_pow_of_prime` exists
  (`Ideal/Norm/AbsNorm.lean:159`) but no DVR `#(R / xR)` corollary (grep `natCard_quotient_span`, `cardQuot_span_singleton`:
  none); `RingTheory/ZMod/UnitsCyclic.lean` has the existential prime-exponent form `exists_one_add_mul_pow_prime_eq`
  (`(1 + u x)^p = 1 + p u (x + v y)` for some `y`), not the explicit-remainder identity for every exponent.
- **Retires here.** Nothing in this repository directly: the lemmas live in local-cft (proposal 0003) and the global
  node `thm:local-pow-index` consumes only `LocalField.index_range_powMonoidHom`. In Mathlib they would shorten
  local-cft's `Existence/Kummer.lean` by ~45 lines and make the index formula a 20-line corollary; local-cft's own
  `UPSTREAM.md`/Part IV is the right owner once the proposal merges — recorded here so the ask is not lost.
- **Status.** proposed. *Numbering:* S15 at the gcft-227 review (ledger commit `36aa30c`); **S20** since the gcft-227
  worker's merge with `main` (2026-11-22), `main` having meanwhile taken S15 (gcft-226, the Kummer triviality criterion),
  S16 (gcft-191, `Gal(ℂ/ℝ)`), S17 (gcft-331, `FractionalIdeal.count`), S18 (gcft-119, the units of a
  restricted product) and S19 (gcft-106, equal valuations and the `adicCompletion` at the localisation).
  Index row and section heading renumbered, the text otherwise unchanged. **S25** since the gcft-227 worker's
  merge with `main` @ `fad94cd` (revision 2, 2026-11-22), `main` having meanwhile taken S20 (gcft-141), S21
  (gcft-104), S22 (gcft-192), S23 (gcft-110) and S24 (gcft-205), all above; index row and heading renumbered again, the
  text otherwise unchanged. **S26** since the gcft-227 worker's merge with `main` @ `f628403` (2026-11-22), `main`
  having meanwhile taken S25 (gcft-173, homology and exact limits), above; index row and heading renumbered again, the
  text otherwise unchanged. **S27** since the gcft-227 worker's merge with `main` @ `91319f0` (2026-11-22), `main`
  having meanwhile taken S26 (gcft-193, automorphism groups and Galois cohomology of units), above; index row and
  heading renumbered again, the text otherwise unchanged. **S39** since the gcft-227 worker's merge with `main` @
  `6d6d9f0` (2026-11-22), `main` having meanwhile taken S27 (gcft-114, `RatFunc.invert` and the residue fields at
  `R_v`), S28 (gcft-175, Tate cohomology and filtered colimits), S29 (gcft-142, places over a place), S30 (gcft-116,
  reindexing a restricted product), S31 (gcft-194, the trivial open normal subgroup and `IsAlgClosure ℝ ℂ`), S32
  (gcft-129, membership in the unit group of a valuation subring), S33 (gcft-333, higher unit groups of a valued field),
  S34 (gcft-126, weak approximation and the adic absolute value), S35 (gcft-115, finite quotients of a discrete
  valuation ring with finite residue field), S36 (gcft-117, maps into a restricted product through a principal factor),
  S37 (gcft-196, groups of order at most two and the norm group of `ℂ/ℝ`) and S38 (gcft-132, the order of a principal
  fractional ideal and finite class groups), all above; index row and heading renumbered again, the text otherwise
  unchanged. **S46** since the gcft-227 worker's merge with `main` @ `892e280` (2026-11-22), `main` having meanwhile
  taken S39 (gcft-130, separating transcendentals and the finiteness inputs of the function-field `S`-unit theorem), S40
  (gcft-224, characters into `μ_n`), S41 (gcft-282, principal units of `ℤ_[p]` and `Φ_{p^r}` irreducible over `ℚ_[p]`),
  S42 (gcft-123, the norm form of the product formula over Dedekind domains), S43 (gcft-335, valuations of fractional
  ideals of a Dedekind domain and the fractional ideal of a finite idèle), S44 (gcft-125, split continuous surjections
  of commutative topological groups) and S45 (gcft-230, the index of the `n`-th powers in a finitely generated abelian
  group), all above; index row and heading renumbered again, the text otherwise unchanged. **S47** since the gcft-227
  worker's merge with `main` @ `5eec133` (2026-11-23), `main` having meanwhile taken S46 (gcft-146, homeomorphic ring
  isomorphisms of valued fields preserve the valuation rings, and continuity of linear maps over `K_v`), above; index
  row and heading renumbered again, the text otherwise unchanged. The gcft-227 task notes and `TechDebt.md` entries,
  kept verbatim, still say S15, S20, S25, S26, S27, S39 or S46; they mean S47 (the S27, S39 and S46 of `main` are
  gcft-114's, gcft-130's and gcft-146's entries).

### S48 — integers of a valuative relation with a discrete compatible valuation; completion does not change `e` and `f` *(filed by the gcft-149 worker, 2026-11-23, on `main` @ `5eec133` + gcft-149 as S47; **S48** since the reviewer's merge with `main` @ `65b527a` at the gcft-149 review, where gcft-227 had meanwhile taken S47 — the "S47" token in the module docstring of `Galois/DecompositionGroup.lean` (updated to S48 by gcft-151) and in the gcft-149 task notes means this entry; → `TechDebt.md` M38)*
- **Target.** (a) `Mathlib/RingTheory/Valuation/DiscreteValuativeRel.lean` (or `Mathlib/Topology/Algebra/Valued/ValuativeRel.lean`,
  where the notation `𝒪[·]`, `𝓂[·]`, `𝓀[·]` lives), with the imports `RingTheory.Valuation.ValuationRing`,
  `RingTheory.DiscreteValuationRing.Basic`, `RingTheory.RamificationInertia.Ramification` and `RingTheory.Valuation.Extension`.
  (b) `Mathlib/RingTheory/DedekindDomain/AdicValuation/Completion.lean` for the residue field of `𝒪[K_v]` (next to S2's
  `residueFieldEquivAdicCompletion`, whose surjectivity it reuses) and `…/AdicValuation/Ramification.lean` for `e` and `f`
  (with S10's algebra `adicCompletion.algebraOfLiesOver` and `valuativeExtension_of_liesOver`, which their statements need).
- **Statement.** Verbatim from `GlobalClassFieldTheory/Galois/DecompositionGroup.lean` (all proved, axiom-clean, 0 warnings):
  ```lean
  -- (a), `{F : Type*} [Field F] [ValuativeRel F]`; first for any compatible `u : Valuation F Γ₀`
  theorem ValuativeRel.mem_integer_iff_le_one (x : F) : x ∈ 𝒪[F] ↔ u x ≤ 1
  theorem ValuativeRel.mem_maximalIdeal_iff_lt_one (x : 𝒪[F]) : x ∈ 𝓂[F] ↔ u x < 1
  theorem ValuativeRel.integer_dvd_iff_le (x y : 𝒪[F]) : x ∣ y ↔ u y ≤ u x
  -- then for a compatible `{u : Valuation F ℤᵐ⁰}`
  theorem ValuativeRel.maximalIdeal_eq_span_singleton {ϖ : 𝒪[F]} (hϖ : u ϖ = WithZero.exp (-1)) :
      𝓂[F] = Ideal.span {ϖ}
  theorem ValuativeRel.exists_valuation_eq_exp_neg_one (hu : Function.Surjective u) :
      ∃ ϖ : 𝒪[F], u ϖ = WithZero.exp (-1)
  theorem ValuativeRel.mem_maximalIdeal_pow_iff (hu : Function.Surjective u) {n : ℕ} {x : 𝒪[F]} :
      x ∈ 𝓂[F] ^ n ↔ u x ≤ WithZero.exp (-(n : ℤ))
  theorem ValuativeRel.isDiscreteValuationRing_integer (hu : Function.Surjective u) :
      IsDiscreteValuationRing 𝒪[F]
  theorem ValuativeRel.ramificationIdx_maximalIdeal_integer_eq (hu : Function.Surjective u) {E : Type*}
      [Field E] [ValuativeRel E] [Algebra F E] [ValuativeExtension F E] {uE : Valuation E ℤᵐ⁰}
      [uE.Compatible] (huE : Function.Surjective uE) {n : ℕ}
      (h : ∀ x, uE (algebraMap F E x) = u x ^ n) :
      (𝓂[E]).ramificationIdx 𝒪[F] = n
  -- (b), for a Dedekind domain `R` with fraction field `K` and `v : HeightOneSpectrum R`
  def IsDedekindDomain.HeightOneSpectrum.toIntegerAdicCompletion : R →+* 𝒪[v.adicCompletion K]
  theorem IsDedekindDomain.HeightOneSpectrum.ker_residue_comp_toIntegerAdicCompletion :
      RingHom.ker ((IsLocalRing.residue 𝒪[v.adicCompletion K]).comp
        (toIntegerAdicCompletion K v)) = v.asIdeal
  theorem IsDedekindDomain.HeightOneSpectrum.residue_comp_toIntegerAdicCompletion_surjective : …
  def IsDedekindDomain.HeightOneSpectrum.residueFieldEquivIntegerAdicCompletion :
      R ⧸ v.asIdeal ≃+* 𝓀[v.adicCompletion K]
  -- (b), in the Dedekind setting `A ⊆ B`, `K ⊆ L`, `w ∣ v` of `adicCompletion.algebraOfLiesOver` (S10)
  theorem IsDedekindDomain.HeightOneSpectrum.ramificationIdx_adicCompletion_eq :
      letI := adicCompletion.algebraOfLiesOver K L v w
      haveI := adicCompletion.valuativeExtension_of_liesOver K L v w
      (𝓂[w.adicCompletion L]).ramificationIdx 𝒪[v.adicCompletion K] = w.asIdeal.ramificationIdx A
  theorem IsDedekindDomain.HeightOneSpectrum.inertiaDeg_adicCompletion_eq :
      letI := adicCompletion.algebraOfLiesOver K L v w
      haveI := adicCompletion.valuativeExtension_of_liesOver K L v w
      (𝓂[w.adicCompletion L]).inertiaDeg 𝒪[v.adicCompletion K] = w.asIdeal.inertiaDeg A
  ```
  plus the `rfl` lemmas `coe_toIntegerAdicCompletion` and `residueFieldEquivIntegerAdicCompletion_mk`. (a): `u x < 1` iff
  `u x ≤ exp (-1)` in `ℤᵐ⁰`, so a uniformiser generates `𝓂[F]`, and divisibility in `𝒪[F]` compares valuations
  (`Valuation.Integers.dvd_iff_le` for the canonical valuation, transported along `ValuativeRel.isEquiv`); a nonzero integer of
  valuation `exp (-n)` is associated to `ϖ ^ n` (`IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization`); `e` by
  `Ideal.ramificationIdx'_spec` through `Ideal.ramificationIdx'_eq_ramificationIdx`. The repository states the ramification lemma
  with `[ValuativeExtension F E]`, whose algebra `𝒪[F] → 𝒪[E]` is Mathlib's `Valuation.HasExtension.instAlgebraInteger` for
  local-cft's instance `ValuativeExtension.hasExtension_valuation` (itself a Mathlib candidate on local-cft's list): in Mathlib
  it reads with `[(valuation F).HasExtension (valuation E)]` until that instance moves, and the probe below uses that form.
  (b): `Valued.v` on `K_v` is compatible and surjective, `w = v ^ e(w|v)` on `K_v` (`adicCompletion.valued_liesOver`, S10), and the
  residue isomorphisms commute with `K_v → L_w`, which extends `K → L`. Mathlib's `Irreducible.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow`
  is the `𝓂 ^ n` statement for the defining valuation of `v.integer`, *assuming* `IsDiscreteValuationRing v.integer`; (a) derives the
  discrete valuation ring and works with any compatible valuation, which is what `𝒪[K_v]` (canonical valuation `ValuativeRel.valuation`)
  versus `Valued.v` needs.
- **Not already in Mathlib.** At `6c9a0a07`: grep `mem_integer`, `maximalIdeal_eq_span`, `mem_maximalIdeal_pow`, `integer_iff` in
  `RingTheory/Valuation/ValuativeRel/`, `Topology/Algebra/ValuativeRel/`, `Topology/Algebra/Valued/ValuativeRel.lean`,
  `NumberTheory/LocalField/` and `RingTheory/Valuation/DiscreteValuativeRel.lean`: none; Mathlib's only source of
  `IsDiscreteValuationRing 𝒪[K]` is `IsNonarchimedeanLocalField` (`NumberTheory/LocalField/Basic.lean`); no residue field or
  ramification statement for `𝒪[v.adicCompletion K]` in `RingTheory/DedekindDomain/AdicValuation/`. Under `import Mathlib`
  (`-DmaxSynthPendingDepth=3`) `exact?` fails on `isDiscreteValuationRing_integer`, `mem_maximalIdeal_pow_iff`,
  `maximalIdeal_eq_span_singleton` and the `HasExtension` form of `ramificationIdx_maximalIdeal_integer_eq`
  (`/tmp/scratch149/probe/S47c.lean`). All 16 names are absent from the pinned build (`blueprint_dag_check.py --lean`).
- **Retires here.** Nothing sorried: they are the whole proof of `IsGlobalField.FinitePlace.ramificationIdx_eq_localField` and
  `inertiaDeg_eq_localField` (`thm:isUnramified-compare`, proved at gcft-149: local-cft's `LocalField.ramificationIdx` /
  `inertiaDeg` are by definition Mathlib's `Ideal.ramificationIdx` / `Ideal.inertiaDeg` of `𝓂[L_w]` over `𝒪[K_v]`, so no
  local-cft change is needed and the local field structure of the completions is not used), hence of
  `isUnramified_completion_iff` up to local-cft's `isUnramified_iff_ramificationIdx_eq_one` (which needs the gateway S4). In
  Mathlib, (a) also gives `IsDiscreteValuationRing 𝒪[v.adicCompletion K]` without `Ring.HasFiniteQuotients R`.
- **Status.** proposed (→ `TechDebt.md` **M38**, numbered at the gcft-149 review, 2026-11-23). Import-minimal `module` probe (worker, 2026-11-23, `-DmaxSynthPendingDepth=3`; re-run by the reviewer, same result): (a) elaborates verbatim
  (the ramification lemma in its `HasExtension` form) with the five imports `Mathlib.Topology.Algebra.Valued.ValuativeRel`,
  `Mathlib.RingTheory.Valuation.ValuationRing`, `Mathlib.RingTheory.DiscreteValuationRing.Basic`,
  `Mathlib.RingTheory.RamificationInertia.Ramification`, `Mathlib.RingTheory.Valuation.Extension`, no warning
  (`/tmp/scratch149/probe/S47a.lean`); `#print axioms`: `[propext, Classical.choice, Quot.sound]` for all eight. (b) needs the
  repository's S2 / S10 declarations and ships after them. PR-time adjustment (`#lint explicitVarsOfIff`, recorded at the gcft-151
  re-review; deferred by gcft-150, the last task touching the module, because turning explicit arguments implicit breaks
  positional callers and `thm:isUnramified-compare`'s consumers are in flight): make `x` of `mem_integer_iff_le_one` /
  `mem_maximalIdeal_iff_lt_one` and `x`, `y` of `integer_dvd_iff_le` implicit (likewise, outside this entry, `y` of
  `FinitePlace.algEquiv_mem_integers_iff` and `K`, `w` of `FinitePlace.isUnramified_completion_iff`). The unused
  `[IsGlobalField K]` of the intrinsic-place corollaries `ramificationIdx_eq_localField` / `inertiaDeg_eq_localField`, the
  other gcft-151 re-review finding, is dropped (gcft-150).

### S49 — compact boxes in restricted products, compact sets of units, discrete subgroups of full rank are lattices, lattices are cocompact *(filed by the gcft-124 worker, 2026-11-23, on `main` @ `5b3436a` + gcft-124, as S48; **S49** since the worker's merge with `main` @ `01db45a`, where gcft-149 had meanwhile taken S48 — the gcft-124 commit message of `9e3680e` ("S48") means this entry)*
- **Target.** (a) `Mathlib/Topology/Algebra/RestrictedProduct/TopologicalSpace.lean`, next to `isOpen_forall_mem` and
  `isEmbedding_coe_of_principal` (no new import). (b) `Mathlib/Topology/Algebra/Group/Units.lean`, next to
  `Submonoid.units_isCompact` (no new import; `@[to_additive]`). (c), (d) `Mathlib/Algebra/Module/ZLattice/Basic.lean`,
  (c) after `Real.finrank_eq_int_finrank_of_discrete`, (d) next to `IsZLattice.isCompact_range_of_periodic` (no new import).
- **Statement.** Verbatim from `GlobalClassFieldTheory/Foundations/IdeleNorm.lean` (all four proved, axiom-clean,
  0 warnings):
  ```lean
  -- (a)
  theorem RestrictedProduct.isCompact_forall_mem {ι : Type*} {R : ι → Type*}
      [∀ i, TopologicalSpace (R i)] {A : (i : ι) → Set (R i)} {B : (i : ι) → Set (R i)}
      (hB : ∀ i, IsCompact (B i)) (hBA : ∀ᶠ i in Filter.cofinite, B i ⊆ A i) :
      IsCompact {a : Πʳ i, [R i, A i] | ∀ i, a i ∈ B i}
  -- (b)
  theorem Units.isCompact_setOf_val_mem_and_val_inv_mem {M : Type*} [Monoid M] [TopologicalSpace M]
      [T1Space M] [ContinuousMul M] {W : Set M} (hW : IsCompact W) :
      IsCompact {u : Mˣ | (u : M) ∈ W ∧ ((u⁻¹ : Mˣ) : M) ∈ W}
  -- (c), (d), with `{E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]`
  theorem IsZLattice.of_finrank_eq (L : Submodule ℤ E) [DiscreteTopology L]
      (h : Module.finrank ℤ L = Module.finrank ℝ E) : IsZLattice ℝ L
  theorem ZLattice.exists_forall_exists_norm_sub_le (L : Submodule ℤ E) [DiscreteTopology L]
      [IsZLattice ℝ L] : ∃ R : ℝ, 0 ≤ R ∧ ∀ y : E, ∃ γ ∈ L, ‖y - γ‖ ≤ R
  ```
  (a): the set is the image, under the continuous `RestrictedProduct.inclusion`, of the same set in the restricted
  product along the principal filter of `{i | B i ⊆ A i}`, which carries the product topology
  (`isEmbedding_coe_of_principal`), where it is the preimage of the Tychonoff box `Set.univ.pi B`. (b): the preimage
  of `W ×ˢ (unop ⁻¹' W)` under the closed embedding `Units.embedProduct` (as in `Submonoid.units_isCompact`, which is
  the case of a compact submonoid `W`). (c): `Real.finrank_eq_int_finrank_of_discrete` (the real span of a discrete
  subgroup has dimension its rank) and `Submodule.eq_top_of_finrank_eq`. (d): for the real basis
  `b = (chooseBasis ℤ L).ofZLatticeBasis ℝ L`, `y - ZSpan.floor b y = ZSpan.fract b y` has norm `≤ ∑ i, ‖b i‖`
  (`ZSpan.norm_fract_le`), and `ZSpan.floor b y ∈ span ℤ (range b) = L` (`ofZLatticeBasis_span`). A Mathlib version of
  (d) might rather state `CompactSpace (E ⧸ L.toAddSubgroup)`; the bounded-distance form is what a compactness argument
  in `J_K` consumes without passing through the quotient.
- **Not already in Mathlib.** At `6c9a0a07`: `RestrictedProduct/TopologicalSpace.lean` has `isOpen_forall_mem`,
  `isOpen_forall_imp_mem` and compactness only inside the proofs of `weaklyLocallyCompactSpace_of_principal` /
  `…_of_cofinite` (grep `IsCompact`); `Topology/Algebra/Group/Units.lean` has `Submonoid.units_isCompact` (a compact
  *submonoid*) and the `CompactSpace Mˣ` instance, no statement for an arbitrary compact set; `ZLattice/Basic.lean` has
  `ZLattice.rank` (lattice ⇒ full rank, the converse direction), `Real.finrank_eq_int_finrank_of_discrete`, the
  fundamental domain `ZSpan.fundamentalDomain` with `ZSpan.norm_fract_le` and `IsZLattice.isCompact_range_of_periodic`,
  but no "full rank ⇒ lattice" and no covering-radius statement. Under `import Mathlib`, `exact?` fails on all four
  statements (worker probe `/tmp/scratch124/Probe.lean`, not committed).
- **Retires here.** Nothing sorried any more: the general inputs of `thm:idele-class-one-compact`
  (`IsGlobalField.IdeleClassGroup.compactSpace_absValueOne`, proved at gcft-124): (a) gives the compactness of the boxes of
  adèles `IsGlobalField.AdeleRing.isCompact_setOf_forall_normalizedAbs_le`, (b) the compact set of idèles `β` with
  `β, β⁻¹` in such a box, (c) and (d) the cocompactness of the `S`-unit lattice
  `IsGlobalField.IdeleGroup.exists_forall_exists_mem_sUnits_abs_log_le` (the `S`-unit theorem, S8, gives the rank). The
  global-field statements of the node (`Place.isCompact_setOf_normalizedAbs_le`, `AdeleRing.finite_setOf_algebraMap_mem`,
  …) belong with S6 (`K` discrete and cocompact in `𝔸_K`) and the idèle-norm API of S42 / S44.
- **Status.** proposed (→ `TechDebt.md` **M39**, numbered at the gcft-124 review, 2026-11-23). Import-minimal probes (worker, 2026-11-23, `lake env lean -DmaxSynthPendingDepth=3`): (a)
  elaborates verbatim with the single import `Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace`, (b) with
  `Mathlib.Topology.Algebra.Group.Units`, (c) and (d) with `Mathlib.Algebra.Module.ZLattice.Basic`
  (`/tmp/scratch124/probe/S48{a,b,c}.lean`, named for the branch number); `#print axioms`: `[propext, Classical.choice, Quot.sound]`.

### S50 — `ℝ_{>0} = ℝ≥0ˣ` is connected *(filed by the gcft-325 worker, 2026-11-23, on `main` @ `e5f6962` + gcft-325)*
- **Target.** `Mathlib/Topology/Instances/NNReal/Lemmas.lean`, namespace `NNReal` (no new import: the file already sees
  `unitsHomeomorphNeZero`, `ContinuousInv₀ ℝ≥0` and `isConnected_Ioi`). The model is Mathlib's anonymous
  `instance : PathConnectedSpace ℂˣ` in `Mathlib/Analysis/Complex/Convex.lean`.
- **Statement.** Verbatim from `GlobalClassFieldTheory/Reciprocity/NormGroups.lean` (proved, axiom-clean, 0 warnings):
  ```lean
  instance NNReal.instConnectedSpaceUnits : ConnectedSpace ℝ≥0ˣ
  ```
  Proof: `unitsHomeomorphNeZero : ℝ≥0ˣ ≃ₜ {x : ℝ≥0 // x ≠ 0}` (the units topology is the subspace topology,
  `ContinuousInv₀ ℝ≥0`), and `{x : ℝ≥0 | x ≠ 0} = Set.Ioi 0` is connected (`isConnected_Ioi`, `ℝ≥0` being a densely
  ordered conditionally complete linear order without maximum); `Function.Surjective.connectedSpace` transports it. A
  Mathlib version might prefer the stronger `PathConnectedSpace ℝ≥0ˣ` (as for `ℂˣ`); Mathlib has no path-connectedness
  statement for order intervals outside real vector spaces, so that form needs a path (e.g. `t ↦ x ^ t`, or the
  homeomorphism with `Set.Ioi (0 : ℝ)`), and the connected form is what a clopen-subgroup argument consumes.
- **Not already in Mathlib.** At `6c9a0a07`: the occurrences of `ℝ≥0ˣ` / `NNRealˣ` are all algebraic —
  `RingTheory/Valuation/RankOne.lean` (a hom `Multiplicative ℝ →* ℝ≥0ˣ`), `Basic/NNReal/Defs.lean` and
  `Basic/ENNReal/Action.lean` (actions), `RingTheory/Polynomial/Cyclotomic/Eval.lean` (`Finset.prod_lt_prod` in
  `NNRealˣ`) — with no topological statement; the only connected unit group is `ℂˣ`
  (`Analysis/Complex/Convex.lean`). Under `import Mathlib`, `inferInstance` fails for `ConnectedSpace ℝ≥0ˣ` and for
  `PreconnectedSpace ℝ≥0ˣ`, and `exact?` fails on `ConnectedSpace ℝ≥0ˣ` (worker probe `/tmp/gcft325/probe/Gap.lean`,
  not committed).
- **Retires here.** Nothing sorried: the connectedness step of
  `IsGlobalField.IdeleClassGroup.finiteIndex_of_isOpen_of_charZero` (`thm:existence-compact`, proved at gcft-325): the
  image of the continuous section `ℝ_{>0} → C_K` of the absolute value (`IsGlobalField.IdeleClassGroup.absValueSection`,
  S44's splitting) is connected through `1`, hence lies in every open (so clopen) subgroup of `C_K`. The companion
  `IsGlobalField.numberField_of_charZero` of the same node is project-level (it unfolds the `IsGlobalField` class) and
  gets no S-entry.
- **Status.** proposed. Import-minimal probe (worker, 2026-11-23, `lake env lean -DmaxSynthPendingDepth=3`): elaborates
  verbatim as a `module` with the single import `Mathlib.Topology.Instances.NNReal.Lemmas`
  (`/tmp/gcft325/probe/S50b.lean`); `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
  *Reviewer (gcft-325 review, 2026-11-23):* → `TechDebt.md` **M41**. Gap re-run under `import Mathlib` at `6c9a0a07`
  (`/tmp/gcft325-review/gap.lean`): `#synth ConnectedSpace ℝ≥0ˣ` and `#synth PreconnectedSpace ℝ≥0ˣ` fail, `#synth ConnectedSpace ℂˣ` →
  `PathConnectedSpace.connectedSpace` — a genuine gap; the committed instance `#print axioms` = `[propext, Classical.choice, Quot.sound]`
  (`/tmp/gcft325-review/axioms.lean`). Numbered on the merged tree with `main` @ `7b7a932` (latest M40; S50 unchanged, `main`'s latest S49).

### S51 — almost all primes of a finite separable extension of Dedekind domains are unramified *(filed by the gcft-151 worker, 2026-11-23, on `main` @ `01db45a` + gcft-151 as S49; S50 since the worker's merge with `main` @ `e5f6962`, where gcft-124 had meanwhile taken S49; **S51** since the worker's merge with `main` @ `75c38fe` after the approval, where gcft-325 had meanwhile taken S50 and M41 — the branch commit `f89c4a5` message ("upstream suggestion S49"), and "S50" in the commits `e72ff18`/`37383ef`, in the gcft-151 Part III entry of `TechDebt.md` and in its review verdict, mean this entry; → `TechDebt.md` **M42**, numbered M41 at the gcft-151 review and renumbered at that merge)*
- **Target.** `Mathlib/RingTheory/DedekindDomain/Different.lean`, after `dvd_differentIdeal_iff` (the new import
  `Mathlib.RingTheory.DedekindDomain.Factorization`, for `Ideal.finite_factors`, is needed there).
- **Statement.** Verbatim from `GlobalClassFieldTheory/Galois/DecompositionGroup.lean` (proved, axiom-clean, 0 warnings):
  ```lean
  -- `{A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
  -- [Module.IsTorsionFree A B]`, with fraction fields `K ⊆ L` in the AKLB form of `Different.lean`
  theorem IsDedekindDomain.HeightOneSpectrum.finite_setOf_not_isUnramifiedAt [Module.Finite A B]
      [Algebra.IsSeparable K L] :
      {P : HeightOneSpectrum B | ¬ Algebra.IsUnramifiedAt A P.asIdeal}.Finite
  ```
  The ramified primes are the prime divisors of the different ideal (`dvd_differentIdeal_iff`), which is nonzero
  (`differentIdeal_ne_bot`), and a nonzero ideal of a Dedekind domain has finitely many prime divisors
  (`Ideal.finite_factors`). The repository states it with `[Algebra.IsSeparable K L]` and transports the separability
  to `FractionRing A → FractionRing B` (the ten-line compatibility `H` of Mathlib's `coeSubmodule_differentIdeal`); inside
  `Different.lean`, whose `FractionRing.liftAlgebra` is a local instance, the PR form can take
  `[Algebra.IsSeparable (FractionRing A) (FractionRing B)]` like its neighbours and is then a one-liner. Corollary on the
  way to places: `P.ramificationIdx A ≠ 1` implies `¬ Algebra.IsUnramifiedAt A P` (`Ideal.ramificationIdx_eq_one`), so
  `{P | P.ramificationIdx A ≠ 1}` is finite too.
- **Not already in Mathlib.** At `6c9a0a07`: no `Set.Finite` statement about `Algebra.IsUnramifiedAt` or `ramificationIdx`
  in `RingTheory/DedekindDomain/Different.lean`, `RingTheory/RamificationInertia/`, `NumberTheory/RamificationInertia/`,
  `RingTheory/Unramified/` (only `Algebra.isOpen_unramifiedLocus`, openness in `Spec B`) or
  `NumberTheory/NumberField/Discriminant/` (only `not_dvd_discr_iff_isUnramifiedIn` over `ℤ`). Under `import Mathlib`
  (`-DmaxSynthPendingDepth=3`) `exact?` fails on both the `IsUnramifiedAt` form and the `ramificationIdx ≠ 1` form, with
  `[Algebra.IsSeparable (FractionRing A) (FractionRing B)]` (`/tmp/gcft151/probe/S49b.lean`, named for the branch number).
- **Retires here.** Nothing sorried: it is the Mathlib-shaped core of `IsGlobalField.FinitePlace.finite_setOf_not_isUnramifiedIn`
  (`thm:almost-all-unramified`, proved at gcft-151 for number fields and function fields alike, through the Dedekind form
  `HeightOneSpectrum.finite_setOf_not_isUnramifiedIn_toFinitePlace`). The other two Dedekind helpers of that proof are stated
  on the repository's `IsGlobalField.FinitePlace` and ship with its vocabulary (S14 / S19 / S29): `comap_toFinitePlace`
  (`B_P ∩ K = A_{P ∩ A}`; its content is the Mathlib-shaped `(P.valuationSubringAtPrime L).comap (algebraMap K L) =
  (P.under A).valuationSubringAtPrime K`) and the Dedekind form `ramificationIdx_toFinitePlace` of gcft-149's
  `NumberField.ramificationIdx_toFinitePlace` (now its case `𝓞 K ⊆ 𝓞 L`).
- **Status.** proposed. Import-minimal `module` probe (worker, 2026-11-23, `-DmaxSynthPendingDepth=3`, Mathlib standard
  linter set): the statement elaborates verbatim with the two imports `Mathlib.RingTheory.DedekindDomain.Different` and
  `Mathlib.RingTheory.DedekindDomain.Factorization`, no warning (`/tmp/gcft151/probe/S49a.lean`, named for the branch number); `#print axioms`:
  `[propext, Classical.choice, Quot.sound]`. Re-run by the reviewer at the gcft-151 review (2026-11-23, `/tmp/gcft151-review/probe/S50a.lean`, the same
  file): elaborates, 0 warnings, `[propext, Classical.choice, Quot.sound]`; `TechDebt.md` **M42** records the Mathlib TODO (M41 at the review; renumbered at the gcft-151 worker's merge with `main` @ `75c38fe`, where gcft-325 had taken M41).

### S52 — open subgroups of `K_wˣ` at an infinite place contain the identity component *(filed by the gcft-334 worker, 2026-11-23, on `main` @ `75c38fe` + gcft-334 as S51; **S52** since the reviewer's merge of `main` @ `77eae64` at the gcft-334 review, where gcft-151's merge-race merge had meanwhile taken S51 — the "S51" tokens in the gcft-334 task notes, commit messages and the worker's probe file names mean this section)*
- **Target.** `Mathlib/NumberTheory/NumberField/Completion/InfinitePlace.lean`, namespace
  `NumberField.InfinitePlace.Completion`, next to `isometryEquivRealOfIsReal` and `isometryEquivComplexOfIsComplex`.
  It needs `PathConnectedSpace ℂˣ` (`Mathlib/Analysis/Complex/Convex.lean`) and S50's `ConnectedSpace ℝ≥0ˣ`
  (`Mathlib/Topology/Instances/NNReal/Lemmas.lean`), so it ships after S50 (with these two imports added, or in a
  small new file importing the three).
- **Statement.** Verbatim from `GlobalClassFieldTheory/IdealTheoretic/CongruenceSubgroup.lean` (proved, axiom-clean,
  0 warnings):
  ```lean
  theorem NumberField.InfinitePlace.Completion.mem_of_isOpen {K : Type*} [Field K]
      {w : InfinitePlace K} {M : Subgroup (w.Completion)ˣ} (hM : IsOpen (M : Set (w.Completion)ˣ))
      {x : (w.Completion)ˣ} (hx : ∀ hw : w.IsReal, 0 < extensionEmbeddingOfIsReal hw x) :
      x ∈ M
  ```
  Proof: `M` is open, hence closed (`Subgroup.isClosed_of_isOpen`), so it contains the connected range, through `1`,
  of every continuous homomorphism from a connected group (`IsPreconnected.subset_isClopen`): at a real place, of
  `ℝ≥0ˣ → K_wˣ` induced by `(ringEquivRealOfIsReal hw).symm` (continuous as the inverse of the isometry
  `isometryEquivRealOfIsReal`), which hits every `x > 0`; at a complex place, of the isomorphism `ℂˣ ≅ K_wˣ` induced by
  `(ringEquivComplexOfIsComplex hw).symm`. A Mathlib version might rather state `connectedComponent 1 ⊆ M` together
  with the identity component of `K_wˣ` (`{x > 0}`, resp. everything); the form above is what a cofinality argument
  for congruence subgroups consumes.
- **Not already in Mathlib.** At `6c9a0a07`: no statement on subgroups, open subgroups or connected components of
  `ℝˣ`, `ℂˣ` or `(w.Completion)ˣ` (`grep -rn "Subgroup.*ℂˣ\|Subgroup ℝˣ\|connectedComponent.*ˣ"` over `Mathlib/`
  finds nothing, and `Mathlib/NumberTheory` mentions no `connectedComponent`). Under `import Mathlib`, `exact?` fails
  on the statement, on `ConnectedSpace (w.Completion)ˣ` for a complex place `w`, and on the `ℝˣ` form (`M : Subgroup
  ℝˣ` open, `0 < (x : ℝ)` ⇒ `x ∈ M`) (worker probe `/tmp/w334/probe/S51gap.lean`, not committed).
- **Retires here.** Nothing sorried: the archimedean step of `NumberField.Modulus.exists_congruenceSubgroup_le`
  (`thm:congruence-subgroups-basis`, proved at gcft-334; NSW (8.3.14) proof: "for archimedean `𝔭` the group `U_𝔭¹`
  has no proper open subgroup"). The companions of the same node — `IsGlobalField.IdeleGroup.component_ofCompletion_self`,
  `component_ofCompletion_of_ne` (moved verbatim to `Foundations/AdeleRing.lean`, node `def:idele-class-group`, by
  gcft-232), `exists_finset_forall_mem_of_mem_nhds_one` and `exists_finset_forall_mem_of_isOpen`
  — are project-level (statements about the repository's `IsGlobalField.IdeleGroup`; their restricted-product input,
  Mathlib's `RestrictedProduct.nhds_eq_map_structureMap`, is used as is) and get no S-entry; the finite-place step is
  local-cft's `LocalField.exists_higherUnitGroup_le`, used at `w.completion` (blueprint `def:local-higher-units`).
- **Status.** proposed. Import-minimal probe (worker, 2026-11-23, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true`): elaborates verbatim as a `module` with the three imports
  `Mathlib.NumberTheory.NumberField.Completion.InfinitePlace`, `Mathlib.Analysis.Complex.Convex` and
  `Mathlib.Topology.Instances.NNReal.Lemmas`, S50's instance restated (`/tmp/w334/probe/S51.lean`), 0 warnings;
  `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
  **Reviewer (gcft-334 review, 2026-11-23):** numbered **M43** in `TechDebt.md` Part IV (M42 on the reviewed HEAD, after `main` @
  `75c38fe`'s M41; **M43** since the merge of `main` @ `77eae64`, where gcft-151 had meanwhile taken M42 and S51). The
  `module` probe re-run verbatim by the reviewer (`/tmp/gcft334-review/S51.lean`, the same three imports and options, S50's
  instance restated): 0 warnings, `#print axioms` `[propext, Classical.choice, Quot.sound]`; the not-in-Mathlib greps re-run at
  `6c9a0a07` (no `connectedComponent` under `Mathlib/NumberTheory`; no `Subgroup ℝˣ` / `Subgroup.*ℂˣ` / `connectedComponent.*ˣ`
  statement). Ships after S50/M41, as the section says.

### S53 — norms along a base change and on finite products; local norms preserve the integers; the idèlic norm *(filed by the gcft-180 worker, 2026-11-23, on `main` @ `d6963b1` + gcft-180)*
- **Target.** (a) `Mathlib/LinearAlgebra/Matrix/Block.lean`, next to `Matrix.BlockTriangular.det_fintype`:
  `Matrix.det_blockDiagonal'`; (b) `Mathlib/LinearAlgebra/Determinant.lean`, next to `LinearMap.det_pi` (with the import
  of (a)'s file, or in a small file importing both): `LinearMap.det_piMap`; (c) `Mathlib/RingTheory/Norm/Defs.lean`,
  next to `Algebra.norm_eq_matrix_det` (with (b) and the import `Mathlib/LinearAlgebra/Dimension/OrzechProperty.lean`):
  `Algebra.norm_pi`, `Module.Basis.algebraMap_eq_sum_smul`, `Algebra.finiteDimensional_span_range_algebraMap`,
  `Algebra.norm_algebraMap_eq_of_span_eq_top`; (d) with S10 (the Dedekind-form `adicCompletion.algebraOfLiesOver` and
  `adicCompletionIntegers.moduleFinite_of_liesOver`), `Mathlib/RingTheory/DedekindDomain/AdicValuation/…`:
  `IsDedekindDomain.HeightOneSpectrum.adicCompletion.norm_mem_adicCompletionIntegers`; (e) the idèlic norm itself on
  `NumberField.IdeleGroup (𝓞 L) L`, with S12's functoriality half.
- **Statement.** Verbatim from `GlobalClassFieldTheory/IdeleCohomology/GaloisAction.lean` (proved, axiom-clean,
  0 warnings):
  ```lean
  theorem Matrix.det_blockDiagonal' {R o : Type*} [CommRing R] [Fintype o] [DecidableEq o]
      {m' : o → Type*} [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)]
      (M : ∀ i, Matrix (m' i) (m' i) R) :
      (blockDiagonal' M).det = ∏ k, (M k).det
  theorem LinearMap.det_piMap {R ι : Type*} [CommRing R] [Fintype ι] {M : ι → Type*}
      [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)]
      [∀ i, Module.Finite R (M i)] (f : ∀ i, M i →ₗ[R] M i) :
      (LinearMap.piMap f).det = ∏ i, (f i).det
  theorem Algebra.norm_pi {R ι : Type*} [CommRing R] [Fintype ι] {S : ι → Type*}
      [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] [∀ i, Module.Free R (S i)]
      [∀ i, Module.Finite R (S i)] (x : ∀ i, S i) :
      Algebra.norm R x = ∏ i, Algebra.norm R (x i)
  theorem Algebra.norm_algebraMap_eq_of_span_eq_top {K L F E : Type*} [Field K] [Field L]
      [Field F] [Algebra K L] [Algebra K F] [FiniteDimensional K L] [CommRing E] [Algebra F E]
      [Algebra L E]
      (hcomp : ∀ k : K, algebraMap F E (algebraMap K F k) = algebraMap L E (algebraMap K L k))
      (hspan : Submodule.span F (Set.range (algebraMap L E)) = ⊤)
      (hdim : Module.finrank F E = Module.finrank K L) (x : L) :
      Algebra.norm F (algebraMap L E x) = algebraMap K F (Algebra.norm K x)
  ```
  with the two helpers `Module.Basis.algebraMap_eq_sum_smul` (the image of `l ∈ L` in `E` is the `F`-combination of
  the images of a `K`-basis with the mapped coordinates) and `Algebra.finiteDimensional_span_range_algebraMap` (the
  `F`-span of the image of `L` is finite-dimensional), and, in the Dedekind form of S10,
  `HeightOneSpectrum.adicCompletion.norm_mem_adicCompletionIntegers` (`x ∈ 𝒪_w ⇒ N_{L_w/K_v}(x) ∈ 𝒪_v`, for any
  finite `L / K`: `𝒪_w` is finite over `𝒪_v` (S10's `moduleFinite_of_liesOver`), Mathlib's `Algebra.isIntegral_norm`
  needs no separability, and `𝒪_v` is integrally closed, S23's `ValuationSubring.mem_of_isIntegral`).
  Proofs: `det_blockDiagonal'` by `Matrix.BlockTriangular.det_fintype` for `Sigma.fst` and a noncomputable linear
  order on the blocks (`LinearOrder.lift'` along `Fintype.equivFin`), each block reindexed by `Equiv.sigmaSubtype`;
  `det_piMap` as Mathlib's `det_pi`, with `Pi.basis` of the chosen bases and `det_blockDiagonal'`; `norm_pi` from
  `lmul (x i)_i = piMap (lmul (x i))`; `norm_algebraMap_eq_of_span_eq_top` by `basisOfTopLeSpanOfCardEqFinrank` on the
  images of `Module.finBasis K L`, in which `leftMulMatrix` is the image of `leftMulMatrix` on `L`, and `RingHom.map_det`.
  A Mathlib version of the last might be phrased with `[Algebra K E] [IsScalarTower K F E] [IsScalarTower K L E]`
  instead of `hcomp`, and as `Algebra.norm F (algebraMap L E x) = algebraMap K F (Algebra.norm K x)` for the
  isomorphism `F ⊗[K] L ≃ₐ[F] E` (its hypotheses say exactly that the canonical map is one); the form above is what the
  in-repo user consumes (`E = ∏_{w ∣ v} L_w`, where no `Algebra K L_w` instance is in scope).
- **In-repo vocabulary (not for Mathlib as such).** `IsGlobalField.Place.algebraMap_norm_eq_finprod`
  (`N_{L/K}(x) = ∏_{w ∣ v} N_{L_w/K_v}(x)` in `K_v`, NSW's `L ⊗_K K_v = ∏_{w ∣ v} L_w`, for any finite `L / K` of global
  fields, separable or not), with `IsGlobalField.Place.isClosed_of_finiteDimensional` (finite-dimensional subspaces over
  a completion are closed: S10's proof-local rank-one normalisation at finite places, `‖2‖ = 2` at infinite places),
  `IsGlobalField.Place.denseRange_algebraMap_pi_comap_eq` (S34's weak approximation for `L` at the places over `v`) and
  `IsGlobalField.Place.finsum_finrank_completion_eq` (S10's `sum_localDegree_eq` over the subtype); the idèlic norm
  `IsGlobalField.IdeleGroup.norm` with `IdeleGroup.norm_apply` (`rfl`-level pin), `IdeleGroup.norm_unitEmbedding`,
  `IdeleClassGroup.norm`, `Place.norm_mem_integers` and `Place.eventually_forall_comap_eq`; its transitivity in towers
  `K ⊆ K' ⊆ L`, `IdeleGroup.norm_norm` and `IdeleClassGroup.norm_norm` (added by gcft-320: the places `w ∣ v` grouped
  by `w|_{K'}` with Mathlib's `Equiv.sigmaSubtypeFiberEquivSubtype`, then Mathlib's `Algebra.norm_norm` for the
  completions `K_v ⊆ K'_u ⊆ L_w`, `Place.isScalarTower_completion`). The Mathlib form of the
  idèlic norm is the same construction on `NumberField.IdeleGroup (𝓞 L) L`: a finite product of the local norms at the
  primes over `𝔭` (Mathlib's `IsDedekindDomain.primesOver_finite`) and at the infinite places over `v`, with (d) for the
  integrality; `norm_unitEmbedding` then needs the decomposition above. On the image of the base, the norm is
  the `[L : K]`-th power: `IdeleGroup.norm_map` (`N_{L/K}` of the image of `α ∈ J_K` in `J_L` is `α ^ [L : K]`,
  componentwise Mathlib's `Algebra.norm_algebraMap` and `Place.finsum_finrank_completion_eq`) and
  `IdeleClassGroup.norm_map` (the same on `C_K`, on representatives), added by gcft-241 for
  `thm:second-inequality-reduction`; the Mathlib form is the same componentwise argument on
  `NumberField.IdeleGroup (𝓞 L) L`, with `∑_{w ∣ v} [L_w : K_v] = [L : K]` from S10.
- **Not already in Mathlib.** At `6c9a0a07`: no `det_blockDiagonal'` (only the non-dependent
  `Matrix.det_blockDiagonal`), no dependent `LinearMap.det_pi` (Mathlib's `det_pi` is for `ι → M →ₗ[R] M`), no norm
  of a product algebra (`grep -rn "norm_pi\b\|norm_prod" Mathlib/RingTheory` finds nothing), no base-change formula for
  `Algebra.norm` other than `Algebra.norm_localization` (localisations) and `Algebra.norm_algebraMap`; no norm map of
  adèles or idèles (`grep -rn "Algebra.norm" Mathlib/NumberTheory/NumberField/{Finite,Infinite,}AdeleRing.lean` finds
  only the absolute norm of principal adèles). Under `import Mathlib`, `exact?` fails on `Algebra.norm_pi` and on
  `LinearMap.det_piMap` and times out (200000 heartbeats) on `Matrix.det_blockDiagonal'` (worker probe
  `/tmp/gcft180/probe/gap.lean`, not committed).
- **Retires here.** `def:idele-norm-map` (sorry-free and `\leanok` since gcft-180; the scaffold's 8 sorries of
  `IdeleGroup.norm`, `IdeleGroup.norm_unitEmbedding`, `IdeleClassGroup.norm`); used by `thm:idele-norm-image`,
  `thm:first-inequality`, the Chevalley and Kummer norm-group nodes and the norm-group nodes of Chapters 9–10; the
  transitivity by `def:contains-norm-subgroup` (`ContainsNormSubgroup.of_comap_norm`, gcft-320) and the towers of
  `thm:second-inequality-reduction`.
- **Status.** proposed. Import-minimal `module` probes (worker, 2026-11-23, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true`, the declarations verbatim): `Matrix.det_blockDiagonal'` over
  `Mathlib.LinearAlgebra.Matrix.Block` alone (`/tmp/gcft180/probe/S53a.lean`); with `LinearMap.det_piMap` over
  `Mathlib.LinearAlgebra.Determinant` + `Mathlib.LinearAlgebra.Matrix.Block` (`S53b.lean`); the three base-change
  lemmas over `Mathlib.RingTheory.Norm.Defs` + `Mathlib.LinearAlgebra.Dimension.OrzechProperty` (`S53c.lean`); all six
  generic lemmas together over those three imports (`S53.lean`): 0 warnings, `#print axioms`
  `[propext, Classical.choice, Quot.sound]` for each.
  Reviewer (gcft-180 review, 2026-11-23): → `TechDebt.md` **M44** (numbered on the merged tree with `main` @ `1c6c9db`, whose latest is
  M43); the six-lemma probe re-run verbatim as a `module` file over `Mathlib.LinearAlgebra.Matrix.Block` + `Mathlib.LinearAlgebra.Determinant` +
  `Mathlib.RingTheory.Norm.Defs` + `Mathlib.LinearAlgebra.Dimension.OrzechProperty` (`/tmp/gcft180-review/S53.lean`, same flags): 0 warnings,
  6/6 `[propext, Classical.choice, Quot.sound]`; greps at `6c9a0a07` confirm only the non-dependent `Matrix.det_blockDiagonal`
  (`LinearAlgebra/Matrix/Determinant/Basic.lean:639`) and `LinearMap.det_pi` (`LinearAlgebra/Determinant.lean:381`), and nothing named
  `norm_pi` / `norm_prod` under `RingTheory/Norm`; all 17 `\lean{}` names of `def:idele-norm-map` `#print axioms`-clean on the reviewed HEAD
  and on the merged tree. The Mathlib PR for (a) should also re-derive the non-dependent `det_blockDiagonal` from `det_blockDiagonal'`.

### S54 — Krasner's lemma against a dense subfield; spectral norm and integrality; conjugate embeddings *(filed by the gcft-316 worker, 2026-11-23, on `main` @ `f26eedc` + gcft-316)*
- **Target.** (a) `Mathlib/Analysis/Normed/Field/Dense.lean`, next to `IsAlgClosed.of_denseRange` (same proof
  pattern, same imports): `IsSeparable.exists_isSeparable_mem_adjoin_of_denseRange`,
  `SeparableClosure.adjoin_range_eq_top_of_denseRange`; (b) `Mathlib/Analysis/Normed/Unbundled/SpectralNorm.lean`,
  next to `spectralValue_le_one_iff` (with the import `Mathlib/RingTheory/Valuation/LocalSubring.lean` for
  `IsIntegrallyClosed` of a valuation subring): `spectralNorm_le_one_iff_isIntegral`; (c)
  `Mathlib/Analysis/Normed/Field/Approximation.lean`: `Polynomial.norm_aeval_le_of_forall_norm_coeff_le`,
  `minpoly.aeval_eq_zero_of_forall_norm_le_one_imp`; (d) `Mathlib/FieldTheory/KrullTopology.lean`, next to
  `stabilizer_isOpen_of_isIntegral`: `isClosed_setOf_apply_eq_of_isIntegral`; (e)
  `Mathlib/FieldTheory/IntermediateField/Adjoin/Defs.lean`, next to `adjoin_algHom_ext`:
  `IntermediateField.eqOn_adjoin`; (f) `Mathlib/FieldTheory/PrimitiveElement.lean`, next to
  `exists_primitive_element_of_finite_intermediateField`: `IntermediateField.exists_primitive_element`; (g)
  `Mathlib/NumberTheory/NumberField/Completion/InfinitePlace.lean`:
  `NumberField.InfinitePlace.Completion.adjoin_range_separableClosure_eq_top`.
- **Statement.** Verbatim from `GlobalClassFieldTheory/Galois/AbsoluteGalois.lean` (proved, axiom-clean, 0 warnings):
  ```lean
  theorem IsSeparable.exists_isSeparable_mem_adjoin_of_denseRange
      {K F Ω : Type*} [Field K] [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
      [NormedField Ω] [NormedAlgebra F Ω] [Algebra.IsAlgebraic F Ω] [IsAlgClosed Ω]
      [Algebra K F] [Algebra K Ω] [IsScalarTower K F Ω]
      (hd : DenseRange (algebraMap K F)) {α : Ω} (hα : IsSeparable F α) :
      ∃ β : Ω, IsSeparable K β ∧ α ∈ F⟮β⟯
  theorem SeparableClosure.adjoin_range_eq_top_of_denseRange {K F : Type*} [Field K]
      [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F] [Algebra K F]
      (hd : DenseRange (algebraMap K F)) (ι : SeparableClosure K →ₐ[K] SeparableClosure F) :
      adjoin F (Set.range ι) = ⊤
  theorem spectralNorm_le_one_iff_isIntegral {F L : Type*} [NormedField F] [Field L]
      [Algebra F L] (O : ValuationSubring F) (hO : ∀ x : F, x ∈ O ↔ ‖x‖ ≤ 1) [Algebra O L]
      [IsScalarTower O F L] {y : L} (hy : IsIntegral F y) :
      spectralNorm F L y ≤ 1 ↔ IsIntegral O y
  theorem minpoly.aeval_eq_zero_of_forall_norm_le_one_imp
      {K F E E' : Type*} [Field K] [NontriviallyNormedField F] [Algebra K F]
      [NormedField E] [NormedAlgebra F E] [Algebra K E] [IsScalarTower K F E]
      [Field E'] [Algebra K E'] (hd : DenseRange (algebraMap K F)) (ι₁ ι₂ : E' →ₐ[K] E)
      (h : ∀ x, ‖ι₁ x‖ ≤ 1 → ‖ι₂ x‖ ≤ 1) (θ : E') :
      Polynomial.aeval (ι₂ θ) (minpoly F (ι₁ θ)) = 0
  theorem NumberField.InfinitePlace.Completion.adjoin_range_separableClosure_eq_top {K : Type*}
      [Field K] (w : InfinitePlace K) (ι : SeparableClosure K →ₐ[K] SeparableClosure w.Completion) :
      adjoin w.Completion (Set.range ι) = ⊤
  ```
  with the four helpers `Polynomial.norm_aeval_le_of_forall_norm_coeff_le` (`‖p(y)‖ ≤ η ∑_{i<n} ‖y‖ⁱ` for
  `natDegree p < n` and coefficients of norm `≤ η`), `isClosed_setOf_apply_eq_of_isIntegral`
  (`IsClosed {τ : Gal(E/F) | τ a = b}` for `E / F` algebraic), `IntermediateField.eqOn_adjoin`
  (`Set.EqOn f g s → Set.EqOn f g (adjoin F s)` for `F`-algebra maps out of a field) and
  `IntermediateField.exists_primitive_element` (`∃ α, F⟮α⟯ = L` for a finite-dimensional separable intermediate
  field `L`). Proofs: (a) is `IsAlgClosed.of_denseRange`'s argument (approximation of the minimal polynomial `f` of
  `α` by a monic `g ∈ K[X]`, continuity of roots, `IsKrasner.krasner`) without the hypothesis that `K` is
  algebraically closed: the root `β` of `g` near `α` satisfies `[F⟮β⟯ : F] ≤ deg g = [F⟮α⟯ : F]`, so
  `F⟮β⟯ = F⟮α⟯`, `β` is separable over `F` with minimal polynomial `g`, and `g` is separable; the separable-closure
  form takes `Ω = F̄` with Mathlib's `spectralNorm.normedField`, and a `β` separable over `K` is in the image of `ι`
  (`Polynomial.Splits.image_rootSet`). (b) from `spectralValue_le_one_iff`, `lifts_and_natDegree_eq_and_monic` and
  `minpoly.isIntegrallyClosed_eq_field_fractions'`. The conjugacy lemma approximates `p = minpoly F (ι₁ θ)` by
  `g ∈ K[X]`: `‖ι₁ (g θ)‖ = ‖(g - p)(ι₁ θ)‖` is small, the hypothesis scaled by `c ∈ K` of small norm makes
  `‖ι₂ (g θ)‖ = ‖g (ι₂ θ)‖` small, and `‖p (ι₂ θ)‖ ≤ ‖g (ι₂ θ)‖ + ‖(p - g)(ι₂ θ)‖`. (g) embeds `K_wˢᵉᵖ` into `ℂ`
  over `K_w → ℂ` (`IsAlgClosed.lift`); the image of `K_w` contains `ℝ`, and a square root of `-1` in `Kˢᵉᵖ` goes to
  `±i`.
- **In-repo vocabulary (not for Mathlib as such).** `IsGlobalField.Place.sepClosureEmbedding`,
  `IsGlobalField.Place.absoluteGaloisEmbedding` (with `_apply`, `_injective`, `range_`) and
  `IsGlobalField.Place.adjoin_range_sepClosureEmbedding_eq_top`: the restriction `G_{K_v} → G_K` along a
  `K`-embedding `Kˢᵉᵖ → K_vˢᵉᵖ`, NSW (8.1.5). A Mathlib form would state the decomposition embedding for any field
  with an absolute value and its completion, and the image as the stabiliser of the valuation subring of `Kˢᵉᵖ`
  induced by `ι` (the compactness argument of `range_absoluteGaloisEmbedding`, from (b), the conjugacy lemma, (d)
  and (f)).
- **Not already in Mathlib.** At `6c9a0a07`: `Analysis/Normed/Field/Dense.lean` has only `IsAlgClosed.of_denseRange`
  (algebraically closed `K`, characteristic zero), its TODO list asks for the separable variants; nothing relates
  `spectralNorm` to integrality (`grep -n IsIntegral Mathlib/Analysis/Normed/Unbundled/SpectralNorm.lean` finds one
  unrelated use); nothing in `FieldTheory/KrullTopology.lean` or `FieldTheory/Galois/` states the closedness of
  `{τ | τ a = b}`; `IntermediateField.adjoin_algHom_ext` / `algHom_ext_of_eq_adjoin` are about maps *out of* the
  adjoin, `AlgHom.eqOn_adjoin_iff` about `Algebra.adjoin`; `Field.exists_primitive_element_of_finite_intermediateField`
  needs finitely many intermediate fields. Under `import Mathlib`, `exact?` fails on `eqOn_adjoin`,
  `isClosed_setOf_apply_eq_of_isIntegral` and `spectralNorm_le_one_iff_isIntegral`, and times out (200000
  heartbeats) on `IntermediateField.exists_primitive_element` (worker probe `/tmp/gcft316/gap.lean`, not committed).
- **Retires here.** `def:decomposition-embedding` (sorry-free and `\leanok` since gcft-316; the scaffold's 3
  sorries of `absoluteGaloisEmbedding`, `absoluteGaloisEmbedding_apply`, `range_absoluteGaloisEmbedding`); used by
  `thm:artin-map-local` (`Place.absoluteGaloisEmbeddingAb`).
- **Status.** proposed (→ `TechDebt.md` **M48**, numbered at the gcft-316 review, 2026-11-23, verdict approve; the reviewer re-ran the not-in-Mathlib greps at `6c9a0a07` — `Dense.lean` has only `IsAlgClosed.of_denseRange` and its TODO, `eqOn_adjoin` exists only for `Derivation`, `PrimitiveElement.lean` has no intermediate-field form, `KrullTopology.lean` no `IsClosed {τ | τ a = b}` — and `#print axioms` on the nine names + the six `Place`-level names: 15/15 `[propext, Classical.choice, Quot.sound]` on the reviewed HEAD and on the merged tree; `#lint` on the module: 1 finding, the PINNED `[IsGlobalField K]` of `range_absoluteGaloisEmbedding`, unused by the proof — the Mathlib form of the in-repo vocabulary drops it). Import-minimal `module` probe (worker, 2026-11-23, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`, the nine general declarations verbatim) over
  `Mathlib.Analysis.Normed.Field.Krasner` + `Mathlib.FieldTheory.KrullTopology` + `Mathlib.FieldTheory.PrimitiveElement`
  + `Mathlib.NumberTheory.NumberField.Completion.InfinitePlace` + `Mathlib.RingTheory.Valuation.LocalSubring` (public)
  and `Mathlib.Analysis.Normed.Field.Approximation` (private) (`/tmp/gcft316/probe/S54.lean`): 0 warnings, 9/9
  `#print axioms` `[propext, Classical.choice, Quot.sound]`.

### S55 — the `n`-th powers of `ℝˣ`, `ℂˣ` and of the completions at infinite places *(filed by the gcft-228 worker, 2026-11-23, on `main` @ `01db45a` + gcft-228, as S49; S50 since the worker's merge with `main` @ `e5f6962`, where gcft-124 had meanwhile taken S49; S52 since the worker's merge with `main` @ `77eae64` after the gcft-228 review, where gcft-325 and gcft-151 had meanwhile taken S50 and S51; S53 since its merge with `main` @ `d6963b1`, where gcft-334 had meanwhile taken S52; S54 since its merge with `main` @ `15036b2` after the gcft-228 re-review, where gcft-180 had meanwhile taken S53; **S55** since the reviewer's merge of `main` @ `227eb54` at the gcft-228 third review, where gcft-316 had meanwhile taken S54 — the gcft-228 commit message `b71204c` ("S49"), the gcft-228 review entry in `TechDebt.md`, the branch commit `f70ca9b` ("S50"), the merge commit `273075f` ("S52"), the merge commits `414fc09`, `13717a0`, `75443e0`, the gcft-228 merge entries and re-review entry in `TechDebt.md` and the re-review's ledger commit `e83d716` ("S53"), and the worker's merge commit `0b92cdb`, the fourth gcft-228 merge entry in `TechDebt.md` and the gcft-228 task file's `notes:` ("S54"), kept verbatim, mean this entry)*
- **Target.** (a) `Mathlib/GroupTheory/Index.lean`, next to `Subgroup.index_map_equiv` (no new import). (b) A new
  `Mathlib/RingTheory/RootsOfUnity/Real.lean`, beside `RingTheory/RootsOfUnity/Complex.lean`, for the two
  roots-of-unity statements; the index statement needs `Real.rpow_inv_natCast_pow`, so it goes to
  `Mathlib/Analysis/SpecialFunctions/Pow/Real.lean` (or, stated for real closed fields, to
  `Mathlib/FieldTheory/IsRealClosed/Basic.lean` through `IsRealClosed.exists_eq_pow_of_odd` and
  `exists_eq_pow_of_nonneg`). (c) `Mathlib/FieldTheory/IsAlgClosed/Basic.lean`, next to `IsAlgClosed.exists_pow_nat_eq`.
  (d) `Mathlib/NumberTheory/NumberField/Completion/InfinitePlace.lean` (with the index formula at an infinite place,
  which also needs `RingTheory/RootsOfUnity/Complex` and `Analysis/Complex/Polynomial/Basic`).
- **Statement.** Verbatim from `GlobalClassFieldTheory/SecondInequality/LocalIndices.lean` (all proved, axiom-clean,
  0 warnings):
  ```lean
  -- (a)
  theorem MulEquiv.index_range_powMonoidHom {G H : Type*} [CommGroup G] [CommGroup H]
      (e : G ≃* H) (n : ℕ) :
      (powMonoidHom n : G →* G).range.index = (powMonoidHom n : H →* H).range.index
  -- (b)
  theorem Real.rootsOfUnity_le_rootsOfUnity_two {n : ℕ} (hn : n ≠ 0) :
      rootsOfUnity n ℝ ≤ rootsOfUnity 2 ℝ
  protected theorem Real.natCard_rootsOfUnity {n : ℕ} (hn : n ≠ 0) :
      Nat.card (rootsOfUnity n ℝ) = n.gcd 2
  theorem Real.index_range_powMonoidHom {n : ℕ} (hn : n ≠ 0) :
      (powMonoidHom n : ℝˣ →* ℝˣ).range.index = n.gcd 2
  -- (c)
  theorem IsAlgClosed.range_powMonoidHom_eq_top (k : Type*) [Field k] [IsAlgClosed k] {n : ℕ}
      (hn : n ≠ 0) : (powMonoidHom n : kˣ →* kˣ).range = ⊤
  -- (d), for `{K : Type*} [Field K] (w : InfinitePlace K)`
  protected theorem NumberField.InfinitePlace.Completion.norm_natCast (n : ℕ) :
      ‖(n : w.Completion)‖ = n
  theorem NumberField.InfinitePlace.Completion.index_range_powMonoidHom {n : ℕ} (hn : n ≠ 0) :
      ((powMonoidHom n : (w.Completion)ˣ →* (w.Completion)ˣ).range.index : ℝ) =
        n * Nat.card (rootsOfUnity n w.Completion) /
          ((‖(n : w.Completion)‖₊ ^ w.mult : ℝ≥0) : ℝ)
  ```
  (a): `Subgroup.index_map_equiv`, the image of `Gⁿ` under `e` being `Hⁿ`. (b): `|ζ|ⁿ = 1` forces `|ζ| = 1`, so
  `μ_n(ℝ) = μ_n(ℝ) ⊓ μ_2(ℝ) = μ_{gcd(n, 2)}(ℝ)` (`rootsOfUnity_inf_rootsOfUnity`), of order `gcd(n, 2)` (`-1` is a
  primitive square root of unity); `ℝˣⁿ` is `ℝ_{>0}` for `n` even, of index `2` by `Subgroup.index_eq_two_iff` with
  `a = -1`, and `ℝˣ` for `n` odd (`x = (±|x|^{1/n})ⁿ`). (c): `IsAlgClosed.exists_pow_nat_eq`. (d): `K_w → ℂ` is an
  isometry (`isometry_extensionEmbedding`); the index formula is transported along `ringEquivRealOfIsReal`,
  `ringEquivComplexOfIsComplex` by (a) and `MulEquiv.restrictRootsOfUnity`, from (b), (c) and
  `Complex.card_rootsOfUnity`.
- **Not already in Mathlib.** At `6c9a0a07`: grep `rootsOfUnity . ℝ`, `rootsOfUnity n ℝ`: nothing (only `ℂ` and the
  circle); the only index-of-powers results are `IsCyclic.index_powMonoidHom_range`/`_ker` (finite cyclic groups) and
  `AddSubgroup.index_range_nsmul` (free abelian groups, see S45); nothing transports `(powMonoidHom n).range.index`
  along an isomorphism; `IsAlgClosed.exists_pow_nat_eq` is the elementwise form of (c), with no `powMonoidHom`
  statement; the norm of a natural number in `w.Completion` is proved only for `ℚ` (`Rat.norm_infinitePlace_completion`),
  and the generic `norm_natCast` needs `NormSMulClass ℤ`, which `w.Completion` does not have (`#synth` fails). Under
  `import Mathlib`, `exact?` fails on all six statements (the last by heartbeat timeout;
  `/tmp/w228/probe/exact.lean`).
- **Retires here.** Nothing sorried: the infinite-place half of `IsGlobalField.Place.index_range_powMonoidHom`
  (`thm:local-pow-index`, proved at gcft-228; its finite-place half is local-cft's `LocalField.index_range_powMonoidHom`,
  landed from the proposal `upstream/local-cft/0003-local-pow-index` as local-cft PR #4 at the pin bump of 2026-11-23,
  through `LocalField.addVal_eq_neg_log`, a local-cft candidate recorded at the gcft-335 review). PR = move.
- **Status.** proposed → `TechDebt.md` **M49** (numbered M41 at the gcft-228 review, 2026-11-23, after `main` @ `7b7a932`'s M40; renumbered M43 at the worker's merge with `main` @ `77eae64`, where the gcft-325 and gcft-151 reviews had meanwhile taken M41 and M42, M44 at its merge with `main` @ `d6963b1`, where the gcft-334 review had meanwhile taken M43, M48 at its merge with `main` @ `15036b2` after the gcft-228 re-review, where the gcft-180, gcft-206, gcft-148 and gcft-169 reviews had meanwhile taken M44, M45, M46 and M47, and **M49** at the reviewer's merge of `main` @ `227eb54` at the gcft-228 third review, 2026-11-23, where the gcft-316 review had meanwhile taken M48 and S54); confirmed again at that third review (verdict approve), on the tree merged with `main` @ `227eb54` — all eleven `\lean{}` names of the node `#print axioms`-clean and the kernel closure (65 272 constants, 0 CFT_clean, 58 local-cft, `sorryAx` not reached) re-walked by the reviewer there (`/tmp/r228c/axioms.out`, `/tmp/r228c/closure.out`); confirmed at the gcft-228 re-review, 2026-11-23 (verdict approve), on the tree merged with `main` @ `1c6c9db`, whose highest numbers are S52 / M43 — the not-in-Mathlib greps re-run at `6c9a0a07` and all seven statements `#print axioms`-clean by the reviewer there, `/tmp/rev228/axioms.out`). Import-minimal `module` probe (worker, 2026-11-23, `-DmaxSynthPendingDepth=3`): the seven
  declarations elaborate verbatim with the imports `Mathlib.GroupTheory.Index`, `Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots`,
  `Mathlib.Analysis.SpecialFunctions.Pow.Real`, `Mathlib.FieldTheory.IsAlgClosed.Basic`,
  `Mathlib.NumberTheory.NumberField.Completion.InfinitePlace`, `Mathlib.RingTheory.RootsOfUnity.Complex` and
  `Mathlib.Analysis.Complex.Polynomial.Basic` (`/tmp/w228/probe/S49.lean`, named for the branch number); `#print axioms`:
  `[propext, Classical.choice, Quot.sound]` for all seven.
### S56 — `0 → W → A → A ⧸ W → 0` is short exact for a subrepresentation *(filed by the gcft-208 worker, 2026-11-23, on `main` @ `271cc83` + gcft-208 as S54; S55 since the worker's merge with `main` @ `227eb54`, where gcft-316 had meanwhile taken S54; **S56** since the reviewer's merge of `main` @ `2df8545` at the gcft-208 review, where gcft-228 had meanwhile taken S55 — the branch commit `5991483` message ("upstream-suggestions S54"), the probe file name `S54.lean`, the gcft-208 task `notes:` ("S55") and the three "S55" tokens in `GlobalClassFieldTheory/FirstInequality/SUnitsHerbrand.lean` (the module docstring's *Implementation notes* and the docstrings of `Rep.subtype_comp_mkQ` / `Rep.shortExact_subtype_mkQ`) mean this entry; Part II, **A Lean docstring cites an upstream suggestion by its lemma name, never by S-number …**)*
- **Target.** `Mathlib/RepresentationTheory/Rep/Basic.lean`, namespace `Rep`, after `Rep.subtype` / `Rep.mkQ`
  (the file needs the imports `Mathlib.Algebra.Homology.ShortComplex.ModuleCat` and
  `Mathlib.Algebra.Homology.ShortComplex.ShortExact`, or the lemmas go in a small new file
  `RepresentationTheory/Rep/ShortExact.lean`).
- **Statement.** Verbatim from `GlobalClassFieldTheory/FirstInequality/SUnitsHerbrand.lean` (proved, axiom-clean,
  0 warnings):
  ```lean
  theorem Rep.subtype_comp_mkQ {k G : Type*} [CommRing k] [Monoid G] (A : Rep k G)
      (W : Submodule k A) (hW : ∀ g, W ≤ W.comap (A.ρ g)) : A.subtype W hW ≫ A.mkQ W hW = 0
  theorem Rep.shortExact_subtype_mkQ {k G : Type*} [CommRing k] [Monoid G] (A : Rep k G)
      (W : Submodule k A) (hW : ∀ g, W ≤ W.comap (A.ρ g)) :
      (ShortComplex.mk _ _ (A.subtype_comp_mkQ W hW)).ShortExact
  ```
  The `Rep` form of `LinearMap.exact_subtype_mkQ` (`Algebra/Exact/Basic.lean`): exactness is reflected by the
  faithful `forget₂ (Rep k G) (ModuleCat k)` and checked by `ShortComplex.moduleCat_exact_iff`; mono and epi by
  `Rep.mono_iff_injective`, `Rep.epi_iff_surjective`. Stated over an arbitrary commutative ring `k` on purpose: over
  `ℤ`, instance synthesis on the carrier of `A.subrepresentation W hW` finds `AddCommGroup.toIntModule` rather than
  the representation's own `Module ℤ` structure (not definitionally equal for an abstract `A`), so the `ℤ`-instance
  of e.g. `Representation.IntertwiningMap.ext` does not apply — the generic statement specialises to `ℤ` without
  any synthesis.
- **Not already in Mathlib.** At `6c9a0a07`: `Rep.subtype`, `Rep.mkQ`, `Rep.subrepresentation`, `Rep.quotient`
  (`RepresentationTheory/Rep/Basic.lean`) come with no exactness statement; the `ShortExact` occurrences under
  `RepresentationTheory/` are about functors applied to short exact sequences (`Rep.Res`, the Tate, group cohomology
  and group homology long exact sequences). Under `import Mathlib`, `exact?` fails on both statements (worker probe
  `/tmp/gcft208/probe/gap.lean`, not committed).
- **Retires here.** Nothing sorried: the short exact sequence `0 → W → A → A ⧸ W → 0` of
  `groupCohomology.herbrandG_quotient_of_finite` (`h(A) = h(A ⧸ W)` for finite `W`), used by
  `IsGlobalField.exists_isZLattice_herbrandG_sUnitsRep_mul` to pass from `L_Sˣ × ℤ` to the lattice
  `λ(L_Sˣ) ⊕ ℤ(1, …, 1)` (`thm:herbrand-s-units`, proved at gcft-208). The companion general lemmas of the same node
  (`groupCohomology.herbrandG_pi`, `herbrandG_quotient_of_finite`, `herbrandG_prod`) are CFT_clean-shaped (pure
  Herbrand-quotient algebra on CFT_clean's `herbrandG`; spec brief §4) and get no S-entry.
- **Status.** proposed (→ `TechDebt.md` **M50**, numbered at the gcft-208 review). Import-minimal `module` probe (worker, 2026-11-23, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true`, the declarations verbatim): elaborates over
  `Mathlib.RepresentationTheory.Rep.Basic` + `Mathlib.Algebra.Homology.ShortComplex.ModuleCat` +
  `Mathlib.Algebra.Homology.ShortComplex.ShortExact` (`/tmp/gcft208/probe/S54.lean`, written as S54): 0 warnings, `#print axioms`
  `[propext, Classical.choice, Quot.sound]`.
### S57 — Mackey's decomposition of a coinduced representation; coinduction preserves cohomological triviality *(filed by the gcft-171 worker, 2026-11-23, on `main` @ `3f808a3` + gcft-171 as S54; **S57** since the worker's merge with `main` @ `7e109a0`, where gcft-316, gcft-228 and gcft-208 had meanwhile taken S54–S56 — the branch commit `9ed9016` message ("upstream-suggestions S54") means this entry)*
- **Target.** (a) `Mathlib/RepresentationTheory/Coinduced.lean` (or a new `Mathlib/RepresentationTheory/Mackey.lean`
  importing it and `Mathlib/GroupTheory/DoubleCoset.lean`): `Rep.mackeySubgroup`, `Rep.mem_mackeySubgroup`,
  `Rep.mackeyHom`, `Rep.apply_mackeyHom`, `Rep.mackeyHom_injective`, `Rep.resCoindToCoindMackey` (+ `_apply`),
  `Rep.coindMackeyExtend` (+ `_of_eq`, `_of_not`, `_mul_left`, `_ρ`, and the well-definedness
  `Rep.coindMackey_ρ_val_eq`), `Rep.coindMackeyToResCoind` (+ `_apply`, and the two composite lemmas
  `Rep.coindMackeyToResCoind_resCoindToCoindMackey_of_eq` / `_of_not`) and the decomposition
  `Rep.sum_resCoindToCoindMackey_comp_coindMackeyToResCoind`; (b) `Mathlib/GroupTheory/DoubleCoset.lean`, next to
  `DoubleCoset.mem_quotToDoubleCoset_iff`: `DoubleCoset.exists_eq_mul_out_mul_iff`; (c) not Mathlib but CFT_clean,
  next to `groupCohomology.tateTrivial_of_isInduced` (`CFT/RepresentationTheory/Homological/GroupCohomology/Triviality/
  HomTensor.lean`): `groupCohomology.TateTrivial.isZero_groupCohomology_res_coind` and
  `groupCohomology.TateTrivial.coind` — they use local-cft's `groupCohomology.TateTrivial.isZero_groupCohomology_res`,
  itself on the brief's §4 local-cft → CFT_clean migration list, so (c) ships with that migration.
- **Statement.** Verbatim from `GlobalClassFieldTheory/IdeleCohomology/LocalFactors.lean` (proved, axiom-clean,
  0 warnings), for `{k : Type u} {G : Type v} {G' : Type v'} [CommRing k] [Group G] [Group G'] {φ : G' →* G}
  (B : Rep.{w} k G') (H : Subgroup G) (g : G)`:
  ```lean
  def Rep.mackeySubgroup : Subgroup H := φ.range.comap ((MulAut.conj g).toMonoidHom.comp H.subtype)
  def Rep.mackeyHom (hφ : Function.Injective φ) : mackeySubgroup φ H g →* G'  -- h ↦ φ⁻¹(g h g⁻¹)
  def Rep.resCoindToCoindMackey (hφ : Function.Injective φ) :
      res H.subtype (coind φ B) ⟶ coind (mackeySubgroup φ H g).subtype (res (mackeyHom H g hφ) B)
  def Rep.coindMackeyToResCoind (hφ : Function.Injective φ) :
      coind (mackeySubgroup φ H g).subtype (res (mackeyHom H g hφ) B) ⟶ res H.subtype (coind φ B)
  theorem Rep.sum_resCoindToCoindMackey_comp_coindMackeyToResCoind
      [Fintype (DoubleCoset.Quotient (φ.range : Set G) H)] (hφ : Function.Injective φ) :
      ∑ D : DoubleCoset.Quotient (φ.range : Set G) H,
        resCoindToCoindMackey B H D.out hφ ≫ coindMackeyToResCoind B H D.out hφ = 𝟙 _
  theorem DoubleCoset.exists_eq_mul_out_mul_iff {G G' : Type*} [Group G] [Group G'] {φ : G' →* G}
      {H : Subgroup G} {q : Quotient (φ.range : Set G) H} {x : G} :
      (∃ p : G' × H, x = φ p.1 * q.out * p.2) ↔ mk φ.range H x = q
  -- (c), CFT_clean, for `{G G' : Type} [Finite G] [Finite G'] {B : Rep ℤ G'}`:
  theorem groupCohomology.TateTrivial.coind (hB : TateTrivial B) {φ : G' →* G}
      (hφ : Function.Injective φ) : TateTrivial (Rep.coind φ B)
  ```
  `resCoindToCoindMackey` is `f ↦ (h ↦ f (g h))`; `coindMackeyToResCoind` is the extension by zero
  `φ τ * g * h ↦ τ • F h` (a choice of the decomposition of each point of the double coset, `Classical.choose`,
  inside the function only — the value does not depend on it, `coindMackey_ρ_val_eq`). Proof of (c): the identity of
  `Coind_φ B` restricted to `H` is the sum (a) of maps factoring through `Coind_{H ∩ g⁻¹ φ(G') g}^H`, whose cohomology
  is that of `B` along the injective `mackeyHom` by Mathlib's Shapiro isomorphism `groupCohomology.coindIso`; CFT_clean's
  criterion `tateTrivial_of_groupCohomology_vanishing_intZero` concludes. A Mathlib form of the cohomological half
  without `TateTrivial` would read: if `Hⁿ(K, Res_ψ B) = 0` for every injective `ψ : K →* G'` and `n > 0`, then
  `Hⁿ(H, Res_H Coind_φ B) = 0` for every `H ≤ G` and `n > 0`; it needs the additivity of
  `groupCohomology.functor k G n`, which Mathlib does not state as an instance (CFT_clean's
  `TateCohomology.groupCohomologyFunctor_additive` does, from `cochainsFunctor`'s and `homologyMap_add`).
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rn "Mackey\|mackey\|DoubleCoset\|doubleCoset"
  Mathlib/RepresentationTheory` finds nothing — Mathlib has coinduction with the restriction–coinduction adjunction
  (`Coinduced.lean`), the finite-index comparison `Ind ≅ Coind` (`FiniteIndex.lean`) and Shapiro
  (`Homological/GroupCohomology/Shapiro.lean`), but no restriction of a coinduced representation to another
  subgroup; `DoubleCoset.lean` has
  `mem_quotToDoubleCoset_iff` and `mem_doubleCoset`, of which (b) is the `φ.range` form with the existential over
  `G' × H`. CFT_clean's double coset material (`TateCohomology/DoubleCoset.lean`, the res ∘ cor formula) and Mackey
  matching (`ContCohomology/HomologyMackey*.lean`, homology layers) are about cohomology classes, not the module
  decomposition; `grep -rn "coind" … | grep -i "tateTrivial\|cohomologicallyTrivial"` in CFT_clean and local-cft finds
  nothing: CFT_clean's `tateTrivial_of_isInduced` is the case `φ : ⊥ →* G` only.
- **Retires here.** Nothing sorried: the generic half of `thm:local-units-unramified-trivial`
  (`IsGlobalField.IdeleGroup.tateTrivial_localUnitsRep_of_isUnramifiedIn`, proved at gcft-171), which
  `thm:s-idele-cohomology` (gcft-174) consumes. The scaffold's sketch said "Shapiro for every subgroup"; Shapiro alone
  covers the whole group only, the subgroups need (a).
- **Status.** proposed → `TechDebt.md` **M51** (numbered at the gcft-171 review, 2026-11-23, on the merged tree `e2485d9`, whose Part IV
  ended at M50). Reviewer re-verification (gcft-171 review): the worker's probe re-run as `/tmp/gcft171-review/probe/S57a.lean` with the same
  three imports and flags — 0 warnings, `#print axioms` of `Rep.sum_resCoindToCoindMackey_comp_coindMackeyToResCoind` and
  `DoubleCoset.exists_eq_mul_out_mul_iff` `[propext, Classical.choice, Quot.sound]`, its `DoubleCoset`/`Rep` sections byte-identical
  (`diff`) to the module's; the not-in-Mathlib greps (`Mackey`/`DoubleCoset` under `Mathlib/RepresentationTheory`, `coind` +
  `TateTrivial`/`CohomologicallyTrivial` in CFT_clean and local-cft) re-run with the same result; all 22 `\lean{}` names of the node
  axiom-clean on the reviewed HEAD `8299dbc` and on the merged tree. *PR note:* `Rep.coindMackeyExtend` is Mathlib's `Function.extend`
  written out (`if hx : ∃ p, x = φ p.1 * g * p.2 then B.ρ hx.choose.1 (F.val hx.choose.2) else 0`); at the cut define it as
  `Function.extend (fun p : G' × H ↦ φ p.1 * g * p.2) (fun p ↦ B.ρ p.1 (F.val p.2)) 0` and derive `coindMackeyExtend_of_eq` from
  `Function.FactorsThrough.extend_apply` (with `coindMackey_ρ_val_eq` as the `FactorsThrough` proof) and `_of_not` from
  `Function.extend_apply'` — mechanical, no statement change. On (c): local-cft's `TateTrivial.isZero_groupCohomology_res` is the
  companion (same module, same proof shape) of `TateTrivial.of_iso_res`, the name the spec brief's §4 migration list carries; both
  travel together. Worker's probe record: import-minimal `module` probe (worker, 2026-11-23, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`, (a) and (b) verbatim, `/tmp/gcft171/probe/S57a.lean`,
  not committed): over `Mathlib.RepresentationTheory.Coinduced` + `Mathlib.GroupTheory.DoubleCoset` +
  `Mathlib.Tactic.Group` alone, 0 warnings, `#print axioms` of `Rep.sum_resCoindToCoindMackey_comp_coindMackeyToResCoind`
  and `DoubleCoset.exists_eq_mul_out_mul_iff` `[propext, Classical.choice, Quot.sound]`.

### S58 — the norm is the product of the conjugates over a left transversal; local norms are continuous *(filed by the gcft-240 worker, 2026-11-23, on `main` @ `f5946b9` + gcft-240 as S57; **S58** since the worker's merge with `main` @ `636fc23`, where gcft-171 had meanwhile taken S57 — the probe file names `S57a3.lean` / `S57b.lean` below and the branch commit `7207875` message ("upstream-suggestions S57") mean this entry; the Lean docstrings cite it by lemma name only)*
- **Target.** (a) `Mathlib/RingTheory/Norm/Transitivity.lean`, namespace `Algebra`, next to
  `Algebra.norm_eq_prod_automorphisms` (needs the import `Mathlib.GroupTheory.Complement`; `AlgHom.card`, `IsGalois`,
  `AlgebraicClosure` already reach the file). (b) `Mathlib/Topology/Algebra/Module/FiniteDimension.lean`, next to
  `LinearMap.continuous_of_finiteDimensional` (needs `Mathlib.Topology.Instances.Matrix` and
  `Mathlib.RingTheory.Norm.Defs`), or a small new file `Topology/Algebra/Algebra/Norm.lean` importing the three.
- **Statement.** Verbatim from `GlobalClassFieldTheory/IdeleCohomology/BaseChange.lean` (moved there, verbatim, from
  `GlobalClassFieldTheory/SecondInequality/Basic.lean` by gcft-210; proved, axiom-clean, 0 warnings):
  ```lean
  theorem Algebra.algebraMap_norm_eq_prod_of_isComplement {K K' L : Type*} [Field K] [Field K']
      [Field L] [Algebra K K'] [Algebra K' L] [Algebra K L] [IsScalarTower K K' L]
      [FiniteDimensional K L] [IsGalois K L] {T : Finset Gal(L/K)}
      (hT : Subgroup.IsComplement (T : Set Gal(L/K))
        (AlgEquiv.restrictScalarsHom K : Gal(L/K') →* Gal(L/K)).range)
      (x : K') :
      algebraMap K L (Algebra.norm K x) = ∏ σ ∈ T, σ (algebraMap K' L x)
  theorem Algebra.continuous_norm_of_finiteDimensional {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
      [CompleteSpace 𝕜] [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
      [Algebra 𝕜 E] [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E] :
      Continuous (Algebra.norm 𝕜 : E → 𝕜)
  ```
  (a) is the intermediate-field form of `Algebra.norm_eq_prod_automorphisms` (the case `K' = L`, `T = ⊤`): over an
  algebraic closure `E` of `L`, `Algebra.norm_eq_prod_embeddings` writes `N_{K'/K}(x)` as the product over the
  `K`-embeddings `K' → E`; `σ ↦ σ|_{K'}` is injective on `T` (if `σ, τ ∈ T` agree on `K'`, then `σ⁻¹ τ` is the image of
  an element of `Gal(L/K')`, and the factorisation `T × Gal(L/K') ≃ Gal(L/K)` is unique) and both sides have `[K' : K]`
  elements (`Subgroup.IsComplement.card_left`, `Subgroup.index_mul_card`, `IsGalois.card_aut_eq_finrank`, `AlgHom.card`).
  (b) writes the norm as `det ∘ Algebra.leftMulMatrix b` (`Algebra.norm_eq_matrix_det`), whose entries are linear forms,
  continuous by `LinearMap.continuous_of_finiteDimensional`, and concludes by `Continuous.matrix_det`.
- **Not already in Mathlib.** At `6c9a0a07`: the only product formulas for `Algebra.norm` are
  `Algebra.norm_eq_prod_embeddings` (all embeddings into an algebraically closed field), `norm_eq_prod_automorphisms`
  (the full Galois group), `norm_eq_prod_roots` and `IntermediateField.AdjoinSimple.norm_gen_eq_prod_roots`; nothing
  indexes the conjugates by a transversal of a subgroup (grep `IsComplement`, `leftTransversals` under `RingTheory/Norm/`
  and `FieldTheory/`: none). No continuity statement for `Algebra.norm` (grep `Continuous (Algebra.norm`,
  `continuous_norm` under `RingTheory/` and `Topology/Algebra/`: none). Under `import Mathlib` `exact?` fails on both
  statements and `fun_prop` fails on (b) ("No theorems found for `Algebra.norm`") (worker probe
  `/tmp/gcft240/probe/gap.lean`, not committed).
- **Retires here.** Nothing sorried: the two generic steps of `IsGlobalField.IdeleGroup.norm_map_eq_prod_smul`
  (`thm:idele-class-base-change`, proved at gcft-240): (a) identifies the right side on the dense image of `K'`, (b)
  through `IsGlobalField.Place.continuous_algebraNorm` (the completion `K_v` with the proof-local normed structure of
  `Place.isClosed_of_finiteDimensional`) makes the local norms continuous. The node's other helpers are in-repo
  vocabulary of S12.
- **Status.** proposed. Import-minimal `module` probes (worker, 2026-11-23, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true`, the declarations verbatim): (a) elaborates over
  `Mathlib.RingTheory.Norm.Transitivity` + `Mathlib.GroupTheory.Complement` (`/tmp/gcft240/probe/S57a3.lean`, written as S57; without
  `GroupTheory.Complement`: unknown `Subgroup.IsComplement`), (b) over `Mathlib.Topology.Algebra.Module.FiniteDimension` +
  `Mathlib.Topology.Instances.Matrix` + `Mathlib.RingTheory.Norm.Defs` (`/tmp/gcft240/probe/S57b.lean`; each of the
  three is needed): 0 warnings, `#print axioms` `[propext, Classical.choice, Quot.sound]`.

### S59 — linear disjointness along a base change *(filed by the gcft-291 worker, 2026-11-23, on `main` @ `16bd07f` + gcft-291; the Lean docstrings cite it by lemma name only)*
- **Target.** `Mathlib/LinearAlgebra/Dimension/OrzechProperty.lean`, next to `basisOfTopLeSpanOfCardEqFinrank` (the
  lemma needs only it and `Module.finBasis`), or with S53's `Algebra.norm_algebraMap_eq_of_span_eq_top` (same hypotheses)
  wherever that lands; it ships with S53's `Module.Basis.algebraMap_eq_sum_smul`, which it uses.
- **Statement.** Verbatim from `GlobalClassFieldTheory/IdeleCohomology/GaloisAction.lean` (proved, axiom-clean,
  0 warnings):
  ```lean
  theorem Algebra.mem_range_algebraMap_of_span_eq_top {K L F E : Type*} [Field K] [Field L]
      [Field F] [Algebra K L] [Algebra K F] [FiniteDimensional K L] [CommRing E] [Algebra F E]
      [Algebra L E]
      (hcomp : ∀ k : K, algebraMap F E (algebraMap K F k) = algebraMap L E (algebraMap K L k))
      (hspan : Submodule.span F (Set.range (algebraMap L E)) = ⊤)
      (hdim : Module.finrank F E = Module.finrank K L) {l : L} {c : F}
      (h : algebraMap L E l = algebraMap F E c) : l ∈ Set.range (algebraMap K L)
  ```
  The hypotheses say that `F ⊗_K L → E` is an isomorphism (without forming the tensor product): the images of a
  `K`-basis `b` of `L` are `[E : F]` vectors spanning `E`, hence an `F`-basis (`basisOfTopLeSpanOfCardEqFinrank`), in
  which the image of `l` has the coordinates of `l` mapped to `F` (`Module.Basis.algebraMap_eq_sum_smul`). If it is
  `c • 1`, they are `c` times those of `1`; some coordinate of `1 ≠ 0` is nonzero, so `c` is the image of a ratio of
  coordinates `k ∈ K`, and `l = k` coordinatewise.
- **Not already in Mathlib.** At `6c9a0a07`: `Subalgebra.LinearDisjoint` / `IntermediateField.LinearDisjoint`
  (`RingTheory/LinearDisjoint.lean`, `FieldTheory/LinearDisjoint.lean`) concern two subalgebras of ONE algebra over `R`,
  with `inf_eq_bot` (`A ⊓ B = ⊥`) as the corresponding consequence; a Mathlib-native proof of this statement would pass
  through the images of `F` and `L` in `E` as `K`-subalgebras, `Subalgebra.LinearDisjoint.of_basis_right` and
  `inf_eq_bot`, plus injectivity of `L → E` — longer than the coordinate argument, and no lemma packages it. Under
  `import Mathlib` `exact?` fails on the statement (worker probe `/tmp/gcft291/Gap.lean`, not committed).
- **Retires here.** Nothing sorried: the generic step of `IsGlobalField.IdeleClassGroup.map_injective`
  (`def:idele-class-transition`, proved at gcft-291) through
  `IsGlobalField.Place.mem_range_algebraMap_of_forall_algebraMap_eq` (`E = ∏_{w ∣ v} L_w`, `F = K_v`: `K_v` and `L` are
  linearly disjoint over `K`). The node's other helpers are in-repo vocabulary of S12.
- **Status.** proposed (→ `TechDebt.md` **M53**, numbered at the gcft-291 review, 2026-11-23; the probe below RE-RUN by the reviewer —
  `/tmp/gcft291-review/probe/S59.lean`, the two declarations extracted verbatim from the module, same two imports, same options: 0 warnings,
  `#print axioms` `[propext, Classical.choice, Quot.sound]`; the not-in-Mathlib grep re-run at `6c9a0a07`: no
  `mem_range_algebraMap_of_span_eq_top` anywhere in `Mathlib/`). Import-minimal `module` probe (worker, 2026-11-23, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true`, the declaration and S53's `Module.Basis.algebraMap_eq_sum_smul` verbatim):
  elaborates over `Mathlib.LinearAlgebra.Dimension.OrzechProperty` + `Mathlib.LinearAlgebra.FiniteDimensional.Defs`
  (`/tmp/gcft291/probe/S59.lean`; each of the two is needed: without the first, unknown
  `basisOfTopLeSpanOfCardEqFinrank`; without the second, `FiniteDimensional` is not a class), 0 warnings,
  `#print axioms` `[propext, Classical.choice, Quot.sound]`.

### S60 — finite fields inside fields: roots of `X ^ N - X`, the constants in valuation subrings *(filed by the gcft-342 worker, 2026-11-23, on `main` @ `d6963b1` + gcft-342 as S53; S54 since the worker's merge with `main` @ `aee7c6e`, where gcft-180 had meanwhile taken S53; S57 since the worker's merge with `main` @ `7e109a0` after the approval, where gcft-316 S54, gcft-228 S55 and gcft-208 S56 had meanwhile been taken; **S60** since the worker's merge with `main` @ `7a0be5c` after the re-review, where gcft-171 S57, gcft-240 S58 and gcft-291 S59 had meanwhile been taken — the "S53" token in the gcft-342 branch commit `2296b18` message, the "S54" tokens of the gcft-342 review, its `TechDebt.md` Part III entry and the branch commits up to `b096cb4`, and the "S57" tokens of the worker's merge `fdb4c66`, of the gcft-342 re-review and of their `TechDebt.md` Part III entries mean this entry; M46 in `TechDebt.md` Part IV at the gcft-342 review, 2026-11-23, M51 since the merge with `main` @ `7e109a0`, where gcft-148 M46, gcft-169 M47, gcft-316 M48, gcft-228 M49 and gcft-208 M50 had meanwhile been taken, **M54** since the merge with `main` @ `7a0be5c`, where gcft-171 M51, gcft-240 M52 and gcft-291 M53 had meanwhile been taken)*
- **Target.** Mathlib, by statement: the two root counts next to `galois_poly_separable` and
  `FiniteField.roots_X_pow_card_sub_X` (`Mathlib/FieldTheory/Finite/GaloisField.lean`, `…/Finite/Basic.lean`);
  `isIntegral_of_pow_eq_self` in `Mathlib/RingTheory/IntegralClosure/IsIntegral/Basic.lean`; `pow_pow_eq_self_of_dvd` in
  `Mathlib/Algebra/Group/Basic.lean`, next to `pow_iterate`; `mem_algebraicClosure_bot_of_pow_eq_self` next to
  `mem_algebraicClosure_iff` (`Mathlib/FieldTheory/AlgebraicClosure.lean`); the two `ValuationSubring` lemmas in `Mathlib/RingTheory/Valuation/ValuationSubring.lean`
  (the second needs `IsLocalRing.ResidueField` and `Module.natCard_eq_pow_finrank`); the dimension bound next to
  `finrank_le_of_span_eq_top` (`Mathlib/LinearAlgebra/Dimension/Constructions.lean`).
- **Statement.** Verbatim from `GlobalClassFieldTheory/FunctionField/ConstantFieldExtension.lean` (proved, axiom-clean,
  0 warnings):
  ```lean
  theorem isIntegral_of_pow_eq_self {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Nontrivial R]
      {N : ℕ} (hN : 1 < N) {x : A} (hx : x ^ N = x) : IsIntegral R x
  theorem pow_pow_eq_self_of_dvd {M : Type*} [Monoid M] {x : M} {q a b : ℕ} (h : x ^ q ^ a = x)
      (hab : a ∣ b) : x ^ q ^ b = x
  theorem exists_apply_eq_of_pow_eq_self {F ι : Type*} [Field F] [Fintype ι] {N : ℕ} (hN : 1 < N)
      {f : ι → F} (hf : Function.Injective f) (hcard : Fintype.card ι = N)
      (hroot : ∀ i, f i ^ N = f i) {x : F} (hx : x ^ N = x) : ∃ i, f i = x
  theorem IsSepClosed.natCard_pow_eq_self {F : Type*} [Field F] [IsSepClosed F] (p : ℕ)
      [CharP F p] {N : ℕ} (hpN : p ∣ N) (hN : 1 < N) : Nat.card {x : F // x ^ N = x} = N
  theorem Module.finrank_le_finrank_of_span_range_eq_top {A B R : Type*} [Field A] [Ring B]
      [Algebra A B] [Field R] (ψ : R →+* B) (F : Subfield R) [Module.Finite F R]
      (hF : ∀ x : F, ψ x ∈ Set.range (algebraMap A B))
      (hspan : Submodule.span A (Set.range ψ) = ⊤) :
      Module.finrank A B ≤ Module.finrank F R
  theorem mem_algebraicClosure_bot_of_pow_eq_self {K : Type*} [Field K] {N : ℕ} (hN : 1 < N)
      {x : K} (hx : x ^ N = x) : x ∈ algebraicClosure (⊥ : Subfield K) K
  theorem ValuationSubring.mem_of_isAlgebraic_bot {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
      [CharP K p] (A : ValuationSubring K) {x : K} (hx : IsAlgebraic (⊥ : Subfield K) x) : x ∈ A
  theorem ValuationSubring.exists_natCard_residueField_eq_pow {K : Type*} [Field K] (p : ℕ)
      [Fact p.Prime] [CharP K p] (A : ValuationSubring K) [Finite (IsLocalRing.ResidueField A)] :
      ∃ t, Nat.card (IsLocalRing.ResidueField A) =
        Nat.card (algebraicClosure (⊥ : Subfield K) K) ^ t
  ```
  Proofs: `X ^ N - X` is monic; induction on the quotient `b / a`; `X ^ N - X` has at most `N` roots
  (`Polynomial.card_le_degree_of_subset_roots`); it is separable when `p ∣ N` (`galois_poly_separable`), so it splits
  with `N` distinct roots in a separably closed field (`Polynomial.card_rootSet_eq_natDegree`); the image of an
  `F`-basis of `R` spans `B` (`finrank_le_of_span_eq_top`); integral over `ℤ`, hence algebraic over the prime field;
  the prime field consists of roots of `X ^ p - X` (it lies in the fixed field of the Frobenius), valuation subrings are
  integrally closed (this repository's `ValuationSubring.mem_of_isIntegral`, S23's neighbourhood); the constants form a
  field, so they embed into the residue field, a vector space over their image (`Module.natCard_eq_pow_finrank`).
- **Not already in Mathlib.** At `6c9a0a07`: no statement on the roots of `X ^ N - X` beyond its degree and
  non-vanishing (`Polynomial.degree_X_pow_sub_X`, `natDegree_X_pow_sub_X`, `X_pow_sub_X_ne_zero`) and the finite-field
  facts (`FiniteField.roots_X_pow_card_sub_X`, `GaloisField.card` for the splitting field over `ZMod p`); no
  `pow_pow_eq_self`, `isIntegral_of_pow_eq_self` or `of_pow_eq_self` anywhere under `Mathlib/` (`grep -rln`); no
  statement on `algebraicClosure (⊥ : Subfield K) K` (`grep -rn "algebraicClosure (⊥"` finds nothing). Under
  `import Mathlib`, `exact?` fails on `isIntegral_of_pow_eq_self`, `pow_pow_eq_self_of_dvd`,
  `IsSepClosed.natCard_pow_eq_self`, `mem_algebraicClosure_bot_of_pow_eq_self` and
  `ValuationSubring.mem_of_isAlgebraic_bot` (worker probe `.lake/scratch/probe.lean`, not committed).
- **Retires here.** Nothing sorried: the finite-field steps of the node `def:ff-constant-extension` (gcft-342). The
  node's other helpers are project-level (`IsGlobalField.constantFieldCard` and `IsGlobalField.FinitePlace.degree` are
  this repository's definitions: `IsGlobalField.finite_algebraicClosure`, `exists_constantFieldCard_eq_pow`,
  `pow_constantFieldCard_of_mem`, `FinitePlace.nonempty_of_charP`, `FinitePlace.natCard_residueField_eq_pow_degree`,
  `FinitePlace.degree_pos`, `FinitePlace.span_image_algebraMap_completion_eq_top`) and get no S-entry; the two
  `LocalField` lemmas (`LocalField.mem_range_algebraMap_of_pow_eq_self`: every root of `X ^ #𝓀[K] - X` in an extension
  of a local field `K` lies in `K`, by the Teichmüller lifts; `LocalField.exists_natCard_residueField_eq_pow`: a finite
  field mapping into a local field embeds into its residue field) belong in local-cft's `Unramified/Basic.lean`, next to
  `LocalField.IsUnramified.isSplittingField`, whose proof contains the first inline.
- **Status.** proposed (→ `TechDebt.md` **M54**, numbered M46 at the gcft-342 review, 2026-11-23, on the reviewed HEAD `16d1531`, which already contained `main` @ `cc3a56c`, whose latest is M45; renumbered M51 at the gcft-342 worker's merge with `main` @ `7e109a0` after the approval, where gcft-148 M46, gcft-169 M47, gcft-316 M48, gcft-228 M49 and gcft-208 M50 had been taken; renumbered **M54** at the gcft-342 worker's merge with `main` @ `7a0be5c` after the re-review, where gcft-171 S57 / M51, gcft-240 S58 / M52 and gcft-291 S59 / M53 had been taken). Reviewer re-verification: the eight statements `#print axioms`-clean (`[propext, Classical.choice, Quot.sound]`; `pow_pow_eq_self_of_dvd` only `propext`) and `#lint`-clean in the module; four `exact?` gap probes under `import Mathlib` re-run at `6c9a0a07` (`/tmp/gcft342-review-edison/probe.lean`: `isIntegral_of_pow_eq_self`, `pow_pow_eq_self_of_dvd`, `IsSepClosed.natCard_pow_eq_self`, `ValuationSubring.mem_of_isAlgebraic_bot` — all four fail, genuine gaps); greps re-run: no `pow_pow_eq_self`, `isIntegral_of_pow_eq_self`, `natCard_pow_eq_self`, `of_pow_eq_self` under `Mathlib/`, no `algebraicClosure (⊥`. PR-time renames suggested in M54 (not asked of the task): `exists_apply_eq_of_pow_eq_self` → `mem_range_of_pow_eq_self`, `IsSepClosed.natCard_pow_eq_self` → `IsSepClosed.natCard_setOf_pow_eq_self`. Re-verified at the gcft-342 RE-REVIEW after the merge-race bounce (2026-11-23, on the bounced tree `fdb4c66` and the merged tree `bb93ceb` = `fdb4c66` + the reviewer's merge of `main` @ `f5946b9`): the eight statements verbatim in the module, `#print axioms`-clean (27/27 names of the node, `/tmp/gcft342-review/axioms.out`) and `#lint`-clean (0 findings, 6 named + 15 default linters, `/tmp/gcft342-review/lint.out`); S57 / M51 collide with nothing on `main` @ `f5946b9` (gcft-167 added no S- or M-entry). *Numbering (the gcft-342 worker's merge with `main` @ `7a0be5c`, 2026-11-23; not a review):* `main` had meanwhile given gcft-171 S57 / M51, gcft-240 S58 / M52 and gcft-291 S59 / M53 (the entries above), so this entry is **S60** / **M54** — the re-review's "S57 / M51" in this paragraph means S60 / M54; S60 / M54 collide with nothing on `main` @ `7a0be5c`.

### S61 — cyclic subextensions of a cyclic extension; cyclic extensions of every degree of a number field *(filed by the gcft-263 worker, 2026-11-23, on `main` @ `89e0b4e` + gcft-263; the Lean docstrings cite it by lemma name only)*
- **Target.** `Mathlib/FieldTheory/Galois/Basic.lean`, after `IsGalois.normalAutEquivQuotient` (the Galois-theoretic
  lemma needs nothing beyond that file: `IsCyclic.index_powMonoidHom_range` is already imported there); the number-field
  statement in `Mathlib/NumberTheory/Cyclotomic/Gal.lean`, after `IsPrimitiveRoot.autToPow_injective` (or a new
  `Mathlib/NumberTheory/NumberField/Cyclotomic/CyclicExtension.lean`), with the imports listed in the probe below.
- **Statement.** Verbatim from `GlobalClassFieldTheory/InvariantMap/CyclotomicSplitting.lean` (proved, axiom-clean,
  0 warnings, `#lint` 0 findings):
  ```lean
  theorem IntermediateField.exists_le_isCyclic_finrank_eq_of_dvd {K Ω : Type*} [Field K] [Field Ω]
      [Algebra K Ω] (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
      [IsCyclic Gal(L/K)] {n : ℕ} (hn : n ∣ Module.finrank K L) :
      ∃ M : IntermediateField K Ω, M ≤ L ∧ FiniteDimensional K M ∧ IsGalois K M ∧
        IsCyclic Gal(M/K) ∧ Module.finrank K M = n
  theorem NumberField.exists_isCyclic_finrank_eq (K : Type*) [Field K] [NumberField K] (n : ℕ)
      (hn : 0 < n) :
      ∃ M : IntermediateField K (SeparableClosure K), FiniteDimensional K M ∧ IsGalois K M ∧
        IsCyclic Gal(M/K) ∧ Module.finrank K M = n
  ```
  Proofs: the subgroup `H` of `n`-th powers of the cyclic `Gal(L/K)` has index `gcd([L : K], n) = n`
  (`IsCyclic.index_powMonoidHom_range`, `IsGalois.card_aut_eq_finrank`), it is normal (`Gal(L/K)` is commutative), and
  `M` is the image in `Ω` of its fixed field (`IntermediateField.lift`, `liftAlgEquiv`), Galois with
  `Gal(M/K) ≃ Gal(L/K) ⧸ H` (`IsGalois.of_fixedField_normal_subgroup`, `IsGalois.normalAutEquivQuotient`), hence cyclic
  of order `n`. For the number field: a prime `ℓ ≡ 1 mod n [K : ℚ]` (`Nat.exists_prime_gt_modEq_one`), a primitive
  `ℓ`-th root of unity `ζ ∈ Kˢᵉᵖ` (`SeparableClosure.hasEnoughRootsOfUnity`); `K⟮ζ⟯ / K` is cyclotomic, Galois, with
  `Gal(K⟮ζ⟯/K) ↪ (ZMod ℓ)ˣ` cyclic (`IsPrimitiveRoot.autToPow_injective`, `ZMod.isCyclic_units_prime`,
  `isCyclic_of_injective`), and `ℓ - 1 = natDegree (minpoly ℚ ζ)` (`Polynomial.cyclotomic_eq_minpoly_rat`) divides
  `[K⟮ζ⟯ : ℚ] = [K : ℚ] [K⟮ζ⟯ : K]` (`minpoly.degree_dvd`, `Module.finrank_mul_finrank`), so `n ∣ [K⟮ζ⟯ : K]`; then the
  first lemma.
- **Not already in Mathlib.** At `6c9a0a07`: the Galois correspondence provides the pieces (`IsGalois.of_fixedField_normal_subgroup`,
  `IsGalois.normalAutEquivQuotient`, `IntermediateField.finrank_fixedField_eq_card`) and `IsCyclic.index_powMonoidHom_range`
  the subgroup, but no lemma produces a cyclic subextension of a given degree; `grep -rn "IsCyclic Gal"` under `Mathlib/`
  finds only Kummer theory (`isCyclic_of_isSplittingField_X_pow_sub_C`, `exists_root_adjoin_eq_top_of_isCyclic`),
  `IsQuadraticExtension.isCyclic`, finite fields and `IsAbelianGalois.of_isCyclic`, and `grep -rln "exists_isCyclic"` only
  `GroupTheory/SpecificGroups/VirtuallyCyclic.lean` (virtually cyclic groups); the cyclotomic files compute
  `Gal(K(ζ_n)/K)` (`IsCyclotomicExtension.autEquivPow` under irreducibility of `Φ_n` over `K`) but state no existence of
  cyclic extensions of a given degree. Under `import Mathlib`, `exact?` fails on both statements and on the
  `L`-intrinsic form `∃ M : IntermediateField K L, IsGalois K M ∧ Module.finrank K M = n` (worker probe
  `/tmp/gcft263/gap.lean`, not committed).
- **Retires here.** Nothing sorried: the number-field case and the Galois-theoretic step of
  `IsGlobalField.exists_isCyclic_finrank_eq` (`thm:exists-cyclic-of-degree`, proved at gcft-263; its function-field case
  is the project's constant-field extension, `FunctionField.isCyclic_constantFieldExtension`, S60's node).
- **Status.** proposed. Import-minimal `module` probes (worker, 2026-11-23, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true`, the declarations verbatim): the first lemma alone elaborates over
  `Mathlib.FieldTheory.Galois.Basic` (`/tmp/gcft263/probe/S61a.lean`), both together over the public imports
  `Mathlib.FieldTheory.Galois.Basic`, `Mathlib.NumberTheory.NumberField.Basic`, `Mathlib.FieldTheory.SeparableClosure` and
  the private imports `Mathlib.NumberTheory.Cyclotomic.Gal`, `Mathlib.NumberTheory.PrimesCongruentOne`,
  `Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed`, `Mathlib.RingTheory.ZMod.UnitsCyclic`
  (`/tmp/gcft263/probe/S61.lean`); 0 warnings; in-repo `#print axioms` of both `[propext, Classical.choice, Quot.sound]`.
  Reviewer re-verification (gcft-263 review, 2026-11-23, on the reviewed HEAD `ec0a705`): both statements verbatim in the module, `#print axioms`
  `[propext, Classical.choice, Quot.sound]` (`/tmp/gcft263-review/probe/axioms.lean`; positive control `exists_isCyclic_forall_dvd_localDegree` →
  `sorryAx`), `#lint in GlobalClassFieldTheory.InvariantMap.CyclotomicSplitting` 0 findings in 5 declarations; the kernel closure of the two
  (39 879 constants) is pure Mathlib — no own constant but themselves, no CFT_clean, no local-cft; not-in-Mathlib greps re-run at `6c9a0a07`:
  `IsCyclic Gal(·/·)` only in Kummer theory, `IsQuadraticExtension.isCyclic`, finite fields and `IsAbelianGalois.of_isCyclic`; `exists_isCyclic`
  only in `GroupTheory/SpecificGroups/VirtuallyCyclic.lean`; no `∧ Module.finrank K _ = n` existence statement under `FieldTheory/` or
  `NumberTheory/`. → `TechDebt.md` **M55** (Part IV; numbered on the reviewed HEAD, whose Part IV ended at M54; no collision with `main` @ `033e900`).

### S62 — `finprod` of integer powers of a fixed element *(filed by the gcft-270 worker, 2026-11-23, on `main` @ `89e0b4e` + gcft-270 as S61; **S62** since the worker's merge with `main` @ `309ca63`, where gcft-263 had meanwhile taken S61 — the "S61" token in the gcft-270 branch commit `395d47f` message means this entry; the Lean docstrings cite it by lemma name only)*
- **Target.** `Mathlib/Algebra/BigOperators/Finprod.lean`, next to `finprod_pow` (`(∏ᶠ i, f i) ^ n = ∏ᶠ i, f i ^ n`) — the
  "varying exponent, fixed base" companion, the `finprod` analogue of `Finset.prod_pow_eq_pow_sum` (ℕ exponents) for
  integer exponents; with `@[to_additive]` it gives `∑ᶠ i, f i • a = (∑ᶠ i, f i) • a` for finitely supported `f : ι → ℤ`
  (Mathlib's `finsum_smul'` covers that additive form for modules, but has no multiplicative counterpart).
- **Statement.** Verbatim from `GlobalClassFieldTheory/InvariantMap/Reciprocity.lean` (proved, axiom-clean, 0 warnings):
  ```lean
  theorem finprod_zpow_eq_zpow_finsum {G ι : Type*} [CommGroup G] (a : G) {f : ι → ℤ}
      (hf : f.HasFiniteSupport) : ∏ᶠ i, a ^ f i = a ^ ∑ᶠ i, f i
  ```
  Proof: both sides are finite sums/products over a finset containing the support
  (`finprod_eq_prod_of_mulSupport_subset`, `finsum_eq_sum_of_support_subset`), and on a finset it is `map_prod` of
  `zpowersHom G a` with `ofAdd_sum`. (A Mathlib proof could be `(zpowersHom G a).map_finprod` once an `ofAdd_finsum`
  exists; there is none — `ofAdd_sum` is the `Finset` form only.)
- **Not already in Mathlib.** At `6c9a0a07`: `Mathlib/Algebra/BigOperators/Finprod.lean` mentions `zpow` nowhere and has
  only fixed-exponent `finprod_pow`; no `zpow_sum`/`finprod_zpow`/`zpow_finsum`/`ofAdd_finsum` anywhere under `Mathlib/`
  (`grep -rn`). Under `import Mathlib.Algebra.BigOperators.Finprod`, `exact?` fails on the statement; under
  `import Mathlib` it times out at 10⁶ heartbeats (worker probes `/tmp/gcft270/probe/S61.lean`, `S61full.lean` — named for the branch number, not
  committed).
- **Retires here.** Nothing sorried: the two `finprod` → exponent steps of `thm:reciprocity-constant-field` (gcft-270) —
  `(a, K 𝔽_{q^r}/K) = ∏_v τ ^ (v(a) deg v) = τ ^ deg a` in `Gal(K 𝔽_{q^r}/K)ᵃᵇ`, and `|a| = ∏_v (q⁻¹) ^ (v(a) deg v) =
  (q⁻¹) ^ deg a` in `ℝ≥0ˣ` (`IsGlobalField.IdeleGroup.degree_unitEmbedding`). The node's other helpers are project-level
  (`IsGlobalField.FinitePlace.*`, `IsGlobalField.IdeleGroup.*`, `IsGlobalField.Place.*`, `FunctionField.*` on this
  repository's places, idèles, local symbols and constant-field extensions) and get no S-entry.
- **Status.** proposed. Import-minimal `module` probe (worker, 2026-11-23, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true`, the declaration verbatim): elaborates over
  `Mathlib.Algebra.BigOperators.Finprod` alone (`/tmp/gcft270/probe/S61mod.lean`), 0 warnings, `#print axioms`
  `[propext, Classical.choice, Quot.sound]`.
  Reviewer (gcft-270 review, 2026-11-23): the `module` probe re-run verbatim (`/tmp/gcft270-review/S62.lean`, same options) — 0 warnings,
  `[propext, Classical.choice, Quot.sound]`; the not-in-Mathlib grep re-run at `6c9a0a07` (`finprod_zpow`/`zpow_finsum`/`ofAdd_finsum`: only
  the unrelated `Meromorphic*.logDeriv_finprod_zpow_eventuallyEq`; `Finprod.lean` has the fixed-exponent `finprod_pow` only).
  → `TechDebt.md` **M56** (Part IV; numbered on the reviewed HEAD `4cd07c0`, whose Part IV ended at M55; no collision with `main` @ `d21bcf3`).

### S63 — injective directed systems of modules embed in their direct limit *(filed by the gcft-294 worker, 2026-11-23, on `main` @ `0b05893` + gcft-294; the Lean docstring cites it by lemma name only)*
- **Target.** `Mathlib/Algebra/Colimit/Module.lean`, in `namespace Module.DirectLimit` right after
  `exists_eq_of_of_eq` (it needs exactly that lemma's hypotheses); an `AddCommGroup.DirectLimit.of_injective`
  restatement would follow the file's pattern for `of.zero_exact`.
- **Statement.** Verbatim from `GlobalClassFieldTheory/FormationModule/IdeleClassRep.lean` (proved, axiom-clean,
  0 warnings; there declared as `_root_.Module.DirectLimit.of_injective` inside `namespace SeparableClosure`):
  ```lean
  theorem Module.DirectLimit.of_injective {R ι : Type*} [Semiring R] [Preorder ι]
      {G : ι → Type*} [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
      {f : ∀ i j, i ≤ j → G i →ₗ[R] G j} [DecidableEq ι] [IsDirectedOrder ι]
      [DirectedSystem G (f · · ·)] (hf : ∀ i j hij, Function.Injective (f i j hij)) (i : ι) :
      Function.Injective (Module.DirectLimit.of R ι G f i)
  ```
  Proof: two elements identified in the limit are identified at a later stage (`exists_eq_of_of_eq`), where the
  transition map is injective.
- **Not already in Mathlib.** At `6c9a0a07`: `Ring.DirectLimit.of_injective` (`Algebra/Colimit/Ring.lean`) and
  `DirectLimit.mk_injective` (`Algebra/Colimit/DirectLimit.lean`, for the type-level `DirectLimit`) are the only
  injectivity statements; `Module.DirectLimit` and `AddCommGroup.DirectLimit` have `of.zero_exact` and
  `exists_eq_of_of_eq` but no `of_injective` (`grep -rn of_injective Mathlib/Algebra/Colimit/`). Under
  `import Mathlib`, `exact?` fails on the statement (worker probe `/tmp/gcft294/probe/S63gap.lean`, not committed).
- **Retires here.** Nothing sorried: the injectivity of the layer maps `C_{F_U} → C` of the idèle class module
  (`def:idele-class-rep`), used by the injectivity and surjectivity halves of
  `SeparableClosure.ideleClassRepInvariantsEquiv` and `ideleClassRepInvariantsEquivFixedField`
  (`thm:idele-class-rep-invariants`, proved at gcft-294). The node's other helpers are in-repo vocabulary of S12.
- **Status.** proposed. Import-minimal `module` probe (worker, 2026-11-23, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true`, the declaration verbatim in `@[expose] public section`): elaborates over
  `Mathlib.Algebra.Colimit.Module` alone (`/tmp/gcft294/probe/S63.lean`), 0 warnings, `#print axioms`
  `[propext, Classical.choice, Quot.sound]`.

### S64 — Shapiro's lemma along an injective group homomorphism; Shapiro's isomorphism is restriction followed by evaluation at `1` *(filed by the gcft-170 worker, 2026-11-23, on `main` @ `227eb54` + gcft-170 as S55; S56 since the worker's merge with `main` @ `2df8545`, where gcft-228 had meanwhile taken S55; S57 since the reviewer's merge of `main` @ `7e109a0` at the gcft-170 review (2026-11-23), where gcft-208 had meanwhile taken S56; S59 since the gcft-170 worker's merge `ba25cf9` of `main` @ `41f72bb` after the approval (2026-11-23), where gcft-171 and gcft-240 had meanwhile taken S57 and S58; **S63** since the worker's second merge, of `main` @ `0b05893` (2026-11-23), where gcft-291, gcft-342, gcft-263 and gcft-270 had meanwhile taken S59, S60, S61 and S62; **S64** since the gcft-170 reviewer's merge of `main` @ `d71523e` at the merge-race re-review (2026-11-23), where gcft-294 had meanwhile taken S63 — the gcft-170 commit `197207a` message ("upstream-suggestions S55"), the merge commit `c7e0069` and the task file's earlier `notes:` ("S56"), the gcft-170 review's ledger text in `TechDebt.md` ("S57"), the merge commit `ba25cf9` with its `TechDebt.md` merge entry ("S59"), and the merge commit `c085ae0` with its `TechDebt.md` merge entry and the task file's `notes:` as of that merge ("S63"), mean this entry)*
- **Target.** (a) `Mathlib/RepresentationTheory/Coinduced.lean`, next to `Rep.coindIso`: `Rep.coindIsoCoindRange`
  (with the `rfl` pin `Rep.coindIsoCoindRange_hom_apply`); (b) `Mathlib/RepresentationTheory/Homological/GroupCohomology/Shapiro.lean`,
  next to `groupCohomology.coindIso` (with the import of `…/GroupCohomology/Functoriality` for `groupCohomology.mapIso`):
  `groupCohomology.coindIsoOfInjective`; (c) the same file: `groupCohomology.coindIso_hom_eq_map` and
  `groupCohomology.coindIsoOfInjective_hom_eq_map` — their proofs here consume CFT_clean's restriction correspondence
  (`TateCohomology.coindIso_unit_realizes_res`, `CFT/…/TateCohomology/ShapiroUnitBridge.lean`) and naturality
  (`TateCohomology.sh_naturality`), so a Mathlib PR needs either that bridge (a statement about Mathlib objects only) or a
  direct bar-resolution proof; (d) CFT_clean, not Mathlib (a dependency-change candidate for
  `CFT/RepresentationTheory/Homological/TateCohomology/Shapiro.lean`, next to `TateCohomology.tateSh`):
  `TateCohomology.tateCohomologyCoindIsoOfInjective` and the `Fintype`-instance bridge
  `TateCohomology.tateCohomologyFintypeIso`.
- **Statement.** Verbatim from `GlobalClassFieldTheory/IdeleCohomology/LocalFactors.lean` (proved, axiom-clean,
  0 warnings):
  ```lean
  def Rep.coindIsoCoindRange {k G S : Type u} [CommRing k] [Group G] [Group S] (φ : S →* G)
      (hφ : Function.Injective φ) (A : Rep k S) :
      coind φ A ≅ coind φ.range.subtype (res (MonoidHom.ofInjective hφ).symm.toMonoidHom A)
  def groupCohomology.coindIsoOfInjective (φ : S →* G) (hφ : Function.Injective φ) (A : Rep k S)
      (n : ℕ) : groupCohomology (Rep.coind φ A) n ≅ groupCohomology A n
  theorem groupCohomology.coindIso_hom_eq_map {H : Subgroup G} (A : Rep k H) (n : ℕ)
      (π : Rep.res H.subtype (Rep.coind H.subtype A) ⟶ A) (hπ : ∀ f, π.hom f = f.val 1) :
      (coindIso A n).hom = map H.subtype π n
  theorem groupCohomology.coindIsoOfInjective_hom_eq_map (φ : S →* G) (hφ : Function.Injective φ)
      (A : Rep k S) (n : ℕ) (π : Rep.res φ (Rep.coind φ A) ⟶ A) (hπ : ∀ f, π.hom f = f.val 1) :
      (coindIsoOfInjective φ hφ A n).hom = map φ π n
  def TateCohomology.tateCohomologyFintypeIso (i₁ i₂ : Fintype G) (M : Rep k G) (n : ℤ) :
      @tateCohomology k G _ _ i₁ M n ≅ @tateCohomology k G _ _ i₂ M n
  def TateCohomology.tateCohomologyCoindIsoOfInjective [Fintype G] [Fintype S] (φ : S →* G)
      (hφ : Function.Injective φ) (A : Rep k S) (n : ℤ) :
      tateCohomology (Rep.coind φ A) n ≅ tateCohomology A n
  ```
  Proofs: (a) `LinearEquiv.ofEq` of the two submodules of `G → A` (`h = φ(φ⁻¹ h)` for `h ∈ φ.range`,
  `MonoidHom.ofInjective_apply`), equivariant by `rfl` (both actions are right translation); (b) `(functor k G n).mapIso`
  of (a), Mathlib's `coindIso` for `φ.range`, and `groupCohomology.mapIso` along `(MonoidHom.ofInjective hφ).symm`, the
  identity on `A`; (c) `sh = sh ∘ Coind(ε)_* ∘ η_* = ε_* ∘ sh ∘ η_* = ε_* ∘ res` from the triangle identity of
  `Rep.resCoindAdjunction` (`Adjunction.right_triangle_components`), `sh_naturality` and
  `coindIso_unit_realizes_res`; the injective form by `groupCohomology.map_comp` and `map_congr`; (d) CFT_clean's
  `tateSh` for `φ.range` and `tateCohomologyIsoOfCompatiblePair` along `MonoidHom.ofInjective hφ`, bracketed by two
  `eqToIso`s between the given `Fintype` instances and CFT_clean's `Fintype.ofFinite` (`Fintype` is a subsingleton).
  The coefficient equivariance proofs are written `fun _ ↦ LinearMap.ext fun _ ↦ rfl`, not `fun _ ↦ rfl`: the abstracted
  auxiliary proof then has the expected type, and `rw` along the definition stays type-correct at `.implicit`
  transparency (with `fun _ ↦ rfl` the abstracted `_proof_1` has type `X = X` where `X = Y` is expected, and the later
  `rw [coindIsoOfInjective, …]` fails: the target is not type-correct at `.implicit` transparency).
- **In-repo vocabulary (not for Mathlib as such).** `IsGlobalField.IdeleGroup.localFactorComponent` (with its `rfl` pin
  `localFactorComponent_hom_apply`), the projection `J_L(v) → L_wˣ` as a map of `Gal(L_w/K_v)`-modules, and the pin
  `IsGlobalField.IdeleGroup.groupCohomologyLocalFactorIso_hom`: `H^q(G, J_L(v)) ≅ H^q(Gal(L_w/K_v), L_wˣ)` is
  `c ↦ π_w(res c)`, NSW (1.6.4) read through `thm:local-factor-induced`.
- **Not already in Mathlib.** At `6c9a0a07`, `Mathlib/RepresentationTheory/Coinduced.lean` and
  `…/Homological/GroupCohomology/Shapiro.lean` state coinduction and Shapiro only along `S.subtype`; neither file (nor
  `Induced.lean`, `…/GroupHomology/Shapiro.lean`) mentions an injective homomorphism (`Function.Injective`,
  `MonoidHom.ofInjective`), and `grep -rn "coindIso" Mathlib` finds only the two definitions `Rep.coindIso` and
  `groupCohomology.coindIso`, no lemma about them.
  CFT_clean at `79ff3682` has the res/cor correspondences of `sh` and `tateSh` along subgroups, no injective-hom form.
- **Probe.** Import-minimal `module` probe of (a)–(b) over `Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro`
  + `…/GroupCohomology/Functoriality` under `-Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false
  -DmaxSynthPendingDepth=3` (`/tmp/gcft170/probe/S55a.lean`, named for the branch numbering, not committed): 0 warnings.
- **Retires here.** `thm:local-factor-shapiro` (the scaffold's 2 sorries of `groupCohomologyLocalFactorIso`,
  `tateCohomologyLocalFactorIso`, sorry-VALUED data replaced by the explicit composites). Next users:
  `thm:local-units-unramified-trivial` (gcft-171: `U_L(v)` is coinduced along the injective
  `G_w.subtype ∘ restrictDecompositionGroup`, so (a) turns it into a subgroup coinduction), `thm:s-idele-cohomology`
  (gcft-174: the Tate isomorphisms on the finitely many `v ∈ S`), `thm:idele-h2-local-brauer` (gcft-178: the local
  components `c_v = π_w(res c)` are `groupCohomologyLocalFactorIso_hom`).
- **Status.** proposed (→ `TechDebt.md` **M58**: M51 at the gcft-170 review, 2026-11-23, on the merged tree = the reviewed HEAD
  `578a2d5` + the reviewer's merge of `main` @ `7e109a0`, whose Part IV ended at M50; M53 since the gcft-170 worker's merge
  `ba25cf9` of `main` @ `41f72bb` after the approval, where gcft-171 and gcft-240 had meanwhile taken M51 and M52; M57 since
  the worker's second merge, of `main` @ `0b05893`, where gcft-291, gcft-342, gcft-263 and gcft-270 had meanwhile taken
  M53, M54, M55 and M56; **M58** since the gcft-170 reviewer's merge of `main` @ `d71523e` at the merge-race re-review
  (2026-11-23), where gcft-294 had meanwhile taken M57 (and S63); filed by the gcft-170 worker, 2026-11-23). Reviewer re-run of the worker's import-minimal `module` probe of (a)–(b)
  (`/tmp/gcft170-review/ProbeS56.lean` = `/tmp/gcft170/probe/S55a.lean` + `#print axioms`, same options): 0 warnings, both
  `[propext, Classical.choice, Quot.sound]`; the not-in-Mathlib greps re-run at `6c9a0a07` (`coindIso` occurs in Mathlib only at
  the two definitions; no `Function.Injective`/`MonoidHom.ofInjective` in `Coinduced.lean`, `Induced.lean` or the two
  `Shapiro.lean`); all six statements `#print axioms`-clean in the repo on the merged tree.

### S65 — a product of objects that are zero outside a set of indices is the product over that set *(filed by the gcft-174 worker, 2026-11-23, on `main` @ `76c6a8e` + gcft-174; the Lean docstrings cite it by lemma name only)*
- **Target.** `Mathlib/CategoryTheory/Limits/Shapes/Products.lean`, next to `Pi.mapIso` (with the import of
  `Mathlib/CategoryTheory/Limits/Shapes/ZeroObjects.lean` for `IsZero`; or in `ZeroObjects.lean` itself, which does
  not import `Products.lean` yet); a dual `Sigma.isoSubtypeOfIsZero` for coproducts would follow by `to_dual`.
- **Statement.** Verbatim from `GlobalClassFieldTheory/IdeleCohomology/SIdelesCohomology.lean` (proved, axiom-clean,
  0 warnings; there declared as `_root_.CategoryTheory.Limits.Pi.isoSubtypeOfIsZero` inside
  `namespace IsGlobalField.IdeleGroup`, in a `noncomputable section`):
  ```lean
  def CategoryTheory.Limits.Pi.isoSubtypeOfIsZero {C : Type*} [Category C] {ι : Type*}
      (X : ι → C) (p : ι → Prop) (h : ∀ i, ¬ p i → IsZero (X i)) [HasProduct X]
      [HasProduct fun i : Subtype p ↦ X i] :
      ∏ᶜ X ≅ ∏ᶜ fun i : Subtype p ↦ X i
  @[reassoc (attr := simp)]
  theorem CategoryTheory.Limits.Pi.isoSubtypeOfIsZero_hom_comp_π … (i : Subtype p) :
      (Pi.isoSubtypeOfIsZero X p h).hom ≫ Pi.π _ i = Pi.π X i
  ```
  Construction: `hom := Pi.lift fun i ↦ Pi.π X i`; `inv := Pi.lift` of `Pi.π _ ⟨i, hi⟩` on the factors in `p` and of
  the unique morphism `(h i hi).from_ _` into a zero object elsewhere (classical `dite`); `hom_inv_id` by `Pi.hom_ext`
  (`simp` on the factors in `p`, `IsZero.eq_of_tgt` elsewhere), `inv_hom_id` by `Pi.hom_ext` and `simp`. No zero
  morphisms are needed.
- **Not already in Mathlib.** At `6c9a0a07`: `CategoryTheory/Limits/Shapes/Products.lean` has no lemma mentioning
  `IsZero` or `Subtype` (`grep -n "IsZero\|Subtype" Mathlib/CategoryTheory/Limits/Shapes/Products.lean`: no hit); the
  biproduct analogues are `isoBiprodZero` / `isoZeroBiprod` (`BinaryBiproducts.lean`, two factors) and
  `biproduct.toSubtype` / `fromSubtype` (no zero-factor isomorphism); `IsLimit.ofIsZero` (`ZeroMorphisms.lean`) is about
  an entirely zero diagram. Under `import Mathlib`, `exact?` fails on `Nonempty (∏ᶜ X ≅ ∏ᶜ fun i : Subtype p ↦ X i)`
  with the hypothesis `h` (worker probe `/tmp/gcft174/probe/S65gap.lean`, not committed).
- **Retires here.** Nothing sorried: the step of `IsGlobalField.IdeleGroup.tateCohomologySIdelesIso`
  (`thm:s-idele-cohomology`, proved at gcft-174) that drops the factors `v ∉ S` of
  `∏_v Ĥ^q(G, J_{L,S} ∩ J_L(v))`, whose Tate cohomology vanishes, and the component computation in its pin
  `tateCohomologySIdelesIso_hom_comp_π`. The node's other helpers (`localFactorProj`, `sIdelesLocalFactor`,
  `sIdelesRepIsoPi`, …) are in-repo vocabulary of S12.
- **Status.** proposed (→ `TechDebt.md` **M59**, numbered at the gcft-174 review, 2026-11-23, on the reviewed HEAD `1bea3a6`, which already
  contained `main` @ `8c800c1`, whose Part IV ends at M58). Reviewer re-check (2026-11-23): the probe below re-run verbatim from a scratch
  (`/tmp/gcft174-review/S65.lean`, same flags) — 0 warnings, both `#print axioms` `[propext, Classical.choice, Quot.sound]`; the not-in-Mathlib
  greps re-run at `6c9a0a07` (no `IsZero`/`Subtype` in `Limits/Shapes/Products.lean`; `biproduct.toSubtype`/`fromSubtype` are maps, not a
  zero-factor iso; `IsLimit.ofIsZero` is the entirely-zero diagram). Import-minimal `module` probe (worker, 2026-11-23, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`, both declarations verbatim in
  `@[expose] public section`, the definition marked `noncomputable`): elaborates over
  `Mathlib.CategoryTheory.Limits.Shapes.Products` + `Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects` alone
  (`/tmp/gcft174/probe/S65.lean`), 0 warnings, `#print axioms` `[propext, Classical.choice, Quot.sound]` for both.

### S66 — cyclic quotients of `(ℤ/2^n)ˣ`, orders modulo prime powers, cyclic quotients of Galois groups, and complex places from `z - z⁻¹` *(filed by the gcft-264 worker, 2026-11-23, on `main` @ `0b05893` + gcft-264 as S63; **S66** since the gcft-264 worker's merge of `main` @ `91f45ed` after the gcft-264 review (2026-11-23), where gcft-294, gcft-170 and gcft-174 had meanwhile taken S63, S64 and S65 — the gcft-264 commits `b3df284`, `6a13e77`, `c3764f5`, the task file's `notes:` as of the review, the gcft-264 review's ledger text in `TechDebt.md` with its commit `ae498b2`, and the probe file names `S63probe.{lean,out}` below ("S63") mean this entry; the Lean docstrings cite it by lemma name only)*
- **Target.** `Mathlib/RingTheory/ZMod/UnitsCyclic.lean` (the two `ZMod.*_quotient_zpowers` lemmas, next to Mathlib's
  `ZMod.isCyclic_units_two_pow_quotient_neg_one`, whose proof they follow); `Mathlib/FieldTheory/Finite/Basic.lean` or
  `Mathlib/Data/ZMod/Units.lean` (`ZMod.pow_dvd_of_natCast_pow_eq_one`); `Mathlib/Data/Nat/Factorization/Basic.lean`
  (`Nat.Prime.pow_dvd_of_pow_dvd_mul_of_le`); `Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean`
  (`IsPrimitiveRoot.pow_two_pow_sub_one_eq_neg_inv`); `Mathlib/FieldTheory/Galois/Basic.lean`
  (`IntermediateField.exists_le_isCyclic_of_monoidHom`, next to S61's `IntermediateField.exists_le_isCyclic_finrank_eq_of_dvd`,
  which it generalises up to the degree count); `Mathlib/NumberTheory/NumberField/InfinitePlace/Ramification.lean`
  (`NumberField.InfinitePlace.isComplex_of_algebraMap_eq_sub_inv`, next to `LiesOver.isComplex_of_isComplex_under`);
  `Mathlib/NumberTheory/Cyclotomic/Gal.lean` (`IsPrimitiveRoot.exists_le_isCyclic_prime_pow`, next to
  `IsPrimitiveRoot.autToPow_injective`, together with S61's `NumberField.exists_isCyclic_finrank_eq`).
- **Statement.** Verbatim from `GlobalClassFieldTheory/InvariantMap/CyclotomicSplitting.lean` (proved, axiom-clean,
  0 warnings):
  ```lean
  theorem ZMod.isCyclic_units_two_pow_quotient_zpowers {n : ℕ} (hn : 2 ≤ n) (τ : (ZMod (2 ^ n))ˣ)
      (hτ : τ ^ 2 = 1) (hτ4 : ZMod.unitsMap (pow_dvd_pow 2 hn) τ = -1) :
      IsCyclic ((ZMod (2 ^ n))ˣ ⧸ Subgroup.zpowers τ)
  theorem ZMod.exists_isCyclic_units_two_pow_quotient_zpowers {k : ℕ} (hk : 2 ≤ k) :
      ∃ τ : (ZMod (2 ^ (k + 1)))ˣ, τ ^ 2 = 1 ∧ (τ : ZMod (2 ^ (k + 1))).val = 2 ^ k - 1 ∧
        IsCyclic ((ZMod (2 ^ (k + 1)))ˣ ⧸ Subgroup.zpowers τ)
  theorem ZMod.pow_dvd_of_natCast_pow_eq_one {ℓ r a q d : ℕ} (hℓ : ℓ.Prime) (hq : 2 ≤ q)
      (hd : 0 < d) (h : (q : ZMod (ℓ ^ r)) ^ d = 1) (hle : q ^ ℓ ^ a ≤ ℓ ^ r) : ℓ ^ a ∣ d
  theorem Nat.Prime.pow_dvd_of_pow_dvd_mul_of_le {ℓ a b c d D : ℕ} (hℓ : ℓ.Prime) (hd : d ≠ 0)
      (hc : c ≠ 0) (hcD : c ≤ D) (hb : a + D ≤ b) (h : ℓ ^ b ∣ d * c) : ℓ ^ a ∣ d
  theorem IsPrimitiveRoot.pow_two_pow_sub_one_eq_neg_inv {L : Type*} [Field L] {k : ℕ} {ζ : L}
      (hζ : IsPrimitiveRoot ζ (2 ^ (k + 1))) : ζ ^ (2 ^ k - 1) = -ζ⁻¹
  theorem IntermediateField.exists_le_isCyclic_of_monoidHom {K Ω : Type*} [Field K] [Field Ω]
      [Algebra K Ω] (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L] {Q : Type*}
      [Group Q] [IsCyclic Q] (f : Gal(L/K) →* Q) :
      ∃ M : IntermediateField K Ω, M ≤ L ∧ FiniteDimensional K M ∧ IsGalois K M ∧
        IsCyclic Gal(M/K) ∧ Module.finrank K M * Nat.card f.ker = Module.finrank K L ∧
        ∀ x : L, (∀ σ ∈ f.ker, σ x = x) → (x : Ω) ∈ M
  theorem NumberField.InfinitePlace.isComplex_of_algebraMap_eq_sub_inv {E L : Type*} [Field E]
      [Field L] [Algebra E L] [Algebra.IsAlgebraic E L] {N : ℕ} (hN : 2 < N) {z : L}
      (hz : IsPrimitiveRoot z N) {x : E} (hx : algebraMap E L x = z - z⁻¹) (w : InfinitePlace E) :
      w.IsComplex
  theorem IsPrimitiveRoot.exists_le_isCyclic_prime_pow (K : Type) [Field K] {ℓ k : ℕ}
      (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) {ζ : SeparableClosure K}
      (hζ : IsPrimitiveRoot ζ (ℓ ^ (k + 1))) :
      ∃ M : IntermediateField K (SeparableClosure K), M ≤ K⟮ζ⟯ ∧ FiniteDimensional K M ∧
        IsGalois K M ∧ IsCyclic Gal(M/K) ∧ (∃ j, Module.finrank K M = ℓ ^ j) ∧
        ∃ c, Module.finrank K K⟮ζ⟯ = Module.finrank K M * c ∧ Nat.Coprime ℓ c
  ```
  (In Mathlib `K : Type*` for the last one; the repository's `Type` follows its universe convention.)
  Proofs: the quotient by `⟨τ⟩` has order `2 ^ (n - 2)` = the order of the class of `5`, as no nontrivial power of `5`
  (`≡ 1 mod 4`) lies in `⟨τ⟩` (reduction mod `4`, Mathlib's `ZMod.unitsMap_unitFive`, `ZMod.orderOf_unitFive`); the
  order `o` of `q` modulo `ℓ ^ r` divides `d` and `φ(ℓ ^ r)`, so `o = ℓ ^ i t` with `t < ℓ`, and `ℓ ^ r < q ^ o`
  forces `i ≥ a`; the `ℓ`-adic valuation of `c` is `< c`; `ζ ^ 2 ^ k = -1`; the fixed field of `ker f` with
  `IsGalois.normalAutEquivQuotient` and `QuotientGroup.kerLift_injective`; an embedding of `E` extends to `L`
  (`IsAlgClosed.lift`), and `conj u = u⁻¹` for a root of unity `u`, so a real embedding would give `u ^ 2 = 1`;
  `Gal(K(ζ)/K) ↪ (ℤ/ℓ^{k+1})ˣ` is cyclic (`ZMod.isCyclic_units_of_prime_pow`), and S61's lemma gives the
  subextension of degree `ℓ ^ v_ℓ([K(ζ) : K])`.
- **Not already in Mathlib.** At `6c9a0a07` (`grep -rn` under `Mathlib/`): no `pow_dvd_of_natCast_pow_eq_one`,
  `pow_dvd_of_pow_dvd_mul`, `exists_le_isCyclic`, `quotient_zpowers` or `pow_two_pow_sub_one`; the only cyclic quotient
  of `(ZMod (2 ^ n))ˣ` is `ZMod.isCyclic_units_two_pow_quotient_neg_one` (by `⟨-1⟩`, whose fixed field is the totally
  real `ℚ(ζ + ζ⁻¹)`; the quotient by `⟨2 ^ (n - 1) - 1⟩` cuts out the totally imaginary `ℚ(ζ - ζ⁻¹)`, the one wanted
  here); the only `isComplex_of_*` lemmas are `LiesOver.isComplex_of_isComplex_under` and its uses (complex places
  stay complex upwards), none produces a complex place from an element. (`NumberField.InfinitePlace.isComplex_of_le`,
  the form of `IsReal.comap` for an inclusion of intermediate fields used by the same proof, is a corollary of
  Mathlib's `InfinitePlace.IsReal.comap` and is not proposed.)
- **Retires here.** Nothing sorried: the `2`-part (`NumberField.exists_le_isCyclic_two_pow`), the odd `ℓ`-part, the
  local-degree bound at places not over `ℓ` (`NumberField.pow_dvd_localDegree_of_isPrimitiveRoot`) and the
  archimedean step of `thm:cyclotomic-local-degrees` (gcft-264). The node's other helpers are project-level (`IsGlobalField.FinitePlace.*`,
  `IsGlobalField.Place.*`, `NumberField.exists_*`, `FunctionField.exists_*` on this repository's intrinsic places,
  completions and local degrees) and get no S-entry.
- **Status.** proposed. Import-minimal `module` probe (worker, 2026-11-23, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true`, the nine declarations of the node verbatim, `isComplex_of_le` included, with
  S61's `IntermediateField.exists_le_isCyclic_finrank_eq_of_dvd` copied in as the prerequisite of the last one):
  elaborates over `Mathlib.FieldTheory.Galois.Basic`, `Mathlib.RingTheory.ZMod.UnitsCyclic`,
  `Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification`, `Mathlib.Analysis.Complex.Polynomial.Basic`,
  `Mathlib.Data.Nat.Factorization.Basic`, `Mathlib.FieldTheory.IsSepClosed` and `Mathlib.NumberTheory.Cyclotomic.Gal`
  (`/tmp/gcft264/S63probe.lean`, not committed); `#print axioms` `[propext, Classical.choice, Quot.sound]` for all
  nine; the only warning is a long line of the probe's own renamed copy of S61's lemma (none from the nine).
  Re-run by the reviewer at the gcft-264 review (2026-11-23, `/tmp/gcft264-review/S63probe.{lean,out}`, the worker's probe verbatim):
  9/9 `[propext, Classical.choice, Quot.sound]`, the one long-line warning at l. 255 (the copy of S61's lemma) and nothing else; the
  not-in-Mathlib greps re-run at `6c9a0a07` (0 hits for `pow_dvd_of_natCast_pow_eq_one`, `pow_dvd_of_pow_dvd_mul`, `exists_le_isCyclic`,
  `quotient_zpowers`, `pow_two_pow_sub_one`; `isComplex_of_*` only `LiesOver.isComplex_of_isComplex_under`; the only cyclic quotient of
  `(ZMod (2 ^ n))ˣ` the one by `⟨-1⟩`). → `TechDebt.md` **M60** (Part IV; numbered M57 on the reviewed HEAD `c3764f5`, whose Part IV ended at
  M56, with no collision with `main` @ `0b05893` then; **M60** since the gcft-264 worker's merge of `main` @ `91f45ed` after
  the review, where gcft-294, gcft-170 and gcft-174 had meanwhile taken M57, M58 and M59 — Part II of `TechDebt.md`, **Part IV M-numbers
  are assigned on the merged tree …**). Merge-race re-review (2026-11-23, of the worker's merge commit `6630967`; verdict approve): the
  S66 / M60 numbering confirmed collision-free on the merged tree (S63–S65 and M57–M59 are gcft-294's, gcft-170's and gcft-174's; no
  duplicate S- or M-heading), the eight statements above still verbatim the module's (the Lean patch is byte-identical to the approved one;
  `#print axioms` 23/23 clean re-run on the merged tree).

### S67 — Tate cohomology functors are additive *(filed by the gcft-176 worker, 2026-11-23, on `main` @ `91f45ed` + gcft-176 as S66; **S67** since the reviewer's second merge of `main` @ `841f342` at the gcft-176 review, 2026-11-24, where gcft-264 had meanwhile taken S66; the Lean docstrings do not cite it; the worker's commits, the task file's `notes:` and the first ledger commit `47b6da8` say S66 and mean this section)*
- **Target.** `Mathlib/RepresentationTheory/Homological/TateCohomology/Basic.lean`, right after
  `instance : (tateComplexFunctor R G).Additive` (no new import).
- **Statement.**
  ```lean
  instance tateCohomologyFunctor.instAdditive (n : ℤ) :
      (tateCohomologyFunctor (R := R) (G := G) n).Additive :=
    inferInstanceAs (tateComplexFunctor R G ⋙ HomologicalComplex.homologyFunctor _ _ n).Additive
  ```
  (`R G : Type u`, `[CommRing R] [Group G] [Fintype G]`, the variables of that section.)
- **Not already in Mathlib.** At `6c9a0a07`, `tateCohomologyFunctor n` is the plain `def`
  `tateComplexFunctor R G ⋙ HomologicalComplex.homologyFunctor _ _ n`; the file has `Additive` and
  `PreservesZeroMorphisms` instances for `tateComplexFunctor R G` only (`grep -n "Additive\|PreservesZeroMorphisms"
  Mathlib/RepresentationTheory/Homological/TateCohomology/Basic.lean`: lines 153 and 179), and no other Mathlib file
  mentions `tateCohomologyFunctor` (`grep -rln tateCohomologyFunctor Mathlib`: `TateCohomology/Basic.lean` only).
  Instance search does not unfold the `def`: `example (n : ℤ) : (tateCohomologyFunctor (R := R) (G := G) n).Additive :=
  inferInstance` fails over `Mathlib.RepresentationTheory.Homological.TateCohomology.Basic` (worker probe
  `/tmp/gcft176/probe_add.lean`, not committed), so every user writes
  `have : (tateCohomologyFunctor n).Additive := by unfold tateCohomologyFunctor; infer_instance` to use
  `Functor.map_zero`, `Functor.map_add` or `Functor.map_nsmul`.
- **Retires here.** Nothing sorried: the local `have` in
  `IsGlobalField.IdeleGroup.tateCohomologyLocalFactorIso_inv_comp_tateCohomologySIdelesToSigma`
  (`GlobalClassFieldTheory/IdeleCohomology/SIdelesCohomology.lean`, `thm:idele-cohomology`, proved at gcft-176), and
  in CFT_clean the three identical local `have`s of `TateCohomology/Annihilation.lean`,
  `GroupCohomology/Triviality/HomVanish.lean` and `TateCohomology/Duality/HomRepLayerPPartIso.lean`.
- **Status.** proposed. Import-minimal `module` probe (worker, 2026-11-23, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`, the instance verbatim in `@[expose] public section`
  over `Mathlib.RepresentationTheory.Homological.TateCohomology.Basic` alone, followed by
  `example (n : ℤ) : (tateCohomologyFunctor (R := R) (G := G) n).Additive := inferInstance`;
  `/tmp/gcft176/probe_add2.lean`): 0 warnings, `#print axioms` `[propext, Classical.choice, Quot.sound]`.


### S68 — a coproduct (resp. product) of zero objects is zero *(filed by the gcft-177 REVIEWER, 2026-11-24, on the reviewed HEAD `4747af7`, directly on `main` @ `32d5bf2`, whose list ended at S67 — no S/M collision; the worker had judged the two-line argument too small for an entry, and the Lean docstrings do not cite it)*
- **Target.** `Mathlib/CategoryTheory/Limits/Shapes/ZeroMorphisms.lean` (no new import: `IsZero.iff_id_eq_zero`, `Sigma.hom_ext` and
  `Pi.hom_ext` are already available there), in the `HasZeroMorphisms` section; `Shapes/ZeroObjects.lean` is the alternative home.
- **Statement.**
  ```lean
  namespace CategoryTheory.Limits

  variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} (f : ι → C)

  /-- A coproduct of zero objects is zero. -/
  theorem isZero_sigma [HasCoproduct f] (h : ∀ i, IsZero (f i)) : IsZero (∐ f) := by
    rw [IsZero.iff_id_eq_zero]
    exact Sigma.hom_ext _ _ fun i ↦ (h i).eq_of_src _ _

  /-- A product of zero objects is zero. -/
  theorem isZero_pi [HasProduct f] (h : ∀ i, IsZero (f i)) : IsZero (∏ᶜ f) := by
    rw [IsZero.iff_id_eq_zero]
    exact Pi.hom_ext _ _ fun i ↦ (h i).eq_of_tgt _ _

  end CategoryTheory.Limits
  ```
- **Not already in Mathlib.** At `6c9a0a07`, `grep -rn "isZero_sigma\|isZero_pi\b\|IsZero (∐\|IsZero (∏" Mathlib` finds nothing, and
  `grep -rln "IsZero (colimit\|isZero_colimit\|IsZero.colimit" Mathlib` nothing either: the `IsZero` API (`Shapes/ZeroObjects.lean`,
  `Shapes/ZeroMorphisms.lean`) has `of_iso`, `iff_id_eq_zero`, `eq_of_src` / `eq_of_tgt`, `isZero_zero` and biproduct-specific facts, but no
  statement about a (co)product indexed by an arbitrary type. The nearest in-repo relative is M59's `Pi.isoSubtypeOfIsZero` (a product of
  objects zero outside `p` is the product over `p`), which does not cover the all-zero case as an `IsZero` statement.
- **Retires here.** Nothing sorried: the inline form in `IsGlobalField.IdeleGroup.isZero_groupCohomology_one`
  (`GlobalClassFieldTheory/IdeleCohomology/SIdelesCohomology.lean`, `thm:idele-h1`, proved at gcft-177 — `rw [IsZero.iff_id_eq_zero]; refine
  Sigma.hom_ext _ _ fun v ↦ ?_; exact (IsZero.of_iso … ((TateCohomology.isoGroupCohomology 1).app _)).eq_of_src _ _`) becomes `isZero_sigma _
  fun v ↦ IsZero.of_iso … _`. Prospective reuse: every "`⊕_v` of vanishing local groups vanishes" step of Ch2–Ch7 (gcft-178's `H²` summands at
  complex places, the factors outside `S` in the `thm:s-idele-cohomology` shape).
- **Status.** proposed. Import-minimal `module` probe (reviewer, 2026-11-24, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`, both theorems verbatim in `@[expose] public section` over
  `Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms` alone; `/tmp/gcft177-review/S68probe.lean`): 0 warnings, both `#print axioms`
  `[propext, Classical.choice, Quot.sound]`.

### S69 — elements of a coproduct of modules are the finite sums of their components; the components of `Sigma.mapIso` *(filed by the gcft-178 worker, 2026-11-24, on `main` @ `32d5bf2` + gcft-178, as S68; **S69** since the gcft-178 review, 2026-11-24 — `main` @ `be716bf`'s gcft-177 review had meanwhile filed S68 / M62, so the gcft-178 commits and the task file's `notes:` say "S68" and mean this section; → `TechDebt.md` **M63**; the Lean docstrings cite it by lemma name only)*
- **Target.** (a) `Mathlib/Algebra/Category/ModuleCat/Products.lean`, after `lof_coprodIsoDirectSum_inv` (no new
  import): `ModuleCat.coprodIsoDirectSum_inv_comp_π`, `ModuleCat.finsum_ι_π_apply`; (b)
  `Mathlib/CategoryTheory/Limits/Shapes/ZeroMorphisms.lean`, section `SigmaPi`, after `Sigma.ι_π` (no new import):
  `CategoryTheory.Limits.Sigma.mapIso_hom_comp_π` (the `Pi.ι` form `Pi.ι ≫ (Pi.mapIso p).hom = (p b).hom ≫ Pi.ι` would
  follow by `to_dual`); (c) CFT_clean, not Mathlib, together with S64 (d) (next to `TateCohomology.tateSh`):
  `TateCohomology.tateCohomologyFintypeIso_hom_comp_isoGroupCohomology` and
  `TateCohomology.tateCohomologyCoindIsoOfInjective_hom_comp_isoGroupCohomology` — under Mathlib's comparison
  isomorphisms `Ĥⁿ ≅ Hⁿ` (`TateCohomology.isoGroupCohomology`, `n ≥ 1`) the in-repo Tate–Shapiro isomorphism along an
  injective homomorphism is `groupCohomology.coindIsoOfInjective`; their proofs consume CFT_clean's
  `TateCohomology.tateSh_hom_comp_iso` and `TateCohomology.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`.
- **Statement.** Verbatim from `GlobalClassFieldTheory/IdeleCohomology/SIdelesCohomology.lean` (proved, axiom-clean,
  0 warnings; there declared with `_root_.` inside `namespace IsGlobalField.IdeleGroup`, in a `noncomputable section`):
  ```lean
  @[reassoc]
  theorem CategoryTheory.Limits.Sigma.mapIso_hom_comp_π {C : Type*} [Category C]
      [HasZeroMorphisms C] {β : Type*} [DecidableEq β] {f g : β → C} [HasCoproductsOfShape β C]
      (p : ∀ b, f b ≅ g b) (b : β) :
      (Sigma.mapIso p).hom ≫ Sigma.π g b = Sigma.π f b ≫ (p b).hom
  theorem ModuleCat.coprodIsoDirectSum_inv_comp_π.{u, v, w} {R : Type u} [Ring R]
      {ι : Type v} [DecidableEq ι] (Z : ι → ModuleCat.{max v w} R) [HasCoproduct Z] (i : ι) :
      (ModuleCat.coprodIsoDirectSum Z).inv ≫ Sigma.π Z i =
        ModuleCat.ofHom (DirectSum.component R ι (fun i ↦ Z i) i)
  theorem ModuleCat.finsum_ι_π_apply.{u, v, w} {R : Type u} [Ring R] {ι : Type v}
      [DecidableEq ι] (Z : ι → ModuleCat.{max v w} R) [HasCoproduct Z] (x : ↑(∐ Z)) :
      ∑ᶠ i, (Sigma.ι Z i).hom ((Sigma.π Z i).hom x) = x
  ```
  Proofs: `Sigma.hom_ext` with `Sigma.ι_mapIso_hom` and `Sigma.ι_π_eq_id` / `Sigma.ι_π_of_ne` (first);
  `DirectSum.linearMap_ext` with `lof_coprodIsoDirectSum_inv`, `Sigma.ι_π` and `DirectSum.component.of` (second); the
  third from the second — the components of `x` are those of `d = (coprodIsoDirectSum Z).hom x`, supported on
  `d.support`, so `finsum_eq_sum_of_support_subset` and `DirectSum.sum_support_of`. The universe pattern and the
  `[HasCoproduct Z]` hypothesis are those of `ModuleCat.coprodIsoDirectSum`.
- **Not already in Mathlib.** At `6c9a0a07`, `Sigma.π` occurs only in its definition and the lemmas `Sigma.ι_π`,
  `Sigma.ι_π_of_ne`, `Sigma.ι_π_eq_id` (`CategoryTheory/Limits/Shapes/ZeroMorphisms.lean`) and in
  `CategoryTheory/Preadditive/LiftToFinset.lean` and `…/GrothendieckCategory/ModuleEmbedding/GabrielPopescu.lean`
  (`grep -rn "Sigma.π" Mathlib`); no lemma relates `Sigma.map` / `Sigma.mapIso` to `Sigma.π` (`Products.lean` has the
  product-side `Pi.mapIso_hom_π` and the coproduct-side `Sigma.ι_mapIso_hom` only), and
  `Algebra/Category/ModuleCat/Products.lean` mentions neither `Sigma.π` nor `finsum`. Under `import Mathlib`, `exact?`
  fails on the `coprodIsoDirectSum` and `Sigma.mapIso` statements and runs out of heartbeats (200000) on the `finsum`
  statement (worker probe `.lake/scratch/probe/gap.lean`, not committed).
- **Retires here.** Nothing sorried: the read-off of the pin `IsGlobalField.IdeleGroup.groupCohomologyTwoIso_hom_apply`
  (`c ↦ ∑ᶠ v, ι_v(c_v)`) from the components `groupCohomologyTwoIso_hom_comp_π`, and the passage of those components
  through the `Sigma.mapIso` of the comparison isomorphisms `Ĥ² ≅ H²` (`thm:idele-h2-local-brauer`, proved at
  gcft-178). (c) is in-repo vocabulary that travels with S64 (d).
- **Status.** proposed (→ **M63**). Reviewer re-run (gcft-178 review, 2026-11-24): the three statements verbatim from the committed module in `/tmp/gcft178-review/probe/S68b.lean` (over `Mathlib.Algebra.Category.ModuleCat.Products` alone) and `S68c.lean` (`Sigma.mapIso_hom_comp_π` over `Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms` alone) — 0 warnings, 3/3 `[propext, Classical.choice, Quot.sound]`; `exact?` under `import Mathlib` fails on the `Sigma.mapIso` and `coprodIsoDirectSum` statements (`probe/gap.out`); the greps hold at `6c9a0a07`. Naming nit for the PR: Mathlib's product-side twin is `Pi.mapIso_hom_π` (no `comp`), so `Sigma.mapIso_hom_π` may be preferred. Import-minimal `module` probes (worker, 2026-11-24, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`, the declarations verbatim in
  `@[expose] public section`): all three over `Mathlib.Algebra.Category.ModuleCat.Products` alone
  (`.lake/scratch/probe/S68b.lean`), and `Sigma.mapIso_hom_comp_π` over
  `Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms` alone (`.lake/scratch/probe/S68c.lean`), not committed — 0
  warnings, `#print axioms` `[propext, Classical.choice, Quot.sound]` for each.

### S70 — Artin–Schreier theory: a cyclic extension of degree `p = char K` is generated by a root of `X ^ p - X - a` *(filed by the gcft-239 worker, 2026-11-23, on `main` @ `c9e60e0` + gcft-239; the Lean docstring cites it)*
- **Target.** `Mathlib/FieldTheory/KummerExtension.lean`, next to `exists_root_adjoin_eq_top_of_isCyclic` (its module docstring:
  "TODO: treat the case where the characteristic `p` of the field divides `n` … For the Galois group part, this is Artin-Schreier
  theory"); the probe needs only `Mathlib.FieldTheory.Galois.Basic`.
- **Statement.**
  ```lean
  open IntermediateField in
  theorem exists_pow_sub_self_mem_range_adjoin_eq_top_of_isCyclic (K L : Type*) [Field K]
      [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]
      (p : ℕ) [Fact p.Prime] [CharP K p] (hL : Module.finrank K L = p) :
      ∃ γ : L, γ ^ p - γ ∈ Set.range (algebraMap K L) ∧ K⟮γ⟯ = ⊤
  ```
  Proof (in `GlobalClassFieldTheory/SecondInequality/ArtinSchreier.lean`, ~70 lines): for a generator `σ`, `N = σ - 1` is a `K`-linear
  endomorphism with `N ^ p = σ ^ p - 1 = 0` (`sub_pow_char` in `K[X]`, pushed through `Polynomial.aeval σ.toLinearMap`) and kernel `K`
  (`IsGalois.mem_bot_iff_fixed`); a `γ` with `N γ ≠ 0 = N (N γ)` exists, `δ = γ / N γ` has `σ δ = δ + 1`, so `δ ^ p - δ` is fixed and
  `K⟮δ⟯ ≠ ⊥` has degree dividing `p`.
- **Not already in Mathlib.** At `6c9a0a07`, `grep -rln "Artin-Schreier\|Artin–Schreier\|ArtinSchreier\|artinSchreier" Mathlib` finds only the TODO
  in `FieldTheory/KummerExtension.lean`; Mathlib's cyclic Kummer theory (`isCyclic_tfae`, `exists_root_adjoin_eq_top_of_isCyclic`) needs
  a primitive `n`-th root of unity, which a field of characteristic `p` never has for `n = p`. local-cft has the converse direction only
  (`isGalois_adjoin_simple_of_pow_sub_eq`, `irreducible_X_pow_sub_X_sub_C`, `LocalClassFieldTheory/Existence/ArtinSchreier.lean`).
- **Retires here.** Nothing sorried: it is the first step of `thm:second-inequality-artin-schreier`, whose theorem stays open (gcft-239
  `notes:`: the reciprocity law and a global duality for Artin–Schreier classes are missing). Prospective: the converse half of a Mathlib
  Artin–Schreier file (with local-cft's `irreducible_X_pow_sub_X_sub_C` and `isGalois_adjoin_simple_of_pow_sub_eq`, a local-cft → Mathlib
  migration candidate).
- **Status.** proposed. Import-minimal `module` probe (worker, 2026-11-23, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`, the theorem verbatim in `@[expose] public section` over
  `Mathlib.FieldTheory.Galois.Basic` alone; `.lake/scratch/probe/S70.lean`, not committed): 0 warnings, `#print axioms`
  `[propext, Classical.choice, Quot.sound]`.
  *Reviewer (gcft-239 review, 2026-11-24): probe re-run from the committed text (identical to the worker's probe file, 72 lines): 0 warnings,
  `[propext, Classical.choice, Quot.sound]`; kernel closure of the lemma 30 520 constants, Mathlib/Init/Batteries only (0 CFT_clean, 0 local-cft);
  `#count_heartbeats` 13 602; `#lint in` the module: all 15 linters pass. → `TechDebt.md` **M64**.*

### S71 — in an extension of degree one every unit is a norm; local norm groups are open *(filed by the gcft-229 worker, 2026-11-24, on `main` @ `c9e60e0` + gcft-229 as S70; **S71** since the worker's merge with `main` @ `71bffc3`, where gcft-239 had meanwhile taken S70 — the gcft-229 commit `481f3f4` says "S70" and means this section; the Lean docstrings cite the lemmas by name only)*
- **Target.** `Mathlib/RingTheory/Norm/Defs.lean`, next to `Algebra.norm_algebraMap` (no new import). Riding along,
  not Mathlib asks: local-cft's `LocalClassFieldTheory/Existence/NormSubgroup.lean`, next to
  `LocalField.continuous_units_map_norm` (and the converse half of the local existence theorem,
  `LocalField.exists_range_units_map_norm_le`), for `LocalField.norm_mem_integer_iff` and
  `LocalField.isOpen_range_units_map_norm` — dependency-change candidates (no proposal filed; nothing is sorried on
  them, as for S60's two `LocalField` lemmas); and `NumberField.InfinitePlace.isOpen_range_unitsMap_norm`, which can
  only move with its in-repo input `NumberField.InfinitePlace.IsRamified.mem_range_norm_iff` (`thm:arch-norm-index`).
- **Statement.** Verbatim from `GlobalClassFieldTheory/SecondInequality/Chevalley.lean` (proved, axiom-clean,
  0 warnings):
  ```lean
  theorem Algebra.range_unitsMap_norm_eq_top_of_finrank_eq_one {F E : Type*} [Field F] [Field E]
      [Algebra F E] (h : Module.finrank F E = 1) :
      (Units.map (Algebra.norm F : E →* F)).range = ⊤
  ```
  Proof: `x = N_{E/F}(x)` for `x ∈ Fˣ`, as `Algebra.norm_algebraMap` gives `x ^ finrank F E = x`. The local-cft
  candidates (`variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (L : Type) [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]`, then
  `[TopologicalSpace L] [IsNonarchimedeanLocalField L]` for the second):
  ```lean
  theorem LocalField.norm_mem_integer_iff (y : L) : Algebra.norm K y ∈ 𝒪[K] ↔ y ∈ 𝒪[L]
  theorem LocalField.isOpen_range_units_map_norm [IsGalois K L] :
      IsOpen ((Units.map (Algebra.norm K : L →* K)).range : Set Kˣ)
  ```
  The first from the uniqueness of the extended valuative relation (`LocalField.valuativeRel_eq_valuativeRelOfFinite`,
  `LocalField.vle_valuativeRelOfFinite_iff`); the second: `N(Lˣ)` has finite index (`LocalField.normResidueMulEquiv`),
  `N(Lˣ) ∩ 𝒪_Kˣ = N(𝒪_Lˣ)` (the first lemma) is compact (`LocalField.continuous_units_map_norm`,
  `Submonoid.units_isCompact`), hence a closed subgroup of finite index of `𝒪_Kˣ`, hence open
  (`Subgroup.isOpen_of_isClosed_of_finiteIndex`).
- **Not already in Mathlib.** At `6c9a0a07`, `RingTheory/Norm/Defs.lean` has `Algebra.norm_algebraMap` but nothing on
  the range of the norm, and `grep -rn "range_norm\|norm_surjective" Mathlib` finds no statement about the field norm;
  under `import Mathlib`, `exact?` fails on the statement and on its `Function.Surjective` form (worker probe
  `/tmp/gcft229/S71gap.lean`, not committed). local-cft at `06df5981` has neither the openness of norm groups (its
  `IsOpen` statements are the hypotheses of the local existence theorem and `isOpen_ker_artinSchreierChar`) nor the
  integrality criterion for norms.
- **Retires here.** Nothing sorried: the degree-one steps of `IsGlobalField.closure_frobenius_eq_top`
  (`thm:frobenius-generate`, proved at gcft-229: at the places outside `S`, which split completely in the cyclic
  subextension, every unit is a local norm) and of `NumberField.InfinitePlace.isOpen_range_unitsMap_norm` (at
  unramified infinite places); the two local-cft candidates are the finite-place half of
  `IsGlobalField.Place.isOpen_range_unitsMap_norm` (PR = move).
- **Status.** proposed. Import-minimal `module` probe (worker, 2026-11-24, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`, the declaration verbatim in
  `@[expose] public section` over `Mathlib.RingTheory.Norm.Defs` alone, `/tmp/gcft229/S71probe.lean`, not
  committed): 0 warnings, `#print axioms` `[propext, Classical.choice, Quot.sound]`.

  *Reviewer (gcft-229 review, 2026-11-24, on the merged tree `5290cb0`): probe re-run from the committed theorem text
  (`/tmp/review-229/probe/S71.lean`, the declaration verbatim in an `@[expose] public section` over `Mathlib.RingTheory.Norm.Defs` alone, the same
  flags): 0 warnings, `#print axioms` `[propext, Classical.choice, Quot.sound]`; the `exact?` gap re-run under `import Mathlib`
  (`/tmp/review-229/probe/S71gap.lean`: "`exact?` could not close the goal"); not-in-Mathlib grep re-run at `6c9a0a07`: `Units.map (Algebra.norm`
  occurs only in `Mathlib/FieldTheory/Finite/GaloisField.lean` (`FiniteField.unitsMap_norm_surjective`, finite fields — which also fixes the
  Mathlib spelling `unitsMap_norm` the in-repo names follow), `grep -rn "range_norm\b\|norm_surjective" Mathlib` finds nothing about the field
  norm's range; `#lint in GlobalClassFieldTheory.SecondInequality.Chevalley`: all 15 linters pass. → `TechDebt.md` **M65**. Two corrections to
  the **Target** line for the local-cft candidates: (a) `LocalField.isOpen_range_units_map_norm` cannot go next to `continuous_units_map_norm` in
  `LocalClassFieldTheory/Existence/NormSubgroup.lean` — its finite-index step is `normResidueMulEquiv`, which lives in `Reciprocity.lean`
  (importing `FormationModule`, `Existence.Kummer`, `Existence.ArtinSchreierSymbol` and CFT_clean's `FiniteReciprocity.Reciprocity`), and
  `NormSubgroup.lean` imports only `Foundations.Basic` + Mathlib; the home is `Reciprocity.lean` next to the other half of the existence
  theorem, `exists_range_units_map_norm_le`. The power-index route (`Kˣⁿ ≤ N(Lˣ)` + `finiteIndex_range_powMonoidHom`) would fit `NormSubgroup.lean`'s
  imports but only under `(n : K) ≠ 0`, i.e. not for `p ∣ [L : K]` in characteristic `p` — so it is not a replacement, at most a companion lemma.
  (b) `LocalField.norm_mem_integer_iff` belongs in `Foundations/Basic.lean` next to `vle_valuativeRelOfFinite_iff` /
  `valuativeRel_eq_valuativeRelOfFinite`, whose `subst` idiom (that of `continuous_units_map_norm`'s proof) it reuses verbatim. Nothing is sorried
  on either; no proposal filed (the gcft-342 S60 precedent); the first task that needs them beyond `thm:frobenius-generate` — `thm:norm-group-open`
  (gcft-319, `NumberField.IdeleClassGroup.isOpen_range_norm`) is the natural carrier — files the series.*

### S72 — inner automorphisms act trivially on `Hⁿ(G, A)`; the terms of the double coset formula as change of group maps followed by corestriction *(filed by the gcft-179 worker, 2026-11-24, on `main` @ `090a8f1` + gcft-179 as S70; S71 since the worker's merge of `main` @ `f515167`, where gcft-239 had meanwhile taken S70; **S72** since the reviewer's merge of `main` @ `e44a4ef` at the gcft-179 review, where gcft-229 had meanwhile taken S71 — the gcft-179 commit `e4f988e` and its first two merge commits say "S70", its later commits and the task file's `notes:` say "S71", and all mean this section; the Lean docstrings cite these lemmas by name only. Target CFT_clean, not Mathlib: a dependency-change CANDIDATE, so no Part IV M-number — the honest route when a task needs these beyond `thm:local-components-inf-res` is an `upstream/cft/` series, worker brief rule 8)*
- **Target.** CFT_clean, not Mathlib: (a) `CFT/RepresentationTheory/Homological/TateCohomology/ChangeCompat.lean`, after
  `TateCohomology.conj_top_eq_id` (no new import): `groupCohomology.isIso_map_subtype_of_eq_top` and
  `groupCohomology.map_conj_eq_id` — in CFT_clean's own vocabulary the latter is `TateCohomology.conjWhole A σ n = 𝟙 _`
  (`conjWhole` is `groupCohomology.map (MulAut.conj σ⁻¹) (conjWholeCoeff A σ) n`, in the same file; no lemma there says it
  is the identity); (b) the same file, after `TateCohomology.res_cor_eq_sum_dcTerm`: `TateCohomology.dcTerm_eq_map_comp_cor`.
- **Statement.** Verbatim from `GlobalClassFieldTheory/IdeleCohomology/SIdelesCohomology.lean` (proved, axiom-clean,
  0 warnings; there declared with `_root_.` inside `namespace IsGlobalField.IdeleGroup`):
  ```lean
  theorem groupCohomology.isIso_map_subtype_of_eq_top.{u} {k G : Type u} [CommRing k]
      [Group G] (A : Rep k G) {S : Subgroup G} (hS : S = ⊤) (n : ℕ) :
      IsIso (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) n)
  theorem groupCohomology.map_conj_eq_id.{u} {k G : Type u} [CommRing k] [Group G]
      (A : Rep k G) (σ : G) (φ : Rep.res (MulAut.conj σ).toMonoidHom A ⟶ A)
      (hφ : ∀ x, φ.hom x = A.ρ σ⁻¹ x) (n : ℕ) :
      groupCohomology.map (MulAut.conj σ).toMonoidHom φ n = 𝟙 _
  theorem TateCohomology.dcTerm_eq_map_comp_cor.{u} {k G : Type u} [CommRing k] [Group G]
      (U V : Subgroup G) (A : Rep k G) [Fintype (G ⧸ V)] (σ : G) (n : ℕ)
      (φ : (TateCohomology.Lsub U V σ).subgroupOf U →* V)
      (ψ : Rep.res φ (Rep.res V.subtype A) ⟶
        Rep.res ((TateCohomology.Lsub U V σ).subgroupOf U).subtype (Rep.res U.subtype A))
      (hφ : ∀ ℓ, (φ ℓ : G) = σ⁻¹ * ((ℓ : U) : G) * σ) (hψ : ∀ x, ψ.hom x = A.ρ σ x) :
      TateCohomology.dcTerm U V A σ n = groupCohomology.map φ ψ n ≫
        TateCohomology.cor (Rep.res U.subtype A) ((TateCohomology.Lsub U V σ).subgroupOf U) n
  ```
  Proofs: the first is Mathlib's `groupCohomology.mapIso` along `Subgroup.topEquiv.symm` after `subst`; the second is
  `TateCohomology.conj_top_eq_id A σ⁻¹ n` composed with the restriction to `⊤` (two `groupCohomology.map_comp`, a
  `map_congr` on `τ ↦ σ τ σ⁻¹`, and cancelling the isomorphism given by the first); the third unfolds `dcTerm` and
  `dcTransport`, turns the transport `eqToHom` into a change of group map (`TateCohomology.map_inclusion_eqToHom`),
  composes the three change of group maps (`groupCohomology.map_comp`) and compares with `map φ ψ` by `map_congr` (the
  coefficient maps are `a ↦ σ a`, the transports being identities).
- **Not already in CFT_clean / Mathlib.** At CFT_clean `79ff368`: `grep -rn "conjWhole" CFT` finds the definitions, their
  use in `conj_inf` and no statement that `conjWhole` is the identity; `grep -rn "dcTerm" CFT` finds the definition, its
  degree-0 base case, its δ-naturality lemmas, `res_cor_eq_sum_dcTerm` and the homology dual `dcTermHomology`
  (`ContCohomology/HomologyDoubleCoset*.lean`), but no description of a term as one change of group map; `grep -rn "map_conj_eq_id\|isIso_map_subtype_of_eq_top\|dcTerm_eq_map_comp_cor" CFT` finds nothing. Mathlib
  (`6c9a0a07`) has no conjugation on group cohomology (`grep -rn "MulAut.conj" Mathlib/RepresentationTheory/Homological/
  GroupCohomology` is empty).
- **Retires here.** Nothing sorried: the inner-automorphism step of `IsGlobalField.IdeleGroup.localComponent_smul` and the
  double-coset terms of `IsGlobalField.IdeleGroup.localComponent_cor` (`thm:local-components-inf-res`, proved at gcft-179).
  Prospective reuse: every "the local data do not depend on the chosen place over `v`" step (the global invariant map, the
  idèlic norm residue symbol), and any further use of `res_cor_eq_sum_dcTerm` (the `inv_cor` square of NSW (8.1.10),
  gcft-262).
- **Status.** proposed. Import-minimal `module` probe (worker, 2026-11-24, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`, the three theorems verbatim in
  `@[expose] public section` over `CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat` alone;
  `/tmp/s179/probe/S70probe.lean` (named for the first number), not committed): 0 warnings, `#print axioms` `[propext, Classical.choice, Quot.sound]`
  for each.

### S73 — a generating set of an elementary abelian `p`-group contains a basis *(filed by the gcft-231 worker, 2026-11-24, on `main` @ `e44a4ef` + gcft-231 as S72; **S73** since the worker's merge with `main` @ `6c7ff7e`, where gcft-179 had meanwhile taken S72 — the gcft-231 commit `9caa194` says "S72" and means this section; the Lean docstrings cite "upstream suggestion in `dashboard/upstream-suggestions.md`" without the number)*
- **Target.** Mathlib, next to `AddCommGroup.zmodModule` (`Mathlib/Algebra/Module/ZMod.lean`) or in `Mathlib/GroupTheory/`
  (with `Group.rank`); the statement needs only `Subgroup.closure`, the proof `Mathlib.FieldTheory.Finiteness`,
  `Mathlib.Algebra.Module.ZMod` and `Mathlib.Algebra.Field.ZMod`.
- **Statement.** Verbatim from `GlobalClassFieldTheory/SecondInequality/Chevalley.lean` (proved, axiom-clean, 0 warnings):
  ```lean
  theorem Subgroup.exists_finset_card_eq_closure_image_eq {G ι : Type*} [Group G]
      {H : Subgroup G} [IsMulCommutative H] {p n : ℕ} [hp : Fact p.Prime]
      (hpow : ∀ x ∈ H, x ^ p = 1) (hH : Nat.card H = p ^ n) {f : ι → G} {s : Set ι}
      (hs : Subgroup.closure (f '' s) = H) :
      ∃ t : Finset ι, ↑t ⊆ s ∧ t.card = n ∧ Subgroup.closure (f '' t) = H
  ```
  Proof (~55 lines): `Additive H` is a `ZMod p`-module (`AddCommGroup.zmodModule`) of dimension `n`
  (`Module.natCard_eq_pow_finrank`) spanned by the generators (`Subgroup.closure_induction`); a linearly independent spanning
  subset (`exists_linearIndependent`) has `n` elements (`finrank_span_set_eq_card`); preimages of distinct basis vectors are
  distinct; and a `ZMod p`-linear combination is a product of powers (`ZMod.natCast_zmod_val`, `Nat.cast_smul_eq_nsmul`,
  `Submodule.span_induction`). Implementation note: the module structure is introduced with `have`, not `let`: with a
  variable `p`, a transparent `let` instance makes `Top (Submodule (ZMod p) _)` "stuck" (the elaborator unfolds
  `AddCommGroup.zmodModule` into the `ZMod p` match).
- **Not already in Mathlib.** At `6c9a0a07`, under `import Mathlib`, `exact?` fails on the statement (worker probe
  `/tmp/scratch129/probe/S72gap.lean` (named for the pre-merge number), not committed). The nearest facts are the linear-algebra half `exists_linearIndependent`
  (no cardinality, no group-theoretic form) and `Group.rank` with `card_dvd_exponent_pow_rank`
  (`Mathlib/GroupTheory/Schreier.lean`: `#G ∣ exp(G) ^ rank G`, a bound, not a basis inside a given generating set); no
  "elementary abelian" API exists beyond `Mathlib/Algebra/Module/ZMod.lean`.
- **Retires here.** Nothing sorried: the last step of `IsGlobalField.exists_finset_closure_frobenius_eq_fixingSubgroup`
  (`thm:chevalley-places`, proved at gcft-231): the Frobenius elements of the places split in `L` generate `Gal(T/L) ≅ (ℤ/p)^{s-1}`,
  and `s - 1` of them, from distinct places, already do (`IsGlobalField.exists_chevalley_places`).
- **Status.** proposed. Import-minimal `module` probe (worker, 2026-11-24, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`, the declaration verbatim in `@[expose] public section`
  over `Mathlib.FieldTheory.Finiteness`, `Mathlib.Algebra.Module.ZMod` and `Mathlib.Algebra.Field.ZMod`,
  `/tmp/scratch129/probe/S72.lean`, named for the pre-merge number, not committed): 0 warnings, `#print axioms` `[propext, Classical.choice, Quot.sound]`.
- **Reviewer (gcft-231 review, 2026-11-24, on the reviewed HEAD `c1c1055` ⊇ `main` @ `6c7ff7e`).** → `TechDebt.md` **M66** (Part IV there ended at
  M65; S72 is gcft-179's CFT_clean candidate without an M-number — no collision). Probe re-run from the COMMITTED theorem text (the declaration
  extracted from `Chevalley.lean`, `_root_.` dropped, in an `@[expose] public section` over `Mathlib.FieldTheory.Finiteness`,
  `Mathlib.Algebra.Module.ZMod` and `Mathlib.Algebra.Field.ZMod` alone, `lake env lean -DmaxSynthPendingDepth=3 -Dweak.linter.mathlibStandardSet=true
  -DrelaxedAutoImplicit=false`, `/tmp/review-231/probe/S73.lean`, not committed): 0 warnings, `#print axioms` `[propext, Classical.choice,
  Quot.sound]`. Not-in-Mathlib grep re-run at `6c9a0a07` (`grep -rn "elementary abelian\|exists_finset_card_eq_closure\|closure_image_eq"
  Mathlib`): the only hit is `ZModModule.exists_submodule_subset_card_le` (`Mathlib/Algebra/Module/ZMod.lean`: a submodule of cardinality between
  `k` and `p k` inside a given one, via `Sylow.exists_subgroup_le_card_le`) — a cardinality bound, not a basis inside a given generating set; the
  target file is therefore confirmed as `Algebra/Module/ZMod.lean`, after that lemma. `#lint in GlobalClassFieldTheory.SecondInequality.Chevalley`:
  the lemma passes all 15 linters (the module's one `unusedArguments` finding is the pinned `IsGlobalField.exists_chevalley_places`). Statement
  unchanged since the worker's filing; `Type*` universes, implicit `H`, `f`, `s` as a Mathlib statement would have them.

### S74 — fibrewise products / sums of a finitely supported function *(filed by the gcft-262 worker, 2026-11-24, on `main` @ `df6d01a` + gcft-262 as S73; **S74** since the reviewer's sync merge of `main` @ `49f7eba` at the gcft-262 review, where gcft-231's review had meanwhile taken S73 / M66; the gcft-262 commits, the task file's `notes:` and the module docstring of `InvariantMap/SumLocal.lean` say "S73" and mean this section, the declaration docstrings cite the lemmas by name only)*
- **Target.** `Mathlib/Algebra/BigOperators/Finprod.lean`, next to `finprod_mem_finset_product'` (whose proof already
  goes through `Finset.prod_fiberwise_of_maps_to` and `Finset.mulSupport_of_fiberwise_prod_subset_image`, the two
  `Finset` inputs here); no new import.
- **Statement.** Verbatim from `GlobalClassFieldTheory/InvariantMap/SumLocal.lean` (proved, axiom-clean, 0 warnings;
  there declared as `_root_.finprod_fiberwise` inside `namespace IsGlobalField.IdeleGroup`, the additive form generated
  by `@[to_additive]`):
  ```lean
  @[to_additive]
  theorem finprod_fiberwise {α β M : Type*} [CommMonoid M] (g : α → β) {f : α → M}
      (hf : Function.HasFiniteMulSupport f) :
      ∏ᶠ (b : β) (a : α) (_ : g a = b), f a = ∏ᶠ a, f a
  -- finsum_fiberwise {α β M : Type*} [AddCommMonoid M] (g : α → β) {f : α → M}
  --     (hf : Function.HasFiniteSupport f) : ∑ᶠ (b : β) (a : α) (_ : g a = b), f a = ∑ᶠ a, f a
  ```
  Proof (8 lines): on the finset `s` of the support, each fibre product is `∏ a ∈ s with g a = b, f a`
  (`finprod_cond_eq_prod_of_cond_iff`), nontrivial only for `b ∈ s.image g`
  (`Finset.mulSupport_of_fiberwise_prod_subset_image`, `finprod_eq_prod_of_mulSupport_subset`), and
  `Finset.prod_fiberwise_of_maps_to` with `finprod_eq_prod` closes it. The direction (fibrewise side on the left)
  follows `Finset.prod_fiberwise` / `Finset.prod_fiberwise_of_maps_to`.
- **Not already in Mathlib.** At `6c9a0a07`, `grep -rn "fiberwise" Mathlib/Algebra/BigOperators/Finprod.lean` finds
  only the auxiliary `Finset.mulSupport_of_fiberwise_prod_subset_image` and its use inside
  `finprod_mem_finset_product'`; `grep -rn "finprod_fiberwise\|finsum_fiberwise" .lake/packages` (Mathlib, CFT_clean,
  local-cft) finds nothing. The nearest statements are the `Set`-indexed `finprod_mem_biUnion` / `finprod_mem_iUnion`
  (pairwise disjoint finite families) and `finprod_curry` (products over `α × β`), neither of which states the
  fibrewise regrouping along a map with a finitely supported integrand. Under `import Mathlib`, `exact?` fails on both
  the multiplicative and the additive statement (worker probe `/tmp/gcft262/gap.lean`, not committed: "`exact?` could
  not close the goal" twice).
- **Retires here.** Nothing sorried: the regrouping steps of `thm:sum-local-inv-inf-res` (gcft-262) —
  `∑_{v'} [K'_{v'} : K_v] inv_v(c_v) = ∑_v (∑_{v' ∣ v} [K'_{v'} : K_v]) inv_v(c_v)` in
  `IsGlobalField.IdeleGroup.inv_res` and `∑_v ∑_{v' ∣ v} inv_{v'}(c_{v'}) = ∑_{v'} inv_{v'}(c_{v'})` in
  `IsGlobalField.IdeleGroup.inv_cor`. Prospective: every "group the places of `L` by their restriction to `K`" step of
  a `finsum` over places (the local degree formula `IsGlobalField.Place.sum_localDegree_eq_of_isScalarTower` regroups
  by hand through `Finset.sum_fiberwise_of_maps_to`, the idèlic norm, the product formula in towers).
- **Status.** proposed. Import-minimal `module` probe (worker, 2026-11-24, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`, the declaration verbatim — docstrings,
  `@[to_additive]` and the `_root_.` name inside `namespace IsGlobalField.IdeleGroup` — in `@[expose] public section`
  over `Mathlib.Algebra.BigOperators.Finprod` alone; `/tmp/gcft262/S73probe.lean`, not committed): 0 warnings,
  `#print axioms` `[propext, Classical.choice, Quot.sound]` for both `finprod_fiberwise` and `finsum_fiberwise`;
  `#lint in GlobalClassFieldTheory.InvariantMap.SumLocal`: all 15 linters pass.
- **Reviewer (gcft-262 review, 2026-11-24).** Re-probed from the committed text: the declaration verbatim (docstrings, `@[to_additive]`, the `_root_.` name
  inside `namespace IsGlobalField.IdeleGroup`) in an `@[expose] public section` over `Mathlib.Algebra.BigOperators.Finprod` alone, `lake env lean
  -DmaxSynthPendingDepth=3 -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false` (`/tmp/review-262/S73probe.lean`): 0 warnings, `#print axioms`
  `[propext, Classical.choice, Quot.sound]` for both `finprod_fiberwise` and `finsum_fiberwise`; `exact?` under `import Mathlib` fails on both forms
  (`/tmp/review-262/gap.lean`, "`exact?` could not close the goal" twice); `grep -rn fiberwise Mathlib/Algebra/BigOperators/Finprod.lean` at `6c9a0a07`: only
  `Finset.mulSupport_of_fiberwise_prod_subset_image` (l. 1271) and its use in `finprod_mem_finset_product'` (l. 1297); `grep -rln "finprod_fiberwise\|finsum_fiberwise"
  .lake/packages`: nothing in Mathlib, CFT_clean or local-cft; `#lint in GlobalClassFieldTheory.InvariantMap.SumLocal`: 0 errors in 10 declarations, 15 linters.
  Numbered **M67** in `TechDebt.md` Part IV (M66 on the branch, after `main` @ `6c7ff7e`'s M65; **M67** since the sync merge of `main` @ `49f7eba`, where gcft-231's review had taken M66). Prospective in-repo consumer noted for the next touch of `Galois/PlacesOver.lean`:
  gcft-145's `IsGlobalField.Place.sum_localDegree_eq_of_isScalarTower` regroups by hand through `Finset.sum_fiberwise_of_maps_to`.

### S75 — adèles with bounded poles, the adelic vanishing of `H¹` and its index formula; the local Artin–Schreier lemmas of gcft-239 session 2 riding along *(filed by the REVIEWER at the gcft-239 second review, 2026-11-24, on the merged tree `57fdfb6` ⊇ `main` @ `f97849e`; the gcft-239 session-2 commits `c069f51` / `e43fd30` record the local-cft dependency-change candidates in the declaration docstrings and the task `notes:` Q10–Q11 but add no row here; the Lean docstrings cite the lemmas by name only)*
- **Target.** Mathlib: `Mathlib/NumberTheory/NumberField/AdeleRing.lean` (next to `NumberField.AdeleRing` and its principal subgroup), or the
  future home of a uniform `IsGlobalField` adèle ring; it depends on the cocompactness of `K` in `𝔸_K` (**S6**, `thm:adele-discrete-cocompact`,
  `IsGlobalField.AdeleRing.compactSpace_quotient`), so it travels after S6. local-cft (candidates, NOT Mathlib asks — no M-number for those, the
  S72 precedent): `Existence/ArtinSchreier.lean` for `LocalField.isUnramified_of_pow_sub_eq`, `Existence/ArtinSchreierSymbol.lean` for the three
  duality lemmas, `Existence/ArtinSchreierCounting.lean` for the three `poleSubgroup` bookkeeping lemmas, `Reciprocity.lean` for
  `killsLayerNorms_localReciprocityMap` and for (U).
- **Statement.** Verbatim from `GlobalClassFieldTheory/SecondInequality/ArtinSchreier.lean` (all proved, axiom-clean, 0 warnings, `#lint` clean):
  ```lean
  def AdeleRing.poleSubgroup (n : FinitePlace K → ℕ) : AddSubgroup (AdeleRing K) where
    carrier := {a | ∀ v : FinitePlace K, a (Sum.inl v) ∈ LocalField.poleSubgroup v.completion (n v)}
    …
  theorem AdeleRing.isOpen_poleSubgroup (n : FinitePlace K → ℕ) : IsOpen (poleSubgroup K n : Set (AdeleRing K))
  theorem AdeleRing.exists_mem_poleSubgroup (a : AdeleRing K) :
      ∃ n : FinitePlace K → ℕ, {v | n v ≠ 0}.Finite ∧ a ∈ poleSubgroup K n
  theorem AdeleRing.exists_sup_poleSubgroup_eq_top :
      ∃ n₀ : FinitePlace K → ℕ, {v | n₀ v ≠ 0}.Finite ∧ ∀ n, n₀ ≤ n →
        (algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔ poleSubgroup K n = ⊤
  theorem AdeleRing.relIndex_comap_poleSubgroup {n n' : FinitePlace K → ℕ} (h : n ≤ n')
      (hn : (algebraMap K (AdeleRing K)).range.toAddSubgroup ⊔ poleSubgroup K n = ⊤) :
      ((poleSubgroup K n).comap (algebraMap K (AdeleRing K)).toAddMonoidHom).relIndex
          ((poleSubgroup K n').comap (algebraMap K (AdeleRing K)).toAddMonoidHom) =
        (poleSubgroup K n).relIndex (poleSubgroup K n')
  ```
  (`𝔸(0)` is the integral adèles, `coe_poleSubgroup_zero`; `mem_poleSubgroup`, `poleSubgroup_mono` are the bookkeeping.) In Mathlib's vocabulary
  the local condition is `Valued.v (a v) ≤ Valued.v π ^ (-(n v : ℤ))` on `v.adicCompletion K`, i.e. `Valuation.leAddSubgroup` at `γ = v(π)^{-n(v)}`
  (`Mathlib/RingTheory/Valuation/Integers.lean` l. 323 ff.). Proofs: `𝔸(n) ⊇ 𝔸(0)`, open by `RestrictedProduct.isOpen_forall_mem`; the image of the
  open `𝔸(0)` in the compact `𝔸_K/K` has finite index (`AddSubgroup.quotient_finite_of_isOpen`), so finitely many representatives of
  `𝔸_K/(K + 𝔸(0))` lie in some `𝔸(n₀)`; the index formula is the modular law `𝔸(n') = 𝔸(n) ⊔ (K ⊓ 𝔸(n'))` (`sup_inf_assoc_of_le`) through
  `AddSubgroup.relIndex_comap` / `relIndex_sup_right`.
  The local-cft candidates, by name: `LocalField.isUnramified_of_pow_sub_eq` (an Artin–Schreier extension `K⟮α⟯` of a nonarchimedean local field
  of characteristic `p` with `α ^ p - α = b`, `v(b) ≤ 1`, is unramified), `LocalField.killsLayerNorms_localReciprocityMap`,
  `LocalField.higherUnitGroup_sup_le_ker_artinSchreierSymbol` (`U^{(k+1)} Kˣᵖ ≤ ker [a, ·)` for `a ∈ 𝓂^{-k}`),
  `LocalField.index_higherUnitGroup_sup_eq_relIndex_and_exists_eq` (`[Kˣ : U^{(k+1)} Kˣᵖ] = [𝓂^{-k} : 𝓂^{-k} ∩ ℘(K)]` and every character of
  `Kˣ / U^{(k+1)} Kˣᵖ` to `ℤ/p` is a symbol `[a, ·)`, `a ∈ 𝓂^{-k}`), `LocalField.mem_higherUnitGroup_sup_iff` (`U^{(k+1)} Kˣᵖ` is the orthogonal of
  `𝓂^{-k}`), `LocalField.poleSubgroup_mono`, `LocalField.mem_poleSubgroup_zero_iff`, `LocalField.exists_mem_poleSubgroup`. **Shape for the series:**
  the three duality lemmas use of `localReciprocityMap` only `KillsLayerNorms` and `DenseRange` — state them for an arbitrary
  `r : Kˣ →* profiniteAbelianization Gal(Kˢᵉᵖ/K)` with `(hr : KillsLayerNorms r) (hrd : DenseRange r)` (local-cft's own shape in
  `containsNormSubgroup_of_index_eq_charP_of_denseRange`, whose `hkill` / `Ψ` block they currently reproduce and should FACTOR), and specialise to
  `localReciprocityMap` in one-liners; this also keeps CFT_clean's profinite-reciprocity closure out of the generic statements (gcft-239 second
  review, **Inherited**).
  **(U), the dependency CHANGE the node needs (N1):** `artinSchreierSymbol p (localReciprocityMap K) c x = ofAdd (addVal x • Tr_{κ_K/𝔽_p}(c̄))` for
  `c ∈ 𝒪_K` — the profinite `localReciprocityMap` read on a finite layer is `normResidueMulEquiv`, then `normResidueMulEquiv_unramified`
  (Frobenius acts on an unramified Artin–Schreier root `β`, `β^p − β = c`, by `β ↦ β + Tr(c̄)`). ~300–600 lines in `Reciprocity.lean`.
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rln "RiemannRoch\|Riemann–Roch\|Riemann-Roch" Mathlib/` — nothing; `grep -rn "poleSubgroup\|bounded
  poles" Mathlib/` — nothing (the local building block `Valuation.leAddSubgroup` exists, `Mathlib/RingTheory/Valuation/Integers.lean`);
  `Mathlib/NumberTheory/NumberField/AdeleRing.lean` has no compactness of `𝔸_K/K`, no discreteness of `K` (S6) and no bounded-pole subgroup. For
  local-cft at `06df5981`: `grep -n localReciprocityMap LocalClassFieldTheory/Reciprocity.lean` gives `_apply`, `denseRange_`, `_eq_one_iff`,
  `abelianizedProj_…_eq_one_iff`, `_injective` — no statement with `frobenius` or `normResidueMulEquiv`; `index_higherUnitGroup_sup_le` states only
  `≤` and finiteness; no `isUnramified_of_pow_sub_eq` (its Kummer twin `isUnramified_iff_of_pow_eq_of_adjoin_eq_top` is PR #2's); `poleSubgroup`
  has `poleSubgroup_le_succ` only.
- **Retires here.** Nothing sorried: Steps 1 and 4 (a), (b) of `thm:second-inequality-artin-schreier` (gcft-239 session 2). (U) is the one input of
  the node's route (Steps 3–5) outside the stack; until it lands the main theorem stays an honest anchored `sorry` with the `notes:` pointer
  (N1–N7). Prospective consumers of the adelic part: the FF genus / constant-field / degree nodes (`Foundations/FunctionFieldGenus.lean`,
  gcft-342 / 343), every "finitely many classes of bounded poles" argument. PR = move, after S6 (Mathlib); one `upstream/local-cft/` series with
  local-cft's own bookkeeping for the candidates + (U) (worker brief rule 8).
- **Status.** proposed. Reviewer's probes on the reviewed HEAD `fee68b0` and the merged tree `57fdfb6` (`/tmp/gcft239-review2/axioms.out`,
  `lint.out`): all 19 declarations `[propext, Classical.choice, Quot.sound]`; `#lint in GlobalClassFieldTheory.SecondInequality.ArtinSchreier`
  "Found 0 errors in 21 declarations … 15 linters"; 0 own-module warnings (gate). No import-minimal probe for the adelic part (it needs the
  repo's `IsGlobalField` adèle ring and S6; a Mathlib PR waits for those).
  *Addendum (gcft-239 worker, session 8, 2026-11-25):* (U) needed no dependency change after all — it was proved in-repo at
  sessions 3–4 (`LocalField.artinSchreierSymbol_localReciprocityMap_of_valuation_le_one`, module
  `SecondInequality/ArtinSchreierSymbol.lean`; a local-cft / CFT_clean dependency-change CANDIDATE like the rest, not a blocker),
  and the main theorem `IsGlobalField.IdeleClassGroup.index_norm_le_of_isCyclic_charP` is proved (session 6), so the "until it
  lands" clause of **Retires here** is moot; the adelic part grew by the count of Step 4 (c), (d), recorded with S77.
  *Addendum (reviewer, gcft-239 THIRD review, 2026-11-25):* the worker's addendum accepted — (U) is a TRANSPORT of CFT_clean's public
  `finiteRec` along local-cft's public layer bridge, not a dependency change (TechDebt.md Part II, the gcft-239 third-review note; Part III, the
  entry's **Inherited** for the 96 CFT_clean marker sites it reaches). So that the sentence "recorded in `dashboard/upstream-suggestions.md`" of
  `ArtinSchreierSymbol.lean`'s module docstring is true, the dependency-change CANDIDATES of that module and of `ArtinSchreierNorm.lean` by name
  (all proved here, axiom-clean, nothing sorried on them; no M-number — the S72 precedent): **CFT_clean** (target `FiniteReciprocity/Reciprocity.lean`
  after `finiteRec_ker`, and `ClassFormations/ReciprocityRecNaturality.lean` after `rec_naturality_square`): `ClassFieldTheory.finiteRec_eq_of_H2π_eq`
  (`finiteRec` depends only on the class of the fundamental cocycle), `ClassFieldTheory.map_finiteRec_H0Iso_inv_of_compatiblePair` and
  `ClassFieldTheory.map_recLayerHom_of_compatiblePair` (the pointwise, `H⁰`-level forms of `rec_naturality_square` for a compatible pair carrying one
  fundamental class to the other), `ClassFieldTheory.recLayerHom_apply` (unfolding), `TateCohomology.groupCohomologyIsoOfCompatiblePair_asIso_hom_H0Iso_inv`
  (target `TateCohomology/CohomologyGroupIso.lean`). **local-cft** (target `Foundations/Layers.lean` / `Compatibility.lean` for the bridge
  bookkeeping, `Reciprocity.lean` after `normResidueMulEquiv_unramified` for the identification and (U), `Existence/ArtinSchreierSymbol.lean` for
  (N)): `SeparableClosure.galoisRestrictHom_comp_layerMulEquiv_top`, `galoisUnitsMap_comp_map_layerCoeffUnitsHom_top`, `layerCohH2UnitsIso_inv`,
  `layerCohH2UnitsIso_wholeGroupLayerIso_map`; `LocalField.coe_inv_galoisUnitsMap_of_finrank_eq_one`, `coe_inv_galoisUnitsMap_top`,
  `coe_inv_fundamentalClass`, `map_fundamentalClass_eq_fundamentalClassLayer` (the bridge carries `u_{F_U/K}` to the layer fundamental class),
  `normResidueMulEquiv_mk_eq_finiteRec`, `abelianizedProj_localReciprocityMap_eq_recLayerHom`, `map_abelianizedProj_localReciprocityMap` (the
  identification), `frobenius_apply_of_pow_sub_eq`, `normalAutEquivQuotient_mk_eq_frobenius_zpow`,
  `artinSchreierSymbol_localReciprocityMap_of_valuation_le_one` ((U)); `artinSchreierSymbol_apply_norm_eq_one_of_pow_sub_eq`,
  `artinSchreierSymbol_apply_norm_eq_one_of_apply_eq_one`, `addVal_norm`, `trace_algebraMap_residueField`, `artinSchreierSymbol_norm_eq_of_apply_eq`,
  `artinSchreierSymbol_norm_of_not_dvd_inertiaDeg`, `valuation_lt_one_of_addVal_pos`, `artinSchreierSymbol_inv_one_add_mul`, `valuation_trace_le_one`,
  `exists_norm_one_add_mul_eq_add_trace_mul`, `residue_trace_of_isUnramified`, `artinSchreierSymbol_norm_of_isUnramified`,
  `valuativeExtension_of_isScalarTower`, `splits_X_pow_card_pow_inertiaDeg_sub_X`, `artinSchreierSymbol_norm` ((N)); plus the two generic lemmas
  `MonoidHom.exists_toAdd_apply_eq_mul_of_ker_le` / `MonoidHom.eq_of_ker_le_of_apply_eq` (characters to `ℤ/p` with nested kernels are proportional —
  Mathlib-shaped, to travel with S77 / M70) and `pow_char_pow_eq_add_sum_of_pow_sub_eq` (`β^{p^n} = β + Σ_{i<n} c^{p^i}` for `℘(β) = c` —
  Mathlib-shaped, `FieldTheory/ArtinSchreier` with S70 / M64). The honest route for the local-cft candidates is ONE `upstream/local-cft/` series
  (with S75's / S76's / S77's) and for the five CFT_clean ones an `upstream/cft/` series, each with the dependency's own bookkeeping, filed by the
  first task needing them in the dependency's vocabulary (worker brief rule 8); the natural carrier is `thm:existence-artin-schreier`.

### S76 — the trace of a root; `℘(L) ∩ K` for Artin–Schreier extensions *(filed by the gcft-239 worker, session 5, 2026-11-24, on the branch merged with `main` @ `a66c944`)*

- **Target.** `Mathlib/RingTheory/Trace/Basic.lean` for the trace lemma (next to `trace_eq_finrank_mul_minpoly_nextCoeff`);
  `Mathlib/FieldTheory/KummerExtension.lean` (whose module docstring lists Artin–Schreier theory as a TODO) or a new
  `FieldTheory/ArtinSchreier.lean` together with S70's `exists_pow_sub_self_mem_range_adjoin_eq_top_of_isCyclic`.
- **Statement.** `Algebra.trace_eq_neg_finrank_mul_nextCoeff_of_aeval_eq_zero {F L} [Field F] [Field L] [Algebra F L]
  [FiniteDimensional F L] {Q : F[X]} (hQ : Q.Monic) (hirr : Irreducible Q) {β : L} (hβ : aeval β Q = 0) :
  trace F L β = -(finrank F⟮β⟯ L * Q.nextCoeff) ∧ Q.natDegree * finrank F⟮β⟯ L = finrank F L`;
  `exists_eq_mul_add_pow_sub_of_pow_sub_eq (K L) [IsGalois K L] [IsCyclic Gal(L/K)] (p) [CharP K p] (hγ : γ ^ p - γ = algebraMap K L a)
  (hgen : K⟮γ⟯ = ⊤) (he : e ^ p - e = algebraMap K L b) : ∃ (c : ZMod p) (f : K), b = castHom c * a + (f ^ p - f)`.
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rln "ArtinSchreier\|artinSchreier" Mathlib/` — nothing; the trace lemmas of
  `RingTheory/Trace/Basic.lean` are stated for `minpoly` (`trace_eq_finrank_mul_minpoly_nextCoeff`, `trace_adjoinSimpleGen`), the form for a given
  monic irreducible `Q` with `aeval β Q = 0` (one `minpoly.eq_of_irreducible_of_monic` away) and the tower identity are not stated.
- **Retires here.** Nothing sorried: the root computation in the Artin–Schreier reciprocity law
  (`IsGlobalField.FinitePlace.exists_artinSchreierSymbol_eq_neg_mul_of_mem`) and Step 5 of `thm:second-inequality-artin-schreier` (the
  annihilator of the norms). The local-cft candidates (listed in the index row) would go with S75's into one `upstream/local-cft/` series.
- **Status.** proposed (→ `TechDebt.md` **M69**, numbered at the gcft-239 THIRD review, 2026-11-25). *Reviewer (gcft-239 third review):* both statements re-read against the committed text (`ArtinSchreierReciprocity.lean` l. 642, `ArtinSchreier.lean` l. 179), `#print axioms` `[propext, Classical.choice, Quot.sound]` (`/tmp/gcft239-probe/Probe.lean` for the main theorem and the chain; the dag check's `--lean` pass for every `\lean{}` name of the node), the greps re-run at `6c9a0a07` (`ArtinSchreier|artinSchreier` in `Mathlib/`: nothing; `trace_eq_finrank_mul_minpoly_nextCoeff` at `RingTheory/Trace/Basic.lean` l. 137 is the `minpoly` form only).

### S77 — characters to `𝔽_p` modulo `p`-th powers, a counting criterion for surjectivity onto a character group, the `p`-basis of a global function field *(filed by the gcft-239 worker, session 8, 2026-11-25, on the branch ⊇ `main` @ `a66c944`; the Lean docstrings cite the lemmas by name only)*

- **Target.** `Mathlib/GroupTheory/FiniteAbelian/Duality.lean` for the two group lemmas (next to
  `CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity`, which separates points for FINITE groups only;
  `AddMonoidHom.surjective_of_ker_le_of_card_le` would travel with local-cft's
  `CommGroup.card_monoidHom_multiplicative_zmod_le`, its one input); `Mathlib/NumberTheory/FunctionField.lean` for the
  `p`-basis (as `FunctionField.exists_eq_sum_pow_mul_pow` for `FunctionField Fq K`, or for any field finitely generated of
  transcendence degree one over a perfect field of characteristic `p`). Riding along, not Mathlib asks: the adelic count
  of Step 4 (c), (d) — `IsGlobalField.AdeleRing.isCompact_poleSubgroup`, `finite_comap_poleSubgroup`,
  `relIndex_poleSubgroup_eq_prod` (with `exists_apply_inl_eq_ite`), `artinSchreierRange_inf_comap_poleSubgroup`,
  `relIndex_artinSchreierRange_comap_poleSubgroup` — travels with S75 (after S6); local-cft dependency-change candidates
  (into the one `upstream/local-cft/` series of S75/S76): `LocalField.mem_range_norm_of_artinSchreierSymbol_eq_one` (the
  kernel of a nontrivial Artin–Schreier symbol `[a, ·)` is the norm group of `F(℘⁻¹ a)`, the Artin–Schreier twin of the
  Kummer criterion), `LocalField.higherUnitGroup_antitone`, `LocalField.isCompact_poleSubgroup`,
  `LocalField.mem_poleSubgroup_of_pow_sub_mem`, `LocalField.relIndex_artinSchreierRange_eq_mul_relIndex`,
  `LocalField.natCard_ker_artinSchreierHom_comp_subtype`, `LocalField.eq_of_valuation_pow_mul_pow_eq`,
  `LocalField.valuation_pow_mul_pow_le_valuation_sum`.
- **Statement.** Verbatim from `GlobalClassFieldTheory/SecondInequality/ArtinSchreierSymbol.lean` and
  `ArtinSchreierUnits.lean` (proved, axiom-clean):
  ```lean
  theorem Subgroup.exists_monoidHom_zmod_ne_one_of_notMem {G : Type*} [CommGroup G] {p : ℕ}
      [Fact p.Prime] {H : Subgroup G} (hH : ∀ g : G, g ^ p ∈ H) {x : G} (hx : x ∉ H) :
      ∃ χ : G →* Multiplicative (ZMod p), H ≤ χ.ker ∧ χ x ≠ 1
  theorem AddMonoidHom.surjective_of_ker_le_of_card_le {V Q : Type*} [AddCommGroup V]
      [Group Q] [Finite Q] (hQ : ∀ a b : Q, a * b = b * a) {p : ℕ} [NeZero p]
      (Ψ : V →+ Additive (Q →* Multiplicative (ZMod p))) {A : AddSubgroup V} (hker : Ψ.ker ≤ A)
      (hcard : Nat.card Q ≤ A.index) : Function.Surjective Ψ
  theorem IsGlobalField.exists_eq_sum_pow_mul_pow [IsGlobalField K] (p : ℕ) [Fact p.Prime]
      [CharP K p] {t : K} (ht : ∀ y : K, y ^ p ≠ t) (z : K) :
      ∃ c : ℕ → K, z = ∑ i ∈ Finset.range p, c i ^ p * t ^ i
  ```
  (`Q` is a `Group` with a commutativity hypothesis so that the lemma applies to quotient groups without unifying
  instances through their `CommGroup` structure; a Mathlib version would take `[CommGroup Q]`.) Proofs: `G ⧸ H` is an
  `𝔽_p`-vector space (`AddCommGroup.zmodModule`) whose dual separates points (`Module.forall_dual_apply_eq_zero_iff`);
  `#Hom(Q, 𝔽_p) ≤ #Q ≤ [V : A] ≤ [V : ker Ψ] = #range Ψ`; for the `p`-basis, with `x` a separating transcendental
  (`K / 𝔽_p(x)` finite separable), `K / Kᵖ(x)` is separable and purely inseparable, so `K = Kᵖ(x)` has degree at most `p`
  over `Kᵖ`, and `Xᵖ - tᵖ` is irreducible over `Kᵖ`, so `K = Kᵖ(t)` with the power basis `1, t, …, tᵖ⁻¹`.
- **Not already in Mathlib.** At `6c9a0a07`: `CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity`
  (`GroupTheory/FiniteAbelian/Duality.lean`) and `ZMod.exists_monoidHom_apply_ne_one`
  (`RingTheory/RootsOfUnity/PrimitiveRoots.lean`) separate points by characters of FINITE groups only — in the use here
  `G ⧸ H = J_K ⧸ Kˣ N_{L/K} J_L`, whose finiteness is what is being bounded; `grep -rn "surjective_of_ker_le\|card_monoidHom"
  Mathlib/` gives only the ring-theoretic `map_of_surjective_of_ker_le` and `card_monoidHom_of_hasEnoughRootsOfUnity` (an
  equality into `Mˣ` under `HasEnoughRootsOfUnity`); `grep -rn "pBasis\|p-basis" Mathlib/` — nothing, and
  `FieldTheory/SeparablyGenerated.lean` treats separably generated extensions, not `[K : Kᵖ]`.
- **Retires here.** Nothing sorried: Step 5 of `thm:second-inequality-artin-schreier` — the separation of points in the
  assembly `IsGlobalField.IdeleClassGroup.index_norm_le_of_isCyclic_charP` and in the local duality
  `LocalField.mem_higherUnitGroup_sup_iff`, the counting in `LocalField.index_higherUnitGroup_sup_eq_relIndex_and_exists_eq`
  and in the global duality `IsGlobalField.IdeleGroup.exists_artinSchreierSymbol_eq` (each formerly carried its own copy),
  the `p`-basis in (Δ), `IsGlobalField.FinitePlace.exists_pow_eq_of_forall_mem_higherUnitGroup_sup`.
- **Status.** proposed (proved axiom-clean in-repo, 0 warnings; no import-minimal probe yet — the `p`-basis needs the
  repo's `IsGlobalField` and the separating transcendental of S21/S39); → `TechDebt.md` **M70**, numbered at the gcft-239 THIRD review, 2026-11-25). *Reviewer (gcft-239 third review):* the three statements re-read against the committed text, `#lint only unusedArguments docBlame unusedHavesSuffices` 0 findings in all six modules (`/tmp/gcft239-probe/Lint.lean`), the greps re-run at `6c9a0a07` (`exists_apply_ne_one_of_hasEnoughRootsOfUnity` is `MulChar.`/`CommGroup.`-for-finite-groups only; `surjective_of_ker_le` only the ring-theoretic `map_of_surjective_of_ker_le`; `pBasis|p-basis` only substring false positives).

### S78 — the exactness of `Ĥ⁻¹(G, C) → Ĥ⁰(G, A) → Ĥ⁰(G, B)` at `Ĥ⁰(G, A)`, on elements *(filed by the gcft-281 worker, 2026-11-25, on `main` @ `ea21adf` + gcft-281; the Lean docstrings cite the lemmas by name only. Target CFT_clean, not Mathlib: a dependency-change CANDIDATE, so no Part IV M-number — the honest route when a task needs it beyond `thm:hasse-norm` is an `upstream/cft/` series, worker brief rule 8)*

- **Target.** CFT_clean, not Mathlib: `CFT/RepresentationTheory/Homological/TateCohomology/TateConnectingReprNeg.lean`,
  after `TateCohomology.negSeam_pullback_diff_mem_norm_range` (whose chase it packages), with
  `CFT.RepresentationTheory.Homological.TateCohomology.LongExactSequence` (for `shortExact_function_exact`) as the one
  extra import. Riding along, not an upstream ask: `IsGlobalField.IdeleGroup.map_norm_eq_prod_automorphisms`
  (`InvariantMap/BrauerHasseNoether.lean`), the idèlic form of `IsGlobalField.IdeleClassGroup.map_norm_eq_prod_automorphisms`
  and of Mathlib's `Algebra.norm_eq_prod_automorphisms`, in in-repo vocabulary (the corestriction formula of S58 for
  `K' = L`); it travels with S12 / S58.
- **Statement.** Verbatim from `GlobalClassFieldTheory/InvariantMap/BrauerHasseNoether.lean` (proved, axiom-clean,
  0 warnings; there declared with `_root_.` inside `namespace IsGlobalField`):
  ```lean
  theorem TateCohomology.mem_range_norm_of_isZero_tateCohomology_neg_one.{u} {k G : Type u}
      [CommRing k] [Group G] [Fintype G] {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact)
      (hC : IsZero (tateCohomology S.X₃ (-1))) {a : S.X₁}
      (ha : S.f.hom a ∈ LinearMap.range S.X₂.ρ.norm) :
      a ∈ LinearMap.range S.X₁.ρ.norm
  ```
  Proof (nine lines): transport `Fintype G` to `Fintype.ofFinite` (CFT_clean's low-degree Tate API binds it there;
  `Fintype` is a subsingleton); for `f a = N_G b`, `N_G (g b) = g (N_G b) = g (f a) = 0`
  (`TateCohomology.repHom_norm_apply`, `TateCohomology.shortExact_function_exact`), so the class of `g b` lies in
  `ker (N_G : C_G → Cᴳ)` (`TateCohomology.normCoinvariantsToInvariants_coinvariantsMk`), which is `0` as it is
  isomorphic to `Ĥ⁻¹(G, C)` (`TateCohomology.tateCohomologyNegOneIsoKerNorm`); then
  `TateCohomology.negSeam_pullback_diff_mem_norm_range` (the well-definedness chase of CFT_clean's explicit connecting
  map in degree `-1`) makes `a` a norm. In CFT_clean's own vocabulary the lemma says that `Ĥ⁰(G, A) → Ĥ⁰(G, B)` is
  injective on `cokernel (tateH0Norm A)` once `Ĥ⁻¹(G, C) = 0`; the element form is what a consumer with explicit
  elements (here a principal idèle) needs.
- **Not already in CFT_clean / Mathlib.** At CFT_clean `79ff368`: `grep -rn "mem_range_norm" CFT` is empty (local-cft's
  only hit, `artinSchreierSymbol_apply_eq_one_of_mem_range_norm`, is unrelated); `negSeam_pullback_diff_mem_norm_range`
  takes the vanishing of the class of `g c` in `C_G` as a HYPOTHESIS, and `TateCohomology.tate_exact₂` / Mathlib's
  `TateCohomology.exact₃` are exactness statements for the Tate cohomology functor maps, not on elements; no lemma
  combines `tateCohomologyNegOneIsoKerNorm` with an `IsZero` hypothesis. Mathlib (`6c9a0a07`) has no low-degree
  identification of `tateCohomology` at all (`grep -rn "Coinvariants" Mathlib/RepresentationTheory/Homological/TateCohomology`
  is empty).
- **Retires here.** Nothing sorried: the Tate-cohomology step of `IsGlobalField.exists_norm_eq_of_forall_isLocalNorm`
  (`thm:hasse-norm`, proved at gcft-281). Prospective reuse: every "a norm locally (in the middle term) is a norm
  globally (in the sub)" step of a Hasse-principle argument for cyclic layers.
- **Status.** proposed. Import-minimal `module` probe (worker, 2026-11-25, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`, the theorem verbatim in `@[expose] public section`
  over `CFT.RepresentationTheory.Homological.TateCohomology.TateConnectingReprNeg` and
  `CFT.RepresentationTheory.Homological.TateCohomology.LongExactSequence` alone; not committed): compiles, its only
  warning the probe's own missing module docstring, `#print axioms` `[propext, Classical.choice, Quot.sound]`.
  *Reviewer (gcft-281 review, 2026-11-25, on the reviewed HEAD `14a1287` ⊇ `main` @ `ea21adf`):* the probe RE-RUN verbatim from the
  committed text (`/tmp/gcft281-review/S78probe.{lean,out}`, a `module` file over `TateConnectingReprNeg` + `LongExactSequence` alone,
  same `-D` options): compiles, `#print axioms` `[propext, Classical.choice, Quot.sound]`; the not-in-dependency greps re-run at the pins
  (`mem_range_norm`: CFT_clean `79ff368` 0 hits, local-cft `06df598` 3 hits all `artinSchreierSymbol_apply_eq_one_of_mem_range_norm`,
  unrelated; Mathlib `6c9a0a07`'s `RepresentationTheory/Homological/TateCohomology/` has no `Coinvariants`); the in-repo statement's
  `[Fintype G]` is the right generality (every instance, transported to CFT_clean's `Fintype.ofFinite` by a `subst`), and its five
  CFT_clean inputs (`normCoinvariantsToInvariants_coinvariantsMk`, `repHom_norm_apply`, `shortExact_function_exact`,
  `tateCohomologyNegOneIsoKerNorm`, `negSeam_pullback_diff_mem_norm_range`) were already in `main`'s kernel closure of
  `thm:second-inequality` — the kernel closure of `thm:hasse-norm`'s three names reaches EXACTLY gcft-243's 6116 dependency constants
  (`TechDebt.md` Part III, gcft-281). No M-number (CFT_clean target, the S72 precedent); the filing trigger for an `upstream/cft/` series
  is a second consumer (`thm:abhn`'s cyclic `Epi g`, or any further `Ĥ⁰` injectivity on `Lˣ → J_L`).

### S79 — the relative Galois correspondence `H/N ≃* Gal(L^N/L^H)`; the cyclic-layers criterion for `H¹ = 0` *(S78 on the branch, **S79** since the reviewer's sync merge of `main` @ `908c8a3` at the gcft-252 review, where gcft-281 had meanwhile taken S78; filed by the gcft-252 worker, 2026-11-25, on `main` @ `ea21adf` + gcft-252; the Lean docstrings cite the lemmas by name only)*
- **Target.** Mathlib `Mathlib/FieldTheory/Galois/Basic.lean`, after `IsGalois.normalAutEquivQuotient` (the case
  `H = ⊤`), for `IsGalois.exists_mulEquiv_quotient_subgroupOf` — a Mathlib version would split the conjunction into an
  `IsGalois` theorem and a `def` of the isomorphism with its `_apply` lemma, the existence form being the one the
  in-repo consumer `IsGlobalField.IdeleClassGroup.quotientToInvariantsIso` needs; Mathlib
  `Mathlib/RepresentationTheory/Homological/GroupCohomology/Functoriality.lean`, after `groupCohomology.H1InfRes_exact`,
  for the `p`-group case `groupCohomology.isZero_H1_of_isPGroup_of_cyclic_layers` (it needs
  `Mathlib.GroupTheory.Sylow` and `Mathlib.GroupTheory.SpecificGroups.Cyclic` besides). The general case
  `groupCohomology.isZero_H1_of_cyclic_layers` rests on CFT_clean's Sylow criterion
  `TateCohomology.isZero_tateCohomology_of_sylow_vanish` (Mathlib has no corestriction), so it is a CFT_clean
  dependency-change CANDIDATE, not a Mathlib ask (no Part IV M-number for that half): next to the Sylow criterion in
  `CFT/RepresentationTheory/Homological/TateCohomology/Sylow.lean`, or next to local-cft's
  `groupCohomology.natCard_H2_dvd_of_cyclic_layers` (its degree-`2` sibling, with the same cyclic-layer hypothesis) when
  that migrates to CFT_clean (`docs/spine-brief.md` §4). No `upstream/cft/` series is filed: nothing here is sorried on
  it.
- **Statement.** Verbatim from `GlobalClassFieldTheory/Cohomology/H1Trivial.lean` (proved, axiom-clean, 0 warnings):
  ```lean
  theorem IsGalois.exists_mulEquiv_quotient_subgroupOf {K L : Type*} [Field K] [Field L]
      [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (H N : Subgroup Gal(L/K)) (hNH : N ≤ H)
      [(N.subgroupOf H).Normal] :
      letI := (IntermediateField.inclusion
        (IntermediateField.fixedField_antitone hNH)).toRingHom.toAlgebra
      IsGalois (IntermediateField.fixedField H) (IntermediateField.fixedField N) ∧
        ∃ e : H ⧸ N.subgroupOf H ≃*
            Gal(IntermediateField.fixedField N/IntermediateField.fixedField H),
          ∀ (σ : H) (x : IntermediateField.fixedField N),
            ((e (QuotientGroup.mk σ) x : IntermediateField.fixedField N) : L) = (σ : Gal(L/K)) x
  theorem groupCohomology.isZero_H1_of_isPGroup_of_cyclic_layers {k G : Type u} [CommRing k]
      [Group G] [Finite G] (A : Rep k G)
      (h : ∀ (H N : Subgroup G) (_ : N ≤ H) [(N.subgroupOf H).Normal],
        IsCyclic (H ⧸ N.subgroupOf H) →
          Limits.IsZero (groupCohomology
            (Rep.quotientToInvariants (Rep.res H.subtype A) (N.subgroupOf H)) 1))
      (p : ℕ) [hp : Fact p.Prime] (P : Subgroup G) (hP : IsPGroup p P) :
      Limits.IsZero (groupCohomology (Rep.res P.subtype A) 1)
  theorem groupCohomology.isZero_H1_of_cyclic_layers {k G : Type u} [CommRing k] [Group G]
      [Finite G] (A : Rep k G)
      (h : ∀ (H N : Subgroup G) (_ : N ≤ H) [(N.subgroupOf H).Normal],
        IsCyclic (H ⧸ N.subgroupOf H) →
          Limits.IsZero (groupCohomology
            (Rep.quotientToInvariants (Rep.res H.subtype A) (N.subgroupOf H)) 1)) :
      Limits.IsZero (groupCohomology A 1)
  ```
  Proofs: for the Galois lemma, transport along `H ≃* Gal(L/L^H)` (`IntermediateField.subgroupEquivAlgEquiv`): the
  image `N'` of `N` is normal in `Gal(L/L^H)`, its fixed field in `L / L^H` is `L^N` by an `L^H`-algebra isomorphism
  `φ` that is the identity on elements of `L` (all fields `rfl`), so `IsGalois.of_algEquiv φ` and
  `QuotientGroup.congr … ≫ IsGalois.normalAutEquivQuotient N' ≫ φ.autCongr`, compatible by
  `AlgEquiv.restrictNormalHom_apply` (~35 lines). For the `p`-group case, induction on `#P` through a normal subgroup
  of index `p` (`Sylow.exists_subgroup_card_pow_prime`, `Sylow.prime_pow_dvd_card_normalizer`) and
  `ShortComplex.Exact.isZero_X₂` on `groupCohomology.H1InfRes_exact` (~45 lines, the degree-`1` twin of the `p`-group
  step of local-cft's `natCard_H2_dvd_of_cyclic_layers`). For the general case, `Ĥ¹ = H¹`
  (`TateCohomology.isoGroupCohomology`) and the Sylow criterion in degree `1` (8 lines; the `Fintype` instances of
  `G` and of the Sylow subgroups are bound through `Fintype.ofFinite`, as CFT_clean's statement binds them, so the
  proof does not depend on CFT_clean's global `Fintype ↥H` instances).
- **Not already in Mathlib.** At `6c9a0a07`, under `import Mathlib`, `exact?` fails on each of the three statements
  (worker probe `/tmp/gcft252/probe/gap.lean`, not committed: the `IsGalois` half, the existence of the isomorphism as
  a `Nonempty`, and the conclusion `IsZero (groupCohomology A 1)` from the cyclic-layer hypothesis). `grep -rn
  "subgroupOf" Mathlib/FieldTheory/Galois/` has no hit; the Galois correspondence for normal subgroups is stated for
  `H = ⊤` only (`IsGalois.of_fixedField_normal_subgroup`, `IsGalois.normalAutEquivQuotient`). The nearest Mathlib facts
  are in the `IsGaloisGroup` language (`Mathlib/FieldTheory/Galois/IsGaloisGroup.lean`: `IsGaloisGroup.quotient`,
  `quotientMulEquiv`, `map_quotientMk'`), where `G ⧸ N` acts on `L^N` through the actions built by
  `IsGaloisGroup.mulSemiringActionQuotient`; they do not give `Gal(L^N/L^H)` for the inclusion algebra of fixed fields.
  `grep -rln "IsPGroup\|Sylow" Mathlib/RepresentationTheory/` has no hit: Mathlib has no Sylow or `p`-group statements
  about group cohomology.
- **Retires here.** Nothing sorried: the three steps of `IsGlobalField.IdeleClassGroup.isZero_groupCohomology_one`
  (`thm:h1-idele-class-trivial`, proved at gcft-252) — the cyclic layers
  `IsGlobalField.IdeleClassGroup.isZero_groupCohomology_one_quotientToInvariants_of_isCyclic` (through the Galois
  lemma), the `p`-group induction and the Sylow reduction. Prospective: the cyclic layers of
  `IsGlobalField.IdeleClassGroup.natCard_groupCohomology_two_dvd` (`thm:h2-idele-class-dvd`), which need the same
  isomorphism `H/N ≃* Gal(L^N/L^H)` for the bridge `IdeleClassGroup.quotientToInvariantsIso`. *Addendum (gcft-253
  worker, 2026-11-25):* realised — the cyclic layers in degree `2`,
  `IsGlobalField.IdeleClassGroup.natCard_groupCohomology_two_quotientToInvariants_of_isCyclic` (proved at gcft-253,
  axiom-clean), take their isomorphism from `IsGalois.exists_mulEquiv_quotient_subgroupOf`, as the degree-`1` layers
  do; nothing is sorried on S79 either way, and the statement wanted is unchanged.
- **Status.** proposed. Import-minimal `module` probes (worker, 2026-11-25, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`, each declaration extracted verbatim from the
  committed file into an `@[expose] public section`, not committed): `/tmp/gcft252/probe/S78a.lean` over
  `Mathlib.FieldTheory.Galois.Basic` alone; `S78b.lean` over `Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality`,
  `Mathlib.GroupTheory.Sylow` and `Mathlib.GroupTheory.SpecificGroups.Cyclic`; `S78c.lean` over these and
  `CFT.RepresentationTheory.Homological.TateCohomology.Sylow`: 0 warnings, `#print axioms` `[propext, Classical.choice,
  Quot.sound]` each. `#lint in GlobalClassFieldTheory.Cohomology.H1Trivial`: 0 errors in 11 declarations (15 linters).
  *Reviewer (gcft-252 review, 2026-11-25):* → `TechDebt.md` **M71** for the Mathlib half (the Galois lemma and the `p`-group case; the Sylow half
  `groupCohomology.isZero_H1_of_cyclic_layers` is a CFT_clean candidate, no M-number). The three statements re-read against the committed text and
  against the blueprint node's itemize (they say exactly what it says; the cyclic-layer hypothesis is local-cft's `h2` shape verbatim, so the
  degree-`2` node reuses it); `#print axioms` 5/5 `[propext, Classical.choice, Quot.sound]` (`/tmp/gcft252-review/Axioms.lean`); `#lint in
  GlobalClassFieldTheory.Cohomology.H1Trivial` 0 errors in 11 declarations (my own run); the not-in-Mathlib greps re-run at `6c9a0a07`
  (`grep -rn subgroupOf Mathlib/FieldTheory/Galois/` empty; `grep -rln "IsPGroup\|Sylow" Mathlib/RepresentationTheory/` empty); one naming note for
  the PR: Mathlib would state the Galois lemma as an `IsGalois` instance plus a `def` of the isomorphism with an `_apply` lemma, not as an existence.

### S82 — the odd-degree cohomology of the units of a cyclic extension vanishes *(filed by the gcft-275 worker, 2026-11-27, on `main` @ `5c8d41a` + gcft-275; the Lean docstrings cite the lemma by name only)*
- **Target.** Mathlib `Mathlib/RepresentationTheory/Homological/GroupCohomology/Hilbert90.lean`, after
  `groupCohomology.H1ofAutOnUnitsUnique` (Hilbert 90 in degree one); it needs
  `Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic` besides (Mathlib's odd-degree periodicity
  `Rep.FiniteCyclicGroup.groupCohomologyIsoOdd`, which `Hilbert90.lean` does not import), or a new file importing both.
- **Statement.** Verbatim from `GlobalClassFieldTheory/InvariantMap/Basic.lean` (proved, axiom-clean, 0 warnings):
  ```lean
  theorem groupCohomology.isZero_groupCohomology_ofAlgebraAutOnUnits_of_odd
      (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsCyclic Gal(E/F)]
      {i : ℕ} (hi : Odd i) :
      Limits.IsZero (groupCohomology (Rep.ofAlgebraAutOnUnits F E) i)
  ```
  Proof (8 lines): `IsCyclic.commGroup` and a generator `σ`; `groupCohomologyIsoOdd _ σ hσ i hi ≪≫
  (groupCohomologyIsoOdd _ σ hσ 1 odd_one).symm` identifies `Hⁱ` with `H¹`, a subsingleton by `H1ofAutOnUnitsUnique`.
  `E / F` need not be Galois; the universe is `Type` because `H1ofAutOnUnitsUnique` is stated there.
- **Not already in Mathlib.** At `6c9a0a07`, under `import Mathlib`, `exact?` fails on the statement and on its
  degree-`3` instance (worker probe `/tmp/gcft275/gap.lean`, not committed). `grep -rn "ofAlgebraAutOnUnits" Mathlib/`
  hits only the definition (`RepresentationTheory/Rep/Basic.lean`) and `Hilbert90.lean`; `grep -rn
  "groupCohomologyIsoOdd" Mathlib/` hits only `GroupCohomology/FiniteCyclic.lean`: Mathlib has the odd-degree
  periodicity of a finite cyclic group and Hilbert 90, but does not combine them.
- **Retires here.** Nothing sorried: `H³(G, Lˣ) = 0` gives the right-exactness of the Brauer sequence
  `0 → H²(G, Lˣ) → H²(G, J_L) → H²(G, C_L) → 0` of a cyclic layer
  (`IsGlobalField.IdeleClassGroup.groupCohomologyTwo_shortExact_of_isCyclic`), so that
  `IsGlobalField.IdeleClassGroup.invOfIsCyclic` (`def:global-inv-cyclic`, NSW (8.1.15) and the paragraph after (8.1.19))
  is the map induced on `H²(G, C_L)` by the idèlic invariant map. The scaffold's sketch went through CFT_clean's Tate
  periodicity (`groupCohomology.tateCohomology_periodic_iso` and `Ĥⁿ = Hⁿ`); the Mathlib route needs neither, which is
  what makes the lemma Mathlib-shaped.
- **Status.** proposed. Import-minimal `module` probe (worker, 2026-11-27, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`, the declaration extracted verbatim from the
  committed file into an `@[expose] public section`, not committed): `/tmp/gcft275/probe_mathlib.lean` over
  `Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90` and
  `Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic` alone: 0 warnings, `#print axioms`
  `[propext, Classical.choice, Quot.sound]`. `#lint in GlobalClassFieldTheory.InvariantMap.Basic`: 0 errors in 9
  declarations (15 linters).
- **Reviewer addendum (gcft-275 review, 2026-11-27, on the reviewed HEAD `719a3bd` ⊇ `main` @ `027aff4`).** → `TechDebt.md` **M73**.
  Re-verified: `#print axioms` `[propext, Classical.choice, Quot.sound]` (`/tmp/gcft275-review/axioms.lean`); the greps at `6c9a0a07`
  (`grep -rln "ofAlgebraAutOnUnits" Mathlib/` → `RepresentationTheory/Rep/Basic.lean`, `…/GroupCohomology/Hilbert90.lean`; `grep -rln
  "groupCohomologyIsoOdd" Mathlib/` → `…/GroupCohomology/FiniteCyclic.lean`; no `IsZero (groupCohomology (Rep.ofAlgebraAutOnUnits …` anywhere);
  the import-minimal `module` probe (`/tmp/gcft275-review/probe_mathlib.lean`, same flags) over
  `Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90` ALONE: 0 warnings, axiom-clean. **Correction to the Target bullet:** at
  `6c9a0a07` `Hilbert90.lean` already `public import`s `Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic` (l. 8) and uses
  `FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff` in `exists_div_of_norm_eq_one` (l. 129 ff.), so the lemma needs NO new import and no new
  file; it belongs after `H1ofAutOnUnitsUnique` (l. 106) and before `variable {K L} [IsGalois K L]` (l. 114), since it needs no `IsGalois` — with
  its own `[IsCyclic Gal(L/K)]` (Mathlib's idiom there is `attribute [local instance] IsCyclic.commGroup in`; the in-repo `let :=
  IsCyclic.commGroup` is equivalent). `#lint in GlobalClassFieldTheory.InvariantMap.Basic` re-run by the reviewer: 0 errors in 9 declarations.

### S84 — degree-two inflation–restriction along a Galois tower, generic in the coefficients *(filed by the gcft-276 worker, 2026-11-27, on `main` @ `a427bb2` + gcft-276 as S83, **S84** since the worker's merge with `main` @ `5f27284`, where gcft-271 had meanwhile taken S83; NOT built — a local-cft dependency-change CANDIDATE, so no Part IV M-number; the honest route when a third instance appears is an `upstream/local-cft/` series, worker brief rule 8)*
- **Target.** local-cft, not Mathlib: `LocalClassFieldTheory/InvariantMap/Basic.lean`, replacing the private core
  `groupCohomology.injective_galoisUnitsMap_two_and_range_eq_ker` of the public `injective_galoisUnitsMap_two` /
  `range_galoisUnitsMap_two_eq_ker` by a public field-generic lemma (or `Foundations/GaloisUnitsMap.lean`, next to
  `groupCohomology.galoisRestrictHom`; the lemma needs only CFT_clean's `TateCohomology.infResComplexHigher`).
- **Statement (shape, not built).** For `k ⊆ F ⊆ E` with `E / k` finite Galois and `F / k` normal, `A : Rep ℤ Gal(E/k)`,
  `B : Rep ℤ Gal(F/k)`, `A' : Rep ℤ Gal(E/F)`, a coefficient map `φ : Rep.res (galoisRestrictHom k k F E) B ⟶ A` which
  is a bijection onto the `Gal(E/F)`-invariants of `A`, a bijective `ψ : Rep.res (galoisRestrictHom k F E E) A ⟶ A'`, and
  `IsZero (groupCohomology A' 1)`: `groupCohomology.map (galoisRestrictHom k k F E) φ 2` is injective and its range is
  the kernel of `groupCohomology.map (galoisRestrictHom k F E E) ψ 2`. The proof is local-cft's private core verbatim
  with `(Fˣ, Eˣ)` replaced by `(B, A)`: CFT_clean's degree-two sequence `TateCohomology.infResComplexHigher` for
  `H = ker(Gal(E/k) → Gal(F/k))`, `H¹(H, A) ≅ H¹(Gal(E/F), A') = 0` along `Gal(E/F) ≅ H`, transported along
  `Gal(E/k)/H ≅ Gal(F/k)` (`QuotientGroup.kerLift`) and `B ≅ A^H` (`groupCohomology.map_bijective_of_bijective`).
- **Instances.** local-cft's units (`B = Fˣ`, `A = A' = Eˣ`, Hilbert 90 for `E / F`) and, in this repo, the idèle
  classes: `IsGlobalField.IdeleClassGroup.injective_galoisMap_two_and_range_eq_ker` (`InvariantMap/Basic.lean`, proved,
  axiom-clean, 0 warnings; `B = C_F`, `A = A' = C_E`, `H¹(Gal(E/F), C_E) = 0` by NSW (8.1.12), `C_F = C_E^{Gal(E/F)}` by
  `thm:idele-class-invariants`), whose ~100-line proof follows the units proof line by line — the measured duplication
  the generic lemma would remove (each instance would keep only its three coefficient facts: the bijection onto the
  invariants, the identity on the restriction side, and `H¹ = 0`).
- **Not already in local-cft / CFT_clean / Mathlib.** At local-cft `06df598` the only Galois-tower transport of
  `infResComplexHigher` is the private units core (`grep -rn "infResComplexHigher_mono"
  LocalClassFieldTheory/` hits `InvariantMap/Basic.lean` l. 149 and the abstract `GroupCohomology/OrderBound.lean`
  l. 135, which is about subgroups of one group); CFT_clean `79ff368` has the sequence for a normal subgroup only;
  Mathlib `6c9a0a07` has inflation–restriction in degree one only (`groupCohomology.H1InfRes`).
- **Retires here.** Nothing sorried: the inflation–restriction step of
  `IsGlobalField.IdeleClassGroup.range_inflation_eq_of_isCyclic` (`thm:h2-cyclic-comparison`, NSW (8.1.20)).
  Prospective consumer: `def:global-inv` (independence of the cyclic choice), which needs the injectivity again.
- **Status.** proposed; nothing filed (two instances, one of them private upstream — the precedent of the gcft-273 S81
  and gcft-179 S72 candidates: file when a task needs the generic form in the dependency's vocabulary).

### S85 — the order of CFT_clean's cyclic target `(1/n)ℤ/ℤ` *(filed by the reviewer at the gcft-278 review, 2026-11-27, on the reviewed HEAD `a20c376` ⊇ `main` @ `2d512ca`; a CFT_clean dependency-change CANDIDATE, so no Part IV M-number; nothing sorried on it)*
- **Target.** CFT_clean, not Mathlib: `CFT/NumberTheory/ClassFieldTheory/ClassFormations/FiniteLayerClassModule.lean`, directly after
  `ClassFieldTheory.addOrderOf_cyclicGen` (which it packages) and before `cyclicTargetAddEquivZMod` (whose local `hcard` it replaces).
- **Statement.** `theorem ClassFieldTheory.natCard_cyclicTarget {n : ℕ} (hn : n ≠ 0) : Nat.card (cyclicTarget n) = n := by
  rw [cyclicTarget, Nat.card_zmultiples, addOrderOf_cyclicGen hn]` — `cyclicTarget n = AddSubgroup.zmultiples (cyclicGen n)` by definition
  (`AxiomsSubstrate.lean`), `cyclicGen n = qmod (1/n)` has additive order `n` (`addOrderOf_cyclicGen`), and Mathlib's `Nat.card_zmultiples`
  turns the order into the cardinality. Optionally `Finite (cyclicTarget n)` as a consequence (`Nat.finite_of_card_ne_zero`).
- **Not already in CFT_clean / local-cft / Mathlib.** At CFT_clean `79ff368` the only statement of the fact is the `have hcard` INSIDE
  `cyclicTargetAddEquivZMod` (`FiniteLayerClassModule.lean` l. 195–196; `grep -rn "card_cyclicTarget\|Nat.card ↥(cyclicTarget" CFT/` hits
  nothing else); local-cft `06df598` never states it; Mathlib `6c9a0a07` has `Nat.card_zmultiples` and `addOrderOf` but not CFT_clean's
  `cyclicTarget`.
- **Retires here.** Nothing sorried. Three inlined `rw` chains, each re-proving the fact: `IsGlobalField.IdeleClassGroup.natCard_groupCohomology_two`
  (`InvariantMap/Basic.lean`, `thm:global-inv-iso`: `rw [Nat.card_congr (inv K L).toEquiv, cyclicTarget, Nat.card_zmultiples,
  addOrderOf_cyclicGen Module.finrank_pos.ne']`), the cardinality branch of `IsGlobalField.IdeleClassGroup.invOfIsCyclic`
  (`def:global-inv-cyclic`, the same chain after `natCard_groupCohomology_two_of_isCyclic`), and `ClassFieldTheory.exists_zsmul_eq_of_addOrderOf_eq`
  (`InvariantMap/Reciprocity.lean`, `thm:sum-inv-zero-rat`), which reaches it the long way round through `cyclicTargetAddEquivZMod` and
  `Nat.card_zmod`. With the lemma each becomes `rw [Nat.card_congr …, natCard_cyclicTarget hn]` or `exact natCard_cyclicTarget hn`.
- **Status.** proposed; nothing filed — a one-line additive change with no existing statement touched (`STATEMENT-HEADERS CHANGED` would be
  1 `+` / 0 `-`), small enough to travel with the next `upstream/cft/` series rather than as its own (the gcft-202 / gcft-179 precedent for
  CFT_clean candidates: file when a task needs it in CFT_clean's vocabulary, or the operator bundles it at a PR-cut); the series would carry
  CFT_clean's own §G-entry and regenerated dashboard (worker brief rule 8).

### S86 — the norm-residue isomorphism of a class module over an ABSTRACT surjection with kernel the norms (the `quotientRangeNormMulEquiv` shape) *(filed by the reviewer at the gcft-313 review, 2026-11-27, on the reviewed HEAD `e9d1087` ⊇ `main` @ `2686417`; a CFT_clean / local-cft dependency-change CANDIDATE, so no Part IV M-number; nothing sorried on it — a kernel-time refactor, no statement changes)*
- **Target.** CFT_clean, not Mathlib: `CFT/NumberTheory/ClassFieldTheory/FiniteReciprocity/Reciprocity.lean`, directly after `finiteRec_ker` /
  `finiteRec_surjective`; then local-cft's `LocalClassFieldTheory/Reciprocity.lean` (`LocalField.normResidueMulEquiv`) rewritten over it with its
  header unchanged.
- **Statement.** For a finite group `G`, a class module `C : Rep ℤ G`, a commutative group `A` (written additively through `Additive A`) and a
  homomorphism `f : groupCohomology.H0 C ⟶ ModuleCat.of ℤ (Additive A)` with `hf : LinearMap.ker f.hom = ClassFieldTheory.normSubmodule C` and
  `hs : Function.Surjective f.hom`, the induced `C.ρ.invariants ⧸ (image of the norm) ≃* A`; in the field situations the invariants are
  identified with the base (`Kˣ` resp. `C_K`) and the norm submodule with `N_{L/K}(Lˣ)` resp. `N_{L/K} C_L` by ONE lemma each (local-cft's
  `finiteRec_ofAlgebraAutOnUnits_H0Iso_inv_eq_zero_iff` already is that lemma for units once `finiteRec` is replaced by an abstract `f`; this repo's
  `IsGlobalField.IdeleClassGroup.H0Iso_inv_mem_normSubmodule_iff` is it for `C_L`). The instantiation at `f = finiteRec C c hC hγ`,
  `hf = finiteRec_ker …`, `hs = finiteRec_surjective …` IS the norm-residue isomorphism; its unfolding lemma is an equation of isomorphisms
  (`rfl`), its cocycle independence is `finiteRec_eq_of_H2π_eq` (this repo's `SecondInequality/ArtinSchreierSymbol.lean`, itself a CFT_clean
  candidate), and the cup-product characterisation is `hOneQModZIsoHom_finiteRec_H0Iso_inv` composed with the unfolding lemma — exactly the
  three-lemma package `IsGlobalField.IdeleClassGroup.{quotientRangeNormMulEquiv, quotientRangeNormMulEquiv_mk, normResidueMulEquiv_mk_eq_finiteRec,
  char_normResidueMulEquiv_eq_inv_cup}` of `Reciprocity/ArtinMap.lean` (gcft-313), which is the template.
- **Not already in CFT_clean / local-cft / Mathlib.** At CFT_clean `79ff368` the only norm-residue isomorphisms are `finiteRec` (a
  `ModuleCat` morphism `H⁰(G, C) ⟶ Additive Gᵃᵇ`) and the profinite `recMul` — no quotient-side `MulEquiv`; local-cft `06df598` builds
  `LocalField.normResidueMulEquiv` in ONE piece (`finiteRec` inlined in the `MulEquiv.ofBijective` with its kernel and surjectivity proofs), and
  this repo's `ClassFieldTheory.unitsNormResidueMulEquiv` (`Archimedean/InvariantMap.lean`, gcft-196) copies that shape for an arbitrary class
  module of units; Mathlib `6c9a0a07` has `QuotientGroup.quotientKerEquivOfSurjective` (the group-theoretic core, which the abstract-`f` shape
  could also be built on) but nothing about `finiteRec`.
- **Retires here.** Nothing sorried. KERNEL TIME: the one-piece shape costs **~46 s of kernel type checking** per definition — the gcft-313 worker
  measured 46.2 s on a renamed copy of `unitsNormResidueMulEquiv`, and the reviewer reproduced 45.8 s on the same construction for `C_L` with
  `finiteRec` bound by `let` inside the definition (`/tmp/rev313/inline_probe.lean`: four defeq checks of 13.9 / 5.7 / 20.5 / 5.7 s, each
  comparing two `finiteRec`-terms through a coercion seam and unfolding the Nakayama–Tate construction on both sides) — against 1 379
  heartbeats and a ~4 s module for the abstract-`f` shape. Candidates: this repo's `ClassFieldTheory.unitsNormResidueMulEquiv` (and its pin
  `hOneQModZIsoHom_unitsNormResidueMulEquiv_mk`), local-cft's `LocalField.normResidueMulEquiv` (and `LocalField.normResidueMulEquiv_mk_eq_finiteRec`,
  this repo's in-repo unfolding of it, which would become the `rfl`-and-`finiteRec_eq_of_H2π_eq` two-liner).
- **Status.** proposed; nothing filed — a performance refactor with every existing header unchanged (`STATEMENT-HEADERS CHANGED` 0 `-`; the new
  generic definition and its unfolding lemma `+`), small enough to travel with the next `upstream/cft/` or `upstream/local-cft/` series rather
  than as its own (the gcft-202 / gcft-179 / S85 precedent for dependency candidates); the in-repo `unitsNormResidueMulEquiv` is the first
  instance to convert (owner: the gcft-196 de-duplication series named in the gcft-313 task `notes:`, or the PR-cut sweep); the series would
  carry the dependency's own bookkeeping (CFT_clean §G-entry + dashboard; local-cft Part III entry + dashboard — worker brief rule 8).

### S88 — a separability-free `Ideal.relNorm_eq_pow_of_isMaximal` (the relative norm of a maximal ideal is the prime below it to the inertia degree, by absolute norms) *(filed by the reviewer at the gcft-339 review, 2026-11-27, on the reviewed HEAD `c2822df` ⊇ `main` @ `9ad08ae`; a Mathlib ask; nothing sorried on it; no Part IV M-number — the in-repo proof is in local-cft's vocabulary, not PR-ready verbatim)*
- **Target.** `Mathlib/RingTheory/Ideal/Norm/RelNorm.lean`, `section absNorm` (after `Ideal.absNorm_relNorm`), as a companion of
  `Ideal.relNorm_eq_pow_of_isMaximal` (l. 438 at `6c9a0a07`).
- **Statement.** `theorem Ideal.relNorm_eq_pow_inertiaDeg_of_isMaximal [Module.Free ℤ R] [Module.Free ℤ S] [Module.Finite ℤ S] (P : Ideal S)
  (p : Ideal R) [P.LiesOver p] [P.IsMaximal] [p.IsMaximal] : relNorm R P = p ^ P.inertiaDeg R` under the section's standing hypotheses
  (`[CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [IsIntegrallyClosed R] [IsIntegrallyClosed S] [Algebra R S] [Module.Finite R S]
  [Module.IsTorsionFree R S] [IsDedekindDomain R] [IsDedekindDomain S]`). Proof: `exists_relNorm_eq_pow_of_isPrime` gives `relNorm R P = p ^ s`;
  `absNorm_relNorm` gives `absNorm p ^ s = absNorm P`; `absNorm_pow_inertiaDeg` (`RamificationInertia/Inertia.lean` l. 195, needs `[Infinite R]
  [Infinite S]`, available from `Module.Free.infinite ℤ` as the section's local instance already does) gives `absNorm p ^ P.inertiaDeg R = absNorm P`;
  `Nat.pow_right_injective` with `2 ≤ absNorm p` (`p` maximal, `R ⧸ p` a nontrivial finite ring: `Ideal.absNorm_pos`-style facts +
  `Ideal.Quotient.nontrivial_iff`) concludes `s = P.inertiaDeg R`.
- **Not already in Mathlib.** At `6c9a0a07` the only statement of this shape is `Ideal.relNorm_eq_pow_of_isMaximal`, whose hypothesis
  `[Algebra.IsSeparable (FractionRing R) (FractionRing S)]` presupposes an `Algebra (FractionRing R) (FractionRing S)` instance; for `R = 𝓞 K`,
  `S = 𝓞 L` of number fields `#synth Algebra (FractionRing (𝓞 K)) (FractionRing (𝓞 L))` FAILS (reviewer's probe `/tmp/rev339/probe.lean` with the
  repo's imports), so the lemma is unusable there without hand-built `FractionRing.liftAlgebra` data — and the separability is vacuous in
  characteristic 0 anyway. `Ideal.absNorm_pow_inertiaDeg` and `Ideal.absNorm_relNorm` exist; their composition does not.
- **Retires here.** Nothing sorried. The residue-field detour of `NumberField.relNorm_eq_pow_inertiaDeg_completion`
  (`GlobalClassFieldTheory/IdealTheoretic/ArtinMapIdeals.lean`, gcft-339): today it proves `relNorm (𝓞 K) Q.asIdeal = (Q.under (𝓞 K)).asIdeal ^
  LocalField.inertiaDeg (K_𝔭) (L_𝔔)` directly from `exists_relNorm_eq_pow_of_isPrime` + `absNorm_relNorm` + local-cft's
  `natCard_residueField_eq_pow_inertiaDeg` + the residue-field identifications `residueFieldEquivIntegerAdicCompletion` /
  `IsLocalization.AtPrime.equivQuotMaximalIdeal` (18 lines); with S88 it becomes Mathlib's lemma + gcft-149's `FinitePlace.inertiaDeg_eq_localField`
  + a localisation comparison `Ideal.inertiaDeg (𝓞 K) Q.asIdeal = Ideal.inertiaDeg (maximalIdeal 𝒪_w) (maximalIdeal 𝒪_v)` (itself a Mathlib-shaped
  one-liner candidate). The same shape is wanted by `thm:hilbert-class-field` (`splitsCompletely_hilbertClassField_iff_isPrincipal`, gcft-341:
  `N_{H/K} 𝔓 = 𝔭` for a totally split prime) and by Ch11's Euler-factor bookkeeping (`thm:zeta-factorisation`).
- **Status.** proposed; the in-repo argument is axiom-clean (`#print axioms` by the reviewer); the Mathlib adaptation is ~15 lines in the existing
  `section absNorm` with no new import; a PR together with the `Ideal.inertiaDeg` localisation comparison when gcft-341 needs it.

### S89 — the connected component of `1` of a compact group is the intersection of its open subgroups; splitting off a compact kernel; compact archimedean balls *(filed by the gcft-326 worker, 2026-11-28, on `main` @ `9ad08ae` + gcft-326 as S88; **S89** since the worker's merge with `main` @ `fd26c04`, where the gcft-339 review had meanwhile taken S88 — the gcft-326 branch commit `5c8a6ff` and the probe file names `S88{a,b,c}.lean` below ("S88") mean this entry; the Lean docstrings cite the lemmas by name only)*
- **Target.** (a) `Mathlib/Topology/Algebra/OpenSubgroup.lean`, directly after
  `IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one` (which it uses; no new import — the file already sees
  `connectedComponent_eq_iInter_isClopen`). (b) Next to S44's `ContinuousMulEquiv.kerProdOfRightInverse` (it is built on
  it), i.e. `Topology/Algebra/ContinuousMonoidHom` or S44's suggested `Topology/Algebra/Group/Splitting`, which then also
  needs `Mathlib.GroupTheory.Index` and `Mathlib.Topology.Algebra.OpenSubgroup`. (c) With S44's `InfinitePlace.Completion`
  API in `Mathlib/NumberTheory/NumberField/Completion/InfinitePlace.lean` (no new import).
- **Statement.** Verbatim from `GlobalClassFieldTheory/Reciprocity/Existence.lean` ((a), (b)) and
  `GlobalClassFieldTheory/Foundations/IdeleNorm.lean` ((c)) (all proved, axiom-clean, 0 warnings):
  ```lean
  -- (a)
  theorem IsTopologicalGroup.connectedComponent_one_eq_iInter_openSubgroup {G : Type*}
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
      connectedComponent (1 : G) = ⋂ H : OpenSubgroup G, (H : Set G)
  -- (b)
  theorem ContinuousMonoidHom.mem_connectedComponent_one_of_rightInverse {G A : Type*}
      [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Group A]
      [TopologicalSpace A] (f : G →ₜ* A) (s : A →ₜ* G) (hs : Function.RightInverse s f)
      (N : Subgroup G) (hN : ∀ x, x ∈ N ↔ f x = 1) [CompactSpace N]
      (hA : ∀ a : A, (∀ H : Subgroup A, IsOpen (H : Set A) → H.FiniteIndex → a ∈ H) →
        a ∈ connectedComponent (1 : A))
      {x : G} (hx : ∀ H : Subgroup G, IsOpen (H : Set G) → H.FiniteIndex → x ∈ H) :
      x ∈ connectedComponent (1 : G)
  -- (c)
  theorem NumberField.InfinitePlace.Completion.isCompact_setOf_nnnorm_pow_mult_le {K : Type*} [Field K]
      (w : InfinitePlace K) (c : ℝ) :
      IsCompact {x : w.Completion | ((‖x‖₊ ^ w.mult : ℝ≥0) : ℝ) ≤ c}
  ```
  (a): `⊆` because an open subgroup is clopen; `⊇` because in a compact Hausdorff space the connected component is the
  intersection of the clopen neighbourhoods (`connectedComponent_eq_iInter_isClopen`), each of which contains an open
  subgroup in a compact group (`IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one`). This is the compact case
  of NSW (1.1.9)(i) (`A⁰` is the intersection of the open normal subgroups of a locally compact group `A`), which Mathlib
  does not have in any generality. (b): `x = r(x) s(f x)` with `r = pr₁ ∘ kerProdOfRightInverse`, a continuous surjection
  onto `N`; the preimages of the open subgroups of `N` (of finite index by compactness, `Subgroup.quotient_finite_of_isOpen`)
  and of the open subgroups of finite index of `A` are open of finite index (`Subgroup.index_comap_of_surjective`), so
  `r(x)` lies in the connected component of `1` of `N` by (a) and `f(x)` in that of `A`; their images in `G` are connected
  through `1` (`Continuous.image_connectedComponent_subset`, `mul_mem_connectedComponent_one`). A Mathlib version might
  prefer stating the conclusion with a named "intersection of the open subgroups of finite index" (no such name exists);
  the hypothesis form is what the idèle-class argument consumes, for `A = ℝ_{>0}` (connected) and `A = ℤ` (discrete,
  residually finite). (c): the ball is closed and lies in the closed ball of radius `max c 1`, compact because `K_w`
  embeds isometrically onto a closed subset of `ℂ` (`InfinitePlace.Completion.isometry_extensionEmbedding`).
- **Not already in Mathlib.** At `6c9a0a07`: `connectedComponent` occurs in `Topology/Algebra` only for its subgroup
  structure (`Subgroup.connectedComponentOfOne`, `mul_mem_connectedComponent_one`, `inv_mem_connectedComponent_one`,
  `Ideal.connectedComponentOfZero`); `Topology/Algebra/OpenSubgroup.lean` and `ClopenNhdofOne.lean` stop at "a clopen
  neighbourhood of `1` of a compact group contains an open (normal) subgroup"; `NumberTheory/NumberField/Completion/InfinitePlace.lean`
  has `locallyCompactSpace` and the isometry `extensionEmbedding` but no compactness of balls. Under `import Mathlib`,
  `exact?` fails on (a) (both the equality and the membership form), on (b) and on (c) (worker probes
  `/tmp/gcft326/Gap.lean`, `/tmp/gcft326/Gap2.lean`, not committed).
- **Retires here.** Nothing sorried: (a) and (b) are the general inputs of
  `IsGlobalField.IdeleClassGroup.connectedComponent_one_eq_iInter_finiteIndex` (`thm:norm-group-connected-component`,
  NSW (8.2.1)(ii): `D_K` is the intersection of the open subgroups of finite index of `C_K`, through the splittings
  `C_K ≅ C_K^0 × ℝ_{>0}` and `C_K ≅ C_K^0 × ℤ`), on which `IsGlobalField.universalNormSubgroup_eq_connectedComponent`
  (NSW (8.2.1)(iii)) rests; (c) is the archimedean arm of `IsGlobalField.Place.isCompact_setOf_normalizedAbs_le`
  (`thm:idele-class-one-compact`), split out at gcft-326 to retire that arm's soft `change` (the gcft-124 review's
  compiled route). At the Mathlib bump that carries the PR: delete the three declarations here (verbatim moves) and drop
  their names from the nodes' `\lean{}`. The function-field degree material of the same node
  (`IsGlobalField.IdeleGroup.coe_absValue_eq_zpow_neg_degree`, `IdeleGroup.continuous_degree`, `IdeleClassGroup.degree`,
  `IdeleClassGroup.mem_absValueOne_iff_degree_eq_one`) is project-level (the repo's idèles) and gets no S-entry.
- **Status.** proposed; **M74** (numbered at the gcft-326 review, 2026-11-28; the reviewer re-ran the three probes below and the Mathlib greps — the S89 row's addendum). Import-minimal `module` probes (worker, 2026-11-28, `lake env lean -DmaxSynthPendingDepth=3`):
  (a) elaborates verbatim with the single import `Mathlib.Topology.Algebra.OpenSubgroup` (`/tmp/gcft326/probe/S88a.lean`);
  (b) with `Mathlib.Topology.Algebra.ContinuousMonoidHom`, `Mathlib.Topology.Algebra.OpenSubgroup`,
  `Mathlib.GroupTheory.Index` and S44's `kerProdOfRightInverse` with its projection lemmas restated verbatim
  (`/tmp/gcft326/probe/S88b.lean`); (c) with the single import `Mathlib.NumberTheory.NumberField.Completion.InfinitePlace`
  (`/tmp/gcft326/probe/S88c.lean`); `#print axioms`: `[propext, Classical.choice, Quot.sound]` for all three.

### S90 — the separable closure of a real completion; its nontrivial automorphism is complex conjugation *(filed by the gcft-318 worker, 2026-11-27, on `main` @ `6afdb4a` + gcft-318 as S87; S89 since the gcft-318 worker's merge of `main` @ `fd26c04` after the gcft-318 review (2026-11-27), where gcft-338 and gcft-339 had meanwhile taken S87 and S88; **S90** since the gcft-318 reviewer's merge of `main` @ `c0c86e6` at the merge-race re-review (2026-11-28), where gcft-326 had meanwhile taken S89 and M74 — "S89" / "M74" in the gcft-318 worker's session-2 `notes:`, in its merge entry and in the first gcft-318 review's text in `TechDebt.md` mean this entry and its Part IV entry **M75** — the gcft-318 commit `069f249`, the task file's `notes:` as of the review, and the gcft-318 review's ledger text in `TechDebt.md` with its commit `c2bdfbc` ("S87") mean this entry; the Lean docstrings cite the lemmas by name only)*
- **Target.** Mathlib `Mathlib/NumberTheory/NumberField/Completion/InfinitePlace.lean`, after `ringEquivRealOfIsReal` (it needs
  `Mathlib.FieldTheory.SeparableClosure` besides, for `SeparableClosure` and `IsSepClosed.exists_pow_nat_eq`).
- **Statement.** Verbatim from `GlobalClassFieldTheory/Reciprocity/ArtinMap.lean` (proved, axiom-clean, 0 warnings), for
  `{K : Type*} [Field K] {v : InfinitePlace K}`:
  ```lean
  theorem NumberField.InfinitePlace.Completion.exists_eq_algebraMap_add_algebraMap_mul (hv : v.IsReal)
      (ψ : SeparableClosure v.Completion →+* ℂ)
      (hψ : ∀ a, ψ (algebraMap v.Completion _ a) = extensionEmbedding v a)
      {j : SeparableClosure v.Completion} (hj : ψ j = Complex.I ∨ ψ j = -Complex.I)
      (α : SeparableClosure v.Completion) :
      ∃ a b : v.Completion, α = algebraMap v.Completion _ a + algebraMap v.Completion _ b * j

  theorem NumberField.InfinitePlace.Completion.apply_algEquiv_eq_conj_of_isReal (hv : v.IsReal)
      (ψ : SeparableClosure v.Completion →+* ℂ)
      (hψ : ∀ a, ψ (algebraMap v.Completion _ a) = extensionEmbedding v a)
      {τ : Gal(SeparableClosure v.Completion/v.Completion)} (hτ : τ ≠ 1)
      (α : SeparableClosure v.Completion) :
      ψ (τ α) = starRingEnd ℂ (ψ α)
  ```
  The first is the real and imaginary parts of `ψ(α)`, values of `K_v ≅ ℝ` (`surjective_extensionEmbeddingOfIsReal`), and the
  injectivity of `ψ`; the second takes `j` from `IsSepClosed.exists_pow_nat_eq` (`CharZero` by `RingHom.charZero ψ`), so `τ j = ±j`, and
  `τ j = j` would fix `K_v(j) = K_vˢᵉᵖ`. A `ψ` exists (`IsAlgClosed.lift` for `(extensionEmbedding v).toAlgebra`); the hypothesis form keeps
  the statements instance-free. An `IsSepClosed`-generic form (any separably closed `E` over a field `F ≅ ℝ`) would read the same.
- **Not already in Mathlib.** At `6c9a0a07`, `grep -rln "SeparableClosure" Mathlib/NumberTheory/NumberField/` is empty: Mathlib's
  archimedean completions never meet a separable closure. The closest results are `Complex.real_algHom_eq_id_or_conj` (`ℂ →ₐ[ℝ] ℂ` is `id`
  or `conj`, for `ℂ` itself) and `NumberField.InfinitePlace.Completion.adjoin_range_separableClosure_eq_top` (this repo,
  `Galois/AbsoluteGalois.lean`, S54: `ι(Kˢᵉᵖ)` generates `K_vˢᵉᵖ`), which contains the first argument inline.
- **Retires here.** Nothing sorried: they are the archimedean input of `IsGlobalField.Place.map_restrictGal_localSymbol_of_isReal`, hence of
  `IsGlobalField.artinMap_ofCompletion_infinite` (`thm:artin-map-local`, NSW (7.2.17), (8.1.11)).
- **Status.** proposed. → `TechDebt.md` **M75** (Part IV; numbered M74 at the gcft-318 review, 2026-11-27, on the reviewed HEAD
  `71f2381` ⊇ `main` @ `d067d75`, whose Part IV ended at M73 and whose `upstream-suggestions.md` ended at S86 — no collision then).
  *Numbering (merge after the review):* S87 on the branch, **S89** since the gcft-318 worker's merge of `main` @ `fd26c04`, made after
  the orchestrator's merge of the approved tip `c2bdfbc` into `main` failed, where gcft-338 and gcft-339 had meanwhile taken S87
  (row-only: `LocalField.isUnramified_of_forall_addVal_eq_zero_mem_range_norm`, a local-cft candidate with no Mathlib half) and S88
  (the reviewer's `Ideal.relNorm_eq_pow_inertiaDeg_of_isMaximal`, not graduated to Part IV); M74 is unchanged (`main` @ `fd26c04`'s
  Part IV still ends at M73; gcft-324, merged meanwhile too, took neither an S- nor an M-number). *Second renumbering (the reviewer's merge at the merge-race re-review, 2026-11-28):* **S90** and **M75** since the
  gcft-318 reviewer's merge of `main` @ `c0c86e6`, where gcft-326 had meanwhile taken S89 (the section above) and M74 — the
  numbers in this file's earlier text ("S89", "M74") mean this entry and its Part IV entry.

### S91 — nonarchimedean groups: units of a valuative field, restricted products along open subgroups, quotients *(→ `TechDebt.md` **M76**, numbered at the gcft-327 review, 2026-11-28; filed by the gcft-327 worker, 2026-11-28, on `main` @ `c0c86e6` + gcft-327 as S90; **S91** since the worker's merge with `main` @ `d769013`, where the gcft-318 merge-race re-review had meanwhile taken S90 — the gcft-327 branch commit `4e525bf` and the probe file names `S90{a,b,c}.lean` below ("S90") mean this entry; the Lean docstrings cite the instances by name only)*
- **Target.** (a) `Mathlib/Topology/Algebra/ValuativeRel/Completion.lean`, after its
  `IsValuativeTopology` instance `IsTopologicalDivisionRing K` (the units topology must be the subspace topology,
  `Units.isEmbedding_val₀`), with the extra import `Mathlib.Topology.Algebra.Group.Units` (for `IsTopologicalGroup Kˣ`);
  or `ValuativeTopology.lean` if that instance moves there. (b) `Mathlib/Topology/Algebra/RestrictedProduct/TopologicalSpace.lean`,
  `section cofinite`, after the `IsTopologicalGroup` instance, with the extra import
  `Mathlib.Topology.Algebra.Nonarchimedean.Basic`. (c) `Mathlib/Topology/Algebra/Nonarchimedean/Basic.lean`, after
  `Prod.instNonarchimedeanGroup` (no new import).
- **Statement.** Verbatim from `GlobalClassFieldTheory/Reciprocity/Existence.lean` (all proved, axiom-clean, 0 warnings;
  the `_root_.` prefixes dropped):
  ```lean
  -- (a)
  instance IsValuativeTopology.instNonarchimedeanGroupUnits {F : Type*} [Field F]
      [ValuativeRel F] [TopologicalSpace F] [IsValuativeTopology F] : NonarchimedeanGroup Fˣ
  -- (b)
  @[to_additive]
  instance RestrictedProduct.instNonarchimedeanGroup {ι : Type*} {G : ι → Type*}
      [Π i, Group (G i)] [Π i, TopologicalSpace (G i)] [∀ i, NonarchimedeanGroup (G i)]
      {B : Π i, Subgroup (G i)} [hB : Fact (∀ i, IsOpen (B i : Set (G i)))] :
      NonarchimedeanGroup (Πʳ i, [G i, B i])
  -- (c)
  @[to_additive]
  instance QuotientGroup.instNonarchimedeanGroup {G : Type*} [Group G] [TopologicalSpace G]
      [NonarchimedeanGroup G] (N : Subgroup G) [N.Normal] : NonarchimedeanGroup (G ⧸ N)
  ```
  (a): a neighbourhood of `1` contains the units in a ball `{x | v(x - 1) < γ}` (`IsValuativeTopology.hasBasis_nhds'`),
  and for `δ = min γ 1` the ball `{u | v(u - 1) < δ}` is an open subgroup of `Fˣ`, its elements having `v(u) = 1`
  (`ab - 1 = a (b - 1) + (a - 1)`, `a⁻¹ - 1 = -((a - 1) a⁻¹)`) — local-cft's `LocalField.higherUnitGroup` is the
  local-field, `ℕ`-indexed specialisation (S33 asks for the subgroup in general; this is its topological half).
  (b): `RestrictedProduct.nhds_eq_map_structureMap` + `nhds_pi` + `Filter.mem_pi'` give a box
  `∏_{i ∈ I} t_i × ∏_{i ∉ I} B_i`; open subgroups `V_i ⊆ t_i` of the factors cut out, with `x_i ∈ B_i` for all `i`
  (`RestrictedProduct.isOpen_forall_mem`), an open subgroup inside it. (c): the quotient map is continuous and open
  (`QuotientGroup.isOpenMap_coe`), so it carries an open subgroup inside the preimage of a neighbourhood of `1` onto an
  open subgroup inside that neighbourhood. With Mathlib's `NonarchimedeanGroup.instTotallySeparated`, (b) and (c) give
  "a Hausdorff quotient of a restricted product of nonarchimedean groups is totally disconnected" — the form the
  gcft-326 review asked for (`TechDebt.md`, the gcft-326 Part III entry, **Where the difficulty lies** (1): "a Hausdorff
  topological group with a neighbourhood basis of `1` of open subgroups is totally disconnected" is Mathlib's
  `NonarchimedeanGroup` class with `instTotallySeparated`; the missing pieces were these three instances, and S89 (a)
  turned out not to be needed for `D_K = 1`).
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rn "instance.*NonarchimedeanGroup"` finds only
  `Prod.instNonarchimedeanGroup` (`Nonarchimedean/Basic.lean`) and the ultrametric-normed `nonarchimedeanGroup`
  (`Analysis/Normed/Group/Ultra.lean`); `Topology/Algebra/RestrictedProduct/` mentions no nonarchimedean structure; under
  `import Mathlib`, `infer_instance` fails on all three statements and `exact?` on (a) and (c) (worker probe
  `/tmp/gcft327/probe/gap.lean`, not committed).
- **Retires here.** Nothing sorried: (a)–(c) are the general inputs of `IsGlobalField.IdeleGroup.nonarchimedeanGroup_of_charP`
  (for a function field every place is finite and `J_K ≅ Πʳ v, [K_vˣ, 𝒪_vˣ]` along
  `IsGlobalField.IdeleGroup.homeomorphRestrictedProduct`, Mathlib's `NonarchimedeanGroup.nonarchimedean_of_emb`) and of
  `IsGlobalField.IdeleClassGroup.totallyDisconnectedSpace_of_charP` (`C_K = J_K / Kˣ`, Hausdorff), on which
  `IsGlobalField.injective_artinMap_of_charP` rests (`thm:artin-map-injective-mod-D`, NSW (8.1.26): `D_K = 1` for function
  fields, NSW VIII §2). At the Mathlib bump that carries the PR: delete the three declarations here (verbatim moves) and
  move their names from the node's `\lean{}` to `def:nonarchimedean-group-mathlib`.
- **Status.** proposed. Import-minimal `module` probes (worker, 2026-11-28, `lake env lean -DmaxSynthPendingDepth=3
  -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false`, declarations verbatim): (a) with
  `Mathlib.Topology.Algebra.ValuativeRel.Completion` + `Mathlib.Topology.Algebra.Group.Units` (`/tmp/gcft327/probe/S90a.lean`);
  (b) with `Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace` + `Mathlib.Topology.Algebra.Nonarchimedean.Basic`
  (`/tmp/gcft327/probe/S90b.lean`); (c) with `Mathlib.Topology.Algebra.Nonarchimedean.Basic` alone
  (`/tmp/gcft327/probe/S90c.lean`) — all three elaborate with 0 warnings; `#print axioms` in the project build:
  `[propext, Classical.choice, Quot.sound]` for all three and for the two `@[to_additive]` companions.

### S94 — `Ẑ` as the Galois group of a procyclic tower: `lift (zpowersHom P g)` is an isomorphism `Ẑ ≃ₜ* P` when `⟨g⟩` is dense and `g` has a finite quotient of every order *(→ `TechDebt.md` **M78**; filed by the reviewer at the gcft-344 review, 2026-11-28, on the reviewed HEAD `04a591b` ⊇ `main` @ `8462ba9`; a Mathlib ask with TWO consumers already written — local-cft's `galMaximalUnramifiedEquivZHat` and this repository's `zHatEquivGalMaximalConstantExtension`, the same ≈ 95-line argument transposed; nothing sorried on it; not drafted in-repo in its generic form)*
- **Target.** `Mathlib/Topology/Algebra/Category/ProfiniteGrp/Completion.lean`, after `lift_unique` (namespace
  `ProfiniteGrp.ProfiniteCompletion`), or a new `…/ProfiniteGrp/Procyclic.lean` importing it with
  `Mathlib.Topology.Algebra.Group.Compact` (`Continuous.homeoOfEquivCompactToT2`) and `Mathlib.GroupTheory.OrderOfElement`.
- **Statement.** For `{P : ProfiniteGrp} (g : P)`:
  ```lean
  theorem bijective_lift_zpowersHom (hd : Dense (Subgroup.zpowers g : Set P))
      (ho : ∀ n : ℕ, 0 < n → ∃ U : OpenNormalSubgroup P,
        orderOf (QuotientGroup.mk g : P ⧸ U.toSubgroup) = n) :
      Function.Bijective (lift (P := P) (GrpCat.ofHom (zpowersHom P g))).hom
  noncomputable def zHatContinuousMulEquivOfDense (hd : …) (ho : …) :
      completion (GrpCat.of (Multiplicative ℤ)) ≃ₜ* P
  theorem zHatContinuousMulEquivOfDense_etaFn_ofAdd_one (hd : …) (ho : …) :
      zHatContinuousMulEquivOfDense g hd ho (etaFn _ (Multiplicative.ofAdd (1 : ℤ))) = g
  ```
  (`ho` can be weakened to `n ∣ orderOf (QuotientGroup.mk g : P ⧸ U.toSubgroup)`.) Surjective: the range is compact, hence
  closed, and contains the dense `zpowers g` (`lift_eta`). Injective: for `z ↦ 1` and `H` of index `n` in `ℤ`, `denseRange`
  gives `k ∈ ℤ` with `k ≡ z (mod H)` and `g ^ k ∈ U`, so `n = orderOf (g mod U) ∣ k`, i.e. `k ∈ H` (`Subgroup.pow_index_mem`).
  Homeomorphism by `Continuous.homeoOfEquivCompactToT2`. This is, line for line, the proof written at
  `GlobalClassFieldTheory/FunctionField/ArtinMap.lean` (`zHatToGalMaximalConstantExtension_surjective` / `_injective` /
  `zHatEquivGalMaximalConstantExtension`) and at local-cft's `Unramified/MaximalUnramified.lean` ll. 600–720.
- **Not already in Mathlib.** At `6c9a0a07`: `Completion.lean` ends with `adjunction` — its declarations are
  `toFiniteIndexNormalSubgroup`, `finiteGrpDiagram`, `diagram`, `completion`, `etaFn`, `eta`, `mono_eta_iff_residuallyFinite`,
  `etaFn_injective_iff_residuallyFinite`, `denseRange`, `preimage`, `quotientMap`, `lift`, `lift_eta`, `lift_unique`,
  `profiniteCompletion`, `homEquiv`, `adjunction` (grepped by the reviewer); `grep -rn "procyclic\|Procyclic\|ZHat\b" Mathlib/`
  finds nothing; nothing identifies `completion (GrpCat.of (Multiplicative ℤ))` with a Galois group.
- **Retires here.** Nothing sorried. Here: `zHatToGalMaximalConstantExtension_surjective`, `_injective`,
  `zHatEquivGalMaximalConstantExtension` (≈ 95 lines) → one application at `g = frobeniusMaximalConstantExtension K p`
  (`hd = dense_zpowers_frobeniusMaximalConstantExtension`; `ho` from the layer `K𝔽_{q^n}` via `InfiniteGalois.normalAutEquivQuotient`
  and `orderOf_eq_of_apply_eq_pow_constantFieldCard`). **Coordinate with** local-cft: `zHatToGalMaximalUnramified_surjective`,
  `_injective`, `galMaximalUnramifiedEquivZHat` are the same lines at `g = frobeniusMaximalUnramified K Ω`; the Mathlib PR retires
  both, and until it lands the duplication is a PR-cut item (the gcft-344 worker's `notes:`), not debt.
- **Status.** proposed. *Re-confirmed at the gcft-344 revision review (2026-11-28, HEAD `4adf16c`): both consumers are sorry-free and axiom-clean (local-cft's `galMaximalUnramifiedEquivZHat` at the pin `06df5981`; this repository's `zHatEquivGalMaximalConstantExtension` with the node `\leanok`); the `_etaFn_ofAdd_one` pin must ascribe the numeral, `(Multiplicative.ofAdd (1 : ℤ))`, as both consumers do.*

### S95 — Euler products over the ideals of a Dedekind domain; absolute convergence of the Dedekind zeta series *(filed by the gcft-352 worker, 2026-11-28, on `main` @ `c7f0fb3` + gcft-352; proved here, axiom-clean `[propext, Classical.choice, Quot.sound]`; a Mathlib ask; nothing sorried on it; a Part IV M-number is the reviewer's to assign)*
- **Target.** A new `Mathlib/NumberTheory/EulerProduct/DedekindDomain.lean` (the ideal analogue of `EulerProduct/Basic.lean`;
  imports `Mathlib.RingTheory.DedekindDomain.Factorization` for `Ideal.finite_factors`), namespace `IsDedekindDomain` (or
  `EulerProduct`, next to `eulerProduct_completely_multiplicative_hasProd`); the zeta half in
  `Mathlib/NumberTheory/NumberField/DedekindZeta.lean`, namespace `NumberField`.
- **Statement.** For `{R : Type*} [CommRing R] [IsDedekindDomain R] {F : Type*} [NormedField F] [CompleteSpace F]`:
  ```lean
  def factoredIdeals (s : Finset (HeightOneSpectrum R)) : Set (Ideal R) :=
    {I | I ≠ ⊥ ∧ ∀ v : HeightOneSpectrum R, v.asIdeal ∣ I → v ∈ s}
  theorem factoredIdeals_empty : factoredIdeals (∅ : Finset (HeightOneSpectrum R)) = {⊤}
  theorem bijective_pow_mul_factoredIdeals {s : Finset (HeightOneSpectrum R)} {P : HeightOneSpectrum R}
      (hP : P ∉ s) :
      Function.Bijective (fun x : ℕ × factoredIdeals s ↦
        (⟨P.asIdeal ^ x.1 * x.2, pow_mul_mem_factoredIdeals hP x.1 x.2.property⟩ :
          factoredIdeals (s.cons P hP)))
  theorem summable_and_hasSum_factoredIdeals_prod_geometric (f : Ideal R →*₀ F)
      (h : ∀ P : HeightOneSpectrum R, ‖f P.asIdeal‖ < 1) (s : Finset (HeightOneSpectrum R)) :
      Summable (fun I : factoredIdeals s ↦ ‖f I‖) ∧
        HasSum (fun I : factoredIdeals s ↦ f I) (∏ P ∈ s, (1 - f P.asIdeal)⁻¹)
  theorem eulerProduct_completely_multiplicative_hasProd (f : Ideal R →*₀ F)
      (hsum : Summable (‖f ·‖)) :
      HasProd (fun P : HeightOneSpectrum R ↦ (1 - f P.asIdeal)⁻¹) (∑' I, f I)
  ```
  and, for a number field `K`,
  ```lean
  theorem NumberField.summable_absNorm_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
      Summable (fun I : Ideal (𝓞 K) ↦ (Ideal.absNorm I : ℝ) ^ (-σ))
  ```
  The Euler product is proved exactly as Mathlib proves the `ℕ` version
  (`EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric` →
  `eulerProduct_completely_multiplicative_hasProd`): induction on `s` (`Finset.cons_induction`, so no `DecidableEq`)
  through the bijection (the multiplicity of `P` by `FiniteMultiplicity.exists_eq_pow_mul_and_not_dvd`, uniqueness by
  cancelling powers of `P`), `HasSum.mul` of the geometric series with the inductive sum; then `Summable.tsum_vanishing`,
  with the prime factors of finitely many nonzero ideals (`Ideal.finite_factors`) in place of `primesBelow`;
  `‖f P‖ < 1` comes for free from `pow_injective_of_not_isUnit`. The zeta half: the twelve lines inside the proof of
  `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT` giving `(∑_{k ∈ [1, n]} #{𝔞 : N𝔞 = k}) / n → dedekindZeta_residue K`,
  then `LSeriesSummable_of_sum_norm_bigO_and_nonneg` and `summable_partition` over the finite fibres of `Ideal.absNorm`.
  Upstream, that inlined first step should become a lemma of its own (this repository had to copy it, with the private
  import `Mathlib.Algebra.BigOperators.Ring.Nat`), and the natural companion is the absolute convergence of
  `NumberField.dedekindZeta` itself, `LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s`
  for `1 < s.re` (proved as the local `hL` of `summable_absNorm_rpow_neg`).
- **Not already in Mathlib.** At `6c9a0a07`: `Mathlib/NumberTheory/EulerProduct/` (`Basic`, `DirichletLSeries`, `ExpLog`) is
  stated over `ℕ` / `Nat.Primes` only (`grep -rln "eulerProduct\|EulerProduct" Mathlib/` adds only the formal Euler products
  `ArithmeticFunction.eulerProduct` of `ArithmeticFunction/LFunction.lean`, used by `NumberField.HeckeCharacter.LFunction`
  and `WeierstrassCurve.LFunction` — coefficientwise limits of arithmetic functions, no analytic convergence);
  `grep -rn "factoredIdeals\|absNorm.*rpow\|rpow.*absNorm\|absNorm.*cpow\|cpow.*absNorm" Mathlib/` finds nothing;
  `DedekindZeta.lean` proves the residue at `s = 1` but states no summability (`grep -rn "Summable" Mathlib/NumberTheory/NumberField/`
  finds only the finite-set bound of `DirichletDensity.lean`).
- **Retires here.** Nothing sorried (proved here, gcft-352). The six `IsDedekindDomain` declarations above (with
  `pow_mul_mem_factoredIdeals`) and `NumberField.summable_absNorm_rpow_neg` (`GlobalClassFieldTheory/Analytic/RayClassCharacter.lean`,
  ≈ 200 lines) become imports; `thm:hecke-l-convergence` keeps only its ray-class layer (`RayClassGroup.ofIdeal_mul`,
  `RayClassCharacter.norm_apply`, `RayClassCharacter.LSeries.term` and its lemmas). The later analytic nodes can reuse the
  generic Euler product (`thm:zeta-factorisation`: Euler products of `ζ_L` and of the `L(s, χ)`).
- **Status.** proposed (proofs ready, PR = verbatim move: both halves compile with no warning in import-minimal probes by the
  worker — the `IsDedekindDomain` section under `import Mathlib.NumberTheory.EulerProduct.Basic` +
  `import Mathlib.RingTheory.DedekindDomain.Factorization` (`/tmp/gcft352/ProbeS95a.lean`), `summable_absNorm_rpow_neg` under
  `import Mathlib.NumberTheory.NumberField.DedekindZeta` + `import Mathlib.Algebra.BigOperators.Ring.Nat`
  (`/tmp/gcft352/ProbeS95b.lean`), both with the lakefile's `[leanOptions]`, 2026-11-28). *Re-confirmed at the gcft-352 review (2026-11-28, HEAD `7ba1aa0`): **M79**;
  all 18 names of the node axiom-clean by the reviewer's `#print axioms`; the module recompiled from source under the lakefile's options with no
  output (0 warnings, 3.45 s); the not-in-Mathlib greps re-run at `6c9a0a07`; at the cut make `K` explicit in `summable_absNorm_rpow_neg` and
  split the copied ideal-count step off as a lemma of its own (M79, "two cosmetics").*

### S96 — The factorisation of `ζ_L` and its generic inputs: products regrouped along finite fibres, characters trivial on a kernel, `∏_ψ (1 - ψ(τ) X)`, the Euler product of `ζ_K` *(filed by the gcft-355 worker, 2026-11-28, on `main` @ `b37ed3a` + gcft-355; proved here, axiom-clean `[propext, Classical.choice, Quot.sound]`; a Mathlib ask; nothing sorried on it; a Part IV M-number is the reviewer's to assign)*
- **Target.** `Mathlib/Topology/Algebra/InfiniteSum/Constructions.lean` (next to `HasProd.tprod_fiberwise`);
  `Mathlib/Algebra/Group/Subgroup/Basic.lean` (next to `MonoidHom.liftOfSurjective`; or `Algebra/BigOperators/Finprod`);
  `Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean` (next to `Polynomial.X_pow_sub_one_eq_prod`);
  `Mathlib/GroupTheory/FiniteAbelian/Duality.lean` (namespace `CommGroup`);
  `Mathlib/RingTheory/DedekindDomain/Ideal/Lemmas.lean` (next to `HeightOneSpectrum.under` and `primesOver_finite`);
  `Mathlib/NumberTheory/NumberField/DedekindZeta.lean` (after S95's Euler product), namespace `NumberField`.
- **Statement.**
  ```lean
  theorem HasProd.finprod_fiberwise {α β γ : Type*} [CommMonoid α] [TopologicalSpace α]
      [ContinuousMul α] [RegularSpace α] {f : β → α} {a : α} (hf : HasProd f a) (g : β → γ)
      (hg : ∀ c, (g ⁻¹' {c}).Finite) :
      HasProd (fun c ↦ ∏ᶠ (b) (_ : g b = c), f b) a
  theorem MonoidHom.finprod_ker_le_ker_eq_finprod_comp {G H M N : Type*} [Group G] [Group H]
      [Group M] [CommMonoid N] (f : G →* H) (hf : Function.Surjective f) (F : (G →* M) → N) :
      ∏ᶠ (χ : G →* M) (_ : f.ker ≤ χ.ker), F χ = ∏ᶠ ψ : H →* M, F (ψ.comp f)
  theorem IsPrimitiveRoot.prod_nthRootsFinset_one_sub_mul {F : Type*} [Field F] {ζ : F} {n : ℕ}
      (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (X : F) :
      ∏ η ∈ nthRootsFinset n (1 : F), (1 - η * X) = 1 - X ^ n
  theorem CommGroup.finprod_one_sub_apply_mul {A : Type*} [CommGroup A] [Finite A] (τ : A) (X : ℂ) :
      ∏ᶠ ψ : A →* ℂˣ, (1 - (ψ τ : ℂ) * X) = (1 - X ^ orderOf τ) ^ (Nat.card A / orderOf τ)
  theorem IsDedekindDomain.HeightOneSpectrum.finite_setOf_under_eq {A B : Type*} [CommRing A]
      [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
      [Module.IsTorsionFree A B] [Algebra.IsIntegral A B] (P : HeightOneSpectrum A) :
      {Q : HeightOneSpectrum B | Q.under A = P}.Finite
  ```
  and, for a number field `K` and `1 < s.re`,
  ```lean
  theorem NumberField.summable_norm_absNorm_cpow_neg :
      Summable (fun I : Ideal (𝓞 K) ↦ ‖(Ideal.absNorm I : ℂ) ^ (-s)‖)
  theorem NumberField.dedekindZeta_eq_tsum_absNorm_cpow_neg :
      dedekindZeta K s = ∑' I : Ideal (𝓞 K), (Ideal.absNorm I : ℂ) ^ (-s)
  theorem NumberField.dedekindZeta_eulerProduct_hasProd :
      HasProd (fun P : HeightOneSpectrum (𝓞 K) ↦ (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹)
        (dedekindZeta K s)
  ```
  Proofs: `HasProd.sigma` along `Equiv.sigmaFiberEquiv g` with `hasProd_fintype` on each finite fibre (Mathlib's
  `HasProd.tprod_fiberwise` needs a complete uniform GROUP, unavailable for products in `ℂ`); `finprod_comp_equiv` along
  `(f.liftOfSurjective hf).symm`; the evaluation at `X⁻¹` of `X_pow_sub_one_eq_prod`; for the character product, the
  evaluation `ψ ↦ ψ(τ)` (`MonoidHom.eval τ`) has kernel the characters trivial on `⟨τ⟩`, of cardinality
  `#(A ⧸ ⟨τ⟩) = #A / orderOf τ` (`CommGroup.card_domRestrictHom_ker`), so its image, inside the `orderOf τ`-th roots of
  unity, has `#Â / (#A / orderOf τ) = orderOf τ` elements (`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`,
  `Finset.card_eq_sum_card_image`, `MonoidHom.card_fiber_eq_of_mem_range`), and `Finset.prod_comp` groups the product
  by the values; `IsDedekindDomain.primesOver_finite` for the fibres of `HeightOneSpectrum.under`; the zeta half groups the
  absolutely convergent sum over the ideals by the norm (`HasSum.tsum_fiberwise`) and applies S95's
  `IsDedekindDomain.eulerProduct_completely_multiplicative_hasProd` to `𝔞 ↦ N𝔞^{-s}` (the analogue of
  `riemannZeta_eulerProduct_hasProd`). Cut-time generalisation: `CommGroup.finprod_one_sub_apply_mul` holds verbatim for
  any field `F` with `HasEnoughRootsOfUnity F (Monoid.exponent A)` in place of `ℂ` (the proof uses only a primitive
  `orderOf τ`-th root of unity and the duality lemmas).
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rn "finprod_fiberwise\|finprod_fiber" Mathlib/` finds nothing;
  `MonoidHom.liftOfSurjective` is used for products only inside the proof of `DirichletCharacter` lemmas
  (`NumberTheory/DirichletCharacter/Basic.lean` l. 153), with no finprod statement; `grep -rn "nthRootsFinset" Mathlib/ |
  grep -i "one_sub"` finds only `nthRootsFinset_pairwise_associated_sub_one_sub_of_prime` (`CyclotomicUnits.lean`), not
  the product; `GroupTheory/FiniteAbelian/Duality.lean` has the cardinality and separation lemmas but no product over
  characters; no lemma on the finiteness of the fibres of `HeightOneSpectrum.under` (only `primesOver_finite`, for the
  set of IDEALS over a maximal ideal); `DedekindZeta.lean` has neither the Dirichlet series over the ideals nor an Euler
  product (`grep -n "eulerProduct\|tsum\|HasProd" Mathlib/NumberTheory/NumberField/DedekindZeta.lean` finds nothing).
- **Retires here.** Nothing sorried (proved here, gcft-355). The eight declarations above
  (`GlobalClassFieldTheory/Analytic/Nonvanishing.lean`, ≈ 200 lines) become imports; `thm:zeta-factorisation` keeps its
  arithmetic layer (`orderOf_artinMapIdeal_ofIdeal`, `absNorm_eq_pow_orderOf_artinMapIdeal`,
  `natCard_under_mul_orderOf_artinMapIdeal`, `finprod_under_eq_finprod_monoidHom`, `dedekindZeta_eq_prod_LSeries`), which
  needs the Artin map on ideals.
- **Status.** proposed (proofs ready, PR = verbatim move: the five generic declarations compile with no warning under
  Mathlib-only imports — `Topology.Algebra.InfiniteSum.Constructions`, `Algebra.BigOperators.Finprod`,
  `RingTheory.Polynomial.Cyclotomic.Basic`, `GroupTheory.FiniteAbelian.Duality`, `RingTheory.RootsOfUnity.Complex`,
  `RingTheory.RootsOfUnity.AlgebraicallyClosed`, `RingTheory.DedekindDomain.Ideal.Lemmas`,
  `Analysis.Complex.Polynomial.Basic`, `FieldTheory.IsSepClosed` — with the lakefile's `[leanOptions]`
  (`/tmp/gcft355/ProbeS96.lean`, 2026-11-28); the three zeta declarations need S95 first).

### S97 — lattice points of translated lattices; translated lattices in the orthants of the fundamental cone; principal ideals with a unit-invariant condition on the generators *(filed by the gcft-353 worker, 2026-11-28, on `main` @ `b37ed3a` + gcft-353 as S96; **S97** since the worker's merge of `main` @ `0778605`, where gcft-355 had meanwhile taken S96 — the gcft-353 commit `4cd0765` ("S96") means this entry; proved here, axiom-clean `[propext, Classical.choice, Quot.sound]`; a Mathlib ask; nothing sorried on it; a Part IV M-number is the reviewer's to assign)*
- **Target.** (a) `Mathlib/Analysis/BoxIntegral/UnitPartition.lean` (the translated-grid Riemann sums, next to
  `unitPartition.prepartition` / `tendsto_card_div_pow_atTop_volume'`) and `Mathlib/Algebra/Module/ZLattice/Covolume.lean`
  (the lattice versions, next to `tendsto_card_le_div''` / `tendsto_card_le_div'`); (b)
  `Mathlib/NumberTheory/NumberField/CanonicalEmbedding/Basic.lean` (the orthants, next to `negAt` / `signSet` / `plusPart`)
  and `.../FundamentalCone.lean` + `.../NormLeOne.lean` (the counts, next to `card_isPrincipal_dvd_norm_le` and
  `volume_frontier_normLeOne`); (c) `Mathlib/RingTheory/Ideal/Quotient/Operations.lean` (or `RingTheory/Coprime/Ideal.lean`)
  for the three `Ideal` lemmas.
- **Statement.** (a) For `[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial E]`:
  ```lean
  theorem ZLattice.covolume.tendsto_card_le_div_vadd' (β : E) {X : Set E} {F : E → ℝ}
      (hX : ∀ ⦃x⦄ ⦃r : ℝ⦄, x ∈ X → 0 < r → r • x ∈ X)
      (h₁ : ∀ x ⦃r : ℝ⦄, 0 ≤ r → F (r • x) = r ^ finrank ℝ E * (F x))
      (h₂ : IsBounded {x ∈ X | F x ≤ 1}) (h₃ : MeasurableSet {x ∈ X | F x ≤ 1})
      (h₄ : volume (frontier {x ∈ X | F x ≤ 1}) = 0) :
      Tendsto (fun c : ℝ ↦ Nat.card ({x ∈ X | F x ≤ c} ∩ (β +ᵥ (L : Set E)) : Set E) / (c : ℝ))
        atTop (𝓝 (volume.real {x ∈ X | F x ≤ 1} / covolume L))
  ```
  with the general (`''`, with a basis) version and, below it, the pi-space count for the translated grid
  `theorem tendsto_card_vadd_div_pow_atTop_volume' (θ : ι → ℝ) (hs₁ hs₂ hs₃ hs₄) : Tendsto (fun x : ℝ ↦
  (Nat.card {ν : ι → ℤ // (fun i ↦ (ν i + θ i) / x) ∈ s} : ℝ) / x ^ card ι) atTop (𝓝 (volume.real s))` and its integer
  form `BoxIntegral.unitPartition.tendsto_card_shiftedTag_div_pow_atTop_volume` (for `θ ∈ (0, 1]^ι`). (b)
  `NumberField.mixedEmbedding.realOrthant (S : Finset {w // IsReal w}) (ε : S → Bool) := {x | ∀ w : S, (0 < x.1 w.val ↔ ε w)}`,
  `volume_frontier_realOrthant`, `sum_volume_real_inter_realOrthant` (the orthants partition the mixed space),
  ```lean
  theorem tendsto_card_le_div_vadd_realOrthant (Λ : Submodule ℤ (mixedSpace K))
      [DiscreteTopology Λ] [IsZLattice ℝ Λ] (β : mixedSpace K) (ε : S → Bool) :
      Tendsto (fun T : ℝ ↦ (Nat.card ({x ∈ fundamentalCone K ∩ realOrthant S ε |
        mixedEmbedding.norm x ≤ T} ∩ (β +ᵥ (Λ : Set (mixedSpace K))) : Set (mixedSpace K)) : ℝ) / T)
        atTop (𝓝 (volume.real (normLeOne K ∩ realOrthant S ε) / ZLattice.covolume Λ))
  theorem fundamentalCone.card_isPrincipal_dvd_norm_le_and (J : Ideal (𝓞 K)) (P : 𝓞 K → Prop)
      (hP : ∀ (u : (𝓞 K)ˣ) (x : 𝓞 K), P (u * x) ↔ P x) (s : ℝ) :
      Nat.card {I : (Ideal (𝓞 K))⁰ // J ∣ (I : Ideal (𝓞 K)) ∧
        (∃ α : 𝓞 K, (I : Ideal (𝓞 K)) = span {α} ∧ P α) ∧ absNorm (I : Ideal (𝓞 K)) ≤ s} * torsionOrder K =
      Nat.card {a : integerSet K // (preimageOfMemIntegerSet a : 𝓞 K) ∈ J ∧
        P (preimageOfMemIntegerSet a) ∧ mixedEmbedding.norm (a : mixedSpace K) ≤ s}
  ```
  with `fundamentalCone.finite_integerSet_norm_le`; (c) `Ideal.isUnit_quotient_mk_iff_isCoprime : IsUnit (Quotient.mk I x) ↔
  IsCoprime (span {x}) I`, `Ideal.isCoprime_span_singleton_of_sub_one_mem`, `Ideal.mem_of_mul_mem_of_isCoprime`, and the
  counting lemma `Nat.card_le_eq_sum_Icc_card_eq`. The proofs follow Mathlib's for `β = 0` line by line: the count of the
  points of `n⁻¹ • (θ + ℤ^ι)` in `s` is the integral sum of `s.indicator 1` over the boxes of `unitPartition.prepartition n B`
  re-tagged at `(ν + θ) / n` (`shiftedPrepartition`, still Henstock and subordinate), so `AEContinuous.hasBoxIntegral` with
  `IntegrationParams.Riemann` applies verbatim; the real variable by the same floor/ceil sandwich (monotonicity only needs
  `x • s ⊆ y • s`); the lattice by `vaddEquiv`, the coordinates of a basis. The orthant is a cone whose frontier lies in the
  coordinate hyperplanes (`Measure.addHaar_submodule`). Mathlib's `card_isPrincipal_dvd_norm_le` is the case `P = ⊤` of
  `card_isPrincipal_dvd_norm_le_and` (a two-step restriction of `integerSetEquiv`, without the fibre-by-norm argument).
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rn "vadd" Mathlib/Analysis/BoxIntegral/ Mathlib/Algebra/Module/ZLattice/`
  finds no translated count — every `tendsto_card_*` of `UnitPartition.lean` / `Covolume.lean` counts `L` itself (the tags of
  `unitPartition.prepartition` are hard-wired to the upper vertices); `grep -rn "Orthant\|orthant" Mathlib/NumberTheory/`
  finds nothing — the closest are `negAt` / `signSet` / `plusPart` of `CanonicalEmbedding/Basic.lean` (`plusPart A` is
  `A ∩ realOrthant univ (fun _ ↦ true)`; Mathlib uses them for the volume of `normLeOne`, not for counts, and a PR could
  state `realOrthant` through `negAt s '' plusPart`); `card_isPrincipal_dvd_norm_le` has no condition on the generators;
  `grep -rn "IsUnit (Ideal.Quotient.mk" Mathlib/RingTheory/` finds only the nilpotent lifting lemmas of
  `Quotient/Nilpotent.lean`.
- **Retires here.** Nothing sorried (proved here, gcft-353): `GlobalClassFieldTheory/Analytic/LatticeCount.lean` and
  `Analytic/FundamentalConeCount.lean` (≈ 750 lines, Mathlib-only imports) become imports; `Analytic/RayClassCount.lean` keeps
  its ray-class layer (`Modulus.residueSign`, the bijection with the principal ideals `(α)`, `α ≡ 1 mod^× 𝔪`, and the final
  density). The later analytic nodes reuse (a)–(b): the error term of `thm:hecke-l-continuation` (gcft-354) is the same count
  with a rate.
- **Status.** proposed (proofs ready; the two modules compile from source under the lakefile's options with no warning and
  Mathlib-only imports — `LatticeCount.lean` under `Mathlib.Algebra.Module.ZLattice.Covolume` + the private imports
  `Mathlib.Data.Int.Interval`, `Mathlib.Data.Pi.Interval`, `FundamentalConeCount.lean` adding
  `Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne` — 2026-11-28).

### S98 — the Lipschitz principle for translated lattices; a Lipschitz parametrisation of the frontier of `normLeOne K` *(filed by the gcft-354 worker, 2026-11-28, on `main` @ `f4ae756` + gcft-354; proved here, axiom-clean `[propext, Classical.choice, Quot.sound]`; a Mathlib ask, after S97; nothing sorried on it; a Part IV M-number is the reviewer's to assign)*
- **Target.** (a) `Mathlib/Analysis/BoxIntegral/UnitPartition.lean` (the grid count with error term, next to S97's
  `shiftedPrepartition`) and `Mathlib/Algebra/Module/ZLattice/Covolume.lean` (the lattice versions, next to S97's
  `tendsto_card_le_div_vadd'`); `IsPreconnected.inter_frontier_nonempty` to `Mathlib/Topology/Connected/Basic.lean`;
  (b) `Mathlib/NumberTheory/NumberField/CanonicalEmbedding/NormLeOne.lean` (the parametrisation of the frontier, next to
  `volume_frontier_normLeOne`, and the count in the orthants, next to S97's `tendsto_card_le_div_vadd_realOrthant`).
- **Statement.** (a) For `[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial E]`:
  ```lean
  theorem ZLattice.covolume.isBigO_card_le_sub_vadd' (β : E) {X : Set E} {F : E → ℝ}
      (hX : ∀ ⦃x⦄ ⦃r : ℝ⦄, x ∈ X → 0 < r → r • x ∈ X)
      (h₁ : ∀ x ⦃r : ℝ⦄, 0 ≤ r → F (r • x) = r ^ finrank ℝ E * (F x))
      (h₂ : IsBounded {x ∈ X | F x ≤ 1}) (h₃ : MeasurableSet {x ∈ X | F x ≤ 1})
      {J κ : Type*} [Finite J] [Fintype κ] (hκ : card κ = finrank ℝ E) {φ : J → (κ → ℝ) → E}
      {K : ℝ≥0} (hφ : ∀ j, LipschitzOnWith K (φ j) (Set.Icc 0 1))
      (h₄ : frontier {x ∈ X | F x ≤ 1} ⊆ ⋃ j, φ j '' frontier (Set.Icc 0 1)) :
      (fun c : ℝ ↦ (Nat.card ({x ∈ X | F x ≤ c} ∩ (β +ᵥ (L : Set E)) : Set E) : ℝ) -
        volume.real {x ∈ X | F x ≤ 1} / covolume L * c) =O[atTop]
          fun c ↦ c ^ (1 - (finrank ℝ E : ℝ)⁻¹)
  ```
  with the general (`''`, with a basis) version; on the grid `isBigO_card_vadd_div_mem_sub` (for `s` with
  `x • s ⊆ y • s`, `0 < x ≤ y`: `#{ν : ι → ℤ | (ν + θ) / x ∈ s} = x ^ card ι · vol s + O(x ^ (card ι - 1))`) and its
  integer forms `BoxIntegral.unitPartition.abs_card_shiftedTag_mem_sub_le` (`|#{ν | (ν + θ)/n ∈ s} - n^d vol s|` is at
  most the number of boxes `unitPartition.box n ν` meeting `frontier s`, given as any finite `F ⊇ index n '' frontier s`),
  `exists_finset_index_mem_of_lipschitzOnWith` (an `L`-Lipschitz image of `Set.Icc (0 : κ → ℝ) 1` meets at most
  `n ^ card κ (2L + 2) ^ card ι` boxes), `exists_finset_index_mem_frontier_of_lipschitzOnWith` (its frontier at most
  `2 card κ · n ^ (card κ - 1) (2L + 2) ^ card ι`), `frontier_Icc_subset_iUnion_image` (the faces of the cube),
  `abs_card_shiftedTag_mem_sub_le_of_frontier_subset`; and
  `theorem IsPreconnected.inter_frontier_nonempty (hS : IsPreconnected S) (h₁ : (S ∩ D).Nonempty)
  (h₂ : (S \ D).Nonempty) : (S ∩ frontier D).Nonempty`. (b) `fundamentalCone.normLeOneParam x := x w₀ • expMapBasis
  (Function.update x w₀ 0)`, smooth, with `frontier (normLeOne K) ⊆ normAtAllPlaces ⁻¹' (normLeOneParam '' frontier
  (Set.Icc 0 1))`; its lift `fundamentalCone.mixedParam η p` (signs `η` at the real places, arguments
  `e^{(2π p - π) i}` at the complex places), smooth hence Lipschitz on the cube (`exists_lipschitzOnWith_mixedParam`), with
  `frontier (normLeOne K ∩ realOrthant S ε) ⊆ ⋃ η, mixedParam η '' frontier (Set.Icc 0 1)`, whence
  ```lean
  theorem isBigO_card_le_sub_vadd_realOrthant (Λ : Submodule ℤ (mixedSpace K))
      [DiscreteTopology Λ] [IsZLattice ℝ Λ] (β : mixedSpace K) (ε : S → Bool) :
      (fun T : ℝ ↦ (Nat.card ({x ∈ fundamentalCone K ∩ realOrthant S ε |
        mixedEmbedding.norm x ≤ T} ∩ (β +ᵥ (Λ : Set (mixedSpace K))) : Set (mixedSpace K)) : ℝ) -
        volume.real (normLeOne K ∩ realOrthant S ε) / ZLattice.covolume Λ * T) =O[atTop]
        fun T ↦ T ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹)
  ```
  The proofs: the grid points in `s` and `n^d vol s` lie between the numbers of boxes contained in and meeting `s`, and a
  box meeting `s` and `sᶜ` meets `frontier s` (boxes are convex); the unit cube of `ℝ^k` is the union of `n^k` subcubes
  of side `1/n` whose images lie within `L/n` of the image of a corner; a face of `[0,1]^d` is the insertion of `0` or `1`
  into `[0,1]^{d-1}` (an isometry); the real variable by monotonicity and `abs_pow_sub_pow_le`. For (b): Mathlib's own
  squeeze `normAtAllPlaces ⁻¹' (expMapBasis '' interior (paramSet K)) ⊆ interior (normLeOne K)`,
  `closure (normLeOne K) ⊆ normAtAllPlaces ⁻¹' (compactSet K)` puts the frontier over
  `expMapBasis '' frontier (paramSet K) ∪ {0}`, reparametrised by `exp (x w₀)` (`expMapBasis_apply''`); the closure of
  `normLeOne K` meets `x_w = 0` only at `0`; smooth maps are Lipschitz on the compact convex cube
  (`ContDiffOn.exists_lipschitzOnWith`).
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rln "isBigO" Mathlib/Analysis/BoxIntegral/ Mathlib/Algebra/Module/ZLattice/
  Mathlib/NumberTheory/NumberField/CanonicalEmbedding/ Mathlib/NumberTheory/NumberField/Ideal/` finds nothing — every lattice
  count there is a limit without rate (`tendsto_card_div_pow_atTop_volume'`, `ZLattice.covolume.tendsto_card_le_div'`,
  `NumberField.Ideal.tendsto_norm_le_div_atTop`); the frontier of `normLeOne K` is only shown null
  (`volume_frontier_normLeOne`, by `volume (interior) = volume (closure)`, which gives no rate); `grep -rn
  "IsPreconnected" Mathlib | grep -i frontier` finds nothing (the closest, `nonempty_frontier_iff`, is for a
  `PreconnectedSpace`); no box-counting / Minkowski-content notion exists (`grep -rln "Minkowski content\|boxCounting"`).
- **Retires here.** Nothing sorried (proved here, gcft-354): `GlobalClassFieldTheory/Analytic/LatticeCountError.lean` and
  `Analytic/FundamentalConeCountError.lean` (≈ 1000 lines, Mathlib-only imports on top of S97's two modules) become imports;
  `Analytic/RayClassCountError.lean` keeps the ray-class layer (`RayClassGroup.isBigO_card_ofIdeal_sub`, which rides with the
  ray class groups of S13) and `Analytic/Continuation.lean` the `L`-series. With S97 this is the ideal count with rate that
  Mathlib's continuation of `ζ_K` past `Re s = 1` (not in Mathlib) would also need.
- **Status.** proposed (proofs ready; the two modules compile from source under the lakefile's options with no warning;
  `LatticeCountError.lean` imports only S97's `LatticeCount.lean` + `Mathlib.Data.Int.Interval`, `Mathlib.Data.Pi.Interval`,
  `FundamentalConeCountError.lean` adds S97's `FundamentalConeCount.lean`, `Mathlib.Analysis.Calculus.ContDiff.RCLike`,
  `Mathlib.Analysis.SpecialFunctions.ExpDeriv` — 2026-11-28).

### S99 — the nonvanishing of ray class `L`-series at `s = 1`; continuity of finitely many Euler factors *(filed by the gcft-356 worker, 2026-11-28, on `main` @ `2caa716` + gcft-356; proved here, axiom-clean `[propext, Classical.choice, Quot.sound]`; the generic half a Mathlib ask, the rest after S13 / S97 / S98 and the class field theory it rests on; nothing sorried on it; a Part IV M-number is the reviewer's to assign)*
- **Target.** (a) `Mathlib/NumberTheory/NumberField/DedekindZeta.lean` (after S95 / S96's Euler product), namespace
  `NumberField`; (b) the ray class `L`-series file of S13 (with S97 / S98's partial zeta functions); (c) with the class
  field theory (the existence theorem, the Artin map on ideals; not Mathlib-bound before it).
- **Statement.** (a) For a number field `K`:
  ```lean
  theorem NumberField.continuousAt_finprod_one_sub_absNorm_cpow_neg_inv
      {p : HeightOneSpectrum (𝓞 K) → Prop} (hp : {P | p P}.Finite) {s : ℂ} (hs : 0 < s.re) :
      ContinuousAt (fun z : ℂ ↦ ∏ᶠ (P : HeightOneSpectrum (𝓞 K)) (_ : p P),
        (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))⁻¹) s
  ```
  (b) for a modulus `𝔪` and a ray class character `χ : RayClassGroup 𝔪 →* ℂˣ`:
  ```lean
  theorem NumberField.RayClassCharacter.exists_tendsto_LSeries_nhdsGT_one (hχ : χ ≠ 1) :
      ∃ c : ℂ, Tendsto (fun s : ℝ ↦ χ.LSeries s) (𝓝[>] 1) (𝓝 c)
  theorem NumberField.RayClassCharacter.tendsto_sub_one_mul_LSeries_one_nhdsGT (𝔪 : Modulus K) :
      Tendsto (fun s : ℝ ↦ (s - 1) * (1 : RayClassCharacter 𝔪).LSeries s) (𝓝[>] 1)
        (𝓝 (dedekindZeta_residue K * Nat.card (𝓞 K ⧸ 𝔪.finite)ˣ / Ideal.absNorm 𝔪.finite))
  ```
  (c)
  ```lean
  theorem NumberField.artinMapIdeal_injective_of_range_norm_le (𝔪 : Modulus K) (L : Type) [Field L]
      [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
      (h : (conductor K L).finite ∣ 𝔪.finite ∧ (conductor K L).infinite ⊆ 𝔪.infinite)
      (hL : (IsGlobalField.IdeleClassGroup.norm K L).range ≤ 𝔪.congruenceSubgroup) :
      Function.Injective (artinMapIdeal 𝔪 L h)
  theorem NumberField.RayClassCharacter.LSeries_one_ne_zero (hχ : χ ≠ 1) :
      ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s : ℝ ↦ χ.LSeries s) (𝓝[>] 1) (𝓝 c)
  ```
  Proofs: (a) the finprod is the product over `hp.toFinset` (`finprod_mem_eq_finite_toFinset_prod`), each factor
  continuous (`Continuous.const_cpow`, `ContinuousAt.inv₀`) with `1 - N𝔭^{-s} ≠ 0` as `N𝔭 ≥ 2` gives
  `‖N𝔭^{-s}‖ = N𝔭^{-Re s} < 1`; (b) the continuation of S98 is continuous at `1` and agrees with `L(s, χ)` for `s > 1`;
  `L(s, 1) = ∑_c ζ(s, c)` and each partial zeta function has residue `κ_K φ(𝔪_f) / (N𝔪_f · #Cl_𝔪)` (S97);
  (c) the argument of `artinMapIdeal_hilbertClassField_bijective` for any modulus; the nonvanishing takes the class
  field `L` of `C_K^𝔪` (existence theorem), whose Artin map on ideals is injective, so that the factorisation of `ζ_L`
  (S96's `dedekindZeta_eq_prod_LSeries`) runs over all the characters of `Cl_𝔪`:
  `(s - 1) ζ_L(s) = E(s) · (s - 1) L(s, 1) · ∏_{ψ ≠ 1} L(s, ψ)`, every factor has a limit as `s → 1⁺`, and the left
  side tends to `κ_L ≠ 0` (`tendsto_sub_one_mul_dedekindZeta_nhdsGT`, `dedekindZeta_residue_ne_zero`).
- **Not already in Mathlib.** At `6c9a0a07`: `Mathlib/NumberTheory/NumberField/HeckeLFunction.lean` has the formal
  `HeckeCharacter.LFunction` / `LSeries` / `localEulerFactor` only (no convergence, continuation or nonvanishing:
  `grep -n "theorem" Mathlib/NumberTheory/NumberField/HeckeLFunction.lean` finds only the `restrict` / `IsUnramifiedAt`
  lemmas); the one nonvanishing theorem at `s = 1` is `DirichletCharacter.LFunction_apply_one_ne_zero`
  (`NumberTheory/LSeries/Nonvanishing.lean` l. 412), for Dirichlet characters, by a different route (quadratic
  characters by the positivity of the coefficients of `L(s, χ) ζ(s)`, the others by the `3-4-1` product inequality; no
  class field theory); `grep -rln "continuousAt_finprod\|finprod.*cpow\|cpow.*finprod" Mathlib` and
  `grep -rn "absNorm.*cpow\|cpow.*absNorm" Mathlib` find nothing (`DedekindZeta.lean` has no Euler factor at all).
- **Retires here.** Nothing sorried (proved here, gcft-356). (a) becomes an import of
  `GlobalClassFieldTheory/Analytic/Nonvanishing.lean`; (b) and (c) stay with the ray class `L`-series and the class
  field theory. `artinMapIdeal_hilbertClassField_bijective`'s injectivity half could then be
  `artinMapIdeal_injective_of_range_norm_le` applied to the trivial modulus (an in-repo cleanup, not done here: it would
  touch `IdealTheoretic/HilbertClassField.lean`, which this module now imports).
- **Status.** proposed (proofs ready; (a) compiles verbatim with no warning under `import
  Mathlib.NumberTheory.NumberField.DedekindZeta` + `Mathlib.Analysis.SpecialFunctions.Pow.Continuity`, the lakefile's
  `[leanOptions]`, and for `K : Type*` (`/tmp/gcft356/ProbeS99.lean`, 2026-11-28); cut-time cosmetic: `K : Type*`
  there, `K : Type` here from the section variable).
- **Reviewer addendum (gcft-356 review, 2026-11-28, on the reviewed HEAD `1cc7aad` ⊇ `main` @ `2caa716`).** Numbered
  **M83** in `TechDebt.md` Part IV. Re-verified by the reviewer: `#print axioms` on the five names (5 × `[propext, Classical.choice,
  Quot.sound]`); the probe re-run under the lakefile's options — byte-identical to the in-repo text, 0 warnings, axiom-clean; the
  in-repo kernel closure of (a) alone has 0 CFT_clean / 0 local-cft constants (35 218 constants), so the Mathlib half is pure
  Mathlib; the not-in-Mathlib greps above re-run at `6c9a0a07` and confirmed (`LFunction_apply_one_ne_zero` at l. 412 of
  `LSeries/Nonvanishing.lean`; `HeckeLFunction.lean` has six `restrict` / `IsUnramifiedAt` theorems only). Second cut-time cosmetic,
  in-repo: de-duplicate (c)'s injectivity lemma against `artinMapIdeal_hilbertClassField_bijective` (move it to
  `IdealTheoretic/ArtinMapIdeals.lean`, derive the Hilbert-class-field injectivity from it) — owner: the next task touching
  `HilbertClassField.lean` / `ArtinMapIdeals.lean`, or this cut. Status unchanged (proposed).

### S100 — primes in ray classes have Dirichlet density `1 / #Cl_𝔪`; expose `HasDirichletDensity`; the divergence of the prime zeta sum; continuous logarithms; orthogonality of characters *(filed by the gcft-357 worker, 2026-11-28, on `main` @ `68256e5` + gcft-357; proved here, axiom-clean `[propext, Classical.choice, Quot.sound]`; the generic halves Mathlib asks, the ray class half after S13 / S95–S99; nothing sorried on it; a Part IV M-number is the reviewer's to assign)*
- **Target.** (a) `Mathlib/NumberTheory/NumberField/DirichletDensity.lean`: `@[expose] public section` (the file's
  `public section` has no `@[expose]`, so `HasDirichletDensity` and `primeIdealZetaSum` are opaque to every importing
  module), or at least an introduction lemma; and the divergence of the prime zeta sum, namespace `NumberField.Set`
  (after S95's Euler product of `ζ_K`); (b) `Mathlib/Analysis/SpecialFunctions/Complex/Log.lean` (or a new
  `…/Complex/LogLift.lean`), the two lifting lemmas; (c) `Mathlib/GroupTheory/FiniteAbelian/Duality.lean`, orthogonality;
  (d) the ray class `L`-series file of S13 (with S95–S99), the density of ray classes.
- **Statement.** (a)
  ```lean
  theorem NumberField.Set.hasDirichletDensity_iff {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} :
      S.HasDirichletDensity δ ↔ Tendsto (fun s : ℝ ↦ S.primeIdealZetaSum s /
        (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) (𝓝[>] 1) (𝓝 δ)
  theorem NumberField.Set.tendsto_primeIdealZetaSum_univ_atTop :
      Tendsto (fun s ↦ (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) (𝓝[>] 1) atTop
  ```
  (b)
  ```lean
  theorem IsPreconnected.eq_of_cexp_eq_one {X : Type*} [TopologicalSpace X] {S : Set X}
      (hS : IsPreconnected S) {H : X → ℂ} (hH : ContinuousOn H S)
      (h1 : ∀ t ∈ S, Complex.exp (H t) = 1) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : H x = H y
  theorem Complex.exists_tendsto_nhdsGT_of_tendsto_exp {f : ℝ → ℂ} {a : ℝ} {ℓ : ℂ} (hℓ : ℓ ≠ 0)
      (hf : ContinuousOn f (Set.Ioi a)) (h : Tendsto (fun x ↦ Complex.exp (f x)) (𝓝[>] a) (𝓝 ℓ)) :
      ∃ c : ℂ, Tendsto f (𝓝[>] a) (𝓝 c)
  ```
  (c)
  ```lean
  theorem CommGroup.sum_apply_eq_ite {A M : Type*} [CommGroup A] [Finite A] [CommRing M] [IsDomain M]
      [HasEnoughRootsOfUnity M (Monoid.exponent A)] [Fintype (A →* Mˣ)] [DecidableEq A] (a : A) :
      ∑ ψ : A →* Mˣ, (ψ a : M) = if a = 1 then (Nat.card A : M) else 0
  ```
  (d) for a modulus `𝔪` and `c : RayClassGroup 𝔪`:
  ```lean
  theorem NumberField.hasDirichletDensity_rayClass (𝔪 : Modulus K) (c : RayClassGroup 𝔪) :
      NumberField.Set.HasDirichletDensity
        {P : HeightOneSpectrum (𝓞 K) | ¬ P.asIdeal ∣ 𝔪.finite ∧ RayClassGroup.ofIdeal 𝔪 P.asIdeal = c}
        (1 / Nat.card (RayClassGroup 𝔪))
  ```
  with its inputs `RayClassCharacter.exp_tsum_primes_log_eq_LSeries` (`exp (∑_{𝔭 ∤ 𝔪} -log (1 - χ(𝔭) N𝔭^{-s})) =
  L(s, χ)` for `Re s > 1`, the analogue of `EulerProduct.exp_tsum_primes_log_eq_tsum`),
  `RayClassCharacter.norm_tsum_neg_log_one_sub_sub_tsum_le` (the logarithm is the prime sum up to `∑_𝔭 N𝔭^{-2}`),
  `RayClassCharacter.continuousOn_tsum_neg_log_one_sub` (continuity in real `s > 1`),
  `RayClassCharacter.isBigO_tsum_primes_nhdsGT_one` (for `χ ≠ 1` the prime sum is `O(1)` as `s → 1⁺`),
  `Modulus.tendsto_primeIdealZetaSum_atTop` (`∑_{𝔭 ∤ 𝔪} N𝔭^{-s} → ∞`) and the orthogonality
  `RayClassCharacter.sum_apply_inv_mul_tsum_primes`.
  Proofs: (a) the iff is `Iff.rfl` in Mathlib's file; the divergence is the case of the trivial modulus of
  `Modulus.tendsto_primeIdealZetaSum_atTop` here, and in Mathlib (without ray classes) the same argument on the Euler
  product of `ζ_K`: `Re ∑_𝔭 -log (1 - N𝔭^{-s}) = log ζ_K(s) → ∞` and differs from `∑_𝔭 N𝔭^{-s}` by at most
  `∑_𝔭 N𝔭^{-2}`; (b) the values of `H` lie in `2πiℤ` (`Complex.exp_eq_one_iff`), so `‖H t - H x‖ ∈ 2πℕ`, and by
  `IsPreconnected.intermediate_value` a value `≥ 2π` would force the value `π`; for the lifting lemma, on some `(a, u)`
  `w = exp f / ℓ` lies in `‖w - 1‖ < 1`, where `Complex.log` is continuous, and `f - log w - log ℓ` is constant by the
  first lemma while `log w → 0`; (c) as `DirichletCharacter.sum_characters_eq` (`exists_apply_ne_one_of_hasEnoughRootsOfUnity`,
  `card_monoidHom_of_hasEnoughRootsOfUnity`); (d) `#Cl_𝔪 ∑_{𝔭 ∈ c} N𝔭^{-s} = ∑_χ χ(c⁻¹) P_χ(s) = ∑_𝔭 N𝔭^{-s} + O(1)`:
  the term of `χ = 1` misses the finitely many `𝔭 ∣ 𝔪_f`, the others are bounded since a continuous logarithm of
  `L(s, χ) → L(1, χ) ≠ 0` (S99) converges (b); divide by `∑_𝔭 N𝔭^{-s} → ∞` (the pole of `L(s, 1)`, S99).
- **Not already in Mathlib.** At `6c9a0a07`: `Mathlib/NumberTheory/NumberField/DirichletDensity.lean` l. 38 is
  `public section` with no `@[expose]` anywhere in the file, and its only theorem concluding `HasDirichletDensity` is
  `hasDirichletDensity_empty`; `grep -rln "HasDirichletDensity\|primeIdealZetaSum" Mathlib` finds that file only, so
  no divergence and no density beyond the empty set (the `ℕ` analogue of the divergence is
  `not_summable_one_div_on_primes`, `NumberTheory/SumPrimeReciprocals.lean` l. 102). A downstream proof of a density
  fails with "The following definitions were not unfolded because their definition is not exposed:
  Set.HasDirichletDensity" (probe `/tmp/gcft357/ModTest.lean`: `h : Tendsto … ⊢ HasDirichletDensity S δ := h` fails as a
  `module`, compiles after `import all Mathlib.NumberTheory.NumberField.DirichletDensity`). `grep -rn "IsPreconnected"
  Mathlib | grep -i exp` finds nothing, and no `exists_tendsto…exp` / `tendsto_of_tendsto_exp` lemma exists; the only
  `sum_apply_eq_ite` is `AddChar.sum_apply_eq_ite` (`Analysis/Fourier/FiniteAbelian/PontryaginDuality.lean` l. 192,
  for `AddChar α ℂ`), and `FiniteAbelian/Duality.lean` has no sum over `G →* Mˣ`; Dirichlet's theorem in Mathlib
  (`NumberTheory/LSeries/PrimesInAP.lean`) goes through `L'/L` and the von Mangoldt function over `ℕ`, with no Dirichlet
  density.
- **Retires here.** Nothing sorried (proved here, gcft-357). (a) retires the
  `import all Mathlib.NumberTheory.NumberField.DirichletDensity` of `GlobalClassFieldTheory/Analytic/Density.lean`
  (its one use: `rw [Set.HasDirichletDensity]` at the end of `hasDirichletDensity_rayClass`; the partial sums go
  through the public `Set.primeIdealZetaSum_def` only) — and every later density proof here (gcft-358 / gcft-359)
  needs the same until then; (b), (c) become imports; (d) stays with the ray class `L`-series.
- **Status.** proposed (proofs ready; (b) and (c) compile verbatim with no warning under `import
  Mathlib.Analysis.SpecialFunctions.Complex.Log` + `Mathlib.GroupTheory.FiniteAbelian.Duality` +
  `Mathlib.Topology.Order.IntermediateValue` only and the lakefile's `[leanOptions]`, `#print axioms`
  `[propext, Classical.choice, Quot.sound]` there (`/tmp/gcft357/ProbeS100.lean`, 2026-11-28); cut-time cosmetic:
  the `_root_.` prefixes of the in-repo copies go).
- **Reviewer (gcft-357 review, 2026-11-28).** Numbered **M84** in `TechDebt.md` Part IV. Verified: all 16 names axiom-clean; the
  generic (b) / (c) and the divergence (a) have kernel closures with 0 CFT_clean / 0 local-cft constants; the probe re-compiles
  byte-identical with 0 warnings; the `import all` is load-bearing at the pin (a two-line `module` probe fails without it) and is
  recorded in `dashboard/annotations.json` (`…Density::import_all::hasDirichletDensity_rayClass`) until (a) lands; gcft-358 / 359
  inherit the same need. Status unchanged (proposed).

### S101 — completely split primes have Dirichlet density `1 / [L : K]`; the primes over a prime as height-one primes; the prime zeta sum is `log (1 / (s - 1)) + O(1)`; an introduction lemma for densities *(filed by the gcft-358 worker, 2026-11-28, on `main` @ `a237fbc` + gcft-358; proved here, axiom-clean `[propext, Classical.choice, Quot.sound]`; (a) Mathlib-only, the rest after S95 / S100(a) (and S51); nothing sorried on it; a Part IV M-number is the reviewer's to assign)*
- **Target.** (a) `Mathlib/RingTheory/DedekindDomain/Ideal/Lemmas.lean` (next to `HeightOneSpectrum.under`) and
  `Mathlib/NumberTheory/RamificationInertia/Galois.lean`: the primes over a prime as height-one primes; (b)
  `Mathlib/NumberTheory/NumberField/DirichletDensity.lean`, namespace `NumberField.Set`: an introduction lemma and the
  `log` asymptotics of the prime zeta sum (after S95's Euler product of `ζ_K` and S100(a)); (c) the same file (or a new
  `…/NumberField/DirichletDensity/SplitPrimes.lean`), the density of the completely split primes, with a notion of
  "splits completely" (Mathlib has none; here `NumberField.splitsCompletelySet`, every prime above with `e = f = 1`).
- **Statement.** (a) for `B` a domain integral over the domain `A` with `A → B` injective, resp. `L / K` finite Galois
  number fields (the second and third hold verbatim for Dedekind `A ⊆ B` with `[IsGaloisGroup G A B]`):
  ```lean
  theorem IsDedekindDomain.HeightOneSpectrum.exists_under_eq (P : HeightOneSpectrum A) :
      ∃ Q : HeightOneSpectrum B, Q.under A = P
  theorem NumberField.natCard_under_mul_ramificationIdxIn_mul_inertiaDegIn (P : HeightOneSpectrum (𝓞 K)) :
      Nat.card {Q : HeightOneSpectrum (𝓞 L) // Q.under (𝓞 K) = P} *
        (P.asIdeal.ramificationIdxIn (𝓞 L) * P.asIdeal.inertiaDegIn (𝓞 L)) = Module.finrank K L
  theorem NumberField.tsum_under_absNorm_rpow_neg (P : HeightOneSpectrum (𝓞 K)) (s : ℝ) :
      ∑' Q : (fun Q : HeightOneSpectrum (𝓞 L) ↦ Q.under (𝓞 K)) ⁻¹' {P},
          (Ideal.absNorm Q.val.asIdeal : ℝ) ^ (-s) =
        Nat.card {Q : HeightOneSpectrum (𝓞 L) // Q.under (𝓞 K) = P} *
          ((Ideal.absNorm P.asIdeal : ℝ) ^ P.asIdeal.inertiaDegIn (𝓞 L)) ^ (-s)
  ```
  (b)
  ```lean
  theorem NumberField.Set.hasDirichletDensity_of_isBigO {S : Set (HeightOneSpectrum (𝓞 K))} {c : ℝ} (hc : c ≠ 0)
      (h : (fun s ↦ c * S.primeIdealZetaSum s -
        (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ))) :
      S.HasDirichletDensity (1 / c)
  theorem NumberField.Set.isBigO_primeIdealZetaSum_univ_add_log :
      (fun s : ℝ ↦ (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s + Real.log (s - 1))
        =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ))
  ```
  (c) for `L / K` finite Galois (with `NumberField.mem_splitsCompletelySet_iff`: `𝔭` splits completely iff
  `e = f = 1`, and `NumberField.finite_setOf_ramificationIdxIn_ne_one`: `e = 1` for almost all `𝔭`, on S51's
  `finite_setOf_not_isUnramifiedAt`):
  ```lean
  theorem NumberField.hasDirichletDensity_splitsCompletely (L : Type) [Field L] [NumberField L] [Algebra K L]
      [FiniteDimensional K L] [IsGalois K L] :
      NumberField.Set.HasDirichletDensity (splitsCompletelySet K L) (1 / Module.finrank K L)
  ```
  with its input `NumberField.isBigO_finrank_mul_primeIdealZetaSum_splitsCompletelySet_sub`
  (`[L : K] ∑_{𝔭 ∈ cs(L/K)} N𝔭^{-s} - ∑_𝔓 N𝔓^{-s} = O(1)`, the second sum over the primes of `𝓞 L`).
  Proofs: (a) a prime of `B` over `P` exists (`Ideal.nonempty_primesOver`) and is nonzero
  (`Ideal.ne_bot_of_mem_primesOver`); the height-one primes over `P` are `P.asIdeal.primesOver B` (an explicit
  `Equiv`), then `Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn` and `IsGalois.card_aut_eq_finrank`;
  each `N𝔓 = N𝔭 ^ f(𝔓|𝔭)` (`Ideal.absNorm_pow_inertiaDeg`) with `f(𝔓|𝔭) = f` (`Ideal.inertiaDegIn_eq_inertiaDeg`),
  and `tsum_const`; (b) divide `c S(s) - P(s) = O(1)` by `P(s) → ∞` (S100(a)'s divergence); for the asymptotics, here
  `∑_𝔭 N𝔭^{-s}` is the real part of the logarithm of the Euler product of `L(s, 1)` for the trivial modulus up to
  `∑_𝔭 N𝔭^{-2}` (S100's `norm_tsum_neg_log_one_sub_sub_tsum_le`) and `log ‖(s - 1) L(s, 1)‖` converges (S99's
  residue); in Mathlib the same argument on the Euler product of `ζ_K` (S95) and
  `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`; (c) group `∑_𝔓 N𝔓^{-s}` over the primes below
  (`HasSum.tsum_fiberwise`): by (a) the `𝔭`-term is `[L : K] N𝔭^{-s}` on `cs(L/K)`, at most `[L : K] N𝔭^{-2}` if
  `f ≥ 2`, at most `[L : K]` for the finitely many `𝔭` with `e ≠ 1`; so `[L : K] ∑_{cs} N𝔭^{-s} = ∑_𝔓 N𝔓^{-s} + O(1)`,
  and (b) for `L` and `K`.
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rln "splitsCompletely\|SplitsCompletely\|splits completely"
  Mathlib` finds nothing, so Mathlib has no completely split primes; `HeightOneSpectrum.under`
  (`RingTheory/DedekindDomain/Ideal/Lemmas.lean` l. 1125) has only its `@[simps]` lemma — no existence of a prime above
  and no fibre count in `HeightOneSpectrum` terms (`equivPrimesOver`, l. 1108, is for `{v // v.asIdeal ∣ map p}`, not for
  `{Q // Q.under A = P}`); `grep -rn primeIdealZetaSum Mathlib` finds `DirichletDensity.lean` only (no asymptotics, no
  density beyond `hasDirichletDensity_empty`, see S100); `DedekindZeta.lean` has no logarithm. The three lemmas of (a)
  compile verbatim, with no warning, under `import Mathlib.NumberTheory.RamificationInertia.Galois` +
  `Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas` + `Mathlib.NumberTheory.NumberField.Basic` +
  `Mathlib.RingTheory.RamificationInertia.Inertia` + `Mathlib.Topology.Algebra.InfiniteSum.Real` +
  `Mathlib.Analysis.SpecialFunctions.Pow.Real` + `Mathlib.FieldTheory.Galois.IsGaloisGroup` +
  `Mathlib.Algebra.CharZero.Infinite` only and the lakefile's `[leanOptions]`, `#print axioms`
  `[propext, Classical.choice, Quot.sound]` there (`/tmp/gcft358/ProbeS101.lean`, 2026-11-28).
- **Retires here.** Nothing sorried (proved here, gcft-358). With S100(a), the second use of the
  `import all Mathlib.NumberTheory.NumberField.DirichletDensity` of `GlobalClassFieldTheory/Analytic/Density.lean`
  (`rw [Set.HasDirichletDensity]` in `Set.hasDirichletDensity_of_isBigO`; `dashboard/annotations.json`,
  `…Density::import_all::Set.hasDirichletDensity_of_isBigO`); (a) becomes an import; (b), (c) move with S95 / S100.
- **Status.** proposed (proofs ready; cut-time cosmetics: the `_root_.` prefix of `exists_under_eq` goes, and (a)'s
  second and third lemmas generalise to Dedekind `A ⊆ B` with `[IsGaloisGroup G A B]` with the same proofs).
### S102 — the modular-law index identity and `#{x // x ≠ a} + 1 = #α` *(filed by the reviewer at the gcft-361 review, 2026-11-28, on the reviewed HEAD `b97b86e` ⊇ `main` @ `b37ed3a` → `TechDebt.md` **M86** (renumbered S98 / M82 at the gcft-361 worker's merge of `main` @ `f4ae756` into the gcft-361 branch (2026-11-28; filed as S96 / M80 on the branch, `main` having meanwhile taken S96 / M80 for gcft-355 and S97 / M81 for gcft-353), then S101 / M85 at the gcft-361 worker's merge of `main` @ `a237fbc` (2026-11-28; `main` having meanwhile taken S98 / M82 for gcft-354, S99 / M83 for gcft-356 and S100 / M84 for gcft-357), then **S102** / **M86** at the gcft-361 THIRD review's merge of `main` @ `fbf9c9b` (2026-11-28; `main` having meanwhile taken S101 / M85 for gcft-358, the section above)); both proved here at gcft-361 session 1, axiom-clean `[propext, Classical.choice, Quot.sound]`; nothing sorried on them)*
- **Target.** `Mathlib/GroupTheory/Index.lean`, after `Subgroup.relIndex_sup_left` / `relIndex_inf_mul_relIndex`, stated for `Subgroup` of a `CommGroup`
  with `@[to_additive relIndex_eq_relIndex_inf_mul_relIndex_sup]` (the in-repo copy is the additive statement alone, `{G : Type*} [AddCommGroup G]`);
  `Mathlib/SetTheory/Cardinal/Finite.lean` for the cardinality lemma (`Set.encard_ne_add_one` in `Data/Set/Card.lean` is its `encard` twin).
- **Statement.**
  ```lean
  theorem AddSubgroup.relIndex_eq_relIndex_inf_mul_relIndex_sup {G : Type*} [AddCommGroup G]
      (P U U' : AddSubgroup G) (h : U ≤ U') :
      U.relIndex U' = (P ⊓ U).relIndex (P ⊓ U') * (P ⊔ U).relIndex (P ⊔ U')
  theorem Nat.card_subtype_ne_add_one {α : Type*} [Finite α] (a : α) :
      Nat.card {x : α // x ≠ a} + 1 = Nat.card α
  ```
  Proofs (as in `GlobalClassFieldTheory/Analytic/RiemannRoch.lean` ll. 84–105 and `Analytic/EffectiveDivisors.lean` ll. 462–473): `(P ⊔ U).relIndex (P ⊔ U')
  = (P ⊔ U).relIndex U'` by `relIndex_sup_right` (every subgroup normal), the modular law `(P ⊔ U) ⊓ U' = U ⊔ (P ⊓ U')` (`sup_inf_assoc_of_le`),
  `U.relIndex (U ⊔ (P ⊓ U')) = (P ⊓ U).relIndex (P ⊓ U')` (`relIndex_sup_left`, `inf_relIndex_right`), then `relIndex_mul_relIndex` along
  `U ≤ U ⊔ (P ⊓ U') ≤ U'`; and `Fintype.card_subtype_compl` + `Fintype.card_subtype_eq` + `omega`.
- **Why it matters here.** The first is the whole Euler characteristic of Weil's adelic Riemann–Roch: with `P = K ⊆ 𝔸_K`, `U = A(D) ≤ U' = A(D')` it reads
  `[A(D') : A(D)] = [L(D') : L(D)] · [K + A(D') : K + A(D)]`, i.e. `ℓ(D') − ℓ(D) + h¹(D) − h¹(D') = deg D' − deg D`
  (`IsGlobalField.natCard_riemannRochSpace_mul_index`); the second converts `#L(D)` into `#(L(D) ∖ 0)` for the count of effective divisors in a class.
- **Not already in Mathlib.** At `6c9a0a07` (grepped by the reviewer): `GroupTheory/Index.lean` has `relIndex_inf_mul_relIndex` (l. 139), `relIndex_sup_right`
  (l. 144), `relIndex_sup_left` (l. 148), `inf_relIndex_right` (l. 131), `relIndex_comap` (l. 88), `relIndex_map_map_of_injective` (l. 93) — no identity
  combining `⊓` and `⊔` for a third subgroup; `card_subtype_ne` / `ne_add_one` occur only as `Set.encard_ne_add_one` (`Data/Set/Card.lean` l. 136), there is no
  `Nat.card` / `Fintype.card` form.
- **Retires here.** Nothing sorried. The two root-namespace declarations leave `Analytic/RiemannRoch.lean` / `Analytic/EffectiveDivisors.lean` and the
  `\lean{}` list of `thm:ff-chebotarev` (since the gcft-361 revision: those of `thm:ff-riemann-roch` / `thm:ff-effective-divisors`) at the
  cut; nothing else changes.
- **Status.** Not opened. proposed (PR-ready, two one-lemma PRs). *(Numbering: renumbered S98 / M82 at the gcft-361 worker's merge of `main` @ `f4ae756` into the gcft-361 branch (2026-11-28; filed as S96 / M80 on the branch, `main` having meanwhile taken S96 / M80 for gcft-355 and S97 / M81 for gcft-353); renumbered S101 / M85 at the gcft-361 worker's merge of `main` @ `a237fbc` into the gcft-361 branch (2026-11-28; `main` having meanwhile taken S98 / M82 for gcft-354, S99 / M83 for gcft-356 and S100 / M84 for gcft-357 — the S99 / M83 anticipated by the reviewer addendum below are gcft-356's) — the gcft-361 texts up to the revision review's ledger commit `494aef5` ("S98" / "M82", and "S99" / "M83" for the anticipated renumbering) mean this entry and M86; renumbered **S102** / **M86** at the gcft-361 THIRD review's merge of `main` @ `fbf9c9b` into the gcft-361 branch (2026-11-28; `main` having meanwhile taken S101 / M85 for gcft-358, the section above) — the gcft-361 texts between `494aef5` and the third review ("S101" / "M85": the worker's session-3 `notes:`, the merge commit `a803d1d`, the `TechDebt.md` merge entry) mean this entry and M86.)*
  *Reviewer addendum (gcft-361 REVISION review, 2026-11-28, on the reviewed HEAD `5777e3e` ⊇ `main` @ `f4ae756`): numbering S98 / M82 held on the
  reviewed tree, but `main` @ `2caa716` (gcft-354, landed during the review) took S98 / M82, so this entry becomes **S99** / **M83** at the worker's
  merge of `main`; the two declarations unchanged by the revision (`#print axioms` `[propext, Classical.choice, Quot.sound]` ×2 re-run), now anchored to
  `thm:ff-riemann-roch` / `thm:ff-effective-divisors`; status unchanged.*
  *Reviewer addendum (gcft-361 THIRD review, 2026-11-28, on the merged tree `3ee603b` = the reviewed HEAD `f34ed01` + `main` @ `fbf9c9b`, merged by the
  reviewer): renumbered **S102** / **M86** at this merge (gcft-358 took S101 / M85 on `main`); the two declarations byte-identical to the first review's
  text (`git diff 5777e3e HEAD` on the two modules empty), `#print axioms` `[propext, Classical.choice, Quot.sound]` ×2 re-run; the not-in-Mathlib greps
  at `6c9a0a07` not repeated (pin unchanged); status unchanged.*

### S103 — Bauer's theorem; the elimination lemma and the subadditivity of densities; restriction on rings of integers; the decomposition group above a split prime; the completely split primes of a compositum *(filed by the gcft-360 worker, 2026-11-28, on `main` @ `fbf9c9b` + gcft-360 as S102, renumbered S103 at the worker's merge of `main` @ `d1ea077`, where the gcft-361 review had taken S102 / M86; proved here, axiom-clean `[propext, Classical.choice, Quot.sound]`; (b) Mathlib-only, (a) with S100(a), (c) / (d) after S101; nothing sorried on it; a Part IV M-number is the reviewer's to assign)*
- **Target.** (a) `Mathlib/NumberTheory/NumberField/DirichletDensity.lean`, namespace `NumberField.Set`: the definition
  of a density as an `iff` (or `@[expose]`, S100(a)) and its subadditivity; (b) `Mathlib/NumberTheory/NumberField/Basic.lean`
  (next to `RingOfIntegers.mapAlgHom`) or `Mathlib/NumberTheory/RamificationInertia/Galois.lean`: `AlgEquiv.restrictNormalHom`
  on rings of integers and their ideals; (c) `Mathlib/NumberTheory/RamificationInertia/Galois.lean` (next to
  `Ideal.card_stabilizer_eq`), with S101's notion of "splits completely": the decomposition group above a completely split
  prime, the split primes of subextensions and composita; (d) the file of S101(c): Bauer's theorem.
- **Statement.** (a)
  ```lean
  theorem NumberField.Set.hasDirichletDensity_iff {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} :
      S.HasDirichletDensity δ ↔ Tendsto (fun s : ℝ ↦ S.primeIdealZetaSum s /
        (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) (𝓝[>] 1) (𝓝 δ)
  theorem NumberField.Set.HasDirichletDensity.le_add_of_subset_union {S T U : Set (HeightOneSpectrum (𝓞 K))}
      {a b c : ℝ} (hS : S.HasDirichletDensity a) (hT : T.HasDirichletDensity b)
      (hU : U.HasDirichletDensity c) (h : S ⊆ T ∪ U) : a ≤ b + c
  ```
  (b) for a tower `F ⊆ L ⊆ M` of fields with `L / F` normal:
  ```lean
  theorem NumberField.RingOfIntegers.algebraMap_restrictNormalHom_smul (σ : Gal(M/F)) (x : 𝓞 L) :
      algebraMap (𝓞 L) (𝓞 M) (AlgEquiv.restrictNormalHom L σ • x) = σ • algebraMap (𝓞 L) (𝓞 M) x
  theorem NumberField.RingOfIntegers.restrictNormalHom_smul_under (σ : Gal(M/F)) (𝔔 : Ideal (𝓞 M)) :
      AlgEquiv.restrictNormalHom L σ • 𝔔.under (𝓞 L) = (σ • 𝔔).under (𝓞 L)
  ```
  (c) for number fields `K ⊆ L ⊆ M` (`L / K` finite Galois in the first), resp. finite Galois `L, L' ≤ E`:
  ```lean
  theorem NumberField.stabilizer_le_ker_restrictNormalHom {𝔭 : HeightOneSpectrum (𝓞 K)}
      (h𝔭 : 𝔭 ∈ splitsCompletelySet K L) (𝔔 : Ideal (𝓞 M)) [𝔔.IsPrime] [𝔔.LiesOver 𝔭.asIdeal] :
      MulAction.stabilizer Gal(M/K) 𝔔 ≤ (AlgEquiv.restrictNormalHom L).ker
  theorem NumberField.splitsCompletelySet_subset_of_isScalarTower :
      splitsCompletelySet K M ⊆ splitsCompletelySet K L
  theorem NumberField.splitsCompletelySet_sup (L L' : IntermediateField K E) [FiniteDimensional K L]
      [FiniteDimensional K L'] [IsGalois K L] [IsGalois K L'] :
      splitsCompletelySet K ↥(L ⊔ L') = splitsCompletelySet K L ∩ splitsCompletelySet K L'
  ```
  (d) for finite Galois `L, L' ≤ E`, resp. `L, L' ≤ Kˢᵉᵖ`:
  ```lean
  theorem NumberField.le_of_splitsCompletelySet_diff_subset {D : Set (HeightOneSpectrum (𝓞 K))}
      (hD : D.HasDirichletDensity 0) (h : splitsCompletelySet K L \ splitsCompletelySet K L' ⊆ D) : L' ≤ L
  theorem NumberField.eq_of_splitsCompletely_eq (L L' : IntermediateField K (SeparableClosure K))
      [FiniteDimensional K L] [FiniteDimensional K L'] [IsGalois K L] [IsGalois K L']
      (h : NumberField.Set.HasDirichletDensity
        (symmDiff (splitsCompletelySet K L) (splitsCompletelySet K L')) 0) : L = L'
  ```
  Proofs: (a) `Iff.rfl`; for `s > 1`, `∑_{𝔭 ∈ S} N𝔭^{-s} ≤ ∑_{𝔭 ∈ T} N𝔭^{-s} + ∑_{𝔭 ∈ U} N𝔭^{-s}` termwise on the
  indicator functions (`tsum_subtype`, `Summable.tsum_le_tsum`, `Summable.tsum_add`; summable by S100's
  `summable_absNorm_heightOneSpectrum_rpow_neg`), divide by `∑_𝔭 N𝔭^{-s} ≥ 0` and `le_of_tendsto_of_tendsto`;
  (b) `RingOfIntegers.ext` + `AlgEquiv.restrictNormal_commutes`, then the proof of Mathlib's `restrictHom_smul_under`
  (`Ideal.mem_pointwise_smul_iff_inv_smul_mem`, `map_inv`); (c) the restriction of `σ ∈ stab(𝔔)` stabilises
  `𝔔.under (𝓞 L)` by (b), and that stabiliser has order `e f = 1` (`Ideal.card_stabilizer_eq`, S101's
  `mem_splitsCompletelySet_iff`, `Subgroup.eq_bot_of_card_eq`); `⊆` of the compositum by `Ideal.ramificationIdx_tower` /
  `Ideal.inertiaDeg_tower` over a prime above (S101's `exists_under_eq`), `⊇` as the stabiliser of a prime of `𝓞 (LL')`
  over `𝔭` is trivial by the first lemma and `IntermediateField.restrictNormalHomSupProd_injective`, of order `e f`
  (`Ideal.card_stabilizer_eq`); (d) with `M = L ⊔ L'`, `cs(L/K) ⊆ cs(M/K) ∪ D`, so `1 / [L : K] ≤ 1 / [M : K] + 0` by (a)
  and S101(c), and `IntermediateField.eq_of_le_of_finrank_le`; the symmetric difference contains both differences.
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rln HasDirichletDensity Mathlib` finds `DirichletDensity.lean` only,
  whose API is `dirichletDensity_eq_zero_of_not_hasDirichletDensity`, `HasDirichletDensity.dirichletDensity_eq`,
  `hasDirichletDensity_empty`, `HasDirichletDensity.nonneg`, `HasDirichletDensity.le_one` (no `iff`, no monotonicity or
  subadditivity — and, the definition not being exposed, no importing `module` can prove one, S100(a));
  `grep -rln restrictNormalHom Mathlib/NumberTheory Mathlib/RingTheory` finds nothing (Mathlib's ring-level restriction
  is `IsGaloisGroup.restrictHom`, with `algebraMap_restrictHom_smul` / `restrictHom_smul_under`; the two maps agree, but
  `IntermediateField.restrictNormalHomSupProd_injective` is stated for `AlgEquiv.restrictNormalHom`, hence (b));
  `grep -rln "splitsCompletely\|SplitsCompletely\|splits completely" Mathlib` finds nothing (S101), and
  `RamificationInertia/HilbertTheory.lean` has decomposition fields (`IsDecompositionField`, `ramificationIdx_eq`,
  `inertiaDeg_eq`) but no statement that the decomposition group lies in `Gal(M/L)`; `grep -rn Bauer Mathlib` finds
  nothing. The two lemmas of (b) compile verbatim, with no warning, under `import Mathlib.NumberTheory.NumberField.Basic`
  + `Mathlib.FieldTheory.Galois.Basic` + `Mathlib.RingTheory.Ideal.Pointwise` + `Mathlib.RingTheory.Ideal.Over` only and
  the lakefile's `[leanOptions]`, `#print axioms` `[propext, Classical.choice, Quot.sound]` there
  (`/tmp/gcft360/ProbeS103.lean`, 2026-11-28).
- **Retires here.** Nothing sorried (proved here, gcft-360). With S100(a), the third use of the
  `import all Mathlib.NumberTheory.NumberField.DirichletDensity` of `GlobalClassFieldTheory/Analytic/Density.lean`
  (`Set.hasDirichletDensity_iff`, `Iff.rfl`; `dashboard/annotations.json`,
  `…Density::import_all::Set.hasDirichletDensity_iff`); (b) becomes an import; (a), (c), (d) move with S100 / S101.
- **Status.** proposed (proofs ready; cut-time cosmetics: (a)'s `iff` is the S100(a) ask itself, and with an exposed
  definition it is `Iff.rfl` or redundant; (c)'s first lemma generalises to Dedekind `A ⊆ B ⊆ C` with
  `[IsGaloisGroup G A C]`, `[IsGaloisGroup G' A B]` and `IsGaloisGroup.restrictHom` in place of `restrictNormalHom`).

*Reviewer addendum (gcft-360 review, 2026-11-28, on the reviewed HEAD `917fe95` ⊇ `main` @ `d1ea077`, no reviewer merge): numbered **M87**
(`TechDebt.md` Part IV; Part IV ended at M86 and this file at S103 — no S/M collision); all nine names `#print axioms` `[propext, Classical.choice,
Quot.sound]` re-run; kernel closure 75 674 constants with **0 CFT_clean / 0 local-cft** (the Galois half alone Mathlib + 10 in-repo constants), so (b) is
Mathlib-only as claimed and (a) / (c) / (d) wait on S100(a) / S101 only; the `module` probe and the `import all` deletion test re-run (three errors, ll. 706 /
800 / 817 of `Density.lean`); the not-in-Mathlib greps re-run at `6c9a0a07` (`HasDirichletDensity` in `DirichletDensity.lean` only with no `iff` and 0
`expose`; `restrictNormalHom` in no `NumberTheory` / `RingTheory` file; `card_stabilizer_eq` at `RamificationInertia/Galois.lean` l. 328 only; `Bauer`
nowhere); NSW (12.2.5) re-read on the text; three cut-time cosmetics in M87 — (c)'s first lemma over Dedekind `A ⊆ B ⊆ C` with `IsGaloisGroup.restrictHom`
(then (b) is Mathlib's own `restrictHom_smul_under`), (d)'s inclusion form with only the smaller field Galois via `cs(L/K) = cs(L̃/K)` for the Galois
closure, (a)'s `iff` = M84's ask; status unchanged.*

### S104 — Čebotarev's density theorem; Frobenius elements of number fields (uniqueness, towers, degree `1` below a Frobenius fixing `M`, the order); the density calculus of prime zeta sums *(filed by the gcft-359 worker, 2026-11-28, on `main` @ `fbf9c9b` + gcft-359; proved here, axiom-clean `[propext, Classical.choice, Quot.sound]`; (a) Mathlib-only, (b) after S100, (c) only with global class field theory; nothing sorried on it; a Part IV M-number is the reviewer's to assign; filed as S102, renumbered S103 at the sync with `main` @ `d1ea077`, where the gcft-361 review had taken S102, and **S104** at the merge of `main` @ `582a3fe`, where gcft-360-bauer had taken S103 / M87)*
- **Target.** (a) `Mathlib/RingTheory/Frobenius.lean` (or `Mathlib/NumberTheory/NumberField/…`) and
  `Mathlib/NumberTheory/RamificationInertia/Galois.lean`: Frobenius elements of number fields and the primes over a
  prime; (b) `Mathlib/NumberTheory/NumberField/DirichletDensity.lean`, namespace `NumberField.Set`: the density
  calculus (after S100(a)); (c) a new `…/NumberField/Chebotarev.lean`, once Mathlib has the Artin map on ideals.
- **Statement.** (a) for number fields `K ⊆ M ⊆ L` with `L / K` (and `L / M`) Galois:
  ```lean
  theorem NumberField.arithFrobAt_eq_of_isArithFrobAt {Q : HeightOneSpectrum (𝓞 L)}
      (hQ : Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal) {τ : Gal(L/K)} (hτ : IsArithFrobAt (𝓞 K) τ Q.asIdeal) :
      arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal = τ
  theorem NumberField.isArithFrobAt_restrictScalars_iff (τ : Gal(L/M)) {Q : Ideal (𝓞 L)}
      (h : Nat.card (𝓞 M ⧸ Q.under (𝓞 M)) = Nat.card (𝓞 K ⧸ Q.under (𝓞 K))) :
      IsArithFrobAt (𝓞 K) (τ.restrictScalars K) Q ↔ IsArithFrobAt (𝓞 M) τ Q
  theorem NumberField.natCard_quotient_under_eq_of_isArithFrobAt (τ : Gal(L/M)) (Q : HeightOneSpectrum (𝓞 L))
      (hτ : IsArithFrobAt (𝓞 K) (τ.restrictScalars K) Q.asIdeal) :
      Nat.card (𝓞 M ⧸ Q.asIdeal.under (𝓞 M)) = Nat.card (𝓞 K ⧸ Q.asIdeal.under (𝓞 K))
  theorem NumberField.isUnramifiedAt_of_under_eq {Q Q' : HeightOneSpectrum (𝓞 L)}
      (h : Q.under (𝓞 K) = Q'.under (𝓞 K)) (hQ : Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal) :
      Algebra.IsUnramifiedAt (𝓞 K) Q'.asIdeal
  theorem NumberField.orderOf_arithFrobAt {Q : HeightOneSpectrum (𝓞 L)}
      (hQ : Algebra.IsUnramifiedAt (𝓞 K) Q.asIdeal) :
      orderOf (arithFrobAt (𝓞 K) Gal(L/K) Q.asIdeal) = Q.asIdeal.inertiaDeg (𝓞 K)
  theorem NumberField.natCard_under_le_finrank (M : Type) [Field M] [NumberField M] [Algebra K M]
      (P : HeightOneSpectrum (𝓞 K)) :
      Nat.card {Q : HeightOneSpectrum (𝓞 M) // Q.under (𝓞 K) = P} ≤ Module.finrank (𝓞 K) (𝓞 M)
  ```
  (b) for sets `S, T, E` of primes of `𝓞 K` and a finite extension `M / K`:
  ```lean
  theorem NumberField.Set.isBigO_primeIdealZetaSum_of_finite (hS : S.Finite) :
      (fun s ↦ S.primeIdealZetaSum s) =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ))
  theorem NumberField.Set.isBigO_primeIdealZetaSum_union (hS : …) (hT : …) :
      (fun s ↦ (S ∪ T).primeIdealZetaSum s) =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ))
  theorem NumberField.Set.isBigO_primeIdealZetaSum_sub_of_symmDiff_subset (h : symmDiff S T ⊆ E)
      (hE : (fun s ↦ E.primeIdealZetaSum s) =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ))) :
      (fun s ↦ S.primeIdealZetaSum s - T.primeIdealZetaSum s) =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ))
  theorem NumberField.summable_absNorm_under_rpow_neg (M : Type) … {σ : ℝ} (hσ : 1 < σ) :
      Summable (fun Q : HeightOneSpectrum (𝓞 M) ↦ (Ideal.absNorm (Q.under (𝓞 K)).asIdeal : ℝ) ^ (-σ))
  theorem NumberField.isBigO_primeIdealZetaSum_absNorm_ne_absNorm_under (M : Type) … :
      (fun s ↦ {Q : HeightOneSpectrum (𝓞 M) |
        Ideal.absNorm Q.asIdeal ≠ Ideal.absNorm (Q.under (𝓞 K)).asIdeal}.primeIdealZetaSum s)
          =O[𝓝[>] 1] (fun _ ↦ (1 : ℝ))
  ```
  (c) Čebotarev (NSW (9.1.3)) with its abelian case
  (`NumberField.isBigO_finrank_mul_primeIdealZetaSum_arithFrobAt_eq_sub`: for `L / K` abelian,
  `[L : K] ∑_{Frob_𝔭 = τ} N𝔭^{-s} - ∑_𝔭 N𝔭^{-s} = O(1)`), Deuring's reduction
  (`NumberField.isBigO_orderOf_mul_tsum_arithFrobAt_eq_sub`) and the count over `C`
  (`NumberField.orderOf_mul_tsum_arithFrobAt_mem_eq`):
  ```lean
  theorem NumberField.hasDirichletDensity_arithFrobAt_mem_conjClass (L : Type) [Field L] [NumberField L]
      [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (C : ConjClasses Gal(L/K)) :
      NumberField.Set.HasDirichletDensity
        {𝔭 : HeightOneSpectrum (𝓞 K) | ∃ P : HeightOneSpectrum (𝓞 L),
          P.asIdeal.LiesOver 𝔭.asIdeal ∧ Algebra.IsUnramifiedAt (𝓞 K) P.asIdeal ∧
            arithFrobAt (𝓞 K) Gal(L/K) P.asIdeal ∈ C.carrier}
        (Nat.card C.carrier / Module.finrank K L)
  ```
  Proofs: (a) uniqueness is `AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt` + `MulSemiringAction.toAlgHom_injective`; the
  tower lemma is `rfl` after rewriting the cardinality; for the degree, `τ` fixes `𝓞 M`, so every element of the finite
  field `𝓞 M ⧸ 𝔮` is a root of `X ^ N𝔭 - X` (`Polynomial.card_le_degree_of_subset_roots`,
  `Polynomial.natDegree_X_pow_sub_X`) and `𝓞 K ⧸ 𝔭 → 𝓞 M ⧸ 𝔮` is injective (`Ideal.algebraMap_quotient_injective`);
  unramifiedness by `Ideal.ramificationIdx_eq_of_isGaloisGroup` + `Ideal.ramificationIdx_eq_one_iff`; the fibre bound
  by `Ideal.sum_ramification_inertia_eq_finrank` with `Ideal.ramificationIdx_pos`, `Ideal.inertiaDeg_pos`; the order of
  a Frobenius here through the places (`IsGlobalField.FinitePlace.orderOf_frobenius` and
  `NumberField.relNorm_eq_pow_inertiaDeg_completion`), in Mathlib rather through `Ideal.Quotient.stabilizerHom` and the
  triviality of the inertia group at an unramified prime; (b) termwise comparison of the absolutely convergent series
  (`tsum_subtype`, `norm_tsum_le_tsum_norm`), the fibre sums by `summable_sigma_of_nonneg`, and `N𝔮 = N𝔭 ^ f` with
  `f ≥ 2` (`Ideal.absNorm_pow_inertiaDeg`); (c) the abelian case from S100's ray class estimate
  (`NumberField.isBigO_natCard_mul_primeIdealZetaSum_rayClass_sub`) through the Artin map on ideals; Deuring's
  reduction with `M` the fixed field of `⟨σ⟩` by (a) and (b); the count over `C` with S101(a) and `isConj_arithFrobAt`;
  and S101(b)'s introduction lemma with `c = [L : K] / #C`.
- **Not already in Mathlib.** At `6c9a0a07`: `grep -rln arithFrobAt Mathlib` finds `RingTheory/Frobenius.lean` only,
  with no `orderOf`, no tower (`restrictScalars`) lemma and no number-field form of the uniqueness;
  `grep -rn "Chebotarev\|Cebotarev\|Čebotarev" Mathlib` finds nothing; the only fibre bound is the deprecated
  `Ideal.card_primesOverFinset_le_finrank` (`NumberTheory/RamificationInertia/Basic.lean` l. 651, for
  `primesOverFinset` of a maximal `p ≠ ⊥`, "Use results of RingTheory.RamificationInertia.Basic"), none in
  `HeightOneSpectrum` terms; `DirichletDensity.lean` has no `IsBigO`. The six Mathlib-only lemmas of (a) and (b)
  (`arithFrobAt_eq_of_isArithFrobAt`, `isArithFrobAt_restrictScalars_iff`,
  `natCard_quotient_under_eq_of_isArithFrobAt`, `isUnramifiedAt_of_under_eq`, `natCard_under_le_finrank`,
  `Set.isBigO_primeIdealZetaSum_of_finite`) compile verbatim, with no warning, under `import Mathlib` alone,
  `#print axioms` `[propext, Classical.choice, Quot.sound]` there (`/tmp/scratch_gcft359/ProbeS102.lean`, 2026-11-28).
- **Retires here.** Nothing sorried (proved here, gcft-359). (a) becomes an import; (b) moves with S100; (c) moves only
  with the global class field theory of this repository (the abelian case uses `artinMapIdeal`).
- **Status.** proposed (proofs ready; cut-time cosmetics: (a)'s lemmas generalise to Dedekind `A ⊆ B` with
  `[IsGaloisGroup G A B]` and finite residue fields, with the same proofs).
- *Reviewer addendum (gcft-359 review, 2026-11-28, on the reviewed HEAD `c85a3e4` ⊇ `main` @ `d1ea077`; verdict request_changes
  on the sync with `main` ONLY):* numbered **M87** in `TechDebt.md` Part IV on the reviewed tree (Part IV ended at M86, this
  file at S102 on `main` @ `d1ea077`; the worker's S102 → S103 renumbering at its sync was correct THEN) — but `main` moved to
  `582a3fe` (gcft-360-bauer) before the verdict and took S103 / M87 for Bauer, so at the worker's merge of `main` THIS entry
  becomes **S104 / M88** (index row, this heading, the task `notes:`, the gcft-359 `TechDebt.md` texts). Re-verified by the reviewer: `#print axioms` ×18 clean; the
  kernel closure of the 18 names (114 756 constants, 5486 CFT_clean / 756 local-cft, marker attribution identical to
  gcft-357's 426 sites) — so (c) is honestly "only with global class field theory"; the ten (a) / (b) lemmas walked
  alone: 73 570 constants, **0 CFT_clean / 0 local-cft** — (a) Mathlib-only, (b) Mathlib + the in-repo `L(s, 1)` tower;
  `orderOf_arithFrobAt` alone: 100 local-cft constants (the place-level Frobenius; a Mathlib-only proof through
  `Ideal.Quotient.stabilizerHom` and the trivial inertia group at an unramified prime would move it into (a) — recorded
  in M87 as a cut-time cosmetic); the probe `ProbeS102.lean` re-run under `import Mathlib` + the lakefile's options:
  six texts byte-identical to the in-repo ones, 0 warnings, axiom-clean ×6. One cut-time remark for (b): the three
  `Set.isBigO_…` lemmas and `isBigO_primeIdealZetaSum_absNorm_ne_absNorm_under` are stated at `𝓝[>] 1` with the
  constant function `1`; Mathlib's `DirichletDensity.lean` would state them for `=O[𝓝[>] 1] (fun _ ↦ (1 : ℝ))`
  verbatim or through an `IsBoundedUnder` form — either is fine, the proofs are termwise. Status unchanged.
- *Reviewer addendum (gcft-359 REVISION review, 2026-11-28, on the merged tree `707ed6d` ⊇ `main` @ `582a3fe`; verdict approve):
  the renumbering to **S104 / M88** prescribed above was carried out by the worker at his merge of `main` @ `582a3fe` and is
  confirmed on the merged tree (index row, this heading, `TechDebt.md` Part IV M88 and the task `notes:` all agree; `main`'s S103 /
  M87 is Bauer's). Re-verified there by the reviewer: `#print axioms` ×18 clean, the kernel closure re-walked (114 756 constants,
  5486 CFT_clean / 756 local-cft, marker attribution identical to the first review's) — figures unchanged, as they must be for
  byte-identical declarations at unchanged pins; `GLOBAL-CFT GATE PASS` on `707ed6d` (census 1 ≤ 1). Status unchanged.*

### S105 — generic helpers of the function-field Čebotarev theorem *(filed by the gcft-361 worker, session 4, 2026-11-28, on `main` @ `d1ea077` + gcft-361 as S103, renumbered S105 at the worker's merge of `main` @ `4c7ccb0`, where gcft-360 had taken S103 / M87 and gcft-359 S104 / M88; proved here, axiom-clean `[propext, Classical.choice, Quot.sound]`; nothing sorried on them; a Part IV M-number is the reviewer's to assign)*
- **Target.** As in the index row: orthogonality next to `IsPrimitiveRoot.geom_sum_eq_zero`; the `Nat` lemmas next to
  `Nat.ModEq.cancel_left_of_coprime` / `Nat.factorization_gcd`; the root count next to `FiniteField.orderOf_frobeniusAlgHom`; the log bounds
  next to `Complex.norm_log_one_add_half_le_self`; the preimage count next to `MonoidHom.card_fiber_eq_of_mem_range`.
- **Statement (selection).**
  ```lean
  theorem IsPrimitiveRoot.sum_range_pow_pow_eq_ite {R : Type*} [CommRing R] [IsDomain R] {ζ : R} {m : ℕ}
      (hζ : IsPrimitiveRoot ζ m) (n : ℕ) :
      ∑ j ∈ Finset.range m, (ζ ^ j) ^ n = if m ∣ n then (m : R) else 0
  theorem Nat.exists_forall_mul_modEq_iff {M k c : ℕ} (hM : 0 < M) (hgc : Nat.gcd M k ∣ c) :
      ∃ a : ℕ, ∀ d : ℕ, k * d ≡ c [MOD M] ↔ d ≡ a [MOD M / Nat.gcd M k]
  theorem forall_pow_pow_eq_pow_pow_iff_modEq {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
      {M : ℕ} (hM : 0 < M) (hR : Nat.card {x : F // x ^ p ^ M = x} = p ^ M) {a b : ℕ} :
      (∀ x : F, x ^ p ^ M = x → x ^ p ^ a = x ^ p ^ b) ↔ a ≡ b [MOD M]
  theorem MonoidHom.card_filter_mem_mul_card {Γ G : Type*} [Group Γ] [Group G] [Fintype Γ] [Fintype G]
      [DecidableEq G] (ρ : Γ →* G) (hρ : Function.Surjective ρ) (Y : Finset G) :
      (Finset.univ.filter fun g ↦ ρ g ∈ Y).card * Fintype.card G = Y.card * Fintype.card Γ
  ```
- **Why it matters here.** They carry the analytic and combinatorial bookkeeping of Čebotarev's twisting argument for function fields
  (`FunctionField.hasDirichletDensity_frobenius_mem_conjClass`, proved at gcft-361 session 4).
- **Not already in Mathlib.** At `6c9a0a07`, `grep -rln` of each of the 15 names in `Mathlib/` returns no file; the orthogonality of the
  powers of a primitive root exists only as `IsPrimitiveRoot.geom_sum_eq_zero` (the case `n = 1`), the root count of `X ^ q ^ m - X` only inside
  the proof of `FiniteField.orderOf_frobeniusAlgHom`.
- **Retires here.** Nothing sorried; the declarations leave the three modules at the cut.
- **Status.** proposed (proofs ready). *Reviewer addendum (gcft-361 FOURTH review, 2026-11-28, on the reviewed HEAD `bb2e88b` ⊇ `main` @ `4c7ccb0`): numbered **M89** in `TechDebt.md` Part IV; the 15 names re-verified by the reviewer — `#print axioms` clean through the dag check's per-name report, kernel closure walked alone 44 111 constants with 0 CFT_clean / 0 local-cft, source recompile and `#lint` clean, not-in-Mathlib greps re-run; three of the fifteen (`Complex.norm_neg_log_one_sub_le`, `Complex.norm_neg_log_one_sub_sub_le`, `Complex.one_sub_mem_slitPlane`) are the `1 − w` forms of Mathlib's `norm_log_one_add_half_le_self` / `norm_log_one_add_sub_self_le` / `mem_slitPlane_of_norm_lt_one` and may be inlined at the cut; `IsPrimitiveRoot.sum_range_pow_pow_eq_ite` generalises `IsPrimitiveRoot.geom_sum_eq_zero`. Status unchanged.*

### S106 — the inertia subgroup of the absolute Galois group of a nonarchimedean local field *(filed by the gcft-402 worker, 2026-12-25, on `main` @ `e035247` + gcft-402; built in-repo, axiom-clean `[propext, Classical.choice, Quot.sound]`; a local-cft dependency-change CANDIDATE, so no Part IV M-number; nothing sorried on it)*
- **Target.** local-cft, not Mathlib: `LocalClassFieldTheory/TateDuality/GaloisGroupBridge.lean`, next to
  `Field.absoluteGaloisGroup.restrictSeparableClosure` (the bridge `Aut(K̄/K) ≃ₜ* Gal(Kˢᵉᵖ/K)` it is pulled back along),
  or `Unramified/MaximalUnramified.lean`, next to `LocalField.maximalUnramified`; the three declarations move verbatim.
- **Statement.**
  ```lean
  def Field.absoluteGaloisGroup.inertiaSubgroup (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K] : Subgroup (Field.absoluteGaloisGroup K) :=
    (LocalField.maximalUnramified K (SeparableClosure K)).fixingSubgroup.comap
      (restrictSeparableClosure K : absoluteGaloisGroup K →* Gal(SeparableClosure K/K))
  theorem Field.absoluteGaloisGroup.mem_inertiaSubgroup_iff (σ : Gal(AlgebraicClosure K/K)) :
      σ ∈ inertiaSubgroup K ↔ ∀ x ∈ LocalField.maximalUnramified K (SeparableClosure K),
        σ (x : AlgebraicClosure K) = x
  instance Field.absoluteGaloisGroup.instNormalInertiaSubgroup : (inertiaSubgroup K).Normal
  ```
  It is NSW's inertia group `T = G(K̄|Kⁿʳ)` (Chapter VII; `K̄` the separable closure there, Mathlib's algebraic closure
  here, the two absolute Galois groups being identified by `restrictSeparableClosure`); normality is
  `InfiniteGalois.normal_iff_isGalois` applied to `LocalField.isGalois_maximalUnramified`, pulled back
  (`Subgroup.normal_comap`).
- **Why it matters here.** It is the restriction datum of the restricted product `P^i(K, A)` of NSW VIII §6: at a finite
  place, `H^i_nr(K_v, A) = ContinuousCohomology.unramifiedSubgroup A i v` is the image of the inflation from the unramified
  quotient `G_{K_v} ⧸ I_v` with coefficients `A^{I_v}`. Prospective consumers in this repository: the localisation map
  (`def:pt-localization-map`, a global class is unramified at almost every place: for `v` unramified in a finite layer `L`
  the inertia subgroup fixes the image of `L` in `K̄_v`, a finite unramified extension of `K_v` lying in `K_vⁿʳ` by
  local-cft's `LocalField.eq_unramifiedOfDegree`) and the global pairing (`def:pt-global-pairing`).
- **(b) The universe of CFT_clean's `continuousInf` (an observation, no ask yet).** CFT_clean states
  `ContinuousCohomology.continuousInf` (and `coeffInf`) with the coefficient ring, the group and the carrier of `X` in one
  universe `u` — load-bearing for its `FiniteLayerCocone.lean` performance, per the comment there. The blueprint-pinned
  signature of `ContinuousCohomology.unramifiedSubgroup` leaves the carrier universe of `A` free, so the definition writes
  the inflation out as Mathlib's `ContinuousCohomology.map (QuotientTopGroup.mk I) (TopRep.inflιapp I X) i` with CFT_clean's
  universe-polymorphic `QuotientTopGroup.mk` and `TopRep.inflιapp` — the same term as `continuousInf X i I`, which it is by
  `rfl` for a carrier in `Type` (`ContinuousCohomology.unramifiedSubgroup_inl`). When Mathlib #41545 (`inflApp`) lands
  universe-polymorphic, the definition can call it directly.
- **Not already in local-cft / CFT_clean / Mathlib.** At the pins (local-cft `d74da79`, CFT_clean `cf9c176`, Mathlib
  `b87ed347`): `grep -rn "inertiaSubgroup"` returns no file in local-cft or CFT_clean (local-cft's inertia notions are for
  finite extensions, e.g. `LocalField.wildInertia : Subgroup Gal(L/K)`); in Mathlib it hits only
  `RingTheory/Valuation/RamificationGroup.lean`, `ValuationSubring.inertiaSubgroup`, a subgroup of the decomposition
  subgroup of a valuation subring of the top field — it would need the valuation ring of `K̄`, which Mathlib does not
  provide for a local field — besides `AddSubgroup.inertia` (the kernel of the action modulo an additive subgroup).
- **Retires here.** Nothing sorried.
- **Status.** proposed (proofs ready); nothing filed (one consumer so far — file as an `upstream/local-cft/` series when a
  second in-repo or local-cft consumer of the absolute inertia group appears).
  *Reviewer addendum (gcft-402 review, 2026-12-25, on the reviewed HEAD `69b5525` ⊇ `main` @ `e035247`; verdict approve): the three
  names re-verified by the reviewer (`#print axioms` clean, `#lint` 0 errors in 8, 0 warnings in the gate's build); the kernel closure of
  the seven names of `def:pt-unramified-subgroup` + `restrictedLocalCohomology` walked (`/tmp/gcft402_review/closure.out`): 51 996
  constants, axioms exactly `{propext, Classical.choice, Quot.sound}`, 35 local-cft constants in 4 modules (`GaloisGroupBridge` 9,
  `Unramified.MaximalUnramified` 11, `Foundations.AdicCompletion` 14 — the gateway —, `Unramified.Basic` 1) and 40 CFT_clean constants in 3
  marker-free modules (`ContCohomology.Inflation` 37, `ContinuousInflation` 2, `Topology.Algebra.Group.Quotient` 1); none of local-cft's 8
  soft sites, none of CFT_clean's 808 strict sites reached. Not-in-dependency greps re-run at the pins: no `inertiaSubgroup` in local-cft
  `d74da79` or CFT_clean `cf9c176`; Mathlib `b87ed347` has only `ValuationSubring.inertiaSubgroup` (a subgroup of a decomposition
  subgroup) and `Subgroup.inertia`. NSW re-read: (7.2.14) is the definition `H^i_nr(k, A) = im(H^i(Γ, A^T) → H^i(G_k, A))`, `T = G(k̄|k̃)`
  the inertia group (VII §2 / §5) — cite the number in the docstrings at the cut. Placement: `Unramified/MaximalUnramified.lean` does not
  import `TateDuality/GaloisGroupBridge.lean` (where `restrictSeparableClosure` lives), so the series should target `GaloisGroupBridge.lean`
  or a new `Unramified/InertiaSubgroup.lean` importing both. (b) stands as an observation: a universe-polymorphic `continuousInf` is a
  CFT_clean ask only if a second consumer with a free carrier universe appears; the `rfl` lemma `unramifiedSubgroup_inl` keeps the two
  spellings glued meanwhile. Status unchanged.*

### S107 — degree-`0` continuous cohomology along a change of group: `zeroIso` is natural along `map`, and inflation is onto in degree `0` *(filed by the gcft-403 worker, 2026-12-25, on `main` @ `82befb4` + gcft-403; built in-repo, axiom-clean `[propext, Classical.choice, Quot.sound]`; a CFT_clean dependency-change CANDIDATE (it generalises a CFT_clean staged lemma), so no Part IV M-number; nothing sorried on it)*
- **Target.** CFT_clean first, then Mathlib with the file it stages: `CFT/RepresentationTheory/Homological/ContCohomology/LowDegree.lean`
  ("For Mathlib: naturality of `ContinuousCohomology.zeroIso`", target Mathlib's `ContCohomology/LowDegree.lean`), next to
  `zeroIso_naturality`, for (a); `CFT/RepresentationTheory/Homological/ContCohomology/ContinuousInflation.lean`, next to `continuousInf`,
  for (b) (Mathlib's `ContCohomology/Inflation.lean` once #41545's `inflApp` lands). Both move verbatim.
- **Statement.**
  ```lean
  -- (a) naturality of `H⁰(G, X) ≅ Xᴳ` along a compatible pair `(φ, f)`
  theorem ContinuousCohomology.map_comp_zeroIso_hom {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      {X : TopRep.{v} k G} {Y : TopRep.{v} k H} (φ : H →ₜ* G) (f : TopRep.res φ X ⟶ Y) :
      map φ f 0 ≫ (zeroIso Y).hom = (zeroIso X).hom ≫ TopRep.invariantsResMap (φ : H →* G) f
  -- (b) inflation `H⁰(G ⧸ S, Xˢ) → H⁰(G, X)` is onto
  theorem ContinuousCohomology.surjective_continuousInf_zero {k G : Type u} [Ring k] [TopologicalSpace k]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep.{u} k G) (S : Subgroup G) [S.Normal] :
      Function.Surjective (continuousInf X 0 S).hom
  ```
  (a) is CFT_clean's `zeroIso_naturality` (`(functor k G 0).map f ≫ (zeroIso Y).hom = (zeroIso X).hom ≫ (invariantsFunctor k G).map f`)
  for a change of group, with the same proof (`π_zeroIso_hom`, `cocycles₀Iso_hom_kerι`, `cyclesMap_i`; on a `0`-cocycle `σ` both sides
  evaluate `f ∘ σ ∘ φ` at `1 = φ 1`, by `ContRepresentation.coind₁Res_apply` and `map_one`); the universes are CFT_clean's (the carrier in
  the universe of the group). The discrete analogue in Mathlib is `groupCohomology.map_H0Iso_hom_f`. (b) follows from (a): under
  `zeroIso` the inflation is the inclusion `(Xˢ)^{G ⧸ S} ⊆ Xᴳ`, and a `G`-invariant vector is `S`-invariant and `G ⧸ S`-invariant.
- **Why it matters here.** NSW VIII §5 (before (8.5.2)): `P⁰` is the full product. `ContinuousCohomology.unramifiedSubgroup_zero`
  (`H⁰_nr(K_v, A) = H⁰(K_v, A)` at every place) is (b) at the inertia subgroup, and gives `restrictedLocalCohomologyZeroEquiv`
  (`P⁰(K, A) ≃ₜ+ ∏_v H⁰(K_v, A)`) and `compactSpace_restrictedLocalCohomology_zero` (`def:pt-restricted-product`, gcft-403).
- **Not already in CFT_clean / local-cft / Mathlib.** At the pins (CFT_clean `cf9c176`, local-cft `d74da79`, Mathlib `b87ed347`):
  Mathlib has `ContinuousCohomology.zeroIso` and no lemma about it (`grep -rn zeroIso Mathlib/` hits only its definition, besides the
  unrelated `zeroIsoInitial` / `zeroIsoTerminal`); CFT_clean's only naturality statement is `zeroIso_naturality` (`φ = id`), and no
  lemma about `continuousInf` in degree `0` (its inflation lemmas are the functoriality of the layer system and the degree `≥ 1`
  inflation–restriction sequence); local-cft has none.
- **Retires here.** Nothing sorried; the two declarations leave `PoitouTate/RestrictedProduct.lean` when CFT_clean takes them.
- **Status.** proposed (proofs ready); nothing filed (file as an `upstream/cft/` series with the next CFT_clean proposal touching
  `ContCohomology/LowDegree.lean`, or when a second consumer appears).

*Reviewer addendum (gcft-403 review, 2026-12-26; verdict approve).* Re-verified on the reviewed HEAD `c99e5d4`: both declarations
`[propext, Classical.choice, Quot.sound]`, `#lint in` 0 errors, the module 0 warnings in the gate's build; the kernel closure of the node's nine
`\lean{}` names (53 372 constants) reaches 55 CFT_clean constants in 7 marker-free modules — the share of these two lemmas is `ContCohomology.LowDegree`
4 (`π_zeroIso_hom`, `π_zeroIso_hom_assoc`, `cocycles₀Iso_hom_kerι`, `cocycles₀Iso.eq_1`), `ContinuousInflation` 2 and the `Inflation` family — so the
series is marker-neutral for CFT_clean by construction. Not-in-dependency greps re-run at the pins: Mathlib `b87ed347` has `zeroIso` (l. 86 of
`ContCohomology/LowDegree.lean`) and no lemma about it; CFT_clean `cf9c176e` has `zeroIso_naturality` only (`φ = id`) and no degree-`0` statement on
`continuousInf`. The proof of (a) is CFT_clean's `zeroIso_naturality` line by line plus one `ContRepresentation.coind₁Res_apply` / `map_one φ` step, so
at the cut `zeroIso_naturality` should become the `φ = ContinuousMonoidHom.id G` corollary of (a) (and `zeroNatIso` keep its proof through it);
(b) depends on (a), so either `ContinuousInflation.lean` imports `LowDegree.lean` or both go in one new `ContCohomology/InflationLowDegree.lean`.
**Numbering:** the in-flight gcft-413 branch also files an "S107" (its reviewer's local-cft candidate); `main` @ `82befb4` ends at S106, so
whichever branch merges second renumbers to S108 (index row, section heading, task `notes:`, `TechDebt.md` texts). Status unchanged.

*Worker addendum (gcft-406, 2026-12-26, on `main` @ `b5fab5d` + gcft-406; no new S-number).* A third declaration of the same family, a
corollary of (a), built in-repo in `PoitouTate/ShaDuality.lean` (`thm:pt-sha-finite`), axiom-clean `[propext, Classical.choice, Quot.sound]`,
`#lint` 0 errors, nothing sorried on it:
```lean
-- (c) restriction is injective on `H⁰`: under `zeroIso` it is the inclusion `Xᴳ ⊆ X^{φ(H)}`
theorem ContinuousCohomology.map_zero_injective {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (X : TopRep.{v} k G) (φ : H →ₜ* G) :
    Function.Injective (map φ (𝟙 (TopRep.res (φ : H →* G) X)) 0).hom
```
Its consumer is `ContinuousCohomology.tateShafarevich_zero_eq_bot` (`Ш⁰(K, A) = 0` for every `A`). It moves with (a) at the cut (same file,
same universes: the carrier in the universe of the group, as CFT_clean's `π_zeroIso_hom` / `cocycles₀Iso_hom_kerι`, which is why
`tateShafarevich_zero_eq_bot` takes `A : TopRep.{0}`; a carrier-polymorphic version needs those two CFT_clean lemmas generalised first).
The discrete analogue in Mathlib is the injectivity of `groupCohomology.map` in degree `0` read off `groupCohomology.map_H0Iso_hom_f`.
Status unchanged.

### S108 — NSW's `K̄ˣ` over Mathlib's absolute Galois group; the Brauer–Sha bridge for perfect and for arbitrary fields *(filed by the reviewer at the gcft-413 review, 2026-12-25, on the reviewed HEAD `fa71c2a` merged with `main` @ `82befb4` as `a4a5906`; the five declarations built in-repo by the gcft-413 worker, axiom-clean `[propext, Classical.choice, Quot.sound]`; a local-cft dependency-change CANDIDATE, so no Part IV M-number; nothing sorried on them; renumbered S107 → S108 at the gcft-413 worker's merge of `main` @ `6dc35aa`, where gcft-403 had taken S107)*
- **Target.** local-cft, not Mathlib: `LocalClassFieldTheory/TateDuality/AbsoluteGaloisGroupDuality.lean`, next to
  `Field.absoluteGaloisGroup.unitsRepHom_injective` / `unitsRepResHom` (the two `Field.absoluteGaloisGroup` lemmas and the abbrev) and
  next to `LocalField.continuousCohomologyShaIso` (the two isomorphisms, whose proof is the positive-degree half of that one with the
  coefficient fixed; they need no local-field hypothesis). The five declarations move verbatim
  (`GlobalClassFieldTheory/PoitouTate/GmTemplate.lean`, ll. 72–186 on `a4a5906`).
- **Statement.**
  ```lean
  theorem Field.absoluteGaloisGroup.unitsRepHom_surjective (K : Type) [Field K] [PerfectField K] :
      Function.Surjective (unitsRepHom K)
  theorem Field.absoluteGaloisGroup.isIso_unitsRepResHom (K : Type) [Field K] [PerfectField K] :
      IsIso (unitsRepResHom K)
  /-- NSW's `K̄ˣ`, `K̄` a separable closure, as a module over Mathlib's `Aut(K̄/K)`. -/
  abbrev Field.absoluteGaloisGroup.sepUnitsRep (K : Type) [Field K] : Rep ℤ (absoluteGaloisGroup K) :=
    Rep.res (absoluteGaloisGroupEquivGalSepGeneral K).toMulEquiv.toMonoidHom (SeparableClosure.unitsRep K)
  def ContinuousCohomology.continuousCohomologyUnitsRepIso (K : Type) [Field K] [PerfectField K] (n : ℕ) (hn : 1 ≤ n) :
      (forgetTopModuleCat ℤ).obj (continuousCohomology n (discreteModel (Field.absoluteGaloisGroup.unitsRep K))) ≅
        tateProfinite (SeparableClosure.unitsRep K) n
  def ContinuousCohomology.continuousCohomologySepUnitsRepIso (K : Type) [Field K] (n : ℕ) (hn : 1 ≤ n) :
      (forgetTopModuleCat ℤ).obj (continuousCohomology n (discreteModel (Field.absoluteGaloisGroup.sepUnitsRep K))) ≅
        tateProfinite (SeparableClosure.unitsRep K) n
  ```
  Routes: `Algebra.IsAlgebraic.isSeparable_of_perfectField` + `separableClosure.eq_top_iff` for the surjectivity; `Rep.mono_iff_injective` /
  `Rep.epi_iff_surjective` + `isIso_of_mono_of_epi` for the isomorphism; the isos are `continuousCohomologyTransportDiscreteModel` along
  `absoluteGaloisGroupEquivGalSepGeneral`, then `(tateProfiniteContinuousCohomologyIso _ _ n _).symm`, then CFT_clean's
  `tateProfiniteMapIso` of the coefficient isomorphism (`asIso (unitsRepResHom K)` composed with `toRepDiscreteModelIso`, resp.
  local-cft's `resSymmResHom`).
- **Why it matters here — and the warning for local-cft.** NSW write `K̄` for a SEPARABLE closure (VI §1: "It depends on the choice of a
  separable closure K̄|K"; VIII §1: "k̄ a separable closure of k"), so NSW's `H²(K, K̄ˣ) ≅ Br K` (6.3.4) holds for every field. Mathlib's
  `Field.absoluteGaloisGroup K` acts on the ALGEBRAIC closure, and local-cft's `Field.absoluteGaloisGroup.unitsRep K =
  Rep.ofAlgebraAutOnUnits K (AlgebraicClosure K)` is the unit group of the algebraic closure — the two coincide exactly for `K` perfect
  (`isIso_unitsRepResHom`). For `K` of characteristic `p`, `x ↦ xᵖ` is an automorphism of the `Aut(K̄/K)`-module `K̄ˣ` (Frobenius is
  injective on a field and onto on an algebraically closed one), so `p • 𝟙` is an isomorphism on every `Hⁿ_cont(Aut(K̄/K), K̄ˣ)` — the group
  is uniquely `p`-divisible, it is `Br(K)(p')` (NSW (6.3.6)) — whereas `Br K = tateProfinite (SeparableClosure.unitsRep K) 2` has `p`-torsion
  for every global field of characteristic `p` (local invariants `1/p`, `−1/p` at two places, `IsGlobalField.brauerGroup_exact`). The
  gcft-413 worker machine-checked `IsEmpty (… ≅ …)` for the `unitsRep`-coefficient bridge over every global field of characteristic `p`
  (scratch file reproduced verbatim in `tasks/gcft-413-pt-gm-brauer-bridge.yaml`; re-run by the reviewer: axiom-clean). The SAME applies
  to a nonarchimedean local field of characteristic `p` (`𝔽_q((t))`: `Br K = ℚ/ℤ` has `p`-torsion): any future local-cft statement
  identifying `H²_cont(Aut(K̄/K), unitsRep K)` with `Br K` must take the coefficient `sepUnitsRep K` (or assume `PerfectField K`).
  local-cft's existing Stage 6 statements are safe: `continuousCohomologyShaIso` is generic in the coefficient, and the Cartier dual
  `Hom(A, K̄ˣ)` of a FINITE `A` sees only roots of unity, which are separable (`isIso_ihom_map_unitsRepResHom`, local-cft's own remark).
- **Not already in local-cft / CFT_clean / Mathlib.** At the pins (local-cft `d74da79`, CFT_clean `cf9c176`, Mathlib `b87ed347`):
  `grep -rn "unitsRepHom_surjective\|isIso_unitsRepResHom\|sepUnitsRep\|continuousCohomologyUnitsRepIso\|continuousCohomologySepUnitsRepIso"`
  returns no file in any of the three; local-cft's `AbsoluteGaloisGroupDuality.lean` has `unitsRepHom_injective`, `exists_unitsRepHom_apply_eq`
  (the torsion of `K̄ˣ` lies in `(Kˢᵉᵖ)ˣ`) and `isIso_ihom_map_unitsRepResHom` (finite `A`), and its docstrings record "ι itself is an
  isomorphism only for `K` perfect" without proving the perfect case; Mathlib has `Rep.ofAlgebraAutOnUnits` and `separableClosure.eq_top_iff`
  but no `Aut(K̄/K)`-module `(Kˢᵉᵖ)ˣ`.
- **Retires here.** Nothing sorried. Realises `def:pt-gm-brauer-bridge` once its coefficient is NSW's (`continuousCohomologySepUnitsRepIso K 2`
  is `globalBrauerShaIso` with `sepUnitsRep`; `continuousCohomologyUnitsRepIso K 2` is the number-field specialisation of the scaffold's
  original statement).
- **Status.** proposed (proofs ready); nothing filed (one consumer so far — cut an `upstream/local-cft/` series when a second consumer of
  the `(Kˢᵉᵖ)ˣ`-over-`Aut(K̄/K)` coefficient appears, e.g. `thm:pt-gm-i2`'s local comparison `H²(G_{K_v}, (Kˢᵉᵖ)ˣ) → Br K_v`).
- **Reviewer addendum (gcft-413 SECOND review, 2026-12-26, on the reviewed HEAD `5a5338d` ⊇ `main` @ `6dc35aa`, no reviewer merge; verdict
  approve).** The "Retires here" clause now HOLDS on `main`-to-be: `ContinuousCohomology.globalBrauerShaIso (K : Type) [Field K]` is
  `continuousCohomologySepUnitsRepIso K 2 one_le_two` over `discreteModel (sepUnitsRep K)` (the `IsGlobalField` hypothesis dropped as unused —
  the bridge is field-generic, as NSW's (6.3.4) is), axiom-clean, `def:pt-gm-brauer-bridge` `\leanok`; census 13 → 12. The five declarations
  re-verified by me on the revised tree: `#print axioms` ×5 `[propext, Classical.choice, Quot.sound]` (×6 with the bridge), `#lint in` the
  module 0 errors; the kernel closure of the six names re-walked (`/tmp/gcft413-review2/closure.out`: 40 312 constants, 658 CFT_clean in 30
  modules, 68 local-cft in 7 — the two isos lean on local-cft's `continuousCohomologyTransportDiscreteModel` / `tateProfiniteContinuousCohomologyIso`
  / `resSymmResHom` / `isDiscrete_res_continuousMulEquiv` / `toRepDiscreteModelIso` / `resGalSep`, exactly the API next to which they would
  live). Two cut-time notes: (i) with `sepUnitsRep` in local-cft, `continuousCohomologySepUnitsRepIso` is the natural `n ≥ 1` restatement of
  the positive-degree half of `LocalField.continuousCohomologyShaIso` for the coefficient `(Kˢᵉᵖ)ˣ` — consider stating it there for a general
  discrete `B : Rep ℤ Gal(Kˢᵉᵖ/K)` (`Hⁿ_cont(Aut(K̄/K), Rep.res φ B) ≅ Ĥⁿ(Gal(Kˢᵉᵖ/K), B)`), of which the `(Kˢᵉᵖ)ˣ` and the perfect-field
  `unitsRep` cases are instances; (ii) the WARNING clause (the `unitsRep` coefficient is `Br(K)(p')` in characteristic `p`) belongs in the
  docstring of local-cft's `Field.absoluteGaloisGroup.unitsRep` at the cut. Status unchanged (proposed; one consumer; the series is cut when
  gcft-414's local comparison — or any other second consumer — appears).
### S109 — the localisation lands in the restricted product: unramified roots over a local field, the absolute Galois group, inflation for discrete `TopRep`s *(filed by the gcft-404 worker, 2026-12-26, on `main` @ `6dc35aa` + gcft-404; built in-repo, axiom-clean `[propext, Classical.choice, Quot.sound]`; local-cft, Mathlib and CFT_clean CANDIDATES; nothing sorried on them)*
- **Target.** (a) local-cft `LocalClassFieldTheory/Unramified/MaximalUnramified.lean`, next to `eq_unramifiedOfDegree` (it uses
  `galResidueHom` / `natCard_residueGal_eq_inertiaDeg` of `Unramified/Basic.lean`, already imported there, and Mathlib's
  `IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub` of `RingTheory/Henselian.lean`); (b) Mathlib `FieldTheory/AbsoluteGaloisGroup.lean`,
  next to `Field.absoluteGaloisGroup.map` (the second lemma needs `FieldTheory/PurelyInseparable/Basic` for `IsPurelyInseparable.pow_mem`);
  (c) CFT_clean `CFT/RepresentationTheory/Homological/ContCohomology/JointSurjectivity.lean` (next to `exists_layer_continuousInf_eq`) and
  `ContinuousInflation.lean` (next to `coeffInfl` / `continuousInflationMap_comp_continuousInf`). All move verbatim.
- **Statement.**
  ```lean
  -- (a) roots of a monic integral polynomial with separable reduction are unramified
  theorem LocalField.mem_maximalUnramified_of_aeval_eq_zero (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (Ω : Type) [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] {g a b : 𝒪[F][X]}
      (hg : g.Monic) (hab : a * g + b * derivative g = 1) {β : Ω}
      (hβ : aeval β (g.map (algebraMap 𝒪[F] F)) = 0) : β ∈ maximalUnramified F Ω
  -- (b) `map f` is restriction along an embedding of algebraic closures; open subgroups of `G_K`
  theorem Field.absoluteGaloisGroup.exists_ringHom_map_apply {K L : Type*} [Field K] [Field L] (f : K →+* L) :
      ∃ ι : AlgebraicClosure K →+* AlgebraicClosure L,
        (∀ c : K, ι (algebraMap K (AlgebraicClosure K) c) = algebraMap L (AlgebraicClosure L) (f c)) ∧
        ∀ (σ : Gal(AlgebraicClosure L/L)) (x : AlgebraicClosure K), ι (AlgEquiv.toAlgHom (map f σ) x) = σ (ι x)
  theorem Field.absoluteGaloisGroup.exists_finset_isSeparable_of_isOpen {K : Type*} [Field K]
      {U : Subgroup (absoluteGaloisGroup K)} (hU : IsOpen (U : Set (absoluteGaloisGroup K))) :
      ∃ s : Finset (AlgebraicClosure K), (∀ y ∈ s, IsSeparable K y) ∧
        ∀ σ : Gal(AlgebraicClosure K/K), (∀ y ∈ s, σ y = y) → σ ∈ U
  -- (c) inflation for discrete `TopRep`s, and inflation vs restriction
  theorem ContinuousCohomology.exists_layer_continuousInf_eq_of_discreteTopology {k G : Type u} [CommRing k]
      [TopologicalSpace k] [DiscreteTopology k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [TotallyDisconnectedSpace G] (X : TopRep.{u} k G) [DiscreteTopology X] (hX : IsDiscrete (TopRep.toRep X)) (n : ℕ)
      (ξ : continuousCohomology n X) :
      ∃ (U : OpenNormalSubgroup G) (ξU : continuousCohomology n ((TopRep.relInvariantsFunctor k (U : Subgroup G)).obj X)),
        (continuousInf X n (U : Subgroup G)).hom ξU = ξ
  def ContinuousCohomology.coeffInfRes (X : TopRep.{u} k G) (φ : H →ₜ* G) (N : Subgroup H) [N.Normal]
      (M : Subgroup G) [M.Normal] (h : N ≤ M.comap φ) :
      TopRep.res (QuotientTopGroup.map N M φ h) ((TopRep.relInvariantsFunctor k M).obj X) ⟶
        (TopRep.relInvariantsFunctor k N).obj (TopRep.res (φ : H →* G) X)
  theorem ContinuousCohomology.continuousInf_comp_map (X : TopRep.{u} k G) (φ : H →ₜ* G) (N : Subgroup H) [N.Normal]
      (M : Subgroup G) [M.Normal] (h : N ≤ M.comap φ) (n : ℕ) :
      continuousInf X n M ≫ map φ (𝟙 (TopRep.res (φ : H →* G) X)) n =
        map (QuotientTopGroup.map N M φ h) (coeffInfRes X φ N M h) n ≫ continuousInf (TopRep.res (φ : H →* G) X) n N
  ```
  (a) The splitting field `E ⊆ Ω` of `g` is Galois; an automorphism acting trivially on the residue field fixes every root `r` (`σ r ≡ r`
  and `g'(r)` is a unit, `b(r) g'(r) = 1`), so local-cft's `galResidueHom` is injective, hence bijective, `f(E/F) = [E : F]` and
  `E = F_{[E:F]} ⊆ Fⁿʳ`. (b) `ι` is the `IsAlgClosed.lift` that `map` chooses (`AlgEquiv.restrictNormal_commutes`); the second is the Krull
  basis (`krullTopology_mem_nhds_one_iff`) plus `q`-th powers of a basis of `E`. (c) The first transports CFT_clean's
  `exists_layer_continuousInf_eq` along the identity `X ≅ discreteModel (toRep X)` (both discrete); the second is `map_comp` + CFT_clean's
  `map_congr` (the shape of CFT_clean's `map_comp_map_congr`), with `coeffInfRes` CFT_clean's `coeffInfl` for a change of group (for `φ = id`
  and `N ≤ M` it is `coeffInfl`).
- **Why it matters here.** NSW (8.6.1): for a discrete `G_K`-module `A`, the restrictions of a class of `H^i(G_K, A)` are unramified at
  almost all places, so the localisation `λ^i : H^i(G_K, A) → P^i(K, A)` of (8.6.2) exists.
  `ContinuousCohomology.eventually_map_mem_unramifiedSubgroup` is that statement (any discrete `A`, all places), from (c) (the class is
  inflated from a finite layer `G_K ⧸ U`, NSW (1.2.5)), (b)+(a) (`I_v` maps into `U` at almost all `v`:
  `IsGlobalField.FinitePlace.eventually_map_mem_of_mem_inertiaSubgroup`) and (c) again (`map_continuousInf_mem_unramifiedSubgroup`).
- **Not already in CFT_clean / local-cft / Mathlib.** At the pins (CFT_clean `cf9c176`, local-cft `d74da79`, Mathlib `b87ed347`): Mathlib's
  `Field.absoluteGaloisGroup.map` has no lemma (its `@[simps!]` generates none: `#print prefix` shows only `_proof_*`), and no statement of
  (b)'s second form (`krullTopology_mem_nhds_one_iff` is the finite-extension form); local-cft has no membership criterion for
  `maximalUnramified` (`grep mem_maximalUnramified` empty; its lemmas are about `X^{q^n} - X`); CFT_clean states the joint surjectivity
  for `discreteModel A` only, and its change-of-group coefficient maps (`continuousCoeffLayerRes`) are for subgroups of `G` and discrete models.
- **Retires here.** Nothing sorried; the six declarations leave `PoitouTate/Localization.lean` when their targets take them.
- **Status.** proposed (proofs ready); nothing filed (no global declaration is sorried on them, so no `upstream/` series yet). **Numbering:**
  S108 on the branch (commit `1d950c3`), **S109** since the worker's merge with `main` @ `3b95bc7`, where gcft-413 had meanwhile taken S108
  (the commit message of `1d950c3`, kept verbatim, says S108 and means this section).
- **Reviewer addendum (gcft-404 review, 2026-12-26; verdict request_changes on the pinned `localizationCochain`, not on these).** Re-verified: `#print axioms` ×6 clean, `#lint in` 0 errors, 0 own-module warnings; the closure of the ten names (65 923 constants) reaches 345 CFT_clean constants in 15 marker-free modules (0 strict, 12 soft `change` behind `exists_layer_continuousInf_eq`) and 124 local-cft constants in 7 modules (0 of 8 soft sites); the not-in-dependency greps re-run at the pins as the section states. **(b) is M90** in `TechDebt.md` Part IV (the Mathlib half; cut-time shape: a named `absoluteGaloisGroup.mapEmbedding f` with a `@[simp]` equation instead of the existential). (a): `Unramified/MaximalUnramified.lean` needs only `Mathlib.RingTheory.Henselian` added to host it. (c): at the cut state CFT_clean's `coeffInfl` as the `φ = id` special case of `coeffInfRes` rather than keeping both. After the gcft-404 revision (the authorised correction `[DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A))` on `localizationCochain`, body `eventually_map_mem_unramifiedSubgroup`), these six carry the realised `def:pt-localization-map`; the trigger for an `upstream/` series stays a second consumer or the operator's cut. Status unchanged.
- **Reviewer addendum (gcft-404 SECOND review, 2026-12-26, on `edd70b1` ⊇ `main` @ `3b95bc7`; verdict approve).** The "Retires here" clause now
  holds: `ContinuousCohomology.localizationCochain` is REALISED with the authorised signature and the body `eventually_map_mem_unramifiedSubgroup A hA i x`,
  `def:pt-localization-map` is `\leanok` (twelve axiom-clean names, incl. the new `continuous_localizationCochain`), census 12 → 11. The six
  declarations are unchanged since the first review (re-verified: `#print axioms` ×12 clean, `#lint in` 0 errors in 13 declarations, closure
  re-walked — 356 CFT_clean constants in 18 marker-free modules, the 11 new ones behind `discreteTopology_continuousCohomology_of_discrete`;
  124 local-cft constants, listing identical). Still one consumer; the series is cut at the second (`def:pt-global-pairing`'s "unramified
  classes annihilate each other", which will want (a) and (c) again) or the operator's cut. Status unchanged.

### S110 — the global pairing's generic ingredients: the sum pairing of restricted products, the embedding under `absoluteGaloisGroup.map`, the Cartier dual along a field extension *(filed by the gcft-407 worker, 2026-12-26, on `main` @ `3b95bc7` + gcft-407; built in-repo, axiom-clean `[propext, Classical.choice, Quot.sound]`; (a), (b) Mathlib-shaped, (c) a local-cft dependency-change CANDIDATE; nothing sorried on them; if an in-flight branch also files an "S109", whichever merges second renumbers — renumbered S109 → **S110** at the gcft-407 worker's merge of `main` @ `7da3385` (revision session, 2026-12-26), where gcft-404 had taken S109 / M90; the gcft-407 commits up to `899d558` and the review discussion say "S109" for this entry)*
- **Target.** (a) Mathlib `Mathlib/Topology/Algebra/RestrictedProduct/Basic.lean`, after the algebraic instances (it needs
  `Mathlib/Algebra/BigOperators/Finprod.lean`). (b) Mathlib `Mathlib/FieldTheory/AbsoluteGaloisGroup.lean`, right after
  `Field.absoluteGaloisGroup.map` (whose docstring says "this depends on an arbitrary choice of embedding of the algebraic closures": (b)
  names that embedding and states the two properties every consumer needs; the in-flight gcft-404 branch proves their existential
  form, `Field.absoluteGaloisGroup.exists_ringHom_map_apply`, for `def:pt-localization-map` — at the cut, one statement). (c) local-cft
  `LocalClassFieldTheory/TateDuality/AbsoluteGaloisGroupDuality.lean`, next to `Field.absoluteGaloisGroup.unitsRepResHom`,
  `isIso_ihom_map_unitsRepResHom` and `LocalField.cartierDualShaResIso`, of which it is the analogue along a field extension. All move
  verbatim from `GlobalClassFieldTheory/PoitouTate/GlobalPairing.lean`.
- **Statement.**
  ```lean
  -- (a)
  theorem RestrictedProduct.hasFiniteSupport_pairing_apply (B : ∀ i, M i →+ N i →+ R)
      (hB : ∀ᶠ i in Filter.cofinite, ∀ x ∈ P i, ∀ y ∈ Q i, B i x y = 0)
      (x : Πʳ i, [M i, P i]) (y : Πʳ i, [N i, Q i]) : Function.HasFiniteSupport fun i => B i (x i) (y i)
  noncomputable def RestrictedProduct.sumPairing (B : ∀ i, M i →+ N i →+ R)
      (hB : ∀ᶠ i in Filter.cofinite, ∀ x ∈ P i, ∀ y ∈ Q i, B i x y = 0) :
      Πʳ i, [M i, P i] →+ Πʳ i, [N i, Q i] →+ R   -- (x, y) ↦ ∑ᶠ i, B i (x i) (y i)   (`sumPairing_apply`, rfl)
  -- (b)
  noncomputable def Field.absoluteGaloisGroup.mapEmbedding (f : F →+* L) : AlgebraicClosure F →+* AlgebraicClosure L
  theorem Field.absoluteGaloisGroup.mapEmbedding_algebraMap (f : F →+* L) (c : F) :
      mapEmbedding f (algebraMap F (AlgebraicClosure F) c) = algebraMap L (AlgebraicClosure L) (f c)
  theorem Field.absoluteGaloisGroup.mapEmbedding_map_apply (f : F →+* L) (σ : Gal(AlgebraicClosure L/L))
      (x : AlgebraicClosure F) :
      mapEmbedding f (DFunLike.coe (F := Gal(AlgebraicClosure F/F)) (map f σ) x) = σ (mapEmbedding f x)
  -- (c)  (F L : Type)
  noncomputable def Field.absoluteGaloisGroup.unitsRepMap (f : F →+* L) :
      Rep.res (map f : absoluteGaloisGroup L →* absoluteGaloisGroup F) (unitsRep F) ⟶ unitsRep L
  theorem Field.absoluteGaloisGroup.isIso_ihom_map_unitsRepMap (f : F →+* L) (B : Rep ℤ (absoluteGaloisGroup L))
      [Finite B] : IsIso ((Rep.ihom B).map (unitsRepMap f))
  noncomputable def LocalField.resCartierDualShaIso (f : F →+* L) (A : TopRep ℤ (Field.absoluteGaloisGroup F)) [Finite A] :
      TopRep.res (Field.absoluteGaloisGroup.map f : _ →* _) (cartierDualSha F A) ≅
        cartierDualSha L (TopRep.res (Field.absoluteGaloisGroup.map f : _ →* _) A)
  ```
  plus `coe_unitsRepMap_apply` (rfl), `unitsRepMap_injective`, `exists_unitsRepMap_apply_eq` (every root of unity of `L̄` comes from
  `F̄`: it is a root of `Xⁿ - 1`, which splits over `F̄`, `Polynomial.Splits.mem_range_of_isRoot`), `LocalField.resCartierDualRepIso` (the
  `Rep`-level iso: local-cft's `TateCohomology.resHomRepIso` — written "CFT_clean's" until the gcft-407 revision —, then `asIso` of the
  postcomposition) and `resCartierDualShaIso_hom_apply` (rfl: `φ ↦ ι ∘ φ`). The `TopRep` iso is CFT_clean's `ContinuousCohomology.discreteModelResMap` of the `Rep` iso, with the inverse
  written out (both sides are discrete).
- **Why it matters here.** NSW VIII §6: the global pairing `P^i(K, A') × P^{2-i}(K, A) → ℚ/ℤ` is the sum of the local pairings, and
  the factor of `P^i(K, A')` at `v` is the cohomology of the GLOBAL Cartier dual restricted to `G_{K_v}` — not the LOCAL Cartier dual of
  the restriction, on which local-cft's `LocalField.localTatePairingSha` (NSW (7.2.6)) and `localTatePairingSha_res_perfect` are stated.
  (c) at `f = algebraMap K K_v` identifies the two (`ContinuousCohomology.localRestrictionCartierDualShaIso`), so local duality applies to
  the factors of `P^i` (`ContinuousCohomology.localTatePairingFinitePlace`); (a) is the summation. Every later use of local duality at a
  place (`def:pt-duality-map`, `thm:pt-global-pairing-perfect`, `thm:pt-gm-i2`) goes through (c).
- **Not already in Mathlib / CFT_clean / local-cft.** At the pins (Mathlib `b87ed347`, CFT_clean `cf9c176`, local-cft `d74da79`):
  Mathlib's `Topology/Algebra/RestrictedProduct/` has no pairing and no `finsum` (`grep -rn "finsum\|Pairing"` empty there);
  `Field.absoluteGaloisGroup.map` is defined with `IsAlgClosed.lift` inside a `letI` and has only the `@[simps!]` lemmas
  `map_toFun_apply` / `map_toFun_symm_apply`, no name for the embedding and no equivariance lemma; local-cft's comparison
  `cartierDualShaResIso` is along `Aut(K̄/K) ≃ Gal(Kˢᵉᵖ/K)` (one field), and `grep -rn "IsAlgClosed.lift"` in local-cft hits only
  `InvariantMap/Basic.lean` / `Compatibility.lean` (finite-extension embeddings, unrelated); CFT_clean has neither.
- **Retires here.** Nothing sorried. They are the realised part of `def:pt-global-pairing`; `globalTatePairing` itself stays sorried
  (task gcft-407 notes: a local Tate pairing at the archimedean places and the annihilation half of NSW (7.2.15) at almost every place
  are missing; the third missing input of session 1, the `A`-hypotheses of the scaffold, was added to its signature at the gcft-407
  revision).
- **Status.** proposed (proofs ready); nothing filed ((c) is cut as an `upstream/local-cft/` series together with S108 when the second
  consumer — the duality map or the `i = 2` template — lands).
- **Reviewer addendum (gcft-407 review, 2026-12-26, verdict request_changes — on the pinned `globalTatePairing`, not on these).** All 16 names
  re-verified (`#print axioms` ×16 clean, `#lint in` 0 errors in 18, from-source recompile: the two anchored `sorry` notices only); (b) verified against
  Mathlib's `absoluteGaloisGroup.map` source — `mapEmbedding f` is literally the `IsAlgClosed.lift` the `letI` hides, so (b) is the right Mathlib ask
  (name the choice, state its two properties); (a) is Mathlib-only in the kernel closure; (c)'s closure reaches only marker-free CFT_clean modules
  (`ContCohomology.TopologicalModels` / `FiniteLayerResSquare` / `Functoriality`, `TateCohomology.Duality.HomRep` / `Duality.TopologicalPairing`) and two
  local-cft modules (`TateDuality.AbsoluteGaloisGroupDuality` — where `TateCohomology.resHomRepIso` actually lives, pace this entry's text, which said "CFT_clean's" until the gcft-407 revision —,
  `ContCohomologyBridge`), none of local-cft's 8 soft sites — the heavy inherited debt of the review (51 strict CFT_clean sites, 25 `erw`, 5
  local-cft soft sites) enters through `localTatePairingFinitePlace` = local-cft's `localTatePairingSha`, the node's prescribed seam, and is recorded in
  `TechDebt.md` Part III, not against this entry. (a)/(b) numbered **M90** in Part IV (now **M91**, see the heading). **Collision**: the in-flight gcft-404 branch also files "S109" and "M90";
  whichever merges second renumbers to S110 / M91. Cut-time: the gcft-404 existential `exists_ringHom_map_apply` is a two-line corollary of (b) — one
  statement at the cut, (b)'s; (c) travels with S108 when `def:pt-duality-map` / `thm:pt-gm-i2` consumes it. Status unchanged.
- **Worker addendum (gcft-407 revision, 2026-12-26).** The attribution corrected above (`TateCohomology.resHomRepIso` is local-cft's; also in the
  module docstring and in `resCartierDualRepIso`'s docstring); the review's signature move applied to `globalTatePairing` and
  `globalTatePairing_perfect` (`[Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A))`, local-cft's shape), which consumes (c) at
  the finite places unchanged. No S110 name or statement changed (the optional type-ascription spelling of `mapEmbedding_map_apply`'s statement
  does not elaborate — the ascription inserts no `CoeFun` through the non-reducible `absoluteGaloisGroup F` — so `DFunLike.coe (F := …)`
  stays). Status unchanged.
- **Reviewer addendum (gcft-407 SECOND review, 2026-12-26, on `f56c937` ⊇ `main` @ `7da3385`, no reviewer merge; verdict approve — task still
  `open`).** The signature move re-verified: `globalTatePairing` / `globalTatePairing_perfect` now carry local-cft's `[Finite A]
  [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A))` (re-read against `localTatePairingSha` at `d74da79f`), bodies `sorry`; the S110
  names unchanged — statements and proofs byte-identical to `f93e9c8` (the Lean diff since the first review read in full), `#print axioms` ×16
  `[propext, Classical.choice, Quot.sound]` by my run, `#lint in` 0 errors in 18, from-source recompile: the two anchored `sorry` notices only;
  the renumbering S109 → S110 / M90 → M91 at the worker's merge audited (index row, this heading, `TechDebt.md` Part IV **M91**, the task
  `notes:`; the two ledger files insertion-only against `main`). The worker's two "not free" findings confirmed and recorded as a `TechDebt.md`
  Part II note (`letI` in a tactic block trips `linter.style.haveILetI`; no `CoeFun` through the non-reducible `absoluteGaloisGroup F`). The
  "Retires here" clause unchanged: `globalTatePairing` itself stays sorried pending the operator's two new nodes (an archimedean local Tate
  pairing, NSW (7.2.17); the annihilation half of NSW (7.2.15) a.e. — its LOCAL half a local-cft dependency change by rule 8, which will want
  (c) and S109(a) again). Cut-time: with gcft-404's M90 now on the same tree, (b)'s named `mapEmbedding` + `mapEmbedding_map_apply` is the one
  statement and `exists_ringHom_map_apply` its two-line corollary. Status unchanged (proposed; one consumer each).

- **Worker addendum (gcft-407 session 3, 2026-12-26).** The "Retires here" clause moved: `ContinuousCohomology.globalTatePairing` is
  realised — `RestrictedProduct.sumPairing` ((a)) of the local pairings at all places, the finite-place summand through (c) unchanged
  — and reaches `sorryAx` only through the local annihilation statement `LocalField.localTatePairingSha_unramified_eq_zero` (S111(c)).
  No S110 name or statement changed.

### S111 — the archimedean summand of the global pairing (discrete models, inflation naturality, `K̄_w ≅ ℂ`, discreteness of `G_{K_w}`) and the local annihilation of unramified classes *(filed by the gcft-407 worker, session 3, 2026-12-26, on `main` @ `7da3385` + gcft-407; (a), (b) built in-repo, axiom-clean `[propext, Classical.choice, Quot.sound]`; (a) CFT_clean, (b) Mathlib, (c) local-cft CANDIDATES; (c) is a `sorry` — the one remaining hole of `ContinuousCohomology.globalTatePairing`)*

- **Target.** (a) CFT_clean: `ContinuousCohomology.continuousInf_naturality` in
  `CFT/RepresentationTheory/Homological/ContCohomology/ContinuousInflation.lean`, after `continuousInflationMap_comp_continuousInf`;
  `ContinuousCohomology.isoDiscreteModel` next to `discreteModel` (local-cft's `ContinuousCohomology.isoResDiscreteModel`,
  `TateDuality/ContCohomologyBridge.lean`, is the same identity along a group isomorphism, and could be restated through it). (b) Mathlib
  `Mathlib/NumberTheory/NumberField/Completion/InfinitePlace.lean`, after `ringEquivRealOfIsReal` (the discreteness instance needs
  `Mathlib/FieldTheory/KrullTopology.lean`'s `krullTopology_discreteTopology_of_finiteDimensional` and `FieldTheory/AbsoluteGaloisGroup`).
  (c) local-cft `LocalClassFieldTheory/TateDuality/AbsoluteGaloisGroupDuality.lean`, after `localTatePairingSha_perfect`, together with
  S106's `Field.absoluteGaloisGroup.inertiaSubgroup`. All from `GlobalClassFieldTheory/PoitouTate/GlobalPairing.lean`.
- **Statement.**
  ```lean
  -- (a)  {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k] [Group G]
  noncomputable def ContinuousCohomology.isoDiscreteModel (X : TopRep k G) [DiscreteTopology X] :
      X ≅ discreteModel (TopRep.toRep X)            -- the identity of the carrier, both ways
  theorem ContinuousCohomology.continuousInf_naturality {X Y : TopRep.{u} k G} (f : X ⟶ Y) (S : Subgroup G) [S.Normal]
      (n : ℕ) : continuousInf X n S ≫ map (ContinuousMonoidHom.id G) f n =
        map (ContinuousMonoidHom.id (G ⧸ S)) ((TopRep.relInvariantsFunctor k S).map f) n ≫ continuousInf Y n S
  -- (b)  {K : Type} [Field K] (w : NumberField.InfinitePlace K)
  theorem NumberField.InfinitePlace.Completion.exists_extensionEmbedding_eq_ofReal (r : ℝ) :
      ∃ x : w.Completion, extensionEmbedding w x = r
  abbrev NumberField.InfinitePlace.Completion.algebraComplex : Algebra w.Completion ℂ := (extensionEmbedding w).toAlgebra
  theorem NumberField.InfinitePlace.Completion.isAlgClosure_complex :
      letI := algebraComplex w; IsAlgClosure w.Completion ℂ        -- with `finiteDimensional_complex`
  noncomputable def NumberField.InfinitePlace.Completion.algebraicClosureRingEquivComplex :
      AlgebraicClosure w.Completion ≃+* ℂ                          -- `_algebraMap`: it extends `extensionEmbedding w`
  instance NumberField.InfinitePlace.Completion.finiteDimensional_algebraicClosure :
      FiniteDimensional w.Completion (AlgebraicClosure w.Completion)
  instance NumberField.InfinitePlace.Completion.discreteTopology_absoluteGaloisGroup :
      DiscreteTopology (Field.absoluteGaloisGroup w.Completion)
  -- (c)  (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]   — SORRIED
  theorem LocalField.localTatePairingSha_unramified_eq_zero (A : TopRep ℤ (Field.absoluteGaloisGroup F))
      [Finite A] [DiscreteTopology A] (hA : IsDiscrete (TopRep.toRep A)) (i : ℕ) (hi : i ≤ 2)
      (x : continuousCohomology i ((TopRep.relInvariantsFunctor ℤ (inertiaSubgroup F)).obj (cartierDualSha F A)))
      (y : continuousCohomology (2 - i) ((TopRep.relInvariantsFunctor ℤ (inertiaSubgroup F)).obj A)) :
      localTatePairingSha F A hA i hi ((continuousInf (cartierDualSha F A) i (inertiaSubgroup F)).hom x)
        ((continuousInf A (2 - i) (inertiaSubgroup F)).hom y) = 0
  ```
- **Why it matters here.** NSW VIII §6: the global pairing is `∑_v ⟨x_v, y_v⟩_v`. At an infinite place `G_{K_w}` is finite and
  discrete ((b)), so the archimedean summand of NSW (7.2.17) is `inv_w` of the cup product of group cohomology
  (`ContinuousCohomology.tatePairingOfInv`, through CFT_clean's `continuousCohomologyDiscreteModelIso` and (a)'s `isoDiscreteModel`),
  `inv_w` being `Complex.invReal` transported along `K_w ≅ ℝ`, `K̄_w ≅ ℂ` ((b)'s `algebraicClosureRingEquivComplex`) at real places
  (`NumberField.InfinitePlace.Completion.brauerInv`). The sum is finite because unramified classes annihilate each other at every finite
  place: (a)'s `continuousInf_naturality` carries them through the comparison of Cartier duals
  (`localTatePairingFinitePlace_eq_zero_of_mem_unramifiedSubgroup`), reducing the annihilation to (c).
- **Not already in Mathlib / CFT_clean / local-cft.** At the pins (Mathlib `b87ed347`, CFT_clean `cf9c176`, local-cft `d74da79`):
  `grep -rn "isoDiscreteModel"` empty in all three; CFT_clean's `ContinuousInflation.lean` has the functoriality of `continuousInf` in the
  subgroup only (`continuousInflationMap_comp`, `continuousInflationMap_comp_continuousInf`), no coefficient naturality; Mathlib has no
  `Algebra v.Completion ℂ` (`NumberField/Completion/` declares only `Algebra v.Completion w.Completion`, scoped) and no discreteness or
  finiteness statement for `Field.absoluteGaloisGroup` of a completion; local-cft's `TateDuality/` never mentions inertia
  (`grep -rn "inertia" TateDuality/` hits only `EulerPoincareWild.lean`, the wild-inertia counting).
- **Retires here.** (a), (b): nothing sorried. (c) is the last `sorryAx` of `ContinuousCohomology.globalTatePairing`,
  `globalTatePairing_apply` and `eventually_localTatePairingPlace_eq_zero` (`def:pt-global-pairing`, task gcft-407). Its proof (task
  gcft-407 notes): the classes come from a finite unramified layer of `Gal(Fˢᵉᵖ/F)` (CFT_clean's joint surjectivity on `G_F ⧸ I`, the
  transport along `absoluteGaloisGroupEquivGalSepGeneral`, local-cft's `tateProfiniteι_comp_tateProfiniteContinuousCohomologyIso_hom`),
  on which the pairing is `inv` of the finite-layer cup product (CFT_clean's `dualityPairing_reflection`, `dualityPairing₁_reflection`,
  `dualityPairing₂_reflection`), which factors through the units of the layer, Tate-trivial for an unramified extension (local-cft's
  `IsUnramified.tateTrivial_integerUnits`).
- **Status.** proposed; (a), (b) proofs ready, (c) statement only (an `upstream/local-cft/` series once proved, with S106 and S110(c)).
- **Reviewer addendum (gcft-407 THIRD review, 2026-12-26, on `7ea49da` ⊇ `main` @ `b5fab5d`; verdict approve, task still `open`).** All ten
  (a)/(b) names re-verified axiom-clean by my per-name sweep; `#lint in` 0 errors in 38; (b) numbered **M92** in `TechDebt.md` Part IV. Cut-time
  notes: (a) `isoDiscreteModel` should be stated in CFT_clean next to `discreteModel` as the special case of local-cft's `isoResDiscreteModel` at the
  identity (or the latter restated through it — one iso, two spellings); `continuousInf_naturality` is a two-line consequence of `map_comp` /
  `map_congr` and belongs right after `continuousInflationMap_comp_continuousInf`. (b) `algebraComplex` must stay an `abbrev`, not an instance
  (Mathlib's `Completion/` keeps `Algebra v.Completion w.Completion` scoped for the same reason); the two instances
  (`finiteDimensional_algebraicClosure`, `discreteTopology_absoluteGaloisGroup`) are Prop-valued and safe; `Finite (Field.absoluteGaloisGroup
  w.Completion)` follows from compact + discrete by Mathlib's instance (checked on this tree) and need not be stated. (c) the statement is NSW
  (7.2.15)'s annihilation half STRENGTHENED (every degree, no hypothesis on `A`) and is TRUE (my check: the values of `Hom(A, K̄ˣ)` on `A` are roots
  of unity, so `inf x ∪ inf y = inf (x ∪' y)` with `x ∪' y ∈ H²(G_F ⧸ I_F, μ(K̄^I)) = 0`, cd `Ẑ` = 1 — NSW's own route goes through `H²(Γ, Õˣ) = 0`);
  its proof is a local-cft PR (rule 8), to be cut with S106's `inertiaSubgroup` (which it needs for the statement) and S110(c); until then the
  in-repo `sorry` is the anchored hole of `def:pt-global-pairing` and nothing else may depend on it being here. Docstring nit for the next
  session: "who state (7.2.15) for `i = 1` and for `A` unramified of order prime to" → NSW state the annihilation for every `i`, for `A` f.g.
  unramified with `#tor(A)` prime to `p`; "for `i = 1`" is the orthogonal-complement clause for infinite `A`.
- **Worker addendum (gcft-407 session 4, 2026-12-26).** (c) is PROVED and FILED: `upstream/local-cft/0004-unramified-annihilation`
  (`series.patch` against local-cft `d74da79`, two commits — the feature commit: new module
  `LocalClassFieldTheory/TateDuality/UnramifiedAnnihilation.lean`, the root import, blueprint nodes `def:inertia-subgroup-sha` and
  `thm:unramified-annihilation-sha`, `dashboard/SUMMARY.md`; and the dependency's own ledger entry, `TechDebt.md` §V.5; `README.md` with the
  adoption diff and the `upstream_check.sh` block). The series carries S106 (the inertia subgroup, which the statement needs, with
  `isClosed_inertiaSubgroup`) and S109(c)'s joint surjectivity (which the proof needs on `G_F ⧸ I_F`), verbatim; S110(c) is not needed and
  travels separately. The proof is NSW's proof of (7.2.15) on finite layers (the third review's route (B1)–(B3), with the units of the layer
  rather than the cheaper `cd Ẑ = 1` route, which would have needed a cup product on Mathlib's continuous cohomology): (B1) `G_F ⧸ I_F` is
  profinite (`QuotientGroup.totallyDisconnectedSpace_of_isClosed`, `Field.absoluteGaloisGroup.isClosed_inertiaSubgroup`), so an unramified
  class is inflated from a finite layer of it, hence from `G_F ⧸ V`, `V ⊇ I_F` (`continuousInf_comp_continuousInf`); local-cft's
  `continuousCohomologyShaIso` — a single `map` along `absoluteGaloisGroupEquivGalSepGeneral`
  (`continuousCohomologyTransportDiscreteModel_hom_eq_map`, `continuousInf_comp_continuousCohomologyTransportDiscreteModel_hom`) then
  `tateProfiniteContinuousCohomologyIso` (`tateProfiniteι` on layers) — carries it to the class of a layer `U ⊇ I'_F`, shrunk to one with
  fixed field `F_m` (`exists_le_fixedField_eq_unramifiedOfDegree`, `tateProfiniteι_hom_eq_of_le`); (B2) CFT_clean's three reflections;
  (B3) `profiniteLayerCup_eq_map` and `tateCohomologyFunctor_map_eq_zero_of_isUnramified` (roots of unity are units:
  `exists_integerUnitsRepIncl_eq_of_nsmul_eq_zero`; `Rep.exists_comp_eq_of_injective` along `quotientUnitsHom`;
  `IsUnramified.tateTrivial_integerUnits` transported by `TateTrivial.of_iso_res`). Validated in this repository first (commit `967f28f`:
  `GLOBAL-CFT GATE PASS`, census 10 → 9, `AXIOM SWEEP PASS — 4447 project decls / 7 sorryAx`, `#lint` 0 errors in 32, `globalTatePairing`
  axiom-clean, `blueprint_dag_check --lean` OK), then moved to the proposal by the next commit; the in-repo statement stays the anchored `sorry`
  of `def:pt-global-pairing` with a pointer (rule 8 (d)), its docstring nit fixed. Reverting that one commit restores the in-repo proof, should
  the operator prefer it until the bump.
- **Reviewer addendum (gcft-407 FOURTH review, 2026-12-26, on `562f895` ⊇ `main` @ `5fc5174`; verdict approve).** (c) re-verified: my own
  `scripts/upstream_check.sh` run PASSES (`LOCAL-CFT GATE PASS`, 2447 decls / 0 `sorryAx`, the new module compiled in the scratch, 0 new warnings;
  `STATEMENT-HEADERS CHANGED: 37`, all `+`, 0 `-`: additive, held for Edison under the zero policy); the series' statement is the in-repo
  statement at the kernel (`pp.all` `cmp`, 110 628 bytes), the carried S106 / S109(c) copies likewise (types + the `def`'s value); the validation
  commit `967f28f` rebuilt and swept per name by me (32 + 4 names clean). Placement of the proof: the third review's ruling stands and was
  followed — the theorem lives in local-cft, `TateDuality/UnramifiedAnnihilation.lean`, a new module rather than `AbsoluteGaloisGroupDuality.lean`
  (it needs `Unramified/MaximalUnramified` and `UnitsCohomology/PowerQuotient` besides), with the two nodes closing `chap:poitou-tate`. Cut-time
  notes for local-cft's reviewer: re-author the two commits (scratch identity `worker@global-cft.invalid`); `Rep` section → `Type*`; re-wrap the
  docstring line that begins with the word `class` (the header detector's false positive); the §V.1 mirror re-sync and the Part IV numbers for the
  Mathlib-shaped helpers (here S112 / M93). Operator: the adoption was not dry-run on a bumped tree — the `pp.all` identities make it drop-in, but
  run the global gate on the bumped tree before pushing the bump. Status: (c) filed, pending the pin bump; (a), (b) unchanged.
- **Worker addendum (gcft-407 session 5, 2026-12-26, on `21f3693` = `main`).** (1) The series revised with the cut-time cosmetics
  above (`Rep` section → `Type*`, the tensor lemmas over any commutative ring; the docstring line that began with `class` re-worded, in
  both sibling docstrings: the comparison sends the inflation of `x` to "the image of" a finite-layer class), the ledger entry updated
  accordingly; a 7-line code diff of the module, no proof touched; `upstream_check.sh` → `UPSTREAM CHECK … PASS` (`LOCAL-CFT GATE PASS`,
  2447 decls / 0 `sorryAx`), `STATEMENT-HEADERS CHANGED: 36`, the number of new declarations, all `+`. The re-authoring of the commits stays
  for the cut. (2) The adoption dry-run on a bumped tree, done in a scratch (global `main` @ `21f3693`, `localClassFieldTheory` = `d74da79` +
  the series, manifest and `.dependency-pins` of the scratch moved to the series head): the README's list of steps lacked one —
  `PoitouTate/RestrictedProduct.lean` imports named local-cft modules, so it must `public import
  LocalClassFieldTheory.TateDuality.UnramifiedAnnihilation` (in place of `AbsoluteGaloisGroupDuality` and `MaximalUnramified`, which that
  module imports publicly); without it, `Unknown constant Field.absoluteGaloisGroup.inertiaSubgroup`. The adoption is now
  `upstream/local-cft/0004-unramified-annihilation/adoption.diff` (Lean + blueprint: the three deletions, the import, the private
  `JointSurjectivity` import of `Localization.lean` dropped, the five names moved to three reused-upstream `\leanok` nodes in a last
  section of `chap:poitou-tate` — no existing node renumbered —, `def:pt-global-pairing` `\leanok` with a proof environment), with the
  bookkeeping steps in the README; on the bumped scratch: `lake build` green (7 anchored notices), `GLOBAL-CFT GATE PASS` (census 9 ≤ 9,
  `AXIOM SWEEP PASS — 4343 project decls scanned, 7 use sorryAx`), `blueprint_dag_check.py --lean` OK (244 `\leanok`, 10 to-prove),
  `globalTatePairing` and its three lemmas axiom-clean, blueprint PDF 133 pages / 0 undefined references / overfull multiset = `main`'s.
  Re-run after the branch's sync merge of `main` @ `306db63` (gcft-406): `GLOBAL-CFT GATE PASS` (census 9 ≤ 9, `AXIOM SWEEP PASS — 4345
  project decls scanned, 7 use sorryAx`), `--lean` OK, PDF overfull multiset = `main`'s; `adoption.diff` regenerated against `306db63`
  (hunks identical but for line numbers). Status: (c) filed, pending the pin bump; (a), (b) unchanged.
- **Reviewer addendum (gcft-407 FIFTH review, 2026-12-26, on the reviewed HEAD `85775c6` ⊇ `main` @ `306db63`; verdict approve, task
  still `open` by rule 8 (d)).** Both items of the session re-done by me, not read: (1) the series' module extracted from `main`'s and HEAD's
  `series.patch` and `diff`ed — exactly the seven lines the worker lists, nothing else (the theorem, the inertia subgroup and the joint
  surjectivity byte-identical, so the fourth review's kernel-level `pp.all` comparison stands); `upstream_check.sh` → `UPSTREAM CHECK … PASS`
  (`LOCAL-CFT GATE PASS`, `AXIOM SWEEP PASS — 2447 project decls scanned, 0 use sorryAx`, own-module notices 2 = the base's deprecations),
  `STATEMENT-HEADERS CHANGED: 36` with `statement-headers.txt` read: 36 `+` headers of NEW declarations, 0 `-` — additive, NOT 0, held for
  Edison; `#lint in` the module 0 errors in 36 declarations; 0 lines over 100 characters. (2) The adoption dry run re-done independently on a
  scratch clone of HEAD with `localClassFieldTheory` → MY patched scratch (head `1598933`; every other package's manifest rev checked against
  its checkout before any `lake` call), the simulated pin, the prebuilt build, `adoption.diff` applied (`git apply`, clean), the proposal
  directory deleted, baseline 9, dashboard regenerated: `lake build` green (only the six `PoitouTate` modules and the root rebuilt; 7 anchored
  notices, 0 other own-module warnings); `GLOBAL-CFT GATE PASS` (census 9 ≤ 9, 0 open proposals, `AXIOM SWEEP PASS — 4345 project decls
  scanned, 7 use sorryAx`, 0 strict sites); `blueprint_dag_check.py --lean` OK (255 nodes, 244 `\leanok` = 49 reused upstream + 195 in-repo,
  10 to-prove, all 2431 `\leanok` names resolve, depth 4); `#print axioms` `[propext, Classical.choice, Quot.sound]` for `globalTatePairing`,
  `globalTatePairing_apply`, `eventually_localTatePairingPlace_eq_zero`, `localTatePairingFinitePlace_eq_zero_of_mem_unramifiedSubgroup`,
  local-cft's `localTatePairingSha_unramified_eq_zero` and the three `Rep` lemmas (`globalTatePairing_perfect` its own `sorryAx`, gcft-408's).
  The worker's figures are reproduced exactly; the missing-import finding is real (an adoption is verified by applying it on a bumped tree,
  which statement identity alone cannot). Status: (c) filed, pending the pin bump — now mechanical: `adoption.diff` + the README's steps 5–7,
  and the global gate on the REAL bumped tree (local-cft's merge commit may carry more than this series); (a), (b) unchanged.


### S112 — the generic helpers of the unramified-annihilation proof (profinite quotients, `OpenNormalSubgroup.comap`, `Rep` factorisation and torsion, inflation transitivity, `tateProfiniteι` cocone, inflation along local-cft's transport) *(recorded by the reviewer at the gcft-407 FOURTH review, 2026-12-26, on `562f895` ⊇ `main` @ `5fc5174`; proved in the local-cft proposal `upstream/local-cft/0004-unramified-annihilation` (first in this repo at the validation commit `967f28f`), axiom-clean `[propext, Classical.choice, Quot.sound]`; (a) Mathlib-shaped — M93; (b) CFT_clean, (c) local-cft CANDIDATES; nothing sorried on them)*

- **Target.** (a) Mathlib: `QuotientGroup.totallyDisconnectedSpace_of_isClosed` in `Mathlib/Topology/Algebra/ClopenNhdofOne.lean` after
  `ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one` (or `Topology/Algebra/Group/Quotient.lean`); `OpenNormalSubgroup.comap` /
  `mem_comap` in `Mathlib/Topology/Algebra/OpenSubgroup.lean` next to `OpenSubgroup.comap`; `Rep.exists_comp_eq_of_injective`,
  `Rep.tensor_nsmul_eq_zero_of_left` / `_of_right` in `Mathlib/RepresentationTheory/Rep/Basic.lean`. (b) CFT_clean: `isDiscrete_toRep_relInvariants`,
  `coeffInfInf`, `continuousInf_comp_continuousInf` in `ContCohomology/ContinuousInflation.lean` (next to `continuousInf`, `coeffInfl`; with
  S109(c)'s `exists_layer_continuousInf_eq_of_discreteTopology` in `JointSurjectivity.lean`); `tateProfiniteι_hom_eq_of_le`, `eqToHom_tateProfiniteι`
  in `ContCohomology/Cup/Basic.lean` next to `tateProfiniteι` (CFT_clean's `Cup/CompatDeltaFstLC.lean` already has a PRIVATE morphism-level
  twin, `inflationMap_comp_tateProfiniteι` — make it public and derive the elementwise form at the cut). (c) local-cft: `coeffInfTransport`,
  `continuousCohomologyTransportDiscreteModel_hom_eq_map` (`rfl`), `continuousInf_comp_continuousCohomologyTransportDiscreteModel_hom` in
  `TateDuality/ContCohomologyBridge.lean` next to `continuousCohomologyTransportDiscreteModel`. All in the series' module
  `LocalClassFieldTheory/TateDuality/UnramifiedAnnihilation.lean`.
- **Statement.**
  ```lean
  -- (a)  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
  theorem QuotientGroup.totallyDisconnectedSpace_of_isClosed (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) :
      TotallyDisconnectedSpace (G ⧸ N)
  def OpenNormalSubgroup.comap (f : G →* N) (hf : Continuous f) (H : OpenNormalSubgroup N) : OpenNormalSubgroup G
  @[simp] theorem OpenNormalSubgroup.mem_comap : g ∈ H.comap f hf ↔ f g ∈ H
  theorem Rep.exists_comp_eq_of_injective {X P Q : Rep k G} (ι : P ⟶ Q) (hι : Function.Injective ι.hom) (f : X ⟶ Q)
      (hf : ∀ x, f.hom x ∈ Set.range ι.hom) : ∃ g : X ⟶ P, g ≫ ι = f
  theorem Rep.tensor_nsmul_eq_zero_of_right {A B : Rep ℤ G} {n : ℕ} (hB : ∀ b : B, n • b = 0) (t : (A ⊗ B : Rep ℤ G)) : n • t = 0
  -- (b)  CFT_clean-shaped, universe u, X : TopRep.{u} k G
  theorem ContinuousCohomology.isDiscrete_toRep_relInvariants (X) (hX : IsDiscrete (TopRep.toRep X)) (N : Subgroup G) [N.Normal] :
      IsDiscrete (TopRep.toRep ((TopRep.relInvariantsFunctor k N).obj X))
  theorem ContinuousCohomology.continuousInf_comp_continuousInf (X) (N : Subgroup G) [N.Normal] (W : Subgroup (G ⧸ N)) [W.Normal] (n : ℕ) :
      continuousInf ((relInvariantsFunctor k N).obj X) n W ≫ continuousInf X n N =
        map (QuotientTopGroup.map (W.comap (QuotientGroup.mk' N)) W (QuotientTopGroup.mk N) le_rfl) (coeffInfInf X N W) n ≫
          continuousInf X n (W.comap (QuotientGroup.mk' N))
  theorem ContinuousCohomology.tateProfiniteι_hom_eq_of_le (A : Rep k G) (n : ℤ) (hn : ¬ n ≤ 0) {U V : OpenNormalSubgroup G} (h : V ≤ U) (ζ) :
      (tateProfiniteι A n hn U).hom ζ = (tateProfiniteι A n hn V).hom ((inflationMap (A := A) h n.toNat).hom ζ)
  -- (c)  φ : P ≃ₜ* Q, A : TopRep.{u} k P with the discrete topology, V ≤ P, U ≤ Q normal, h : U ≤ V.comap (contHom φ.symm)
  theorem ContinuousCohomology.continuousInf_comp_continuousCohomologyTransportDiscreteModel_hom … (n : ℕ) :
      continuousInf A n V ≫ (continuousCohomologyTransportDiscreteModel φ A n).hom =
        map (QuotientTopGroup.map U V (contHom φ.symm) h) (coeffInfTransport φ A V U h) n ≫
          continuousInf (discreteModel (Rep.res φ.symm.toMulEquiv.toMonoidHom (TopRep.toRep A))) n U
  ```
- **Retires here.** Nothing sorried. They are the (B1) and (B3) steps of the proof of S111(c) (`LocalField.localTatePairingSha_unramified_eq_zero`):
  unramified classes come from a finite unramified layer, and a torsion-valued morphism into the layer units is zero on Tate cohomology. In-repo
  nothing: the validation module `PoitouTate/UnramifiedAnnihilation.lean` of commit `967f28f` was deleted at the move commit `a824d59`.
- **Why not in the dependencies yet.** Mathlib at `b87ed347`: `OpenSubgroup.comap` exists, `OpenNormalSubgroup.comap` does not (the
  `OpenNormalSubgroup` namespace has the lattice instances only); `ProfiniteGrp.ofClosedSubgroup` handles closed SUBgroups, nothing makes a quotient
  by a closed normal subgroup totally disconnected; `Rep/Basic.lean` has no factorisation-through-injective lemma. CFT_clean `cf9c176`:
  `continuousInflationMap_comp_continuousInf` / `coeffInfl` cover one inflation step, not the composite through an intermediate quotient; the
  cocone condition of `finiteLayerSystem` for `tateProfiniteι` exists only as the PRIVATE `inflationMap_comp_tateProfiniteι` of
  `Cup/CompatDeltaFstLC.lean` (morphism-level), not as a public elementwise lemma. local-cft `d74da79`:
  `continuousCohomologyTransportDiscreteModel` has no inflation-compatibility lemma (CFT_clean's `continuousInf_comp_continuousCohomologyTransport`
  is the automorphism case).
- **Status.** proposed; (a) numbered M93; (b), (c) dependency candidates without an M-number. They land in local-cft with proposal 0004 and are
  re-filed upstream from there (local-cft's §V.5 entry for the series names them as its own Mathlib asks / CFT_clean candidates). Cut-time notes:
  the `Rep` section is universe-monomorphic (`{k G : Type}`) in the series — `Type*` at the cut; `eqToHom_tateProfiniteι` is a `subst; rfl` and may
  be inlined.

### S113 — degree-`1` continuous cohomology by crossed homomorphisms; elementwise homology in `TopModuleCat` *(filed by the gcft-406 worker, session 3, 2026-12-26, on `main` @ `21f3693` + gcft-406; built in-repo, axiom-clean `[propext, Classical.choice, Quot.sound]`; (a), (b) Mathlib-shaped, (c) a local-cft dependency-change CANDIDATE; nothing sorried on them)*

- **Target.** (a) `Mathlib/Algebra/Category/ModuleCat/Topology/Homology.lean`, after `TopModuleCat.isColimitCoker` (the explicit
  kernel and cokernel are already there; the three lemmas transport along `IsLimit.conePointUniqueUpToIso` /
  `IsColimit.coconePointUniqueUpToIso` from Mathlib's `HomologicalComplex.cyclesIsKernel` / `homologyIsCokernel`).
  (b) `Mathlib/RepresentationTheory/Homological/ContCohomology/LowDegree.lean`, after `zeroIso` (needs `Functoriality.lean` for
  `cocyclesMap` / `π_map`); it is the degree-`1` half of the file's TODO "Give the usual description of cochains in terms of
  `n`-ary functions". (c) local-cft `LocalClassFieldTheory/TateDuality/GaloisGroupBridge.lean`, after
  `Field.absoluteGaloisGroupEquivGalSepGeneral_apply`.
- **Statement.**
  ```lean
  -- (a)  {R : Type u} [Ring R] [TopologicalSpace R] {c : ComplexShape ι} (K : HomologicalComplex (TopModuleCat.{w} R) c)
  theorem TopModuleCat.homologyπ_surjective (i j : ι) (hi : c.prev j = i) : Function.Surjective (K.homologyπ j).hom
  theorem TopModuleCat.exists_toCycles_eq_of_homologyπ_eq_zero (i j : ι) (hi : c.prev j = i) {z : K.cycles j}
      (hz : (K.homologyπ j).hom z = 0) : ∃ b : K.X i, (K.toCycles i j).hom b = z
  theorem TopModuleCat.iCycles_injective (i j : ι) (hj : c.next i = j) : Function.Injective (K.iCycles i).hom
  -- (b)  {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k], G, H topological groups, X : TopRep k G
  noncomputable def ContinuousCohomology.cocycleOneEval (z : cocycles X 1) : C(G, X)   -- g ↦ z(1)(g)
  theorem ContinuousCohomology.cocycleOneEval_mul (z) (g h : G) :
      cocycleOneEval z (g * h) = cocycleOneEval z g + X.ρ g (cocycleOneEval z h)
  theorem ContinuousCohomology.cocycleOneEval_injective : Function.Injective (cocycleOneEval (X := X))
  theorem ContinuousCohomology.cocycleOneEval_cocyclesMap (φ : H →ₜ* G) (f : res φ X ⟶ Y) (z) (h : H) :
      cocycleOneEval (cocyclesMap φ f 1 |>.hom z) h = f.hom (cocycleOneEval z (φ h))
  theorem ContinuousCohomology.π_one_surjective (X) : Function.Surjective (π X 1).hom
  theorem ContinuousCohomology.exists_cocycleOneEval_eq_sub {z} (hz : (π X 1).hom z = 0) :
      ∃ a : X, ∀ g : G, cocycleOneEval z g = X.ρ g a - a
  -- (c)
  theorem Field.coe_absoluteGaloisGroupEquivGalSepGeneral_apply (ρ : absoluteGaloisGroup K) (y : SeparableClosure K) :
      ((absoluteGaloisGroupEquivGalSepGeneral K ρ y : SeparableClosure K) : AlgebraicClosure K) =
        DFunLike.coe (F := Gal(AlgebraicClosure K/K)) ρ (y : AlgebraicClosure K)
  ```
  plus the helpers `oneCochainEval`, `cocycleOneEval_apply` (`rfl`), `iCycles_one_apply_apply`, `cocycleOneEval_one`, `cocycleOneEval_inv`,
  `cocycleOneEval_conj`, `homogeneousCochains_one_apply_mul`, `homogeneousCochains_zero_apply_mul`, `homogeneousCochains_d_one_apply`,
  `homogeneousCochains_d_zero_apply`.
- **Not already in Mathlib / the dependencies.** At the pins: Mathlib `b87ed347`'s `ContCohomology/LowDegree.lean` stops at `H⁰`
  (`zeroIso`; no `cocycles X 1` lemma), `Functoriality.lean` has no elementwise lemma; `Algebra/Category/ModuleCat/Topology/Homology.lean`
  has the `CategoryWithHomology` instance and `cokerπ_surjective` only; CFT_clean `cf9c176e` has `LowDegree.lean` (`π_zeroIso_hom`,
  `cocycles₀Iso_hom_kerι`, `zeroIso_naturality`) and its own continuous cochain model `contCohomology` (not Mathlib's
  `continuousCohomology`), no crossed-homomorphism description of Mathlib's `H¹`; local-cft `d74da79` has
  `absoluteGaloisGroupEquivGalSepGeneral_apply` (`= restrictSeparableClosure K σ`) and no elementwise form.
- **Retires here.** Nothing sorried; at the cut the in-repo copies are deleted and `ShaOneFinite.lean` imports them.
- **Consumers.** `ContinuousCohomology.finite_tateShafarevich_one` (the degree-`1` case of `thm:pt-sha-finite`, gcft-406) only.
- **Reviewer (gcft-406 THIRD review, 2026-12-26).** Numbered **M94** ((a)/(b)) in `TechDebt.md` Part IV; (c) a local-cft candidate, no M-number. Verified: axiom-clean ×24, `#lint` 0 errors, from-source recompile silent, the generic closure Mathlib-only (0 CFT_clean constants; local-cft only through (c)). Cut-time notes: (b)'s `cocycleOneEval_apply` is `rfl` and may be inlined as the `simp` normal form; the `TopRep.{max v w}` carrier universe of (b) is Mathlib's own; add `Field.absoluteGaloisGroup.mul_apply` (`rfl`) to the `AbsoluteGaloisGroup.lean` cut so the consumer's one soft `change` can go.
