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
| S1 | `Ring.HasFiniteQuotients 𝔽_q[X]` and for function-field rings of integers | `RingTheory/Ideal/Quotient/HasFiniteQuotients`, `NumberTheory/FunctionField` | `thm:polynomial-finite-quotients`, `thm:function-field-finite-quotients` | proposed |
| S2 | Finite residue field of `v.adicCompletionIntegers K` under `HasFiniteQuotients R` | `RingTheory/DedekindDomain/AdicValuation/Completion` | `thm:adic-residue-finite` | proposed |
| S3 | `CompactSpace (v.adicCompletionIntegers K)`, `LocallyCompactSpace (v.adicCompletion K)` | same | `thm:adic-locally-compact` | proposed |
| S4 | `IsNonarchimedeanLocalField (v.adicCompletion K)` (the gateway instance) | same (or `Topology/Algebra/Valued/LocalField`) | `thm:adic-is-local-field` | proposed (also a local-cft dependency-change candidate) |
| S5 | `LocallyCompactSpace (FiniteAdeleRing R K)` / `(NumberField.AdeleRing (𝓞 K) K)` | `RingTheory/DedekindDomain/FiniteAdeleRing`, `NumberTheory/NumberField/AdeleRing` | `thm:finite-adele-locally-compact` | proposed |
| S6 | `K` discrete and `𝔸_K / K` compact | `NumberTheory/NumberField/AdeleRing` | `thm:adele-discrete-cocompact` | proposed |
| S7 | `IsEmpty (NumberField.InfinitePlace K)` in positive characteristic | `NumberTheory/NumberField/InfinitePlace/Basic` | `thm:infinite-place-global` | proposed |
| S8 | The `S`-unit theorem (`Set.unit K` f.g. of rank `#S − 1`), declared TODO in Mathlib's `SInteger.lean` | `NumberTheory/NumberField/Units/…` / `RingTheory/DedekindDomain/SInteger` | `thm:s-unit-theorem` | proposed |
| S9 | Non-cyclic Kummer theory (`K(Δ^{1/n})`, the Kummer pairing, `[L:K] = [Δ:Kˣⁿ]`) | `FieldTheory/KummerExtension` | `def:kummer-pairing`, `thm:kummer-galois-abelian`, `thm:kummer-correspondence` | proposed |
| S10 | Extensions of adic completions `K_v → L_w` (`Algebra`, `FiniteDimensional`, `ValuativeExtension`, `[L_w:K_v] = e f`) | `RingTheory/DedekindDomain/AdicValuation/Ramification` | `def:local-extension`, `thm:local-degree` | proposed |
| S11 | Decomposition group `≃*` local Galois group `Gal(L_w/K_v)` | `NumberTheory/RamificationInertia/HilbertTheory` (+ completions) | `thm:decomposition-equiv-local-galois` | proposed |
| S12 | Galois action on adèles, idèles and idèle classes | `NumberTheory/NumberField/AdeleRing` | `def:idele-galois-action`, `thm:idele-galois-action-continuous` | proposed |
| S13 | Moduli and ray class groups | new `NumberTheory/NumberField/RayClassGroup` | `def:modulus`, `def:ray-class-group`, `thm:ray-class-group-finite` | proposed |
| S14 | Function-field places at infinity | `NumberTheory/FunctionField` | `def:ff-infinite-places`, `thm:ff-places-partition` | proposed |
| S15 | Restriction and Galois translates of discrete valuation subrings are discrete valuation rings | `RingTheory/Valuation/Discrete/IsDiscreteValuationRing`, `RingTheory/Valuation/ValuationSubring` | `def:place-action` (sorry-free, gcft-141) | proposed (→ `TechDebt.md` M4) |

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
- **Status.** proposed

### S2 — finite residue field of `adicCompletionIntegers`
- **Target.** `Mathlib/RingTheory/DedekindDomain/AdicValuation/Completion.lean`.
- **Statement.** `IsLocalRing.ResidueField (v.adicCompletionIntegers K) ≃+* R ⧸ v.asIdeal` and
  `instance [Ring.HasFiniteQuotients R] : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K))`.
- **Not already in Mathlib.** `#synth Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K))` fails for a number
  field `K`; no `residueField` lemma in the completion files (grep).
- **Retires here.** `thm:adic-residue-finite`.
- **Status.** proposed

### S3 — compact integers, locally compact completion
- **Target.** same file as S2.
- **Statement.** `instance [Ring.HasFiniteQuotients R] : CompactSpace (v.adicCompletionIntegers K)`,
  `instance [Ring.HasFiniteQuotients R] : LocallyCompactSpace (v.adicCompletion K)`, from
  `Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField` + S2.
- **Not already in Mathlib.** both `#synth`s fail for a number field.
- **Retires here.** `thm:adic-locally-compact`.
- **Status.** proposed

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
- **Status.** proposed

### S5 — local compactness of the (finite) adèle ring
- **Target.** `Mathlib/RingTheory/DedekindDomain/FiniteAdeleRing.lean`, `Mathlib/NumberTheory/NumberField/AdeleRing.lean`.
- **Statement.** `instance : LocallyCompactSpace (FiniteAdeleRing R K)` (from `RestrictedProduct.locallyCompactSpace_of_addGroup`
  + S3) and `instance : LocallyCompactSpace (NumberField.AdeleRing (𝓞 K) K)`.
- **Not already in Mathlib.** both `#synth`s fail; `RestrictedProduct.locallyCompactSpace_of_addGroup` exists with exactly
  the hypotheses S3 supplies.
- **Retires here.** `thm:finite-adele-locally-compact`.
- **Status.** proposed

### S6 — `K` discrete and cocompact in `𝔸_K`
- **Target.** `Mathlib/NumberTheory/NumberField/AdeleRing.lean`.
- **Statement.** `DiscreteTopology (NumberField.AdeleRing.principalSubgroup (𝓞 K) K)` and
  `CompactSpace (NumberField.AdeleRing (𝓞 K) K ⧸ NumberField.AdeleRing.principalSubgroup (𝓞 K) K)`.
- **Not already in Mathlib.** the `CompactSpace` `#synth` fails; `principalSubgroup` exists as an `AddSubgroup` with no
  topological lemma.
- **Retires here.** `thm:adele-discrete-cocompact` (and through it compactness of `C_K^0`, `thm:idele-class-one-compact`).
- **Status.** proposed

### S7 — no infinite places in positive characteristic
- **Target.** `Mathlib/NumberTheory/NumberField/InfinitePlace/Basic.lean`.
- **Statement.** `instance [CharP K p] [Fact p.Prime] : IsEmpty (NumberField.InfinitePlace K)` (a ring hom `K →+* ℂ`
  forces characteristic `0`).
- **Not already in Mathlib.** `#synth IsEmpty (NumberField.InfinitePlace F)` fails for `[CharP F 5]`.
- **Retires here.** `thm:infinite-place-global` (`S_∞ = ∅` for function fields, needed by every `S ⊇ S_∞` hypothesis).
- **Status.** proposed

### S8 — the `S`-unit theorem
- **Target.** Mathlib's `SInteger.lean` states it as a TODO; natural home next to `NumberField.Units.rank`.
- **Statement.** for a number field and a finite `S : Set (HeightOneSpectrum (𝓞 K))`: `Module.Finite ℤ (Additive (S.unit K))`
  and `Module.finrank ℤ (Additive (S.unit K) ⧸ torsion) = NumberField.Units.rank K + #S`.
- **Not already in Mathlib.** `Set.unit`, `Set.unitEquivUnitsInteger` exist (checked); no rank statement (grep for
  `unit.*rank` in `SInteger`/`Units` finds only the Dirichlet rank of `(𝓞 K)ˣ`).
- **Retires here.** `thm:s-unit-theorem` (hard node 3's arithmetic input via `thm:s-units-log-lattice`).
- **Status.** proposed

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
- **Status.** proposed

### S10 — extensions of adic completions
- **Target.** `Mathlib/RingTheory/DedekindDomain/AdicValuation/Ramification.lean`.
- **Statement.** scaffold `GlobalClassFieldTheory/Galois/PlacesOver.lean`:
  `IsDedekindDomain.HeightOneSpectrum.adicCompletion.algebraOfLiesOver K L v w` (the completion of `K → L`),
  `adicCompletion.finiteDimensional_of_liesOver`, `adicCompletion.valuativeExtension_of_liesOver`,
  `finrank_adicCompletion_eq_ramificationIdx_mul_inertiaDeg` (`[L_w : K_v] = e(w|v) f(w|v)`).
- **Not already in Mathlib.** `uniformContinuous_algebraMap_liesOver` exists (same file) but no algebra between the
  completions; the analogue exists only for infinite places (`AbsoluteValue.Completion.algebraOfLiesOver`,
  `NumberField/Completion/LiesOverInstances.lean`).
- **Retires here.** `def:local-extension`, `thm:local-degree`.
- **Status.** proposed

### S11 — decomposition groups are local Galois groups
- **Target.** `Mathlib/NumberTheory/RamificationInertia/HilbertTheory.lean` (with S10).
- **Statement.** scaffold `GlobalClassFieldTheory/Galois/DecompositionGroup.lean`:
  `IsGlobalField.FinitePlace.decompositionGroupMulEquivGal : G_w ≃* Gal(L_w/K_v)` with `_apply` (in Mathlib form: for
  Dedekind `A ⊆ B`, `L/K` Galois, `w ∣ v`, `stabilizer Gal(L/K) w ≃* Gal(L_w/K_v)` by continuous extension).
- **Not already in Mathlib.** `IsDecompositionField` (HilbertTheory) is purely algebraic; no completion appears (grep
  `adicCompletion` in `RamificationInertia/`: none). The infinite-place analogue is also absent.
- **Retires here.** `thm:decomposition-restrict`, `thm:decomposition-card`, `thm:decomposition-equiv-local-galois`.
- **Status.** proposed

### S12 — the Galois action on adèles and idèle classes
- **Target.** `Mathlib/NumberTheory/NumberField/AdeleRing.lean`.
- **Statement.** scaffold `GlobalClassFieldTheory/IdeleCohomology/GaloisAction.lean`:
  `MulSemiringAction Gal(L/K) (AdeleRing L)` (pinned componentwise by `AdeleRing.galAction_apply`), the induced
  `MulDistribMulAction` on `IdeleClassGroup L`, continuity (`AdeleRing.continuous_galAction`), `J_L^G = J_K`,
  `C_L^G = C_K`.
- **Not already in Mathlib.** `NumberField.IdeleClassGroup` is a bare quotient; no action on `AdeleRing`/`IdeleGroup`
  (grep `MulSemiringAction`, `MulAction` in `AdeleRing.lean`: none); Mathlib has only
  `MulAction Gal(K/k) (InfinitePlace K)` (`InfinitePlace/Ramification.lean`).
- **Retires here.** `def:idele-galois-action`, `thm:idele-galois-action-continuous`, `thm:idele-invariants`,
  `thm:idele-class-invariants`.
- **Status.** proposed

### S13 — moduli and ray class groups
- **Target.** a new `Mathlib/NumberTheory/NumberField/RayClassGroup.lean` (next to `ClassNumber.lean`).
- **Statement.** scaffold `GlobalClassFieldTheory/IdealTheoretic/Modulus.lean`: `NumberField.Modulus K` (nonzero
  `𝔪_f : Ideal (𝓞 K)` and a finite set of real places), `Modulus.idealsCoprime`, `Modulus.raySubgroup`,
  `NumberField.RayClassGroup 𝔪 := I^𝔪 / P_{𝔪,1}`, `RayClassGroup.finite`, `RayClassGroup.toClassGroup_surjective`.
- **Not already in Mathlib.** grep `RayClassGroup`, `rayClass`, `Modulus` in `NumberTheory/`: none (only `ClassGroup`).
- **Retires here.** `def:modulus`, `def:ray-class-group`, `thm:ray-class-group-finite`.
- **Status.** proposed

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
- **Status.** proposed

Entry S15 was added 2026-11-21 by `gcft-141-place-action`, which built (sorry-free) the Mathlib-shaped lemmas
it needed under `ValuationSubring`; probed by name against the pinned Mathlib `6c9a0a07` + CFT_clean + local-cft
in a `lake env lean` scratch (none exists).

### S15 — restriction and Galois translates of discrete valuation subrings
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
- **Status.** proposed — graduated to `TechDebt.md` Part IV **M4** at the gcft-141 review (statements proved, target
  files fixed)
