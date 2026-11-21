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
